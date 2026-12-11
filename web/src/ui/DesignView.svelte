<script lang="ts">
  import { encodeShare, SHARE_WARN } from '../core/doc';
  import { contraCells, describeContra, findContra, startMarks } from '../core/marks';
  import type { PuzzleData } from '../core/types';
  import { emptyBinairo, parsePicture, printPicture } from '../games/binairo';
  import { modelOf } from '../games';
  import { parseClues, printClues, sudokuUnits } from '../games/sudoku';
  import { entryHash, router } from '../state/router.svelte';
  import { solveInWorker } from '../strategies/client';
  import type { SolveResult } from '../strategies/engine';
  import { workspace, type Entry } from '../state/workspace.svelte';
  import BinairoBoard from './boards/BinairoBoard.svelte';
  import SudokuEditor from './boards/SudokuEditor.svelte';
  import Panel from './panels/Panel.svelte';
  import { copy, downloadDoc, shareUrl } from './util';

  let { entry }: { entry: Entry } = $props();

  const puzzle = $derived(entry.puzzle);
  const locked = $derived(entry.locked);
  const model = $derived(modelOf(puzzle));
  const start = $derived(startMarks(model));
  const contra = $derived(findContra(model, start));
  /** Cells to show in red: for sudoku every clue that repeats in a row, column or box. */
  const conflicts = $derived.by(() => {
    if (puzzle.game !== 'sudoku') return contra ? contraCells(model, contra) : [];
    const c = parseClues(puzzle.spec);
    const out = new Set<number>();
    for (const u of sudokuUnits)
      for (const a of u)
        for (const b of u) if (a < b && c[a] && c[a] === c[b]) out.add(a).add(b);
    return [...out];
  });

  let report = $state<(SolveResult & { ms: number }) | null>(null);
  let searching = $state(false);
  let toast = $state<string | null>(null);
  let hover = $state<string | null>(null);

  // Re-run the solver (in the worker) after each edit, debounced.
  $effect(() => {
    const p: PuzzleData = { game: puzzle.game, rows: puzzle.rows, cols: puzzle.cols, spec: puzzle.spec, meta: {} };
    searching = true;
    const t = setTimeout(() => {
      solveInWorker(p)
        .then((r) => {
          report = r;
          searching = false;
        })
        .catch(() => {});
    }, 150);
    return () => clearTimeout(t);
  });

  function setPuzzle(patch: Partial<PuzzleData>) {
    if (locked) return;
    workspace.update(entry.id, { puzzle: { ...puzzle, ...patch, meta: { ...puzzle.meta, ...(patch.meta ?? {}) } } });
  }

  function setClue(k: number, d: number) {
    const c = parseClues(puzzle.spec);
    if (c[k] === d) return;
    c[k] = d;
    setPuzzle({ spec: printClues(c) });
  }

  function cycleCell(b: number, back: boolean) {
    const s = parsePicture(puzzle.rows, puzzle.cols, puzzle.spec);
    const order = [-1, 1, 0];
    const at = order.indexOf(s.given[b]);
    s.given[b] = order[(at + (back ? 2 : 1)) % 3];
    setPuzzle({ spec: printPicture(s) });
  }

  function cycleSign(dir: 'right' | 'down', b: number, back: boolean) {
    const s = parsePicture(puzzle.rows, puzzle.cols, puzzle.spec);
    const order = [-1, 1, 0];
    const arr = dir === 'right' ? s.right : s.down;
    arr[b] = order[(order.indexOf(arr[b]) + (back ? 2 : 1)) % 3];
    setPuzzle({ spec: printPicture(s) });
  }

  function resize(rows: number, cols: number) {
    if (rows === puzzle.rows && cols === puzzle.cols) return;
    const has = /[01=xX×]/.test(puzzle.spec.replace(/\|/g, ''));
    if (has && !confirm('Changing the size clears the board. Continue?')) return;
    setPuzzle({ rows, cols, spec: printPicture(emptyBinairo(rows, cols)) });
  }

  function clearAll() {
    if (!confirm('Clear every clue?')) return;
    setPuzzle({ spec: puzzle.game === 'sudoku' ? '.'.repeat(81) : printPicture(emptyBinairo(puzzle.rows, puzzle.cols)) });
  }

  function startSolving() {
    workspace.update(entry.id, { locked: true });
    router.go(entryHash(entry.id, 'solve'));
  }

  function fork() {
    const e = workspace.add({
      puzzle: { ...puzzle, meta: { ...puzzle.meta, name: `${puzzle.meta.name ?? 'puzzle'} (fork)` } },
      locked: false,
    });
    router.go(entryHash(e.id, 'design'));
  }

  function remove() {
    if (!confirm('Delete this puzzle and its proof from this browser?')) return;
    workspace.remove(entry.id);
    router.go('#/');
  }

  async function share() {
    const url = shareUrl(await encodeShare({ version: 1, puzzle }));
    const ok = await copy(url);
    toast = url.length > SHARE_WARN ? 'link is long; consider downloading the JSON' : ok ? `link copied (${url.length} chars)` : url;
    setTimeout(() => (toast = null), 2500);
  }

  const SIZES = [4, 6, 8, 10, 12, 14];
</script>

<div class="design" data-game={puzzle.game}>
  <main class="stage">
    {#if locked}
      <div class="banner">
        <span class="warn">locked</span> — its proof has started, so the clues are fixed.
        <button onclick={fork}>fork as a new puzzle</button>
      </div>
    {/if}
    <div class="boardbox">
      {#if puzzle.game === 'sudoku'}
        <SudokuEditor clues={parseClues(puzzle.spec)} readonly={locked} onchange={setClue} {conflicts} />
      {:else}
        <BinairoBoard
          rows={puzzle.rows}
          cols={puzzle.cols}
          spec={puzzle.spec}
          marks={start}
          editing={!locked}
          hl={contra ? { cells: conflicts, items: [], tone: 'bad', text: '' } : null}
          oncell={cycleCell}
          onsign={cycleSign}
          onhover={(t) => (hover = t)}
        />
      {/if}
    </div>
    <div class="hintline dim">
      {#if hover}{hover}{:else if puzzle.game === 'binairo' && !locked}click a cell to cycle empty → ● → ○ · click the gap between cells to cycle none → = → × · right-click goes back{/if}
    </div>
  </main>

  <aside class="side">
    <Panel id="d-puzzle" title="puzzle">
      <label>name <input value={puzzle.meta.name ?? ''} disabled={locked} oninput={(e) => setPuzzle({ meta: { name: e.currentTarget.value } })} placeholder="untitled" /></label>
      <label>author <input value={puzzle.meta.author ?? ''} disabled={locked} oninput={(e) => setPuzzle({ meta: { author: e.currentTarget.value } })} /></label>
      <label>source <input value={puzzle.meta.source ?? ''} disabled={locked} oninput={(e) => setPuzzle({ meta: { source: e.currentTarget.value } })} /></label>
      {#if puzzle.game === 'binairo'}
        <label
          >size
          <span class="size">
            <select value={puzzle.rows} disabled={locked} onchange={(e) => resize(+e.currentTarget.value, puzzle.cols)}>
              {#each SIZES as n}<option value={n}>{n}</option>{/each}
            </select>
            ×
            <select value={puzzle.cols} disabled={locked} onchange={(e) => resize(puzzle.rows, +e.currentTarget.value)}>
              {#each SIZES as n}<option value={n}>{n}</option>{/each}
            </select>
          </span>
        </label>
      {/if}
    </Panel>

    <Panel id="d-check" title="check">
      {#if contra}
        <p class="bad">✗ the clues break a rule: {describeContra(model, contra)}</p>
      {:else}
        <p class="ok">✓ the clues break no rule</p>
      {/if}
      <p>
        {#if searching}<span class="dim">solver: searching…</span>
        {:else if report}
          {#if !report.complete}<span class="warn">solver: gave up after {(report.ms / 1000).toFixed(1)}s ({report.solutions.length} found)</span>
          {:else if report.solutions.length === 0}<span class="bad">solver: no solution</span> <span class="dim">→ prove it empty</span>
          {:else if report.solutions.length === 1}<span class="ok">solver: one solution</span> <span class="dim">→ prove it unique</span>
          {:else}<span class="warn">solver: several solutions</span> <span class="dim">→ prove multiple</span>{/if}
          <span class="faint">· {report.nodes} nodes, {report.ms.toFixed(0)} ms</span>
        {/if}
      </p>
      <p class="faint">The solver is a hint for designing. Only the proof you build is checked by Lean.</p>
    </Panel>

    <Panel id="d-actions" title="actions">
      <div class="row">
        {#if !locked}
          <button class="primary" onclick={startSolving}>▶ start solving (locks the clues)</button>
        {:else}
          <button class="primary" onclick={() => router.go(entryHash(entry.id, 'solve'))}>▶ go to the proof</button>
        {/if}
      </div>
      <div class="row">
        <button onclick={share}>⧉ share puzzle</button>
        <button onclick={() => downloadDoc({ version: 1, puzzle }, 'puzzle')}>⇩ download</button>
        {#if !locked}<button onclick={clearAll}>clear</button>{/if}
        <button onclick={fork}>fork</button>
        {#if !entry.catalogId}<button class="danger" onclick={remove}>delete</button>{/if}
      </div>
      {#if toast}<p class="dim">{toast}</p>{/if}
    </Panel>
  </aside>
</div>

<style>
  .design {
    display: grid;
    grid-template-columns: minmax(0, 1fr) 360px;
    gap: 10px;
    padding: 10px;
    height: calc(100vh - 38px);
  }
  .stage {
    display: flex;
    flex-direction: column;
    align-items: center;
    gap: 8px;
    min-height: 0;
  }
  .banner {
    display: flex;
    gap: 10px;
    align-items: center;
    padding: 4px 10px;
    border: 1px dashed var(--warn);
    border-radius: 4px;
  }
  .boardbox {
    flex: 1 1 0;
    min-height: 0;
    width: 100%;
    display: grid;
    place-items: center;
  }
  .hintline {
    min-height: 20px;
    font-size: 12px;
    text-align: center;
  }
  .side {
    display: flex;
    flex-direction: column;
    gap: 8px;
    overflow: auto;
  }
  label {
    display: grid;
    grid-template-columns: 60px 1fr;
    align-items: center;
    gap: 8px;
    margin-bottom: 6px;
    color: var(--dim);
  }
  .size {
    display: flex;
    gap: 6px;
    align-items: center;
  }
  p {
    margin: 0 0 6px;
  }
  .row {
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
    margin-bottom: 6px;
  }
  .danger:hover {
    border-color: var(--bad) !important;
    color: var(--bad);
  }
  @media (max-width: 900px) {
    .design {
      grid-template-columns: 1fr;
      height: auto;
    }
  }
</style>
