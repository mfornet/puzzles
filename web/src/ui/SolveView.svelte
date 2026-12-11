<script lang="ts">
  import { onMount, tick } from 'svelte';
  import { encodeShare, SHARE_WARN } from '../core/doc';
  import { describeContra } from '../core/marks';
  import type { ProofDoc } from '../core/types';
  import { Session } from '../state/session.svelte';
  import { settings, STRATEGIES, type Mode } from '../state/settings.svelte';
  import type { Entry } from '../state/workspace.svelte';
  import Board from './boards/Board.svelte';
  import Panel from './panels/Panel.svelte';
  import { copy, downloadDoc, shareUrl, slug } from './util';

  let { entry }: { entry: Entry } = $props();

  // One session per mounted view (the parent keys this component by entry id).
  // svelte-ignore state_referenced_locally
  const s = new Session(entry);
  const model = s.model;
  const puzzle = s.entry.puzzle;

  let hover = $state<string | null>(null);
  /** What a plain click assumes: the item on (`=4`, black) or off (`≠4`, white). Right-click flips it. */
  let clickOn = $state(true);
  let toast = $state<{ text: string; tone: string } | null>(null);
  let toastTimer: ReturnType<typeof setTimeout>;
  let logEl = $state<HTMLDivElement>();

  const stats = $derived.by(() => s.stats());
  const claim = $derived.by(() => s.claim());
  const view = $derived.by(() => s.view());
  const node = $derived.by(() => s.focusNode());
  const path = $derived.by(() => {
    void s.rev;
    return s.tree.has(s.focus) ? s.tree.path(s.focus) : [];
  });
  const openCount = $derived(stats.open);
  const solved = $derived.by(() => s.solvedLeaves());
  const buttons = $derived(STRATEGIES.filter((st) => settings.mode(s.game, st.id) === 'button'));
  const LOG_SHOW = 150;
  let logAll = $state(false);
  const logStart = $derived(logAll ? 0 : Math.max(0, s.log.length - LOG_SHOW));

  function say(text: string, tone = 'dim') {
    toast = { text, tone };
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => (toast = null), 2600);
  }

  $effect(() => {
    if (s.error) {
      say(s.error, 'bad');
      s.error = null;
    }
  });

  // Keep the log scrolled to the newest line, unless stepping through it.
  $effect(() => {
    void s.log.length;
    if (s.viewing === null && logEl) tick().then(() => logEl && (logEl.scrollTop = logEl.scrollHeight));
  });
  $effect(() => {
    if (s.viewing !== null && logEl) {
      const row = logEl.querySelector(`[data-k="${s.viewing}"]`);
      row?.scrollIntoView({ block: 'nearest' });
    }
  });

  function doc(final: boolean): ProofDoc {
    const c = final ? s.finalClaim() : null;
    // Field order: puzzle, claim, then the (long) tree.
    return {
      version: 1,
      puzzle: { ...puzzle, meta: { ...puzzle.meta } },
      ...(c ? { claim: c } : {}),
      tree: s.tree.toJson(),
    };
  }

  function exportLean() {
    const v = s.verify();
    if (!v.ok) return say(`the tree does not check: ${v.errors[0]}`, 'bad');
    const d = doc(true);
    if (!d.claim) return say('the proof is not finished yet', 'warn');
    downloadDoc(d, 'proof');
    say(`exported a ${d.claim.kind} proof · check it with #check_proof`, 'ok');
  }

  async function share(withProof: boolean) {
    const d = withProof ? doc(false) : { version: 1 as const, puzzle };
    const url = shareUrl(await encodeShare(d));
    const ok = await copy(url);
    if (url.length > SHARE_WARN)
      say(`link is ${(url.length / 1024).toFixed(0)} KB — long; consider "save draft" instead${ok ? ' (copied anyway)' : ''}`, 'warn');
    else say(ok ? `link copied (${url.length} chars)` : url, ok ? 'ok' : 'dim');
  }

  function onkey(e: KeyboardEvent) {
    const t = e.target as HTMLElement;
    if (t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA' || t.tagName === 'SELECT')) return;
    const mod = e.metaKey || e.ctrlKey;
    if (mod && e.key.toLowerCase() === 'z') {
      e.preventDefault();
      if (e.shiftKey) s.redo();
      else s.undo();
    } else if (mod && e.key.toLowerCase() === 'y') {
      e.preventDefault();
      s.redo();
    } else if (e.key === 'Escape') s.viewStep(null);
    else if (s.viewing !== null && e.key === 'ArrowLeft') s.viewStep(s.viewing - 1);
    else if (s.viewing !== null && e.key === 'ArrowRight') s.viewStep(s.viewing + 1);
    else if (!mod && e.key === 'n') s.nextOpen(1);
    else if (!mod && e.key === 'N') s.nextOpen(-1);
    else if (!mod && e.key === 'f' && settings.mode(s.game, 'forced-moves') !== 'hidden') s.forced();
  }

  onMount(() => {
    addEventListener('keydown', onkey);
    const flush = () => s.flush();
    addEventListener('beforeunload', flush);
    addEventListener('pagehide', flush);
    return () => {
      removeEventListener('keydown', onkey);
      removeEventListener('beforeunload', flush);
      removeEventListener('pagehide', flush);
      s.flush();
    };
  });

  const claimTone = (k: string | undefined) => (k === 'unique' ? 'ok' : k === 'empty' ? 'bad' : k === 'multiple' ? 'warn' : 'dim');
  const MODES: Mode[] = ['auto', 'button', 'hidden'];
  const byVar = (by: string) => `var(--by-${STRATEGIES.some((x) => x.id === by) ? by : 'user'})`;

  function stepSolved(dir: number) {
    if (!solved.length) return;
    const at = solved.indexOf(s.focus);
    s.goto(solved[(((at < 0 ? (dir > 0 ? -1 : 0) : at) + dir) % solved.length + solved.length) % solved.length]);
  }
</script>

<div class="solve" data-game={s.game}>
  <main class="stage">
    <div class="pathbar" title="assumptions on the way to this leaf">
      <span class="chip root" class:here={path.length === 0}>start</span>
      {#each path as p, k (p.node)}
        <span class="sep">›</span>
        <span class="chip" class:on={p.value} class:last={k === path.length - 1}>
          {model.label(p.item, p.value)}
          <button class="x" title="prune: forget everything from this split down" onclick={() => s.prune(p.node)}>✕</button>
        </span>
      {/each}
      {#if path.length > 14}<span class="dim depth">depth {path.length}</span>{/if}
    </div>

    <div class="boardbox" class:viewing={!view.live}>
      <Board
        {puzzle}
        marks={view.marks}
        hl={view.hl}
        interactive={view.live && node.kind === 'open'}
        onsplit={(i, v) => s.split(i, clickOn ? v : !v)}
        onhover={(t) => (hover = t)}
      />
    </div>

    <div class="hintline">
      {#if !view.live}
        <span class="warn">◷ step {s.viewing! + 1}/{s.log.length}</span>
        <span>{view.hl?.text}</span>
        <span class="dim">← → to step · esc to return</span>
      {:else if node.kind === 'contra'}
        <span class="bad">✗ closed</span> <span>{describeContra(model, node.rule!)}</span>
      {:else if node.kind === 'solved'}
        <span class="ok">✓ solved leaf</span> <span class="dim">{solved.indexOf(node.id) + 1} of {solved.length}</span>
      {:else if s.flash}
        <span class={s.flash.tone === 'bad' ? 'bad' : s.flash.tone === 'ok' ? 'ok' : 'focus'}>{s.flash.text}</span>
      {:else if hover}
        <span class="dim">{hover}</span>
      {:else if openCount === 0}
        <span class="ok">no open leaves · the tree is finished</span>
      {:else}
        <span class="dim">click a {s.game === 'sudoku' ? 'candidate' : 'cell'} to split on it and follow the {clickOn ? (s.game === 'sudoku' ? '=' : 'black') : s.game === 'sudoku' ? '≠' : 'white'} branch · right-click follows the other</span>
      {/if}
    </div>

    <div class="controls">
      <span class="seg assume" title="what a click assumes (right-click: the other one)">
        <button class:active={clickOn} onclick={() => (clickOn = true)}>{s.game === 'sudoku' ? '= digit' : '● black'}</button>
        <button class:active={!clickOn} onclick={() => (clickOn = false)}>{s.game === 'sudoku' ? '≠ digit' : '○ white'}</button>
      </span>
      <span class="divider"></span>
      <button onclick={() => s.undo()} disabled={!s.canUndo()} title="undo (⌘Z)">↶ undo</button>
      <button onclick={() => s.redo()} disabled={!s.canRedo()} title="redo (⇧⌘Z)">↷ redo</button>
      <span class="divider"></span>
      <button onclick={() => s.nextOpen(-1)} disabled={openCount === 0} title="previous open leaf (N)">◂</button>
      <span class="count" class:done={openCount === 0}>{openCount} open</span>
      <button onclick={() => s.nextOpen(1)} disabled={openCount === 0} title="next open leaf (n)">▸</button>
      {#if solved.length}
        <span class="divider"></span>
        <button onclick={() => stepSolved(-1)}>◂</button>
        <span class="count ok">{solved.length} solved</span>
        <button onclick={() => stepSolved(1)}>▸</button>
      {/if}
      {#if buttons.length}<span class="divider"></span>{/if}
      {#each buttons as st (st.id)}
        <button
          class="strat"
          style="--c:{byVar(st.id)}"
          onclick={() => s.runButton(st.id)}
          disabled={!!s.busy || node.kind !== 'open'}
          title={st.about}
        >▶ {st.name}{st.id === 'forced-moves' ? ' (f)' : ''}</button>
      {/each}
      {#if s.busy}<span class="dim busy">{s.busy}</span>{/if}
    </div>
  </main>

  <aside class="side">
    <Panel id="status" title="proof">
      {#snippet actions()}
        <span class="pill {claimTone(claim?.kind)}">{claim ? claim.kind : 'in progress'}</span>
      {/snippet}
      <div class="stats">
        <div><span class="dim">open</span> <b class:warn={stats.open > 0}>{stats.open}</b></div>
        <div><span class="dim">contra</span> <b>{stats.contra}</b></div>
        <div><span class="dim">solved</span> <b class:ok={stats.solved > 0}>{stats.solved}</b></div>
        <div><span class="dim">splits</span> <b>{stats.splits}</b></div>
      </div>
      <p class="claimline">
        {#if !claim}
          {#if stats.solved === 1}<span class="dim">one solution found; close the {stats.open} open leaves to prove it is unique, or find a second one.</span>
          {:else}<span class="dim">every leaf must close (empty), or end in exactly one solution (unique); two solutions prove multiple.</span>{/if}
        {:else if claim.kind === 'unique'}<span class="ok">proves the solution is unique.</span>
        {:else if claim.kind === 'empty'}<span class="bad">proves there is no solution.</span>
        {:else}<span class="warn">proves there are several solutions{stats.open ? ` (${stats.open} leaves left open)` : ''}.</span>{/if}
      </p>
      <div class="row">
        <button class="primary" disabled={!claim} onclick={exportLean} title="download the final proof for Lean">⇩ export for Lean</button>
        <button onclick={() => downloadDoc(doc(false), 'draft')} title="download the work so far">save draft</button>
      </div>
      <div class="row">
        <button onclick={() => share(true)}>⧉ share proof</button>
        <button onclick={() => share(false)}>⧉ share puzzle</button>
      </div>
      {#if claim}
        {@const file = `${slug(s.entry.puzzle.meta.name ?? s.entry.puzzle.game)}.proof.json`}
        <p class="faint leanhint">Check the export in Lean, with the kernel:</p>
        <pre class="lean">#check_proof "{file}"</pre>
        <p class="faint leanhint">or <code>lake exe puzzles verify {file}</code></p>
      {/if}
    </Panel>

    <Panel id="log" title="log · {s.log.length}" grow>
      {#snippet actions()}
        <button class="ghost" onclick={() => s.viewStep(s.viewing === null ? s.log.length - 1 : s.viewing - 1)} disabled={!s.log.length} title="step back">◂</button>
        <button class="ghost" onclick={() => s.viewStep(s.viewing === null ? null : s.viewing + 1)} disabled={s.viewing === null} title="step forward">▸</button>
        <button class="ghost" class:live={s.viewing === null} onclick={() => s.viewStep(null)}>live</button>
      {/snippet}
      <div class="log" bind:this={logEl}>
        {#if logStart > 0}
          <button class="ghost more" onclick={() => (logAll = true)}>show {logStart} earlier lines</button>
        {/if}
        {#each s.log.slice(logStart) as l, j (l.seq)}
          {@const k = logStart + j}
          <button
            class="line"
            class:undone={s.undone.has(l.batch)}
            class:sel={s.viewing === k}
            class:batchstart={k === 0 || s.log[k - 1].batch !== l.batch}
            style="--c:{byVar(l.by)}"
            data-k={k}
            onclick={() => s.viewStep(k)}
          >
            <span class="seq">{l.seq}</span>
            <span class="by">{l.by}</span>
            <span class="txt">{l.text}</span>
          </button>
        {:else}
          <p class="dim">every change to the proof tree shows up here.</p>
        {/each}
      </div>
    </Panel>

    <Panel id="strategies" title="strategies">
      {#each STRATEGIES as st (st.id)}
        <div class="strategy">
          <div class="sname" style="color:{byVar(st.id)}">{st.name}</div>
          <div class="seg" role="radiogroup" aria-label={st.name}>
            {#each MODES as m}
              <button
                class:active={settings.mode(s.game, st.id) === m}
                role="radio"
                aria-checked={settings.mode(s.game, st.id) === m}
                onclick={() => settings.setMode(s.game, st.id, m)}>{m}</button
              >
            {/each}
          </div>
          <div class="about dim">{st.about}</div>
        </div>
      {/each}
    </Panel>

    <Panel id="rules" title="rules" open={false}>
      {#if s.game === 'sudoku'}
        <p>Each row, column and 3×3 box holds 1–9 once. A split assumes a digit in a cell, or not; placing a digit rules it out of its row, column, box and cell.</p>
        <p class="dim">Leaves close when a cell has no digit left, a digit has no place in a row/column/box, two peers share a digit, or an item is both on and off.</p>
      {:else}
        <p>Fill every cell black ● or white ○: rows and columns are half black, no three equal in a line, <b>=</b> joins equal cells and <b>×</b> different ones.</p>
        <p class="dim">Leaves close on a broken sign, three in a line, a line with more than half of one color, or a cell both colors.</p>
      {/if}
      <p class="dim"><span class="kbd">n</span>/<span class="kbd">N</span> next/prev open leaf · <span class="kbd">f</span> forced moves · <span class="kbd">⌘Z</span> undo · <span class="kbd">esc</span> back to live</p>
    </Panel>
  </aside>

  {#if toast}<div class="toast {toast.tone}">{toast.text}</div>{/if}
</div>

<style>
  .solve {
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
    min-width: 0;
    min-height: 0;
  }
  .pathbar {
    align-self: stretch;
    display: flex;
    flex-wrap: wrap;
    gap: 3px 4px;
    align-items: center;
    min-height: 26px;
    max-height: 56px;
    overflow: auto;
    font-size: 12px;
  }
  .chip {
    display: inline-flex;
    align-items: center;
    gap: 3px;
    padding: 1px 2px 1px 7px;
    border: 1px solid var(--line2);
    border-radius: 10px;
    color: var(--dim);
  }
  .chip.on {
    color: var(--text);
  }
  .chip.last {
    border-color: var(--focus);
  }
  .chip.root {
    padding-right: 7px;
  }
  .chip.root.here {
    border-color: var(--focus);
  }
  .chip .x {
    border: 0;
    background: transparent;
    padding: 0 4px;
    color: var(--faint);
    font-size: 10px;
    border-radius: 8px;
  }
  .chip .x:hover {
    color: var(--bad);
    background: color-mix(in srgb, var(--bad) 15%, transparent);
  }
  .sep {
    color: var(--faint);
  }
  .boardbox {
    flex: 1 1 0;
    min-height: 0;
    width: 100%;
    display: grid;
    place-items: center;
    border-radius: 6px;
    transition: box-shadow 120ms;
  }
  .boardbox.viewing {
    box-shadow: inset 0 0 0 1px var(--warn);
  }
  .hintline {
    min-height: 20px;
    display: flex;
    gap: 10px;
    font-size: 12px;
    flex-wrap: wrap;
    justify-content: center;
  }
  .focus {
    color: var(--focus);
  }
  .controls {
    display: flex;
    gap: 6px;
    align-items: center;
    flex-wrap: wrap;
    justify-content: center;
  }
  .divider {
    width: 1px;
    height: 18px;
    background: var(--line2);
    margin: 0 4px;
  }
  .count {
    min-width: 64px;
    text-align: center;
    color: var(--warn);
  }
  .count.done {
    color: var(--ok);
  }
  .strat {
    border-color: color-mix(in srgb, var(--c) 60%, var(--line2));
    color: var(--c);
  }
  .busy {
    animation: blink 1s infinite;
  }
  @keyframes blink {
    50% {
      opacity: 0.3;
    }
  }
  .side {
    display: flex;
    flex-direction: column;
    gap: 8px;
    min-height: 0;
    overflow: auto;
  }
  .stats {
    display: grid;
    grid-template-columns: repeat(4, 1fr);
    gap: 4px;
    text-align: center;
  }
  .stats div {
    display: flex;
    flex-direction: column;
    font-size: 11px;
  }
  .stats b {
    font-size: 16px;
    font-weight: 600;
  }
  .claimline {
    margin: 8px 0;
    font-size: 12px;
  }
  .row {
    display: flex;
    gap: 6px;
    margin-top: 6px;
    flex-wrap: wrap;
  }
  .leanhint {
    margin: 8px 0 0;
    font-size: 11px;
  }
  .lean {
    margin: 8px 0 0;
    padding: 6px 8px;
    background: var(--bg);
    border: 1px solid var(--line);
    border-radius: 3px;
    font-size: 11px;
    overflow: auto;
    color: var(--dim);
  }
  .log {
    min-height: 48px;
    font-size: 12px;
    display: flex;
    flex-direction: column;
    max-height: 100%;
    overflow: auto;
    margin: -8px -10px;
    padding: 4px 0;
  }
  .line {
    display: grid;
    grid-template-columns: 34px 92px 1fr;
    gap: 6px;
    text-align: left;
    border: 0;
    border-left: 3px solid var(--c);
    border-radius: 0;
    background: transparent;
    padding: 1px 8px 1px 6px;
    color: var(--text);
  }
  .line:active {
    transform: none !important;
  }
  .line.batchstart {
    margin-top: 3px;
  }
  .line:hover {
    background: var(--bg2);
  }
  .line.sel {
    background: color-mix(in srgb, var(--warn) 16%, transparent);
  }
  .line.undone {
    opacity: 0.35;
    text-decoration: line-through;
  }
  .seq {
    color: var(--faint);
    text-align: right;
  }
  .by {
    color: var(--c);
    overflow: hidden;
    text-overflow: ellipsis;
  }
  .txt {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .more {
    font-size: 11px;
    color: var(--dim);
  }
  .live {
    color: var(--ok);
  }
  .strategy {
    display: grid;
    grid-template-columns: 1fr auto;
    gap: 2px 8px;
    align-items: center;
    padding: 6px 0;
    border-bottom: 1px dashed var(--line);
  }
  .strategy:last-child {
    border-bottom: 0;
  }
  .about {
    grid-column: 1 / -1;
    font-size: 11px;
  }
  .seg {
    display: inline-flex;
    vertical-align: middle;
    border: 1px solid var(--line2);
    border-radius: 3px;
    overflow: hidden;
  }
  .seg button {
    border: 0;
    border-radius: 0;
    padding: 1px 7px;
    font-size: 11px;
    background: transparent;
    color: var(--dim);
  }
  .assume button {
    padding: 3px 9px;
    font-size: 12px;
  }
  .seg button.active {
    background: var(--accent);
    color: var(--bg);
  }
  p {
    margin: 0 0 6px;
  }
  .toast {
    position: fixed;
    bottom: 16px;
    left: 50%;
    transform: translateX(-50%);
    background: var(--panel);
    border: 1px solid var(--line2);
    padding: 6px 14px;
    border-radius: 4px;
    max-width: 80vw;
    overflow-wrap: anywhere;
    box-shadow: 0 6px 24px rgb(0 0 0 / 0.35);
    z-index: 10;
  }
  .toast.ok {
    border-color: var(--ok);
  }
  .toast.bad {
    border-color: var(--bad);
  }
  .toast.warn {
    border-color: var(--warn);
  }
  @media (max-width: 900px) {
    .solve {
      grid-template-columns: 1fr;
      height: auto;
    }
    .boardbox {
      flex: none;
    }
  }
</style>
