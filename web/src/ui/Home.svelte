<script lang="ts">
  import { decodeShare } from '../core/doc';
  import type { GameId, PuzzleData } from '../core/types';
  import { GAMES } from '../games';
  import challenges from '../generated/challenges.json';
  import { openDoc } from '../state/open';
  import { entryHash, router } from '../state/router.svelte';
  import { workspace, type Entry } from '../state/workspace.svelte';
  import Thumb from './Thumb.svelte';
  import { ago, readFile } from './util';

  interface Challenge {
    id: string;
    title: string;
    description: string;
    puzzle: PuzzleData;
  }
  const catalog = challenges as Challenge[];
  const byGame = (g: GameId) => catalog.filter((c) => c.puzzle.game === g);

  let newGame = $state<GameId>('sudoku');
  let newSize = $state(6);
  let link = $state('');
  let error = $state<string | null>(null);

  const mine = $derived(workspace.entries.filter((e) => !e.catalogId));
  const progress = (id: string) => workspace.entries.find((e) => e.catalogId === id);

  function openChallenge(c: Challenge) {
    const e = workspace.forCatalog(c.id, { ...c.puzzle, meta: { ...c.puzzle.meta } });
    router.go(entryHash(e.id, 'solve'));
  }

  function create() {
    const p = GAMES[newGame].empty(newSize, newSize);
    p.meta = { name: `new ${GAMES[newGame].name}` };
    const e = workspace.add({ puzzle: p, locked: false });
    router.go(entryHash(e.id, 'design'));
  }

  async function onfile(ev: Event) {
    const input = ev.currentTarget as HTMLInputElement;
    const f = input.files?.[0];
    input.value = '';
    if (!f) return;
    try {
      error = openDoc(await readFile(f));
    } catch (e) {
      error = `could not read ${f.name}: ${String((e as Error).message ?? e)}`;
    }
  }

  async function openLink() {
    const m = link.match(/#s=([A-Za-z0-9_-]+)/) ?? link.trim().match(/^([A-Za-z0-9_-]+)$/);
    if (!m) return void (error = 'paste a share link (it contains #s=…)');
    try {
      error = openDoc(await decodeShare(m[1]));
    } catch (e) {
      error = `could not open the link: ${String((e as Error).message ?? e)}`;
    }
  }

  const statusTone = (s: Entry['status']) =>
    s === 'unique' ? 'ok' : s === 'empty' ? 'bad' : s === 'multiple' ? 'warn' : 'dim';
  const statusText = (e: Entry | undefined) =>
    !e ? 'new' : e.status && e.status !== 'progress' ? `proved ${e.status}` : e.tree ? 'in progress' : 'new';
</script>

<div class="home">
  <section class="intro">
    <h1><span class="accent">▚</span> lean puzzles</h1>
    <p>
      Prove facts about logic puzzles by clicking. Every click splits on an assumption; every branch ends in a
      broken rule or a solution. The proof is plain JSON that <b>Lean checks</b> — this page only previews it.
    </p>
    <p class="dim">
      Empty, unique or multiple: the claim follows from the leaves. Nothing leaves your browser unless you share a link.
    </p>
  </section>

  <div class="cols">
    <div class="main">
      {#each ['sudoku', 'binairo'] as const as g}
        <section>
          <h2>{GAMES[g].name} <span class="faint">· {byGame(g).length} challenges</span></h2>
          <div class="cards" data-game={g}>
            {#each byGame(g) as c (c.id)}
              {@const e = progress(c.id)}
              <button class="card" onclick={() => openChallenge(c)}>
                <div class="head">
                  <span class="id">{c.id}</span>
                  <span class="pill {statusTone(e?.status)}">{statusText(e)}</span>
                </div>
                <div class="title">{c.title.replace(/^[^:]*:\s*/, '')}</div>
                <Thumb puzzle={c.puzzle} />
                {#if c.description}<div class="desc dim">{c.description}</div>{/if}
              </button>
            {/each}
          </div>
        </section>
      {/each}
    </div>

    <aside class="side">
      <section class="box">
        <h3>new puzzle</h3>
        <div class="row">
          <select bind:value={newGame}>
            <option value="sudoku">Sudoku 9×9</option>
            <option value="binairo">Binairo+</option>
          </select>
          {#if newGame === 'binairo'}
            <select bind:value={newSize}>
              {#each [4, 6, 8, 10, 12, 14] as n}<option value={n}>{n}×{n}</option>{/each}
            </select>
          {/if}
          <button class="primary" onclick={create}>design</button>
        </div>
      </section>

      <section class="box">
        <h3>open</h3>
        <label class="file">
          <input type="file" accept=".json,application/json" onchange={onfile} />
          <span>⇧ open a .json puzzle, draft or proof</span>
        </label>
        <div class="row">
          <input placeholder="paste a share link" bind:value={link} onkeydown={(e) => e.key === 'Enter' && openLink()} />
          <button onclick={openLink}>open</button>
        </div>
        {#if error}<pre class="err">{error}</pre>{/if}
      </section>

      <section class="box">
        <h3>your puzzles <span class="faint">· {mine.length}</span></h3>
        {#each mine as e (e.id)}
          <div class="mine" data-game={e.puzzle.game}>
            <a href={entryHash(e.id, e.locked ? 'solve' : 'design')} onclick={(ev) => { ev.preventDefault(); router.go(entryHash(e.id, e.locked ? 'solve' : 'design')); }}>
              {e.puzzle.meta.name || 'untitled'}
            </a>
            <span class="faint">{GAMES[e.puzzle.game].name} {e.puzzle.rows}×{e.puzzle.cols}</span>
            <span class="pill {statusTone(e.status)}">{e.locked ? statusText(e) : 'designing'}</span>
            <span class="faint when">{ago(e.updated)}</span>
          </div>
        {:else}
          <p class="dim">Designed, forked and opened puzzles appear here. They are kept in this browser.</p>
        {/each}
      </section>
      {#if workspace.saveError}<p class="bad">could not save: {workspace.saveError}</p>{/if}
    </aside>
  </div>
</div>

<style>
  .home {
    max-width: 1280px;
    margin: 0 auto;
    padding: 18px 16px 40px;
  }
  .intro {
    margin-bottom: 18px;
    max-width: 760px;
  }
  h1 {
    font-size: 22px;
    margin: 0 0 8px;
    letter-spacing: 0.02em;
  }
  .accent {
    color: var(--accent);
  }
  .intro p {
    margin: 0 0 6px;
  }
  h2 {
    font-size: 13px;
    text-transform: uppercase;
    letter-spacing: 0.1em;
    color: var(--dim);
    margin: 18px 0 8px;
    font-weight: 600;
  }
  h3 {
    font-size: 11px;
    text-transform: uppercase;
    letter-spacing: 0.1em;
    color: var(--dim);
    margin: 0 0 8px;
    font-weight: 600;
  }
  .cols {
    display: grid;
    grid-template-columns: minmax(0, 1fr) 340px;
    gap: 18px;
  }
  .cards {
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(200px, 1fr));
    gap: 8px;
  }
  .card {
    text-align: left;
    background: var(--panel);
    border: 1px solid var(--line);
    border-radius: 4px;
    padding: 10px;
    display: flex;
    flex-direction: column;
    gap: 6px;
    white-space: normal;
  }
  .card:hover {
    border-color: var(--accent);
  }
  .head {
    display: flex;
    justify-content: space-between;
    align-items: center;
  }
  .id {
    color: var(--accent);
    font-weight: 700;
  }
  .title {
    font-weight: 600;
  }
  .desc {
    font-size: 11px;
    display: -webkit-box;
    -webkit-line-clamp: 3;
    line-clamp: 3;
    -webkit-box-orient: vertical;
    overflow: hidden;
  }
  .side {
    display: flex;
    flex-direction: column;
    gap: 10px;
    padding-top: 18px;
  }
  .box {
    background: var(--panel);
    border: 1px solid var(--line);
    border-radius: 4px;
    padding: 10px;
  }
  .row {
    display: flex;
    gap: 6px;
  }
  .row input {
    flex: 1;
    min-width: 0;
  }
  .file {
    display: block;
    border: 1px dashed var(--line2);
    border-radius: 3px;
    padding: 8px;
    margin-bottom: 8px;
    cursor: pointer;
    color: var(--dim);
    text-align: center;
  }
  .file:hover {
    border-color: var(--accent);
    color: var(--text);
  }
  .file input {
    display: none;
  }
  .err {
    color: var(--bad);
    white-space: pre-wrap;
    font-size: 11px;
    margin: 8px 0 0;
  }
  .mine {
    display: grid;
    grid-template-columns: 1fr auto;
    gap: 0 8px;
    padding: 5px 0;
    border-bottom: 1px dashed var(--line);
    align-items: center;
  }
  .mine:last-child {
    border-bottom: 0;
  }
  .mine .pill {
    justify-self: start;
  }
  .mine a {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .when {
    text-align: right;
    font-size: 11px;
  }
  p {
    margin: 0;
  }
  @media (max-width: 900px) {
    .cols {
      grid-template-columns: 1fr;
    }
  }
</style>
