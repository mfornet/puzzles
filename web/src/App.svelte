<script lang="ts">
  import { decodeShare } from './core/doc';
  import { GAMES } from './games';
  import { openDoc } from './state/open';
  import { entryHash, router } from './state/router.svelte';
  import { settings } from './state/settings.svelte';
  import { workspace } from './state/workspace.svelte';
  import DesignView from './ui/DesignView.svelte';
  import Home from './ui/Home.svelte';
  import SolveView from './ui/SolveView.svelte';

  const route = $derived(router.route);
  const entry = $derived(route.page === 'entry' ? workspace.get(route.id) : undefined);
  let shareError = $state<string | null>(null);

  $effect(() => {
    document.documentElement.classList.toggle('light', settings.state.theme === 'light');
  });

  // Share links: decode, open, and replace the URL with the entry's.
  $effect(() => {
    if (route.page !== 'share') return;
    const payload = route.payload;
    shareError = null;
    decodeShare(payload)
      .then((doc) => (shareError = openDoc(doc, true)))
      .catch((e) => (shareError = `could not open this link: ${String(e?.message ?? e)}`));
  });

  // Opening the solve mode of an unlocked puzzle locks it.
  $effect(() => {
    if (route.page === 'entry' && route.mode === 'solve' && entry && !entry.locked) workspace.update(entry.id, { locked: true });
  });

  function setMode(mode: 'design' | 'solve') {
    if (!entry) return;
    if (mode === 'solve' && !entry.locked && !confirm('Start solving? This locks the clues of the puzzle.')) return;
    router.go(entryHash(entry.id, mode));
  }
</script>

<header class="top" data-game={entry?.puzzle.game}>
  <a class="brand" href="#/" onclick={(e) => { e.preventDefault(); router.go('#/'); }}><span class="mark">▚</span> lean puzzles</a>
  {#if entry}
    <span class="sep">/</span>
    <span class="game">{GAMES[entry.puzzle.game].name}</span>
    <span class="sep">/</span>
    <span class="name">{entry.puzzle.meta.name || 'untitled'}</span>
    <nav class="modes">
      <button class:active={route.page === 'entry' && route.mode === 'design'} onclick={() => setMode('design')}>design</button>
      <button class:active={route.page === 'entry' && route.mode === 'solve'} onclick={() => setMode('solve')}>solve</button>
    </nav>
  {/if}
  <span class="spacer"></span>
  <span class="faint tag">proofs as data · checked by Lean</span>
  <button class="ghost" onclick={() => settings.toggleTheme()} title="toggle theme">{settings.state.theme === 'dark' ? '☾' : '☀'}</button>
</header>

{#if route.page === 'home'}
  <Home />
{:else if route.page === 'share'}
  <div class="msg">
    {#if shareError}<pre class="bad">{shareError}</pre><a href="#/">← home</a>{:else}<span class="dim">opening link…</span>{/if}
  </div>
{:else if !entry}
  <div class="msg"><p class="dim">This puzzle is not in this browser.</p><a href="#/">← home</a></div>
{:else if route.mode === 'design'}
  {#key entry.id}<DesignView {entry} />{/key}
{:else if entry.locked}
  {#key entry.id}<SolveView {entry} />{/key}
{/if}

<style>
  .top {
    height: 38px;
    display: flex;
    align-items: center;
    gap: 8px;
    padding: 0 12px;
    border-bottom: 1px solid var(--line);
    background: var(--bg2);
    position: sticky;
    top: 0;
    z-index: 5;
  }
  .brand {
    color: var(--text);
    font-weight: 700;
    letter-spacing: 0.02em;
  }
  .brand:hover {
    text-decoration: none;
  }
  .mark {
    color: var(--accent);
  }
  .sep {
    color: var(--faint);
  }
  .game {
    color: var(--accent);
  }
  .name {
    max-width: 30vw;
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .modes {
    display: inline-flex;
    margin-left: 12px;
    border: 1px solid var(--line2);
    border-radius: 3px;
    overflow: hidden;
  }
  .modes button {
    border: 0;
    border-radius: 0;
    background: transparent;
    padding: 2px 12px;
    color: var(--dim);
  }
  .modes button.active {
    background: var(--accent);
    color: var(--bg);
    font-weight: 600;
  }
  .spacer {
    flex: 1;
  }
  .tag {
    font-size: 11px;
  }
  .msg {
    padding: 40px;
    text-align: center;
  }
  @media (max-width: 700px) {
    .tag,
    .game,
    .game + .sep,
    .name {
      display: none;
    }
    .brand {
      white-space: nowrap;
    }
    .modes {
      margin-left: auto;
    }
  }
</style>
