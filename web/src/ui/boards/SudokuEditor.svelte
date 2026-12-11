<script lang="ts">
  import { onMount } from 'svelte';

  let {
    clues,
    readonly = false,
    onchange,
    conflicts = [],
  }: { clues: number[]; readonly?: boolean; onchange?: (k: number, d: number) => void; conflicts?: number[] } = $props();

  const BOXES = [...Array(9).keys()].map((b) =>
    [...Array(9).keys()].map((i) => (Math.floor(b / 3) * 3 + Math.floor(i / 3)) * 9 + (b % 3) * 3 + (i % 3)),
  );
  const COLS = 'abcdefghi';
  let sel = $state(0);
  const bad = $derived(new Set(conflicts));

  function set(d: number) {
    if (!readonly) onchange?.(sel, d);
  }

  function onkey(e: KeyboardEvent) {
    const t = e.target as HTMLElement;
    if (readonly || (t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA'))) return;
    const r = Math.floor(sel / 9), c = sel % 9;
    if (/^[1-9]$/.test(e.key)) set(+e.key);
    else if (e.key === '0' || e.key === 'Backspace' || e.key === 'Delete' || e.key === '.') set(0);
    else if (e.key === 'ArrowLeft') sel = r * 9 + ((c + 8) % 9);
    else if (e.key === 'ArrowRight') sel = r * 9 + ((c + 1) % 9);
    else if (e.key === 'ArrowUp') sel = ((r + 8) % 9) * 9 + c;
    else if (e.key === 'ArrowDown') sel = ((r + 1) % 9) * 9 + c;
    else return;
    e.preventDefault();
  }
  onMount(() => {
    addEventListener('keydown', onkey);
    return () => removeEventListener('keydown', onkey);
  });
</script>

<div class="ed">
  <div class="board">
    {#each BOXES as cells}
      <div class="box">
        {#each cells as k (k)}
          <button
            class="cell"
            class:sel={!readonly && sel === k}
            class:bad={bad.has(k)}
            tabindex="-1"
            aria-label="{COLS[k % 9]}{Math.floor(k / 9) + 1}"
            onclick={() => (sel = k)}
            oncontextmenu={(e) => { e.preventDefault(); sel = k; set(0); }}
          >{clues[k] || ''}</button>
        {/each}
      </div>
    {/each}
  </div>
  {#if !readonly}
    <div class="palette">
      {#each [1, 2, 3, 4, 5, 6, 7, 8, 9] as d}
        <button class:cur={clues[sel] === d} onclick={() => set(d)}>{d}</button>
      {/each}
      <button onclick={() => set(0)} title="clear (0, backspace, right-click)">⌫</button>
    </div>
    <p class="dim">{COLS[sel % 9]}{Math.floor(sel / 9) + 1} · click a cell, then a digit (or type 1–9, arrows to move)</p>
  {/if}
</div>

<style>
  .ed {
    display: flex;
    flex-direction: column;
    align-items: center;
    gap: 10px;
    width: min(64vh, 100%);
  }
  .board {
    width: 100%;
    aspect-ratio: 1;
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    gap: 2px;
    background: var(--line2);
    border: 2px solid var(--line2);
    container-type: inline-size;
  }
  .box {
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    gap: 1px;
    background: var(--line);
  }
  .cell {
    border: 0;
    border-radius: 0;
    background: var(--cell);
    font-size: 5cqw;
    font-weight: 700;
    color: var(--given);
    padding: 0;
    min-width: 0;
  }
  .cell:active {
    transform: none !important;
  }
  .cell.sel {
    background: color-mix(in srgb, var(--accent) 22%, var(--cell));
    box-shadow: inset 0 0 0 2px var(--accent);
  }
  .cell.bad {
    color: var(--bad);
    background: color-mix(in srgb, var(--bad) 18%, var(--cell));
  }
  .palette {
    display: flex;
    gap: 4px;
    flex-wrap: wrap;
    justify-content: center;
  }
  .palette button {
    width: 36px;
    height: 32px;
    font-size: 15px;
  }
  .palette .cur {
    border-color: var(--accent);
    color: var(--accent);
  }
  p {
    margin: 0;
    font-size: 12px;
  }
</style>
