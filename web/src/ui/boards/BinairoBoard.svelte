<script lang="ts">
  import type { Marks } from '../../core/types';
  import { cellName, parsePicture } from '../../games/binairo';
  import type { Highlight } from '../../state/session.svelte';

  let {
    rows,
    cols,
    spec,
    marks,
    hl = null,
    interactive = false,
    editing = false,
    onsplit,
    onhover,
    oncell,
    onsign,
  }: {
    rows: number;
    cols: number;
    spec: string;
    marks: Marks;
    hl?: Highlight | null;
    interactive?: boolean;
    editing?: boolean;
    onsplit?: (item: number, prefer: boolean) => void;
    onhover?: (text: string | null) => void;
    oncell?: (b: number, back: boolean) => void;
    onsign?: (dir: 'right' | 'down', b: number, back: boolean) => void;
  } = $props();

  const s = $derived(parsePicture(rows, cols, spec));
  const hlCells = $derived(new Set(hl?.cells ?? []));
  const hlItems = $derived(new Set(hl?.items ?? []));
  const LETTERS = 'abcdefghijklmnopqrstuvwxyz';
  const R = $derived([...Array(rows).keys()]);
  const C = $derived([...Array(cols).keys()]);
  const tracks = (n: number) => Array.from({ length: n }, (_, i) => (i + 1 < n ? '1fr 0.34fr' : '1fr')).join(' ');
  const sign = (v: number) => (v === 1 ? '=' : v === 0 ? '×' : '');
</script>

<div class="wrap" style="--rows:{rows};--cols:{cols}; aspect-ratio: {cols * 1.34 - 0.34 + 0.6} / {rows * 1.34 - 0.34 + 0.6};">
  <div class="colhdr" style="grid-template-columns: {tracks(cols)}">
    {#each C as c}<span style="grid-column:{2 * c + 1}">{LETTERS[c]}</span>{/each}
  </div>
  <div class="rowhdr" style="grid-template-rows: {tracks(rows)}">
    {#each R as r}<span style="grid-row:{2 * r + 1}">{r + 1}</span>{/each}
  </div>
  <div
    class="board"
    class:interactive
    style="grid-template-columns: {tracks(cols)}; grid-template-rows: {tracks(rows)}"
    role="grid"
    tabindex="-1"
    onmouseleave={() => onhover?.(null)}
  >
    {#each R as r (r)}
      {#each C as c (c)}
        {@const b = r * cols + c}
        {@const m = marks[b]}
        {@const given = s.given[b] >= 0}
        <button
          class="cell"
          class:black={m === 1}
          class:white={m === 2}
          class:conflict={m === 3}
          class:unknown={m === 0}
          class:given
          class:hl-bad={hlCells.has(b) && hl?.tone === 'bad'}
          class:hl-ok={hlCells.has(b) && hl?.tone !== 'bad'}
          class:hl-item={hlItems.has(b)}
          class:clickable={editing || (interactive && m === 0)}
          style="grid-row:{2 * r + 1};grid-column:{2 * c + 1}"
          tabindex="-1"
          aria-label={cellName(r, c)}
          onclick={() => (editing ? oncell?.(b, false) : interactive && m === 0 && onsplit?.(b, true))}
          oncontextmenu={(e) => {
            e.preventDefault();
            if (editing) oncell?.(b, true);
            else if (interactive && m === 0) onsplit?.(b, false);
          }}
          onmouseenter={() =>
            onhover?.(
              editing
                ? `${cellName(r, c)}: click cycles empty → ● → ○`
                : interactive && m === 0
                  ? `${cellName(r, c)}: black / white`
                  : null,
            )}
        ><span class="disc"></span></button>
        {#if c + 1 < cols}
          <button
            class="sign h"
            class:editable={editing}
            style="grid-row:{2 * r + 1};grid-column:{2 * c + 2}"
            tabindex="-1"
            disabled={!editing}
            onclick={() => onsign?.('right', b, false)}
            oncontextmenu={(e) => { e.preventDefault(); onsign?.('right', b, true); }}
          >{sign(s.right[b])}</button>
        {/if}
        {#if r + 1 < rows}
          <button
            class="sign v"
            class:editable={editing}
            style="grid-row:{2 * r + 2};grid-column:{2 * c + 1}"
            tabindex="-1"
            disabled={!editing}
            onclick={() => onsign?.('down', b, false)}
            oncontextmenu={(e) => { e.preventDefault(); onsign?.('down', b, true); }}
          >{sign(s.down[b])}</button>
        {/if}
      {/each}
    {/each}
  </div>
</div>

<style>
  .wrap {
    display: grid;
    grid-template-columns: 18px 1fr;
    grid-template-rows: 18px 1fr;
    width: min(100%, calc(72vh * var(--cols) / var(--rows)));
    max-height: 76vh;
    user-select: none;
  }
  .colhdr,
  .rowhdr {
    display: grid;
    color: var(--faint);
    font-size: 11px;
    text-align: center;
  }
  .colhdr {
    grid-column: 2;
    padding: 0 0.3em;
  }
  .rowhdr {
    grid-row: 2;
    align-items: center;
    padding: 0.3em 0;
  }
  .board {
    grid-row: 2;
    grid-column: 2;
    display: grid;
    padding: 0.3em;
    background: var(--board, var(--bg2));
    border: 1px solid var(--line2);
    border-radius: 4px;
    container-type: inline-size;
    outline: none;
  }
  .cell {
    padding: 0;
    border: 0;
    background: transparent;
    display: grid;
    place-items: center;
    cursor: default;
    min-width: 0;
    min-height: 0;
    border-radius: 6px;
    transition: background 90ms;
  }
  .cell:active {
    transform: none !important;
  }
  .cell.clickable {
    cursor: pointer;
  }
  .disc {
    width: 78%;
    height: 78%;
    border-radius: 50%;
    border: 2px dashed var(--line2);
    transition: background 90ms, border-color 90ms, transform 120ms;
  }
  .cell.clickable:hover .disc {
    border-color: var(--accent);
    transform: scale(1.05);
  }
  .black .disc {
    background: var(--black);
    border: 2px solid var(--black-edge);
  }
  .white .disc {
    background: var(--white);
    border: 2px solid var(--white-edge);
  }
  .given .disc {
    box-shadow: 0 0 0 3px var(--board, var(--bg2)), 0 0 0 4px var(--faint);
  }
  .conflict .disc {
    background: var(--bad);
    border: 2px solid var(--bad);
  }
  .hl-bad {
    background: color-mix(in srgb, var(--bad) 22%, transparent);
    animation: flash 0.5s ease-out;
  }
  .hl-ok {
    background: color-mix(in srgb, var(--focus) 18%, transparent);
  }
  .hl-item .disc {
    outline: 2px solid var(--focus);
    outline-offset: 3px;
  }
  .sign {
    padding: 0;
    border: 0;
    background: transparent;
    color: var(--accent);
    font-weight: 700;
    font-size: 4cqw;
    line-height: 1;
    display: grid;
    place-items: center;
    min-width: 0;
    min-height: 0;
    border-radius: 3px;
  }
  .sign:disabled {
    opacity: 1;
    cursor: default;
  }
  .sign.editable:hover {
    background: color-mix(in srgb, var(--accent) 18%, transparent);
  }
  .sign.editable:empty::after {
    content: '·';
    color: var(--faint);
  }
  @keyframes flash {
    from {
      background: color-mix(in srgb, var(--bad) 55%, transparent);
    }
  }
</style>
