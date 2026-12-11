<script lang="ts">
  import type { Marks } from '../../core/types';
  import { parseClues } from '../../games/sudoku';
  import type { Highlight } from '../../state/session.svelte';

  let {
    spec,
    marks,
    hl = null,
    interactive = false,
    onsplit,
    onhover,
  }: {
    spec: string;
    marks: Marks;
    hl?: Highlight | null;
    interactive?: boolean;
    onsplit?: (item: number, prefer: boolean) => void;
    onhover?: (text: string | null) => void;
  } = $props();

  const COLS = 'abcdefghi';
  const DIG = [1, 2, 3, 4, 5, 6, 7, 8, 9];
  const CELLS = [...Array(81).keys()];
  /** Cells of each 3×3 box, row-major (Lean's `boxCell`). */
  const BOXES = [...Array(9).keys()].map((b) =>
    [...Array(9).keys()].map((i) => (Math.floor(b / 3) * 3 + Math.floor(i / 3)) * 9 + (b % 3) * 3 + (i % 3)),
  );
  const clues = $derived(parseClues(spec));
  const hlCells = $derived(new Set(hl?.cells ?? []));
  const hlItems = $derived(new Set(hl?.items ?? []));
  const hlCellOfItem = $derived(new Set((hl?.items ?? []).map((i) => Math.floor(i / 9))));
  let hover = $state(-1);

  /** Per cell: the placed digit (0 if none), and whether it has a conflict. */
  const cells = $derived(
    CELLS.map((k) => {
      let digit = 0;
      let conflict = false;
      let left = 0;
      for (let d = 0; d < 9; d++) {
        const b = marks[k * 9 + d];
        if (b === 3) conflict = true;
        if (b & 1) digit = digit || d + 1;
        if (!(b & 2)) left++;
      }
      return { digit, conflict: conflict || (!digit && left === 0) };
    }),
  );

  const box = (k: number) => Math.floor(k / 27) * 3 + Math.floor((k % 9) / 3);
  const peer = (a: number, b: number) =>
    a >= 0 && (Math.floor(a / 9) === Math.floor(b / 9) || a % 9 === b % 9 || box(a) === box(b));
  const name = (k: number) => `${COLS[k % 9]}${Math.floor(k / 9) + 1}`;
</script>

<div class="wrap">
  <div class="colhdr">
    {#each COLS as c}<span>{c}</span>{/each}
  </div>
  <div class="rowhdr">
    {#each DIG as r}<span>{r}</span>{/each}
  </div>
  <div class="board" class:interactive role="grid" tabindex="-1" onmouseleave={() => { hover = -1; onhover?.(null); }}>
    {#each BOXES as bcells}
    <div class="box">
    {#each bcells as k (k)}
      {@const c = cells[k]}
      <div
        class="cell"
        class:peer={hover !== k && peer(hover, k)}
        class:hover={hover === k}
        class:conflict={c.conflict}
        class:hl-bad={hlCells.has(k) && hl?.tone === 'bad'}
        class:hl-ok={hlCells.has(k) && hl?.tone !== 'bad'}
        class:hl-item={hlCellOfItem.has(k)}
        role="gridcell"
        tabindex="-1"
        onmouseenter={() => (hover = k)}
      >
        {#if c.digit}
          <span class="digit" class:given={clues[k] === c.digit}>{c.digit}</span>
        {:else}
          <div class="cands">
            {#each DIG as d}
              {@const i = k * 9 + d - 1}
              {@const b = marks[i]}
              {#if b & 2}
                <span class="cand off" class:bad={b === 3}></span>
              {:else if interactive}
                <button
                  class="cand"
                  class:pulse={hlItems.has(i)}
                  tabindex="-1"
                  aria-label="{name(k)}={d}"
                  onclick={() => onsplit?.(i, true)}
                  oncontextmenu={(e) => { e.preventDefault(); onsplit?.(i, false); }}
                  onmouseenter={() => onhover?.(`${name(k)}=${d} / ${name(k)}≠${d}`)}
                >{d}</button>
              {:else}
                <span class="cand" class:pulse={hlItems.has(i)}>{d}</span>
              {/if}
            {/each}
          </div>
        {/if}
      </div>
    {/each}
    </div>
    {/each}
  </div>
</div>

<style>
  .wrap {
    --size: min(72vh, 100%);
    display: grid;
    grid-template-columns: 18px 1fr;
    grid-template-rows: 18px 1fr;
    width: min(calc(72vh + 18px), 100%);
    aspect-ratio: 1;
    user-select: none;
  }
  .colhdr {
    grid-column: 2;
    display: grid;
    grid-template-columns: repeat(9, 1fr);
    text-align: center;
    color: var(--faint);
    font-size: 11px;
  }
  .rowhdr {
    grid-row: 2;
    display: grid;
    grid-template-rows: repeat(9, 1fr);
    align-items: center;
    color: var(--faint);
    font-size: 11px;
  }
  .board {
    grid-row: 2;
    grid-column: 2;
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    grid-template-rows: repeat(3, 1fr);
    border: 2px solid var(--line2);
    background: var(--line2);
    gap: 2px;
    outline: none;
    container-type: inline-size;
  }
  .box {
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    grid-template-rows: repeat(3, 1fr);
    gap: 1px;
    background: var(--line);
    min-width: 0;
    min-height: 0;
  }
  .cell {
    position: relative;
    background: var(--cell);
    display: grid;
    place-items: center;
    min-width: 0;
    min-height: 0;
    transition: background 90ms;
  }
  .cell.peer {
    background: var(--cell-hi);
  }
  .cell.hover {
    background: color-mix(in srgb, var(--accent) 10%, var(--cell));
  }
  .cell.hl-ok {
    background: color-mix(in srgb, var(--focus) 18%, var(--cell));
  }
  .cell.hl-bad {
    background: color-mix(in srgb, var(--bad) 20%, var(--cell));
    animation: flash 0.5s ease-out;
  }
  .cell.hl-item {
    box-shadow: inset 0 0 0 2px var(--focus);
  }
  .cell.conflict {
    background: color-mix(in srgb, var(--bad) 28%, var(--cell));
  }
  .digit {
    font-size: 5.2cqw;
    font-weight: 500;
    color: var(--accent);
    line-height: 1;
  }
  .digit.given {
    color: var(--given);
    font-weight: 700;
  }
  .cands {
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    grid-template-rows: repeat(3, 1fr);
    width: 100%;
    height: 100%;
    padding: 6%;
  }
  .cand {
    display: grid;
    place-items: center;
    font-size: 1.9cqw;
    color: var(--dim);
    line-height: 1;
    padding: 0;
    border: 0;
    border-radius: 2px;
    background: transparent;
    min-width: 0;
    min-height: 0;
  }
  button.cand {
    cursor: pointer;
    transition: none;
  }
  button.cand:hover {
    background: var(--accent);
    color: var(--bg);
    transform: none;
  }
  .cand.off.bad {
    background: var(--bad);
  }
  .cand.pulse {
    color: var(--focus);
    font-weight: 700;
  }
  @keyframes flash {
    from {
      background: color-mix(in srgb, var(--bad) 55%, var(--cell));
    }
  }
</style>
