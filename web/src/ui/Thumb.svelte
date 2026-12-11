<script lang="ts">
  import type { PuzzleData } from '../core/types';
  import { parsePicture } from '../games/binairo';

  let { puzzle }: { puzzle: PuzzleData } = $props();

  const text = $derived.by(() => {
    if (puzzle.game === 'sudoku') {
      const rows: string[] = [];
      for (let r = 0; r < 9; r++) {
        let line = '';
        for (let c = 0; c < 9; c++) {
          const ch = puzzle.spec[r * 9 + c];
          line += (ch >= '1' && ch <= '9' ? ch : '·') + (c === 2 || c === 5 ? '│' : c < 8 ? ' ' : '');
        }
        rows.push(line);
        if (r === 2 || r === 5) rows.push('─────┼─────┼─────');
      }
      return rows.join('\n');
    }
    const s = parsePicture(puzzle.rows, puzzle.cols, puzzle.spec);
    const out: string[] = [];
    for (let r = 0; r < s.rows; r++) {
      let a = '', b = '';
      for (let c = 0; c < s.cols; c++) {
        const k = r * s.cols + c;
        a += s.given[k] === 1 ? '●' : s.given[k] === 0 ? '○' : '·';
        b += s.down[k] === 1 ? '=' : s.down[k] === 0 ? '×' : ' ';
        if (c + 1 < s.cols) {
          a += s.right[k] === 1 ? '=' : s.right[k] === 0 ? '×' : ' ';
          b += ' ';
        }
      }
      out.push(a);
      if (r + 1 < s.rows) out.push(b);
    }
    return out.join('\n');
  });
</script>

<pre class="thumb {puzzle.game}">{text}</pre>

<style>
  .thumb {
    margin: 0;
    font-size: 10px;
    line-height: 1.15;
    color: var(--dim);
    letter-spacing: 0.02em;
  }
  .binairo {
    line-height: 1;
  }
</style>
