<script lang="ts">
  import type { Marks, PuzzleData } from '../../core/types';
  import type { Highlight } from '../../state/session.svelte';
  import BinairoBoard from './BinairoBoard.svelte';
  import SudokuBoard from './SudokuBoard.svelte';

  let {
    puzzle,
    marks,
    hl = null,
    interactive = false,
    onsplit,
    onhover,
  }: {
    puzzle: PuzzleData;
    marks: Marks;
    hl?: Highlight | null;
    interactive?: boolean;
    onsplit?: (item: number, prefer: boolean) => void;
    onhover?: (text: string | null) => void;
  } = $props();
</script>

{#if puzzle.game === 'sudoku'}
  <SudokuBoard spec={puzzle.spec} {marks} {hl} {interactive} {onsplit} {onhover} />
{:else}
  <BinairoBoard rows={puzzle.rows} cols={puzzle.cols} spec={puzzle.spec} {marks} {hl} {interactive} {onsplit} {onhover} />
{/if}
