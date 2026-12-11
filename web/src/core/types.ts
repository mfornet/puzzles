/**
 * The data shared with Lean: puzzles, proof trees and the JSON document (`version: 1`).
 * See docs/web-plan.md.
 */

export type GameId = 'sudoku' | 'binairo';

export interface PuzzleMeta {
  name?: string;
  author?: string;
  source?: string;
}

/** A puzzle as data: the game, its size and its spec in the game's text format. */
export interface PuzzleData {
  game: GameId;
  rows: number;
  cols: number;
  /** Sudoku: 81 characters, `1`-`9` or `.`. Binairo: the picture of `Binairo.Spec.ofString`. */
  spec: string;
  meta: PuzzleMeta;
}

/** A contradiction rule: its name and integer arguments (see each game for the meaning). */
export interface Rule {
  rule: string;
  args: number[];
}

/** Game coordinates of an item: `[r, c, d]` (d in 1..9) for sudoku, `[r, c]` for binairo. */
export type Coord = number[];

/** A node of the proof tree as JSON. `by` says who made it (ignored by Lean). */
export type JsonNode =
  | { split: Coord; on: JsonNode; off: JsonNode; by?: string }
  | { contra: Rule; by?: string }
  | { solved: string; by?: string }
  | { open: true; by?: string };

export type ClaimKind = 'empty' | 'unique' | 'multiple';

/** The claim of a final proof, with its grids written out. */
export interface ClaimData {
  kind: ClaimKind;
  /** `unique`: the solution; `multiple`: two different solutions; `empty`: none. */
  grids: string[];
}

/** A proof document: a puzzle, and optionally a tree (draft) and its claim (final). */
export interface ProofDoc {
  version: 1;
  puzzle: PuzzleData;
  claim?: ClaimData;
  tree?: JsonNode;
}

/**
 * Marks: one byte per item, bit 1 = marked on, bit 2 = marked off (3 = both, a contradiction).
 * This mirrors Lean's two bitmasks `on`, `off` of `Lookahead.Rules`.
 */
export type Marks = Uint8Array;

export const ON = 1;
export const OFF = 2;
