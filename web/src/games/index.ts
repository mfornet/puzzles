import type { GameDef, Model } from '../core/game';
import type { GameId, PuzzleData } from '../core/types';
import { binairo } from './binairo';
import { sudoku } from './sudoku';

export const GAMES: Record<GameId, GameDef> = { sudoku, binairo };

const cache = new Map<string, Model>();

/** Compile a puzzle, memoized by its content. */
export function modelOf(p: PuzzleData): Model {
  const key = `${p.game}|${p.rows}|${p.cols}|${p.spec}`;
  let m = cache.get(key);
  if (!m) {
    const g = GAMES[p.game];
    if (!g) throw new Error(`unknown game ${p.game}`);
    m = g.compile(p);
    if (cache.size > 50) cache.clear();
    cache.set(key, m);
  }
  return m;
}
