import { mkdirSync, writeFileSync } from 'node:fs';
import { describe, expect, it } from 'vitest';
import challenges from '../src/generated/challenges.json';
import { checkClaim, supportedClaim, verifyTree } from '../src/core/check';
import { decodeShare, encodeShare, readDoc, writeDoc } from '../src/core/doc';
import { findContra, setItem, startMarks } from '../src/core/marks';
import { Tree } from '../src/core/tree';
import type { JsonNode, PuzzleData } from '../src/core/types';
import { parsePicture, printPicture } from '../src/games/binairo';
import { modelOf } from '../src/games';
import { forcedSteps, solve } from '../src/strategies/engine';

/** Build a full proof the way the app does: forced moves, then split, until every leaf closes. */
function prove(p: PuzzleData): Tree {
  const model = modelOf(p);
  const t = new Tree(model);
  const work = [t.root];
  while (work.length) {
    let id = work.pop()!;
    for (;;) {
      const m = t.marksAt(id);
      const r = findContra(model, m);
      if (r) { t.apply({ t: 'close', node: id, rule: r, by: 'auto-close' }); break; }
      const g = model.gridOf(m);
      if (g) { t.apply({ t: 'solve', node: id, grid: g, by: 'auto-finish' }); break; }
      const steps = forcedSteps(model, m);
      for (const s of steps) {
        t.apply({ t: 'split', node: id, item: s.item, by: 'forced-moves' });
        const n = t.get(id);
        const [keep, dead] = s.value ? [n.on!, n.off!] : [n.off!, n.on!];
        t.apply({ t: 'close', node: dead, rule: s.rule, by: 'forced-moves' });
        id = keep;
      }
      if (steps.length) continue;
      const i = model.pickBranch(m)!;
      t.apply({ t: 'split', node: id, item: i, by: 'user' });
      const n = t.get(id);
      work.push(n.off!);
      id = n.on!;
    }
  }
  return t;
}

/** Number of solutions of each challenge (2 = at least two). */
const EXPECTED: Record<string, number> = {
  B001: 1, B002: 1, B003: 1, S001: 1, S002: 0, S003: 2, S004: 1, S005: 1, S006: 1, S007: 1, S008: 1, S009: 1,
  B004: 1, B005: 1, B006: 1, B007: 1, B008: 1, B009: 1, B010: 1, S010: 1,
};

// The app's solver takes 20–50 s on these, which stalls the test worker: run them with `SLOW=1`.
const SLOW = new Set(['B008', 'B009', 'B010']);

describe('challenges', () => {
  for (const c of challenges as { id: string; puzzle: PuzzleData }[]) {
    it.skipIf(SLOW.has(c.id) && !process.env.SLOW)(`${c.id}: the solver and a full proof agree`, () => {
      const model = modelOf(c.puzzle);
      const res = solve(model, startMarks(model));
      expect(res.complete).toBe(true);
      expect(res.solutions.length).toBe(EXPECTED[c.id]);
      const t = prove(c.puzzle);
      const json = t.toJson();
      const v = verifyTree(model, json);
      expect(v.errors).toEqual([]);
      const claim = supportedClaim(v)!;
      expect(claim.kind).toBe(['empty', 'unique', 'multiple'][res.solutions.length]);
      if (claim.kind !== 'empty') expect(res.solutions).toContain(claim.grids[0]);
      expect(checkClaim(model, json, claim)).toBeNull();
      // `WRITE_PROOFS=1 npm test` refreshes the proofs that the Lean tests check.
      if (process.env.WRITE_PROOFS) {
        const dir = new URL('../../Tests/Proofs/', import.meta.url);
        mkdirSync(dir, { recursive: true });
        writeFileSync(new URL(`${c.id}.proof.json`, dir),
          writeDoc({ version: 1, puzzle: c.puzzle, claim, tree: json }, false) + '\n');
      }
    }, 120_000);
  }
});

describe('checker rejects bad trees', () => {
  const p = (challenges as { id: string; puzzle: PuzzleData }[]).find((c) => c.id === 'S008')!.puzzle;
  const model = modelOf(p);
  const json = prove(p).toJson();
  it('wrong rule', () => {
    const bad = structuredClone(json) as JsonNode;
    const find = (n: any): any => ('contra' in n ? n : 'split' in n ? find(n.on) ?? find(n.off) : null);
    const n = find(bad);
    n.contra = { rule: 'rowMissing', args: [0, 1] };
    expect(verifyTree(model, bad).ok).toBe(false);
  });
  it('dropped branch → open, not unique', () => {
    const bad = structuredClone(json) as any;
    bad.off = { open: true };
    const v = verifyTree(model, bad);
    expect(v.ok).toBe(true);
    expect(supportedClaim(v)).toBeNull();
  });
  it('wrong grid', () => {
    const bad = structuredClone(json) as any;
    let n = bad;
    for (;;) {
      if ('solved' in n) break;
      n = 'contra' in n.on ? n.off : n.on;
    }
    n.solved = n.solved.slice(0, 80) + (n.solved[80] === '1' ? '2' : '1');
    expect(verifyTree(model, bad).ok).toBe(false);
  });
});

describe('claims', () => {
  it('empty: clashing givens', () => {
    const p: PuzzleData = { game: 'sudoku', rows: 9, cols: 9, spec: '11' + '.'.repeat(79), meta: {} };
    const model = modelOf(p);
    const r = findContra(model, startMarks(model))!;
    const json: JsonNode = { contra: r };
    expect(supportedClaim(verifyTree(model, json))?.kind).toBe('empty');
  });
  it('multiple: 4x4 binairo with no clues', () => {
    const p: PuzzleData = { game: 'binairo', rows: 4, cols: 4, spec: '', meta: {} };
    const model = modelOf(p);
    const sols = solve(model, startMarks(model), 2).solutions;
    expect(sols.length).toBe(2);
    const t = new Tree(model);
    // Walk toward each solution by splitting on every cell.
    for (const g of sols) {
      let id = t.root;
      for (let i = 0; i < model.nItems; i++) {
        const n = t.get(id);
        if (n.kind === 'open') t.apply({ t: 'split', node: id, item: i, by: 'user' });
        const s = t.get(id);
        id = g[i] === '1' ? s.on! : s.off!;
      }
      t.apply({ t: 'solve', node: id, grid: g, by: 'auto-finish' });
    }
    const v = verifyTree(model, t.toJson());
    expect(v.ok).toBe(true);
    expect(supportedClaim(v)?.kind).toBe('multiple');
  });
});

describe('undo/redo keeps ids', () => {
  it('split, close, undo both, redo both', () => {
    const p = (challenges as any[])[0].puzzle as PuzzleData;
    const model = modelOf(p);
    const t = new Tree(model);
    const ops: any[] = [{ t: 'split', node: t.root, item: 1, by: 'user' }];
    const inv: any[] = [t.apply(ops[0])];
    const on = t.get(t.root).on!;
    ops.push({ t: 'close', node: on, rule: { rule: 'overlap', args: [0, 1] }, by: 'x' });
    inv.push(t.apply(ops[1]));
    const before = JSON.stringify(t.toJson());
    t.apply(inv[1]); t.apply(inv[0]);
    expect(t.get(t.root).kind).toBe('open');
    t.apply(ops[0]); t.apply(ops[1]);
    expect(JSON.stringify(t.toJson())).toBe(before);
  });
});

describe('formats', () => {
  it('binairo picture round trip', () => {
    for (const c of challenges as any[]) {
      if (c.puzzle.game !== 'binairo') continue;
      const s = parsePicture(c.puzzle.rows, c.puzzle.cols, c.puzzle.spec);
      expect(parsePicture(s.rows, s.cols, printPicture(s))).toEqual(s);
    }
  });
  it('B001 reads like Lean', () => {
    const s = parsePicture(6, 6, (challenges as any[]).find((c) => c.id === 'B001').puzzle.spec);
    expect(s.given.slice(0, 6)).toEqual([0, -1, 1, 1, -1, -1]);
    expect(s.right[4]).toBe(0); // (0,4) x (0,5)
    expect(s.down[4]).toBe(0); // "        x" under cell (0,4)
    expect(s.right[6]).toBe(0); // (1,0) x (1,1)
  });
  it('share round trip', async () => {
    const p = (challenges as any[])[3].puzzle as PuzzleData;
    const doc = { version: 1 as const, puzzle: { ...p }, tree: prove(p).toJson() };
    const enc = await encodeShare(doc);
    expect(enc).toMatch(/^[A-Za-z0-9_-]+$/);
    const back = await decodeShare(enc);
    expect(writeDoc(back)).toBe(writeDoc(readDoc(writeDoc(doc))));
  });
  it('set is monotone', () => {
    const p = (challenges as any[])[5].puzzle as PuzzleData;
    const model = modelOf(p);
    const m = startMarks(model);
    const n = setItem(model, m, 0, true);
    for (let i = 0; i < m.length; i++) expect(n[i] & m[i]).toBe(m[i]);
  });
});
