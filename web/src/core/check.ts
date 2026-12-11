import type { Model } from './game';
import { checkContra, checkSolved, setItem, startMarks } from './marks';
import type { ClaimData, JsonNode, Marks } from './types';

export interface Verdict {
  /** Every leaf checks (open leaves are allowed here; the claim decides if they are fine). */
  ok: boolean;
  errors: string[];
  open: number;
  contra: number;
  solved: number;
  /** Grids of the solved leaves, in tree order. */
  grids: string[];
}

/**
 * Check a JSON tree from the start marks: the TS twin of the Lean checker. Each split sets its
 * item both ways, each `contra` leaf's rule must hold, each `solved` leaf's grid must be valid and
 * agree with every mark.
 */
export function verifyTree(model: Model, tree: JsonNode): Verdict {
  const v: Verdict = { ok: true, errors: [], open: 0, contra: 0, solved: 0, grids: [] };
  const fail = (path: string, msg: string) => {
    v.ok = false;
    if (v.errors.length < 20) v.errors.push(`${path}: ${msg}`);
  };
  const walk = (j: JsonNode, m: Marks, path: string) => {
    if (typeof j !== 'object' || j === null) return fail(path, 'not a node');
    if ('split' in j) {
      const i = Array.isArray(j.split) ? model.item(j.split) : null;
      if (i === null) return fail(path, `bad item ${JSON.stringify(j.split)}`);
      walk(j.on, setItem(model, m, i, true), `${path}.on`);
      walk(j.off, setItem(model, m, i, false), `${path}.off`);
    } else if ('contra' in j) {
      v.contra++;
      if (!j.contra || !checkContra(model, m, j.contra))
        fail(path, `rule ${JSON.stringify(j.contra)} does not hold`);
    } else if ('solved' in j) {
      v.solved++;
      v.grids.push(j.solved);
      if (typeof j.solved !== 'string' || !checkSolved(model, m, j.solved))
        fail(path, 'the grid is not valid or does not match the marks');
    } else if ('open' in j) {
      v.open++;
    } else fail(path, 'unknown node');
  };
  walk(tree, startMarks(model), 'tree');
  return v;
}

/** The claim a checked tree supports, or `null` while it is unfinished. */
export function supportedClaim(v: Verdict): ClaimData | null {
  if (!v.ok) return null;
  if (v.open === 0 && v.solved === 0) return { kind: 'empty', grids: [] };
  if (v.open === 0 && v.solved === 1) return { kind: 'unique', grids: [v.grids[0]] };
  if (v.solved >= 2 && v.grids[0] !== v.grids[1])
    return { kind: 'multiple', grids: [v.grids[0], v.grids[1]] };
  return null;
}

/** Does the tree prove `claim`? (What Lean checks for a final export.) */
export function checkClaim(model: Model, tree: JsonNode, claim: ClaimData): string | null {
  const v = verifyTree(model, tree);
  if (!v.ok) return v.errors.join('\n');
  switch (claim.kind) {
    case 'empty':
      if (v.open || v.solved) return 'empty: every leaf must be a contradiction';
      return null;
    case 'unique':
      if (v.open) return 'unique: the tree has open leaves';
      if (v.solved !== 1) return `unique: needs exactly one solved leaf, found ${v.solved}`;
      if (claim.grids.length !== 1 || claim.grids[0] !== v.grids[0])
        return 'unique: the claimed grid is not the solved leaf';
      return null;
    case 'multiple':
      if (claim.grids.length !== 2 || claim.grids[0] === claim.grids[1])
        return 'multiple: needs two different grids';
      if (!claim.grids.every((g) => v.grids.includes(g)))
        return 'multiple: the claimed grids must be solved leaves';
      return null;
  }
}
