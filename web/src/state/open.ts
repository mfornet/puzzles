import { verifyTree } from '../core/check';
import { writeDoc } from '../core/doc';
import type { ProofDoc } from '../core/types';
import { modelOf } from '../games';
import { entryHash, router } from './router.svelte';
import { workspace } from './workspace.svelte';

/**
 * Open a puzzle or proof document (from a file or a share link) in the workspace, after
 * checking it. Returns an error message, or `null` on success.
 */
export function openDoc(doc: ProofDoc, replace = false): string | null {
  let model;
  try {
    model = modelOf(doc.puzzle);
  } catch (e) {
    return `bad puzzle: ${String(e)}`;
  }
  if (doc.tree) {
    const v = verifyTree(model, doc.tree);
    if (!v.ok) return `the proof does not check:\n${v.errors.join('\n')}`;
  }
  const same = (a: unknown, b: unknown) => JSON.stringify(a ?? null) === JSON.stringify(b ?? null);
  const found = workspace.entries.find(
    (e) =>
      e.puzzle.game === doc.puzzle.game &&
      e.puzzle.rows === doc.puzzle.rows &&
      e.puzzle.cols === doc.puzzle.cols &&
      e.puzzle.spec === doc.puzzle.spec &&
      (doc.tree ? same(e.tree, doc.tree) : true),
  );
  const entry =
    found ??
    workspace.add({
      puzzle: { ...doc.puzzle, meta: { ...doc.puzzle.meta } },
      tree: doc.tree,
      locked: true,
    });
  router.go(entryHash(entry.id, 'solve'), replace);
  void writeDoc;
  return null;
}
