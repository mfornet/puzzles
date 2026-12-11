import type { GameId, ProofDoc, PuzzleData } from './types';

const GAMES: GameId[] = ['sudoku', 'binairo'];

/** Read and shape-check a puzzle. */
export function readPuzzle(x: unknown): PuzzleData {
  const p = x as PuzzleData;
  if (!p || typeof p !== 'object') throw new Error('puzzle: missing');
  if (!GAMES.includes(p.game)) throw new Error(`puzzle: unknown game ${String(p.game)}`);
  if (!Number.isInteger(p.rows) || !Number.isInteger(p.cols)) throw new Error('puzzle: bad size');
  if (typeof p.spec !== 'string') throw new Error('puzzle: bad spec');
  const meta = p.meta && typeof p.meta === 'object' ? p.meta : {};
  const str = (v: unknown) => (typeof v === 'string' && v.trim() ? v : undefined);
  return {
    game: p.game,
    rows: p.rows,
    cols: p.cols,
    spec: p.spec,
    meta: { name: str(meta.name), author: str(meta.author), source: str(meta.source) },
  };
}

/** Read and shape-check a proof document (the tree itself is checked by `verifyTree`). */
export function readDoc(text: string): ProofDoc {
  let x: ProofDoc;
  try {
    x = JSON.parse(text);
  } catch {
    throw new Error('not valid JSON');
  }
  if (!x || typeof x !== 'object') throw new Error('not a proof document');
  if (x.version !== 1) throw new Error(`unsupported version ${String(x.version)}`);
  const doc: ProofDoc = { version: 1, puzzle: readPuzzle(x.puzzle) };
  if (x.tree !== undefined) doc.tree = x.tree;
  if (x.claim !== undefined) {
    const c = x.claim;
    if (!c || !['empty', 'unique', 'multiple'].includes(c.kind) || !Array.isArray(c.grids))
      throw new Error('bad claim');
    doc.claim = { kind: c.kind, grids: c.grids.map(String) };
  }
  return doc;
}

/** Drop undefined fields so the JSON is tidy. */
export function writeDoc(doc: ProofDoc, pretty = true): string {
  return JSON.stringify(doc, (_, v) => (v === undefined ? undefined : v), pretty ? 1 : undefined);
}

/* ---------- Share links: JSON, deflate-raw, base64url ---------- */

function toB64url(bytes: Uint8Array): string {
  let s = '';
  for (let i = 0; i < bytes.length; i += 0x8000) s += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
  return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

function fromB64url(s: string): Uint8Array {
  const b = atob(s.replace(/-/g, '+').replace(/_/g, '/'));
  const out = new Uint8Array(b.length);
  for (let i = 0; i < b.length; i++) out[i] = b.charCodeAt(i);
  return out;
}

async function pipe(bytes: Uint8Array, stream: CompressionStream | DecompressionStream): Promise<Uint8Array> {
  const out = new Response(new Blob([bytes as BlobPart]).stream().pipeThrough(stream));
  return new Uint8Array(await out.arrayBuffer());
}

export async function encodeShare(doc: ProofDoc): Promise<string> {
  const bytes = new TextEncoder().encode(writeDoc(doc, false));
  return toB64url(await pipe(bytes, new CompressionStream('deflate-raw')));
}

export async function decodeShare(s: string): Promise<ProofDoc> {
  const bytes = await pipe(fromB64url(s), new DecompressionStream('deflate-raw'));
  return readDoc(new TextDecoder().decode(bytes));
}

/** Links longer than this get a warning: download the file instead. */
export const SHARE_WARN = 32 * 1024;
