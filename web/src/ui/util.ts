import { readDoc, writeDoc } from '../core/doc';
import type { ProofDoc } from '../core/types';

export function download(name: string, text: string) {
  const url = URL.createObjectURL(new Blob([text], { type: 'application/json' }));
  const a = document.createElement('a');
  a.href = url;
  a.download = name;
  a.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

export async function copy(text: string): Promise<boolean> {
  try {
    await navigator.clipboard.writeText(text);
    return true;
  } catch {
    return false;
  }
}

export const slug = (s: string) =>
  s.toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '').slice(0, 40) || 'puzzle';

export function downloadDoc(doc: ProofDoc, kind: 'proof' | 'draft' | 'puzzle') {
  download(`${slug(doc.puzzle.meta.name ?? doc.puzzle.game)}.${kind}.json`, writeDoc(doc));
}

export function readFile(file: File): Promise<ProofDoc> {
  return file.text().then(readDoc);
}

export function shareUrl(payload: string): string {
  return `${location.origin}${location.pathname}#s=${payload}`;
}

export function ago(t: number): string {
  const s = (Date.now() - t) / 1000;
  if (s < 60) return 'just now';
  if (s < 3600) return `${Math.floor(s / 60)}m ago`;
  if (s < 86400) return `${Math.floor(s / 3600)}h ago`;
  return `${Math.floor(s / 86400)}d ago`;
}
