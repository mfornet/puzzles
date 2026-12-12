// Export the repo's challenges (Challenges/**/*.lean) as JSON for the web app.
// Reads the spec literals of the Lean files: `Sudoku.Clues := .ofString "…"` and
// `Binairo.Spec R C := .ofString "…"`. Run: node scripts/export-challenges.mjs
import { readFileSync, readdirSync, writeFileSync, mkdirSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const root = join(here, '..', '..', 'Challenges');
const out = [];
// The app plays these two games; the other folders of Challenges/ hold games it does not show.
for (const dir of ['Binairo', 'Sudoku']) {
  for (const file of readdirSync(join(root, dir)).sort()) {
    if (!file.endsWith('.lean')) continue;
    const src = readFileSync(join(root, dir, file), 'utf8');
    const id = file.replace(/\.lean$/, '');
    const title = (src.match(/^# (.+)$/m) || [])[1] || id;
    const doc = (src.match(/\/-!([\s\S]*?)-\//) || [])[1] || '';
    const para = doc.split(/\n\s*\n/).slice(1).find((p) => p.trim() && !/^\s{4}/.test(p) && !/Submit/.test(p));
    const description = para ? para.replace(/\s+/g, ' ').trim() : '';
    let puzzle;
    const sud = src.match(/Sudoku\.Clues := \.ofString\s*"([^"]*)"/);
    const bin = src.match(/Binairo\.Spec (\d+) (\d+) := \.ofString "([^"]*)"/);
    if (sud) puzzle = { game: 'sudoku', rows: 9, cols: 9, spec: sud[1] };
    else if (bin) {
      const spec = bin[3].split('\n').map((l) => l.trim()).filter((l) => l.startsWith('|')).join('\n') + '\n';
      puzzle = { game: 'binairo', rows: +bin[1], cols: +bin[2], spec };
    } else {
      console.warn(`skip ${dir}/${file}: no spec found`);
      continue;
    }
    puzzle.meta = { name: `${id}: ${title.replace(/^[^:]*:\s*/, '')}`, source: `Challenges/${dir}/${file}` };
    out.push({ id, title, description, puzzle });
  }
}
const target = join(here, '..', 'src', 'generated', 'challenges.json');
mkdirSync(dirname(target), { recursive: true });
writeFileSync(target, JSON.stringify(out, null, 1) + '\n');
console.log(`wrote ${out.length} challenges to ${target}`);
