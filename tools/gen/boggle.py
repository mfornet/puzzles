"""Boggle challenges: `python3 tools/gen/boggle.py`.

A grid gets random letters, drawn with English letter frequencies. Every word of the
dictionary (`/usr/share/dict/words`, the public-domain Webster's list: lowercase words of the
letters a–z only, of 3 to 8 letters, none containing a word of the blocklist of
`wordsearch.py`) is traced through the grid in every possible way, by a search over a trie of
the words. The candidates are the words with exactly one path, of the lengths of the
difficulty, that look common: words of the list of common words of `wordsearch.py`, and words
of more than 4 letters that make another word of the dictionary when followed by one of the
`SUFFIXES` (rare words seldom do). The puzzle lists some of them at random, the common words
of `wordsearch.py` first; a grid with too few candidates is drawn again. Every listed word has
exactly one path, so the answer is unique (no solver is needed: the search lists all the
paths).
"""

import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game  # noqa: E402
from wordsearch import AVOID, BLOCK, WORDS  # noqa: E402

COMMON = set(WORDS.split())

DICT = "/usr/share/dict/words"

# English letter frequencies (per cent).
FREQ = {"e": 12.7, "t": 9.1, "a": 8.2, "o": 7.5, "i": 7.0, "n": 6.7, "s": 6.3, "h": 6.1,
        "r": 6.0, "d": 4.3, "l": 4.0, "c": 2.8, "u": 2.8, "m": 2.4, "w": 2.4, "f": 2.2,
        "g": 2.0, "y": 2.0, "p": 1.9, "b": 1.5, "v": 1.0, "k": 0.8, "j": 0.15, "x": 0.15,
        "q": 0.1, "z": 0.07}
LETTERS = sorted(FREQ)
WEIGHTS = [FREQ[c] for c in LETTERS]
# A word of more than 4 letters is listed only if the dictionary has a word made of it and one
# of these suffixes (or if it is a common word of `wordsearch.py`).
SUFFIXES = {"s", "es", "ed", "d", "er", "ers", "ing", "ly", "ness", "ful", "less", "ment",
            "able", "ish", "y", "al", "ic", "ion", "ity", "ive", "ize", "ous", "est", "r", "st"}


def load_trie(lo=3, hi=8):
    """The trie of the usable words, and for every word the number of words of the dictionary
    made of it and a common suffix (a rough sign that it is a common word)."""
    with open(DICT) as f:
        raw = {w.strip() for w in f}
    suffixed = {}
    for w in raw:
        for k in range(lo, min(hi, len(w) - 1) + 1):
            if w[k:] in SUFFIXES:
                suffixed[w[:k]] = suffixed.get(w[:k], 0) + 1
    trie = {}
    for w in sorted(raw):
        if not (lo <= len(w) <= hi) or not all("a" <= c <= "z" for c in w):
            continue
        if w in AVOID or any(b in w for b in BLOCK):
            continue
        node = trie
        for c in w:
            node = node.setdefault(c, {})
        node["$"] = w
    return trie, suffixed


def traced(grid, n, trie):
    """Every word traceable in the n×n grid, with its paths (at most 2 kept per word)."""
    found = {}

    def go(cell, node, path):
        node = node.get(grid[cell])
        if node is None:
            return
        path.append(cell)
        if "$" in node:
            ps = found.setdefault(node["$"], [])
            if len(ps) < 2:
                ps.append(list(path))
        r, c = cell
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                x = (r + dr, c + dc)
                if x != cell and 0 <= x[0] < n and 0 <= x[1] < n and x not in path:
                    go(x, node, path)
        path.pop()

    for r in range(n):
        for c in range(n):
            go((r, c), trie, [])
    return found


def make(n, count, lo, hi, trie, suffixed, rng):
    tries = 0
    while True:
        tries += 1
        cells = [(r, c) for r in range(n) for c in range(n)]
        grid = dict(zip(cells, rng.choices(LETTERS, WEIGHTS, k=n * n)))
        found = traced(grid, n, trie)
        cands = sorted(w for w, ps in found.items() if len(ps) == 1 and lo <= len(w) <= hi
                       and (w in COMMON or (len(w) > 4 and suffixed.get(w, 0) >= 1)))
        if len(cands) < count:
            continue
        # The common words of `wordsearch.py` first, then others, at random.
        common = [w for w in cands if w in COMMON]
        rest = [w for w in cands if w not in COMMON]
        words = rng.sample(common, min(count, len(common)))
        words += rng.sample(rest, count - len(words))
        words.sort(key=lambda w: (len(w), w))
        return grid, words, {w: found[w][0] for w in words}, tries


def num(x):
    return "0123456789abcdefghijklmnopqrstuvwxyz"[x]


PLAN = [(3, "easy", 4, 3, 4), (3, "normal", 5, 3, 5), (4, "easy", 6, 3, 4),
        (4, "normal", 8, 3, 6), (4, "hard", 8, 5, 7), (5, "normal", 10, 4, 6),
        (5, "hard", 10, 5, 8), (5, "hard", 12, 6, 8), (6, "hard", 14, 6, 8),
        (6, "hard", 16, 6, 8)]


def main():
    t0 = time.time()
    rng = random.Random(2026)
    trie, suffixed = load_trie()
    puzzles = []
    for n, d, count, lo, hi in PLAN:
        grid, words, paths, tries = make(n, count, lo, hi, trie, suffixed, rng)
        spec = [" ".join(grid[(r, c)].upper() for c in range(n)) for r in range(n)]
        spec += [""] + [w.upper() for w in words]
        answer = [" ".join(num(r) + num(c) for r, c in paths[w]) + "  " + w.upper()
                  for w in words]
        lens = [len(w) for w in words]
        puzzles.append(Puzzle(
            n, n, d, spec, answer,
            note=f"{count} words of {min(lens)} to {max(lens)} letters.",
            spec_type=str(count)))
        print(n, d, count, "tries", tries, words, flush=True)
    write_game(Game("Boggle", "Boggle", "BG", "tools/gen/boggle.py", "Boggle.paths",
                    spec_type=lambda p: f"Boggle.Spec {p.rows} {p.cols} {p.spec_type}"),
               puzzles)
    print(f"{time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
