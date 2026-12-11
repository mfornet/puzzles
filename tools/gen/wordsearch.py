"""Word Search challenges: `python3 tools/gen/wordsearch.py`.

The words come from a list of common English words written for these puzzles (`WORDS` below):
no palindromes (a palindrome reads the same both ways, so it would have two places), no word
from a small blocklist, and no word inside another word of the same puzzle (forwards or
backwards). They are placed at random, longest first, where they fit (crossing other words when
the letters agree), in the directions of the difficulty: easy puzzles only left to right and
top to bottom, normal ones also diagonally down and up to the right, hard ones in all 8
directions. The other cells get random letters, redrawn while some word appears in the grid
more than once (in any of the 8 directions, whatever the difficulty) or a blocklisted word
appears (in any direction). Every word then has exactly one place, so the answer is unique:
this is checked by listing all the places of every word (no solver is needed).
"""

import os
import random
import string
import sys
import time

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game  # noqa: E402

# Never used, and never left in a grid (in any direction): a word containing one of these is
# dropped from the list.
BLOCK = ["fuck", "shit", "cunt", "nigg", "slut", "whore", "bitch", "rape", "porn", "kike",
         "twat", "wank", "nazi", "penis", "vagin", "pussy", "retard", "fag", "dick", "cock",
         "piss", "sex", "spic", "chink", "dyke"]
# Words also dropped from the list (only as whole words).
AVOID = {"ass", "tit", "tits", "cum", "gay", "jew", "negro", "coon", "homo", "kill", "dead",
         "die", "nude", "naked", "anus", "anal", "bastard", "scrotum", "semen", "butt", "crap",
         "damn", "hell", "lust", "orgy", "pimp", "racist", "suicide", "murder", "slave", "lynch",
         "hore", "harlot", "bugger", "bum", "poop", "turd", "fart", "rectum", "teat", "testes"}

# Directions: (row step, column step), numbered as in `Puzzles/WordSearch/Basic.lean`.
DIRS = [(-1, 0), (-1, 1), (0, 1), (1, 1), (1, 0), (1, -1), (0, -1), (-1, -1)]
NAMES = ["N", "NE", "E", "SE", "S", "SW", "W", "NW"]
ALLOWED = {"easy": [2, 4], "normal": [2, 4, 3, 1], "hard": list(range(8))}
WHERE = {"easy": "all words run left to right or top to bottom",
         "normal": "all words run left to right, top to bottom, or diagonally to the right",
         "hard": "words may run in any of the 8 directions"}


# The words: a list of common English words written for these puzzles.
WORDS = """
acorn adventure afternoon airplane airport algebra almond anchor ant antelope ape apple
artist ash astronaut athlete autumn avocado backpack bacon badger bag baker bamboo banjo
bark basket basketball bat bay beach bean bear beaver bee beetle bicycle binoculars biology
birch birthday biscuit blanket blizzard blossom blueberry boulder bowl box brave bread
breeze bridge bright broccoli bronze bucket buffalo builder bun bus butter butterfly
butterscotch cab cabbage cactus cake calculator calm camel candle candy canoe canyon cap car
carpenter carpet carrot cashew castle cat caterpillar cauliflower cave cedar celebration
celery cello cereal chair champion championship cheese cheetah chemistry chestnut chimpanzee
chisel chocolate cinema cinnamon circle circus city clever cliff clock cloud cloudy coast
cocoa coconut cod comet communication compass computer concert constellation cookie copper
corn couch country cow crab crayon cricket crimson crocodile crystal cup cylinder cypress
daisy dance dancer dandelion december decimal deer desert detective dew diamond dinosaur
discovery doctor dog dolphin door dragon dragonfly drill drizzle drum duck dumpling dune
eager eagle earthquake eclipse eel egg electricity elephant elk elm emerald emu encyclopedia
engine eraser evening explorer falcon family farmer february fern ferry festival field fig
fingerprint fir firefighter firefly fireplace flame flamingo floor flour flute fog forest
fork fox fraction friend frog frost frozen galaxy garden gardener garlic gentle geography
geometry giant ginger gingerbread giraffe glacier goat goblin golden goose gorilla
grandfather grandmother granite grape grapefruit grasshopper guitar hail hammer hamster
happy harbor hare harp harvest hat hedgehog helicopter hen heron hexagon highway hill hippo
history holiday honest honey horizon hornet horse hummingbird ice imagination ink inventor
island ivy jacket jaguar jam january jar jay jet jolly journey juice jungle kangaroo kayak
kettle key keyboard kind kindergarten kingdom kit kiwi knife knight koala ladder ladybug
lake lamb lamp lantern lavender leaf lemon lemonade leopard lesson letter lettuce library
lid lighthouse lightning lily lime lion lizard llama lobster lotus lucky luggage macaroni
magnificent mango map maple marathon marble marker marshmallow mathematics meadow meadowlark
melon mermaid merry meteor microscope midnight milk mirror mist mittens mole monkey monsoon
moon morning moss moth mountain muffin mug mule museum music mustard mystery nebula neighbor
neighborhood net noodle notebook novel november number nurse nut oak oar ocean octagon
october octopus olive omelet onion orange orbit orchard orchestra orchid organ ostrich otter
owl oyster painter palace pan pancake panda paper parade parrot passport pasta pea peach
peacock peanut pear pebble pelican pen pencil penguin pentagon pepper peppermint phoenix
photographer physics piano pickle pie pig pigeon pillow pilot pineapple pirate pizza planet
plate playground pliers plum plumber poem pond poppy porcupine pot potato pretzel princess
proud pumpkin purple puzzle pyramid quiet rabbit radish railway rain rainbow rake ram
raspberry rat raven rectangle reed refrigerator reindeer rhino rhinoceros rice riddle river
robin rock rocket roof root rose row rug sailboat sailor salad salmon salt sand sandal
sandwich saw saxophone scarecrow scarf scarlet school science scientist scooter sea seal
secret seed shark shelf shore shovel silver singer skateboarding sky skyscraper slipper
sneaker snow snowboard snowflake song soup spaghetti sparrow sphere spider spinach spoon
spring spruce square squirrel star station stone stork storm story storyteller strawberry
student submarine sugar suitcase summer summit sun sunflower sunglasses sunny sunrise sunset
swan sweater table tailor tea teacher telescope temperature temple thanksgiving theater
thunder thunderstorm ticket tiger toad toast tomato toothbrush tornado tortoise tower toy
tractor trampoline travel treasure tree triangle trout trumpet tuba tulip tunnel turkey
turquoise turtle umbrella unicorn valley van vanilla victory village vine vineyard violet
violin volcano volleyball voyage waffle wagon wall walnut walrus water watercolor waterfall
watermelon weekend whale wheelbarrow willow wind window windy winter wizard wolf wrench
writer xylophone yacht yak yam yellow yogurt zebra
"""


def load_words(lo=3, hi=15):
    """The usable words, by length (sorted, so that the choice is repeatable)."""
    out = {}
    for w in sorted(set(WORDS.split())):
        if not (lo <= len(w) <= hi) or not all(c in string.ascii_lowercase for c in w):
            continue
        if w == w[::-1] or w in AVOID or any(b in w for b in BLOCK):
            continue
        out.setdefault(len(w), []).append(w)
    return out


def cells_of(r, c, d, k):
    dr, dc = DIRS[d]
    return [(r + t * dr, c + t * dc) for t in range(k)]


def places(grid, n, w):
    """All places (r, c, d) of word `w` in the n×n grid (a dict cell -> letter)."""
    out = []
    for r in range(n):
        for c in range(n):
            if grid.get((r, c)) != w[0]:
                continue
            for d in range(8):
                cs = cells_of(r, c, d, len(w))
                if all(0 <= a < n and 0 <= b < n for a, b in cs) and \
                        all(grid.get(x) == ch for x, ch in zip(cs, w)):
                    out.append((r, c, d))
    return out


def pick_words(by_len, count, lo, hi, rng):
    chosen = []
    while len(chosen) < count:
        w = rng.choice(by_len[rng.randint(lo, hi)])
        if any(w in v or w[::-1] in v or v in w or v[::-1] in w for v in chosen):
            continue
        chosen.append(w)
    return chosen


def attempt(n, words, dirs, rng):
    grid, sol = {}, {}
    for w in sorted(words, key=lambda w: (-len(w), w)):
        cands = []
        for r in range(n):
            for c in range(n):
                for d in dirs:
                    cs = cells_of(r, c, d, len(w))
                    if all(0 <= a < n and 0 <= b < n for a, b in cs) and \
                            all(grid.get(x, ch) == ch for x, ch in zip(cs, w)):
                        cands.append((r, c, d))
        if not cands:
            return None
        r, c, d = rng.choice(cands)
        for x, ch in zip(cells_of(r, c, d, len(w)), w):
            grid[x] = ch
        sol[w] = (r, c, d)
    used = set(grid)
    free = [(r, c) for r in range(n) for c in range(n) if (r, c) not in used]
    for x in free:
        grid[x] = rng.choice(string.ascii_lowercase)
    for _ in range(500):
        bad = None
        for w in words:
            extra = [p for p in places(grid, n, w) if p != sol[w]]
            if extra:
                bad = (extra[0], len(w))
                break
        if bad is None:
            for b in BLOCK:
                ps = places(grid, n, b)
                if ps:
                    bad = (ps[0], len(b))
                    break
        if bad is None:
            return grid, sol
        (r, c, d), k = bad
        redo = [x for x in cells_of(r, c, d, k) if x not in used]
        if not redo:
            return None
        grid[rng.choice(redo)] = rng.choice(string.ascii_lowercase)
    return None


def make(n, count, lo, hi, difficulty, by_len, rng):
    tries = 0
    while True:
        tries += 1
        words = pick_words(by_len, count, lo, hi, rng)
        got = attempt(n, words, ALLOWED[difficulty], rng)
        if got is not None:
            grid, sol = got
            for w in words:
                assert places(grid, n, w) == [sol[w]]
            return words, grid, sol, tries


def num(x):
    return "0123456789abcdefghijklmnopqrstuvwxyz"[x]


PLAN = [(5, "easy", 4, 3, 5), (5, "normal", 5, 3, 5), (8, "easy", 6, 4, 7),
        (8, "normal", 8, 4, 8), (10, "normal", 10, 4, 9), (10, "hard", 12, 5, 10),
        (12, "normal", 14, 5, 10), (12, "hard", 16, 5, 12), (15, "hard", 18, 5, 13),
        (15, "hard", 22, 6, 11)]


def main():
    t0 = time.time()
    rng = random.Random(2026)
    by_len = load_words()
    puzzles = []
    for n, d, count, lo, hi in PLAN:
        words, grid, sol, tries = make(n, count, lo, hi, d, by_len, rng)
        spec = [" ".join(grid[(r, c)].upper() for c in range(n)) for r in range(n)]
        spec += [""] + [w.upper() for w in words]
        answer = []
        for w in words:
            r, c, k = sol[w]
            answer.append(f"{num(r)} {num(c)} {NAMES[k]:2s} {w.upper()}")
        lens = [len(w) for w in words]
        puzzles.append(Puzzle(
            n, n, d, spec, answer,
            note=f"{count} words of {min(lens)} to {max(lens)} letters; {WHERE[d]}.",
            spec_type=str(count)))
        print(n, d, count, "tries", tries, flush=True)
    write_game(Game("WordSearch", "Word Search", "WS", "tools/gen/wordsearch.py",
                    "WordSearch.places",
                    spec_type=lambda p: f"WordSearch.Spec {p.rows} {p.cols} {p.spec_type}"),
               puzzles)
    print(f"{time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
