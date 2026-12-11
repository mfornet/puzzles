-- This module serves as the root of the `«Puzzles»` library.
-- Import modules here that should be built as part of the library.
import «Puzzles».Basic
import «Puzzles».Challenge
import «Puzzles».Check
import «Puzzles».EncodeAttr
import «Puzzles».Embedding
import «Puzzles».ExactCover
import «Puzzles».OneHot
import «Puzzles».Packed
-- Shared by every game: solving by lookahead, its tactics and board panels.
import «Puzzles».Lookahead.Basic
import «Puzzles».Lookahead.Tactic
import «Puzzles».Lookahead.Widget
-- Games.
import «Puzzles».Sudoku
import «Puzzles».Binairo
-- Games from puzzle-loop.com and its sister sites: the rules, with challenges in `Challenges/`.
import «Puzzles».Grid
import «Puzzles».GridTactic
import «Puzzles».Slitherlink
import «Puzzles».Mosaic
import «Puzzles».Minesweeper
import «Puzzles».LightUp
import «Puzzles».BinairoClassic
import «Puzzles».Kakurasu
import «Puzzles».Nonograms
import «Puzzles».Futoshiki
import «Puzzles».Renzoku
import «Puzzles».Skyscrapers
import «Puzzles».Hitori
import «Puzzles».Kurodoko
import «Puzzles».Heyawake
import «Puzzles».Tents
import «Puzzles».Battleships
import «Puzzles».Thermometers
import «Puzzles».Aquarium
import «Puzzles».Masyu
import «Puzzles».Shingoki
import «Puzzles».Nurikabe
import «Puzzles».YinYang
import «Puzzles».Tapa
import «Puzzles».JigsawSudoku
import «Puzzles».KillerSudoku
import «Puzzles».Kakuro
import «Puzzles».Hashi
import «Puzzles».Pipes
import «Puzzles».Stitches
import «Puzzles».Shikaku
import «Puzzles».SquareJam
import «Puzzles».Galaxies
import «Puzzles».Lollipops
import «Puzzles».Chess
import «Puzzles».Slant
import «Puzzles».Shakashaka
-- Proofs made in the web app: the proof tree, and `#check_proof`.
import «Puzzles».Proof.Tree
import «Puzzles».Proof.Check
