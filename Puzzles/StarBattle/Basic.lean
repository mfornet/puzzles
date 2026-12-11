module
public import Puzzles.Grid

/-!
# Star Battle

A grid is divided into regions. With a number `k` of stars given with the puzzle, place stars
in some cells so that

1. every row holds exactly `k` stars;
2. every column holds exactly `k` stars;
3. every region holds exactly `k` stars;
4. no two stars touch, not even diagonally.

## Writing a puzzle

The number of stars `k` is the last argument of the spec type (`StarBattle.Spec rows cols k`).
`Spec.ofString` reads one line per row of cells, with the cells at even positions: a letter
naming the region of the cell (`a`–`z`, then `A`–`Z`). A region is the set of cells with the
same letter; in the challenges every region is side-connected.

    def spec : StarBattle.Spec 4 4 1 := .ofString "
      |a a b b
      |a a b b
      |c c d d
      |c c d d
    "

(This one has no solution: it only shows the format.)

## Writing an answer

`stars` reads one line per row of cells, with the cells at even positions: `*` for a star,
anything else (write `.`) for no star.

    stars "
      |. * . .
      |. . . *
      |* . . .
      |. . * .
    "
-/

@[expose] public section

namespace StarBattle

open Grid (Cell)

/-- The regions of a puzzle with `k` stars in every row, column and region. -/
structure Spec (rows cols k : Nat) where
  /-- The name of the region of a cell: cells with the same name are in the same region. -/
  region : Cell rows cols → Char

variable {rows cols k : Nat}

/-- The number of stars in the region of cell `a`. -/
def regionCount (s : Spec rows cols k) (f : Cell rows cols → Bool) (a : Cell rows cols) : Nat :=
  (Grid.all rows cols).countP fun b => s.region b == s.region a && f b

/-- Two different cells touch: they are side or corner neighbours. -/
def touch (a b : Cell rows cols) : Bool :=
  a != b && a.1.val ≤ b.1.val + 1 && b.1.val ≤ a.1.val + 1 &&
    a.2.val ≤ b.2.val + 1 && b.2.val ≤ a.2.val + 1

/-- The rules of Star Battle, for the stars `f` (`true` is a star). -/
def Valid (s : Spec rows cols k) (f : Cell rows cols → Bool) : Prop :=
  -- Every row holds exactly `k` stars.
  (∀ r : Fin rows, (List.finRange cols).countP (fun c => f (r, c)) = k) ∧
  -- Every column holds exactly `k` stars.
  (∀ c : Fin cols, (List.finRange rows).countP (fun r => f (r, c)) = k) ∧
  -- Every region holds exactly `k` stars (the region of every cell).
  (∀ a, regionCount s f a = k) ∧
  -- No two stars touch, not even diagonally.
  (∀ a, f a = true → ∀ b, f b = true → touch a b = false)

instance (s : Spec rows cols k) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Star Battle puzzle `s`. -/
abbrev puzzle (s : Spec rows cols k) : Puzzle where
  Domain := Cell rows cols
  Image := Bool
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols k
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols k :=
  let p := Picture.lines s
  ⟨fun a => Picture.get p a.1.val (2 * a.2.val)⟩

/-- The stars drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def stars (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun a => Picture.get p a.1.val (2 * a.2.val) == '*'

/-- The stars as a picture (see the module doc): `*` for a star, `.` elsewhere. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "*" else "."

instance (s : Spec rows cols k) : Render (puzzle s) := ⟨render⟩

end StarBattle
