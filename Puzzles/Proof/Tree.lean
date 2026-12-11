module
public import Puzzles.Lookahead.Basic

/-!
# Proofs as data: the proof tree

The web app builds proofs by clicking and exports them as JSON (`docs/web-plan.md`). This file
is the game-independent half of checking them in Lean.

A proof is a binary tree over the boolean form of a puzzle (`Lookahead.Rules`):

* `split i t₁ t₂`: item `i` (given by its bit) is on in the solutions of `t₁`, off in those of
  `t₂`;
* `overlap i`: item `i` is marked both on and off;
* `contra r`: the marks break the rule `r` of the game;
* `solved`: the marks spell out the claimed solution;
* `todo`: an open leaf (only drafts and proofs of "several solutions" have them).

`Tree.check` walks the tree from the marks of the givens, setting the item of each split one way
then the other (`Rules.set`), and checks every leaf. It only does arithmetic on numbers, so the
kernel runs it fast (`decide +kernel`). `Tree.check_sound` proves it right once and for all: every
solution that fits the marks at the root reaches a leaf that accepts it. Each game says how to
read an item from its bit and how to check its rules (`Checker`).

The claims follow (`empty_sound`, `unique_sound`): with no `solved` leaf, no solution fits;
with `solved` leaves for `f`, every solution is `f`.
-/

@[expose] public section

namespace Proof

open Lookahead

/-- A proof tree, with items as their bits and the rules of the game in `C`. -/
inductive Tree (C : Type) where
  | split (item : Nat) (on off : Tree C)
  | overlap (item : Nat)
  | contra (rule : C)
  | solved
  | todo
  deriving Inhabited, Repr

/-- What a game adds to check proof trees: reading items, and checking its rules. -/
structure Checker {I : Type} (R : Rules I) (C : Type) where
  /-- The item with bit `n`, if any. It need not be right: a wrong item only makes a check
  fail. -/
  item : Nat → Option I
  /-- Do the marks `on`, `off` break rule `r`? -/
  rule : C → Nat → Nat → Bool
  rule_sound : ∀ r on off, rule r on off = true → Contra R on off

variable {I C : Type} {R : Rules I} (K : Checker R C) (fin : Nat → Nat → Bool)

/-- Check the tree from the marks `s = (on, off)`. A `solved` leaf is checked by `fin`. -/
def Tree.check : Tree C → Nat × Nat → Bool
  | .split n t₁ t₂, s =>
    match K.item n with
    | some i => t₁.check (R.set i true s) && t₂.check (R.set i false s)
    | none => false
  | .overlap n, s =>
    match K.item n with
    | some i => s.1.testBit (R.bit i) && s.2.testBit (R.bit i)
    | none => false
  | .contra r, s => K.rule r s.1 s.2
  | .solved, s => fin s.1 s.2
  | .todo, _ => false

/-- A tree that checks: every solution `g` that fits the marks has property `P`, as long as
`solved` leaves only accept marks whose solutions have it. -/
theorem Tree.check_sound (P : (I → Bool) → Prop)
    (hfin : ∀ on off, fin on off = true → ∀ g, R.Valid g → R.Fits on off g → P g) :
    ∀ (t : Tree C) (s : Nat × Nat), t.check K fin s = true →
      ∀ g, R.Valid g → R.Fits s.1 s.2 g → P g
  | .split n t₁ t₂, s, h, g, hg, hf => by
    simp only [Tree.check] at h
    split at h
    · rename_i i _
      rw [Bool.and_eq_true] at h
      cases hgi : g i
      · exact Tree.check_sound P hfin t₂ _ h.2 g hg (hf.set hg hgi)
      · exact Tree.check_sound P hfin t₁ _ h.1 g hg (hf.set hg hgi)
    · cases h
  | .overlap n, s, h, g, hg, hf => by
    simp only [Tree.check] at h
    split at h
    · rename_i i _
      rw [Bool.and_eq_true] at h
      exact (Contra.overlap (R := R) i h.1 h.2 g hg hf).elim
    · cases h
  | .contra r, s, h, g, hg, hf => (K.rule_sound r s.1 s.2 h g hg hf).elim
  | .solved, s, h, g, hg, hf => hfin s.1 s.2 h g hg hf
  | .todo, _, h, _, _, _ => by cases h

/-- The marks of the givens. -/
def start (R : Rules I) : Nat × Nat := R.setAll R.givens (0, 0)

theorem fits_start {g : I → Bool} (hg : R.Valid g) : R.Fits (start R).1 (start R).2 g :=
  Rules.Fits.setAll hg _ (0, 0) (R.givens_sound g hg) Rules.fits_zero

/-- `solved` leaves for the assignment `e`: every item is marked as in `e`. -/
def solvedAt (e : I → Bool) (on off : Nat) : Bool :=
  R.items.all fun j => R.Marked on off j (e j)

theorem eq_of_solvedAt {e : I → Bool} {on off : Nat} (h : solvedAt (R := R) e on off = true)
    {g : I → Bool} (hf : R.Fits on off g) : g = e :=
  funext fun j => hf.marked (List.all_eq_true.mp h j (R.mem_items j))

section Claims
variable {P : Puzzle} {enc : (P.Domain → P.Image) → I → Bool}

/-- A tree with no `solved` leaf: no solution. -/
theorem empty_sound (sound : ∀ f, P.is_valid f → R.Valid (enc f)) (t : Tree C)
    (h : t.check K (fun _ _ => false) (start R) = true) : (Claim.none : Claim P).Holds :=
  fun f hf => Tree.check_sound K _ (fun _ => False) (fun _ _ h => by cases h) t _ h _
    (sound f hf) (fits_start (sound f hf))

/-- A tree whose `solved` leaves spell out `f`, a solution: it is the only one. -/
theorem unique_sound (inj : Function.Injective enc) (sound : ∀ f, P.is_valid f → R.Valid (enc f))
    {f : P.Domain → P.Image} (hv : P.is_valid f) (t : Tree C)
    (h : t.check K (solvedAt (R := R) (enc f)) (start R) = true) :
    (Claim.unique f : Claim P).Holds :=
  ⟨hv, fun f' hf' => inj <| Tree.check_sound K _ (· = enc f)
    (fun _ _ hs _ _ hf => eq_of_solvedAt hs hf) t _ h _ (sound f' hf') (fits_start (sound f' hf'))⟩

end Claims

/-- Two different, valid assignments: several solutions. Needs no tree. -/
theorem multiple_sound {P : Puzzle} {f g : P.Domain → P.Image} (hne : f ≠ g)
    (hf : P.is_valid f) (hg : P.is_valid g) : (Claim.multiple f g : Claim P).Holds :=
  ⟨hne, hf, hg⟩

/-- Counting a tree's nodes, for messages. -/
structure Tree.Stats where
  splits : Nat := 0
  contra : Nat := 0
  solved : Nat := 0
  todo : Nat := 0
  depth : Nat := 0
  deriving Repr

def Tree.stats : Tree C → Tree.Stats
  | .split _ t₁ t₂ =>
    let a := t₁.stats
    let b := t₂.stats
    { splits := a.splits + b.splits + 1, contra := a.contra + b.contra,
      solved := a.solved + b.solved, todo := a.todo + b.todo,
      depth := max a.depth b.depth + 1 }
  | .overlap _ | .contra _ => { contra := 1 }
  | .solved => { solved := 1 }
  | .todo => { todo := 1 }

end Proof
