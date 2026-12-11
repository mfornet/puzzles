module
public import Puzzles.Challenge

/-!
# Solving by lookahead, for any puzzle

A game-independent way to prove, step by step and the way a person would, that a puzzle has a
unique solution, or none.

The puzzle is seen in *boolean form*: a finite set of items `I`, each on or off in a solution
(`g : I → Bool`). For sudoku an item is `(cell, digit)`; for binairo it is a cell, on when it
is black. `Rules I` gives the solutions of the boolean form (`Valid`), and a numbering of the
items (`bit`).

What is known so far is kept as two bitmasks: `on` (items on in every solution) and `off` (off
in every solution). The kernel computes with numbers natively, so a step costs a few number
operations however large the board.

There are two kinds of goals:

* `Solving R on off G`: knowing the marks, prove `G` (in the end, the claim of the challenge).
* `Contra R on off`: no solution fits the marks. This is the goal inside a lookahead, and when
  proving there is no solution. The game-independent contradiction is `Contra.overlap`: an
  item marked both on and off. Every game adds its own (`Sudoku.Contra.no_digit`, …).

The step is `lookahead i v` (`Solving.lookahead`, `Contra.lookahead`): if setting item `i` to
`!v` leads to a contradiction, set it to `v`. Setting an item also sets the items it forces
(`Rules.onMask`, `Rules.offMask`): for sudoku, placing a digit rules it out of its row, column
and box.

The tactics driving these lemmas are in `Puzzles.Lookahead.Tactic`.
-/

@[expose] public section

namespace Lookahead

/-- A puzzle in boolean form, with what the lookahead steps need to know about it. -/
structure Rules (I : Type) where
  /-- The solutions, in boolean form. -/
  Valid : (I → Bool) → Prop
  /-- The bit of each item in the bitmasks. -/
  bit : I → Nat
  bit_inj : ∀ {i j : I}, bit i = bit j → i = j
  /-- Every item, in display order. -/
  items : List I
  mem_items : ∀ i, i ∈ items
  /-- The bits of the items that item `i` being `v` switches on (`i` itself not needed). -/
  onMask : I → Bool → Nat
  /-- The bits of the items that item `i` being `v` switches off (`i` itself not needed). -/
  offMask : I → Bool → Nat
  onMask_sound : ∀ g, Valid g → ∀ i j, (onMask i (g i)).testBit (bit j) = true → g j = true
  offMask_sound : ∀ g, Valid g → ∀ i j, (offMask i (g i)).testBit (bit j) = true → g j = false
  /-- Items with a value given by the puzzle (the clues). -/
  givens : List (I × Bool)
  givens_sound : ∀ g, Valid g → ∀ p ∈ givens, g p.1 = p.2

variable {I : Type} (R : Rules I)

namespace Rules

/-- `g` agrees with the marks: items in `on` are on, items in `off` are off. -/
def Fits (on off : Nat) (g : I → Bool) : Prop :=
  ∀ j, (on.testBit (R.bit j) = true → g j = true) ∧ (off.testBit (R.bit j) = true → g j = false)

/-- Item `j` is marked `v`: on if `v`, off otherwise. -/
def Marked (on off : Nat) (j : I) (v : Bool) : Bool :=
  (bif v then on else off).testBit (R.bit j)

/-- The marks `s = (on, off)` with item `i` set to `v`, and the items it forces. -/
def set (i : I) (v : Bool) (s : Nat × Nat) : Nat × Nat :=
  (s.1 ||| R.onMask i v ||| (bif v then 2 ^ R.bit i else 0),
   s.2 ||| R.offMask i v ||| (bif v then 0 else 2 ^ R.bit i))

/-- Set every item of the list, in order. -/
def setAll : List (I × Bool) → Nat × Nat → Nat × Nat
  | [], s => s
  | p :: l, s => setAll l (R.set p.1 p.2 s)

/-- The items marked on or off, with their value. -/
def known (on off : Nat) : List (I × Bool) :=
  R.items.filterMap fun i =>
    if on.testBit (R.bit i) then some (i, true)
    else if off.testBit (R.bit i) then some (i, false) else none

end Rules

/-- Every solution fits the marks. -/
def Known (on off : Nat) : Prop := ∀ g, R.Valid g → R.Fits on off g

/-- The goal while solving: knowing the marks `on`, `off`, prove `G`. -/
def Solving (on off : Nat) (G : Prop) : Prop := Known R on off → G

/-- The goal inside a lookahead: no solution fits the marks. -/
def Contra (on off : Nat) : Prop := ∀ g, R.Valid g → R.Fits on off g → False

variable {R} {g : I → Bool} {on off : Nat} {G : Prop}

/-! ### Fitting the marks -/

theorem Rules.Fits.marked (hf : R.Fits on off g) {j : I} {v : Bool}
    (h : R.Marked on off j v = true) : g j = v := by
  cases v
  · exact (hf j).2 h
  · exact (hf j).1 h

theorem Rules.fits_zero : R.Fits 0 0 g := fun _ => by simp

theorem Rules.Fits.set (hg : R.Valid g) {s : Nat × Nat} (hf : R.Fits s.1 s.2 g) {i : I}
    {v : Bool} (hi : g i = v) : R.Fits (R.set i v s).1 (R.set i v s).2 g := by
  subst hi
  intro j
  simp only [Rules.set, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro ((h | h) | h)
    · exact (hf j).1 h
    · exact R.onMask_sound g hg i j h
    · cases hgi : g i <;> simp only [hgi, Bool.cond_true, Bool.cond_false, Nat.zero_testBit,
        Nat.testBit_two_pow, decide_eq_true_eq, Bool.false_eq_true] at h
      exact R.bit_inj h ▸ hgi
  · rintro ((h | h) | h)
    · exact (hf j).2 h
    · exact R.offMask_sound g hg i j h
    · cases hgi : g i <;> simp only [hgi, Bool.cond_true, Bool.cond_false, Nat.zero_testBit,
        Nat.testBit_two_pow, decide_eq_true_eq, Bool.false_eq_true] at h
      exact R.bit_inj h ▸ hgi

theorem Rules.Fits.setAll (hg : R.Valid g) :
    ∀ (l : List (I × Bool)) (s : Nat × Nat), (∀ p ∈ l, g p.1 = p.2) → R.Fits s.1 s.2 g →
      R.Fits (R.setAll l s).1 (R.setAll l s).2 g
  | [], _, _, hf => hf
  | p :: l, _, hl, hf =>
    Rules.Fits.setAll hg l _ (fun q hq => hl q (.tail _ hq)) (hf.set hg (hl p (.head _)))

theorem Rules.Fits.known (hf : R.Fits on off g) : ∀ p ∈ R.known on off, g p.1 = p.2 := by
  intro p hp
  simp only [Rules.known, List.mem_filterMap] at hp
  obtain ⟨i, -, hi⟩ := hp
  split at hi
  · cases hi; exact (hf i).1 ‹_›
  · split at hi
    · cases hi; exact (hf i).2 ‹_›
    · cases hi

/-! ### Starting -/

/-- The givens, set one by one from no marks, are known. Both hypotheses close with
`decide +kernel`. -/
theorem known_start (on off : Nat) (h₁ : on = (R.setAll R.givens (0, 0)).1)
    (h₂ : off = (R.setAll R.givens (0, 0)).2) : Known R on off := fun g hg => by
  subst h₁ h₂
  exact Rules.Fits.setAll hg _ (0, 0) (R.givens_sound g hg) Rules.fits_zero

theorem Solving.start (hk : Known R on off) (h : Solving R on off G) : G := h hk

/-! ### Lookahead -/

theorem Rules.eq_not_of_ne {a b : Bool} (h : ¬a = b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Lookahead: if setting `i` to `!v` leads to a contradiction (first goal), set it to `v`.
The new marks are given as numbers, with equations checked by `decide +kernel`. -/
theorem Solving.lookahead (i : I) (v : Bool) (on₁ off₁ on₂ off₂ : Nat)
    (h₁ : R.set i (!v) (on, off) = (on₁, off₁)) (h₂ : R.set i v (on, off) = (on₂, off₂))
    (hc : Contra R on₁ off₁) (h : Solving R on₂ off₂ G) : Solving R on off G :=
  fun hk => h fun g hg => by
    have hf := hk g hg
    by_cases hgi : g i = v
    · have := hf.set (s := (on, off)) hg hgi
      rwa [h₂] at this
    · have := hf.set (s := (on, off)) hg (Rules.eq_not_of_ne hgi)
      rw [h₁] at this
      exact (hc g hg this).elim

/-- Lookahead inside a lookahead. -/
theorem Contra.lookahead (i : I) (v : Bool) (on₁ off₁ on₂ off₂ : Nat)
    (h₁ : R.set i (!v) (on, off) = (on₁, off₁)) (h₂ : R.set i v (on, off) = (on₂, off₂))
    (hc : Contra R on₁ off₁) (h : Contra R on₂ off₂) : Contra R on off :=
  fun g hg hf => by
    by_cases hgi : g i = v
    · have := hf.set (s := (on, off)) hg hgi
      rw [h₂] at this
      exact h g hg this
    · have := hf.set (s := (on, off)) hg (Rules.eq_not_of_ne hgi)
      rw [h₁] at this
      exact hc g hg this

/-! ### Propagating -/

/-- Set again every item that is marked, which also sets the items it forces. -/
theorem Solving.propagate (on₂ off₂ : Nat)
    (h₁ : on₂ = (R.setAll (R.known on off) (on, off)).1)
    (h₂ : off₂ = (R.setAll (R.known on off) (on, off)).2)
    (h : Solving R on₂ off₂ G) : Solving R on off G :=
  fun hk => h fun g hg => by
    subst h₁ h₂
    exact Rules.Fits.setAll hg _ (on, off) (hk g hg).known (hk g hg)

theorem Contra.propagate (on₂ off₂ : Nat)
    (h₁ : on₂ = (R.setAll (R.known on off) (on, off)).1)
    (h₂ : off₂ = (R.setAll (R.known on off) (on, off)).2)
    (h : Contra R on₂ off₂) : Contra R on off :=
  fun g hg hf => by
    subst h₁ h₂
    exact h g hg (Rules.Fits.setAll hg _ (on, off) hf.known hf)

/-! ### Contradictions -/

/-- An item is marked both on and off. -/
theorem Contra.overlap (j : I) (h₁ : on.testBit (R.bit j) = true)
    (h₂ : off.testBit (R.bit j) = true) : Contra R on off :=
  fun g _ hf => by
    have h₃ := (hf j).1 h₁
    have h₄ := (hf j).2 h₂
    simp_all

/-! ### Finishing

Connecting the boolean form to the puzzle `P` of the challenge takes an encoding
`enc : (P.Domain → P.Image) → I → Bool` that is injective and turns solutions of `P` into
solutions of the boolean form. For a puzzle that is already boolean (binairo), `enc` is `id`. -/

section Finish
variable {P : Puzzle} {enc : (P.Domain → P.Image) → I → Bool}

/-- The marks spell out `f`, a solution: it is the only one. -/
theorem Solving.finish_of (inj : Function.Injective enc)
    (sound : ∀ f, P.is_valid f → R.Valid (enc f)) {f : P.Domain → P.Image} (hv : P.is_valid f)
    (hm : ∀ j, R.Marked on off j (enc f j) = true) :
    Solving R on off (Claim.unique f : Claim P).Holds :=
  fun hk => ⟨hv, fun f' hf' => inj (funext fun j => (hk _ (sound f' hf')).marked (hm j))⟩

/-- `Solving.finish_of`, checking the marks item by item along `R.items`: closes with
`decide +kernel`. -/
theorem Solving.finish (inj : Function.Injective enc)
    (sound : ∀ f, P.is_valid f → R.Valid (enc f)) {f : P.Domain → P.Image} (hv : P.is_valid f)
    (hm : (R.items.all fun j => R.Marked on off j (enc f j)) = true) :
    Solving R on off (Claim.unique f : Claim P).Holds :=
  Solving.finish_of inj sound hv fun j => List.all_eq_true.mp hm j (R.mem_items j)

/-- No solution fits the known marks: there is no solution. -/
theorem Contra.none (sound : ∀ f, P.is_valid f → R.Valid (enc f)) (hk : Known R on off)
    (hc : Contra R on off) : (Claim.none : Claim P).Holds :=
  fun f hf => hc _ (sound f hf) (hk _ (sound f hf))

end Finish

end Lookahead
