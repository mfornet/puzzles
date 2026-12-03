module
public import Puzzles.Challenge
public import Puzzles.EncodeAttr

/-!
# Moving proofs between puzzle encodings

An `Embedding P Q` re-encodes the assignments of `P` as assignments of `Q`. It is injective,
and an assignment is valid in `Q` exactly when the assignment it came from is valid in `P`.

The claim of a challenge stays written in `P` (the checker wants a literal). Only the proof
moves: `holds_of_map` reduces `c.Holds` to `(e.mapClaim c).Holds`, a statement about `Q`.
The `encode e` tactic does this and unfolds the result.

`holds_of_map` is always sound. It is only useful when `Q` has no valid assignments outside
the image of `P`: such extra solutions would make the claims `unique` and `none` false in `Q`.
-/

@[expose] public section

/-- Exactly one `a` satisfies `p`. The same as `∃! a, p a`, but written so that it is
decidable when `α` is a `Fintype` (Mathlib has no `Decidable (∃! a, p a)` instance). -/
def ExactlyOne {α : Type} (p : α → Prop) : Prop :=
  ∃ a, p a ∧ ∀ b, p b → b = a

instance {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
    Decidable (ExactlyOne p) := by
  unfold ExactlyOne; infer_instance

theorem ExactlyOne.iff_existsUnique {α : Type} {p : α → Prop} : ExactlyOne p ↔ ∃! a, p a :=
  Iff.rfl

theorem ExactlyOne.unique {α : Type} {p : α → Prop} (h : ExactlyOne p) {a b : α}
    (ha : p a) (hb : p b) : a = b := by
  obtain ⟨c, -, hc⟩ := h
  exact (hc a ha).trans (hc b hb).symm

/-- Re-encode the assignments of `P` as assignments of `Q`, preserving validity both ways. -/
structure Puzzle.Embedding (P Q : Puzzle) where
  toFun : (P.Domain → P.Image) → (Q.Domain → Q.Image)
  inj : Function.Injective toFun
  valid_iff : ∀ f, Q.is_valid (toFun f) ↔ P.is_valid f

namespace Puzzle.Embedding

variable {P Q R : Puzzle}

/-- Keep the same encoding. -/
def refl (P : Puzzle) : Embedding P P where
  toFun := id
  inj := Function.injective_id
  valid_iff _ := Iff.rfl

@[encode_simps] theorem refl_toFun (P : Puzzle) : (refl P).toFun = id := rfl

/-- Chain two encodings. -/
def trans (e : Embedding P Q) (e' : Embedding Q R) : Embedding P R where
  toFun := e'.toFun ∘ e.toFun
  inj := e'.inj.comp e.inj
  valid_iff f := (e'.valid_iff _).trans (e.valid_iff f)

@[encode_simps] theorem trans_toFun (e : Embedding P Q) (e' : Embedding Q R) :
    (e.trans e').toFun = e'.toFun ∘ e.toFun := rfl

/-- `P` with its rules restated as `V`: same cells, same values. -/
abbrev Restate (P : Puzzle) (V : (P.Domain → P.Image) → Prop) [DecidablePred V] : Puzzle :=
  { P with is_valid := V, is_valid_decidable := inferInstance }

/-- Switch to restated rules, given that they accept the same assignments. -/
def restate (P : Puzzle) (V : (P.Domain → P.Image) → Prop) [DecidablePred V]
    (h : ∀ f, V f ↔ P.is_valid f) : Embedding P (Restate P V) where
  toFun := id
  inj := Function.injective_id
  valid_iff := h

@[encode_simps] theorem restate_toFun (P : Puzzle) (V : (P.Domain → P.Image) → Prop)
    [DecidablePred V] (h : ∀ f, V f ↔ P.is_valid f) : (restate P V h).toFun = id := rfl

/-- Re-encode a claim. -/
def mapClaim (e : Embedding P Q) : Claim P → Claim Q
  | .unique f => .unique (e.toFun f)
  | .none => .none
  | .multiple f g => .multiple (e.toFun f) (e.toFun g)

/-- The bridge: proving the re-encoded claim proves the original one. -/
theorem holds_of_map (e : Embedding P Q) : ∀ c : Claim P, (e.mapClaim c).Holds → c.Holds
  | .unique f, ⟨hv, hu⟩ =>
    ⟨(e.valid_iff f).mp hv, fun g hg => e.inj (hu _ ((e.valid_iff g).mpr hg))⟩
  | .none, h => fun f hf => h _ ((e.valid_iff f).mpr hf)
  | .multiple f g, ⟨hne, hf, hg⟩ =>
    ⟨fun h => hne (congrArg e.toFun h), (e.valid_iff f).mp hf, (e.valid_iff g).mp hg⟩

end Puzzle.Embedding

/-- `encode e` turns the goal `c.Holds` about puzzle `P` into the same claim about `Q`,
where `e : Puzzle.Embedding P Q`, and unfolds it with the `encode_simps` lemmas. -/
macro "encode " e:term : tactic =>
  `(tactic| (refine Puzzle.Embedding.holds_of_map $e _ ?_
             try simp only [Puzzle.Embedding.mapClaim, Claim.Holds, Puzzle.SolvedBy, encode_simps]))
