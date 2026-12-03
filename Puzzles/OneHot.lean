module
public import Puzzles.Embedding
public import Mathlib.Data.Fintype.Inv
public import Mathlib.Data.Fintype.Prod

/-!
# One-hot encoding

Any puzzle `Domain → Image` can be read as `Domain × Image → Bool`: `(k, v)` is `true` when
cell `k` holds `v`. Valid one-hot assignments have exactly one `true` per cell, and decode
to a valid assignment of the original puzzle.

This generic version still checks validity by decoding. Puzzle-specific encodings that
state the rules directly on the `Bool`s (such as `Sudoku.exactCover`) are easier to reason
about; they embed the same way.
-/

@[expose] public section

namespace Puzzle

variable (P : Puzzle)

/-- Exactly one value is `true` for every cell. -/
def OneHotShape (g : P.Domain × P.Image → Bool) : Prop :=
  ∀ k, ExactlyOne fun v => g (k, v) = true

instance : DecidablePred P.OneHotShape := fun _ => by unfold OneHotShape; infer_instance

/-- Read a one-hot assignment back as an assignment of `P`. -/
def oneHotDecode (g : P.Domain × P.Image → Bool) (h : P.OneHotShape g) : P.Domain → P.Image :=
  fun k => Fintype.choose _ (h k)

/-- Write an assignment of `P` in one-hot form. -/
def oneHotEncode (f : P.Domain → P.Image) : P.Domain × P.Image → Bool :=
  fun (k, v) => f k = v

/-- `P` in one-hot form. -/
abbrev oneHot : Puzzle where
  Domain := P.Domain × P.Image
  Image := Bool
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := P.Instance
  inst := P.inst
  is_valid g := ∃ h : P.OneHotShape g, P.is_valid (P.oneHotDecode g h)
  is_valid_decidable _ := inferInstance

theorem oneHotEncode_shape (f : P.Domain → P.Image) : P.OneHotShape (P.oneHotEncode f) :=
  fun k => ⟨f k, by simp [oneHotEncode], fun v hv => by simp_all [oneHotEncode]⟩

theorem oneHotDecode_encode (f : P.Domain → P.Image) (h : P.OneHotShape (P.oneHotEncode f)) :
    P.oneHotDecode (P.oneHotEncode f) h = f :=
  funext fun k =>
    (of_decide_eq_true (Fintype.choose_spec (fun v => P.oneHotEncode f (k, v) = true) (h k))).symm

/-- Every puzzle embeds in its one-hot form. -/
def toOneHot : Embedding P P.oneHot where
  toFun := P.oneHotEncode
  inj f g h := funext fun k => by
    simpa [oneHotEncode, eq_comm] using congrFun h (k, f k)
  valid_iff f := by
    have hs := P.oneHotEncode_shape f
    have hd := P.oneHotDecode_encode f hs
    show (∃ h, P.is_valid (P.oneHotDecode _ h)) ↔ _
    exact ⟨fun ⟨_, hv⟩ => by rw [← hd]; exact hv, fun hv => ⟨hs, by rw [hd]; exact hv⟩⟩

@[encode_simps] theorem toOneHot_toFun : P.toOneHot.toFun = P.oneHotEncode := rfl

end Puzzle
