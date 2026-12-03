module
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Unique

@[expose] public section

structure Puzzle where
  Domain : Type
  Image : Type
  domain_finite : Fintype Domain
  image_finite : Fintype Image
  image_decEq : DecidableEq Image
  Instance : Type
  inst : Instance
  is_valid : (Domain → Image) → Prop
  is_valid_decidable : DecidablePred is_valid

instance (P : Puzzle) : Fintype P.Domain := P.domain_finite
instance (P : Puzzle) : Fintype P.Image := P.image_finite
instance (P : Puzzle) : DecidableEq P.Image := P.image_decEq
instance (P : Puzzle) : DecidablePred P.is_valid := P.is_valid_decidable

class Board (B : Type) (p : outParam Puzzle) where
  get? : B → p.Domain → Option p.Image
  empty : B
  update : (b : B) → (k : p.Domain) → ((get? b k).isNone) → p.Image → B

  empty_is_empty : ∀ k, get? empty k = none
  get?_update_self : ∀ b k h v, get? (update b k h v) k = some v
  get?_update_ne : ∀ b k h v k', k ≠ k' → get? (update b k h v) k' = get? b k'
  ext : ∀ b b', (∀ k, get? b k = get? b' k) → b = b'

namespace Board

variable {B : Type} {P : Puzzle}

def is_complete [Board B P] (b : B) : Prop :=
  ∀ k, (get? b k).isSome

def total [Board B P] (b : B) (h : is_complete b) : P.Domain → P.Image
| k => (Board.get? b k).get (h k)

inductive Reach [Board B P] : B → B → Type
| rfl : (b : B) → Reach b b
| trans : (b₀ b₁ b₂ : B) → Reach b₀ b₁ → (∃ k h v, b₂ = Board.update b₁ k h v) → Reach b₀ b₂

instance [Board B P] : HasSubset B where
  Subset b₀ b₁ := Nonempty (Reach b₀ b₁)

instance [Board B P] : HasSSubset B where
  SSubset b₀ b₁ := b₀ ⊆ b₁ ∧ ¬ b₁ ⊆ b₀

def IsSolution (b : B) [Board B P] : Prop :=
  ∃ s : P.Domain → P.Image, P.is_valid s ∧ ∀ k, get? b k = some (s k)

abbrev Solution  {B : Type} {P : Puzzle} [Board B P] :=
  {b : B // Board.IsSolution b}

abbrev SubSolutions {B : Type} {P : Puzzle} [Board B P] (b : B) := { s : B // Board.IsSolution s ∧ b ⊆ s }

/-- `b` is pointwise below `s`: every key assigned in `b` has the same value in `s`. -/
def Le [Board B P] (b s : B) : Prop :=
  ∀ k v, get? b k = some v → get? s k = some v

theorem le_update [Board B P] (b : B) (k : P.Domain) (h : (get? b k).isNone) (v : P.Image) :
    Le b (update b k h v) := fun k' w hw => by
  have : k ≠ k' := by rintro rfl; simp [hw] at h
  rw [get?_update_ne _ _ _ _ _ this]; exact hw

theorem le_of_subset [Board B P] {b s : B} (h : b ⊆ s) : Le b s := by
  obtain ⟨r⟩ := h
  induction r with
  | rfl => exact fun _ _ h => h
  | trans _ _ _ hstep ih =>
    obtain ⟨k', h', v', rfl⟩ := hstep
    exact fun k v hk => le_update _ _ _ _ k v (ih k v hk)

/-- If `s` extends `b` pointwise then it is reachable from `b`: fill in the missing keys
one at a time. -/
theorem subset_of_le [Board B P] {b s : B} (hle : Le b s) : b ⊆ s := by
  classical
  -- For every finite set of keys `S`, some board reachable from `b` agrees
  -- with `s` on `S` and with `b` outside of `S`.
  have key : ∀ S : Finset P.Domain, ∃ c : B, b ⊆ c ∧
      ∀ k, get? c k = if k ∈ S then get? s k else get? b k := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨b, ⟨Reach.rfl _⟩, fun k => by simp⟩
    | insert a S ha ih =>
      obtain ⟨c, ⟨hr⟩, hc⟩ := ih
      have hca : get? c a = get? b a := by simp [hc a, ha]
      cases hb : get? b a with
      | some v =>
        refine ⟨c, ⟨hr⟩, fun k => ?_⟩
        rw [hc k]
        by_cases hk : k = a
        · subst hk; simp [ha, hb, hle _ _ hb]
        · simp [hk]
      | none =>
        cases hsa : get? s a with
        | none =>
          refine ⟨c, ⟨hr⟩, fun k => ?_⟩
          rw [hc k]
          by_cases hk : k = a
          · subst hk; simp [ha, hb, hsa]
          · simp [hk]
        | some w =>
          have hn : (get? c a).isNone := by simp [hca, hb]
          refine ⟨update c a hn w, ⟨Reach.trans _ _ _ hr ⟨a, hn, w, rfl⟩⟩, fun k => ?_⟩
          by_cases hk : k = a
          · subst hk; simp [get?_update_self, hsa]
          · rw [get?_update_ne _ _ _ _ _ (Ne.symm hk), hc k]; simp [hk]
  obtain ⟨c, hr, hc⟩ := key Finset.univ
  have : c = s := Board.ext _ _ fun k => by simp [hc k]
  exact this ▸ hr

theorem subset_iff [Board B P] {b s : B} : b ⊆ s ↔ Le b s :=
  ⟨le_of_subset, subset_of_le⟩

/-- Every board is reachable from the empty board. -/
theorem empty_subset [Board B P] (b : B) : (Board.empty : B) ⊆ b :=
  subset_of_le fun k v h => by simp [empty_is_empty] at h

/-- A complete board has nothing strictly above it. -/
theorem eq_of_complete_le [Board B P] {b s : B} (hc : is_complete b) (hle : Le b s) : s = b :=
  Board.ext _ _ fun k => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hc k)
    rw [hv, hle k v hv]

theorem SubSolution_of_empty {B : Type} {P : Puzzle} [Board B P]: Solution (B := B) = SubSolutions (B := B) Board.empty := by
  unfold Solution SubSolutions
  congr
  funext s
  exact propext ⟨fun h => ⟨h, empty_subset s⟩, fun h => h.1⟩

/-- Number of unassigned keys; decreases with every `update`. -/
def unassignedCount [Board B P] (b : B) : Nat :=
  (Finset.univ.filter fun k => (get? b k).isNone).card

theorem unassignedCount_update_lt [Board B P] (b : B) (k : P.Domain) (h : (get? b k).isNone)
    (v : P.Image) : unassignedCount (update b k h v) < unassignedCount b := by
  apply Finset.card_lt_card
  have hsub : (Finset.univ.filter fun k' => (get? (update b k h v) k').isNone) ⊆
      (Finset.univ.filter fun k' => (get? b k').isNone) := by
    intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    by_cases hkk : k = k'
    · subst hkk; exact h
    · rwa [get?_update_ne _ _ _ _ _ hkk] at hk'
  exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨k, by simpa using h, by simp [get?_update_self]⟩

theorem unassignedCount_le_of_subset [Board B P] {b b' : B} (h : b ⊆ b') :
    unassignedCount b' ≤ unassignedCount b := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none] at hk ⊢
  cases hb : get? b k with
  | none => rfl
  | some v => simp [le_of_subset h k v hb] at hk

theorem subset_trans [Board B P] {a b c : B} (h₁ : a ⊆ b) (h₂ : b ⊆ c) : a ⊆ c :=
  subset_of_le fun k v h => le_of_subset h₂ k v (le_of_subset h₁ k v h)

/-- The total assignment `f` agrees with every key assigned in `b`. -/
def Extends [Board B P] (b : B) (f : P.Domain → P.Image) : Prop :=
  ∀ k v, get? b k = some v → f k = v

/-- Bridge between boards and total assignments: for a board `s` that represents `f`,
being above `b` is the same as `f` extending `b`. -/
theorem subset_iff_extends [Board B P] {b s : B} {f : P.Domain → P.Image}
    (hs : ∀ k, get? s k = some (f k)) : b ⊆ s ↔ Extends b f := by
  rw [subset_iff]
  simp [Le, Extends, hs]

/-- The result of refining a partial board `b` without changing its set of solutions. -/
inductive Refined [Board B P] (b : B) : Type
  /-- `b'` extends `b`, and every valid assignment extending `b` also extends `b'`. -/
  | board (b' : B) (sub : b ⊆ b')
      (complete : ∀ f, P.is_valid f → Extends b f → Extends b' f)
  /-- No valid assignment extends `b`. -/
  | dead (h : ∀ f, P.is_valid f → ¬ Extends b f)

namespace Refined

variable [Board B P]

/-- Leave the board unchanged. -/
def rfl (b : B) : Refined b := .board b (subset_of_le fun _ _ h => h) (fun _ _ h => h)

/-- Refine `b` to `b'`, then continue with a refinement of `b'`. -/
def after {b b' : B} (sub : b ⊆ b') (complete : ∀ f, P.is_valid f → Extends b f → Extends b' f) :
    Refined b' → Refined b
  | .board b'' sub' complete' =>
    .board b'' (subset_trans sub sub') fun f hf he => complete' f hf (complete f hf he)
  | .dead h => .dead fun f hf he => h f hf (complete f hf he)

/-- Chain two refinements. -/
def bind {b : B} (r : Refined b) (g : (b' : B) → Refined b') : Refined b :=
  match r with
  | .board b' sub complete => after sub complete (g b')
  | .dead h => .dead h

/-- If every valid assignment extending `b` maps `k` to `v`, we may fill in `k := v`. -/
def forced (b : B) (k : P.Domain) (hn : (get? b k).isNone) (v : P.Image)
    (h : ∀ f, P.is_valid f → Extends b f → f k = v) : Refined b :=
  .board (update b k hn v) (subset_of_le (le_update b k hn v)) fun f hf he k' w hw => by
    by_cases hkk : k = k'
    · subst hkk
      rw [get?_update_self] at hw
      cases hw
      exact h f hf he
    · rw [get?_update_ne _ _ _ _ _ hkk] at hw
      exact he k' w hw

/-- Apply `step` repeatedly until it stops filling in new keys (or reports a dead end). -/
def iterate (step : (b : B) → Refined b) (b : B) : Refined b :=
  match step b with
  | .dead h => .dead h
  | .board b' sub complete =>
    if unassignedCount b' < unassignedCount b then after sub complete (iterate step b')
    else .board b' sub complete
termination_by unassignedCount b

/-- Same solutions before and after a refinement. -/
theorem subSolutions_iff {b b' : B} (sub : b ⊆ b')
    (complete : ∀ f, P.is_valid f → Extends b f → Extends b' f) (s : B) :
    (IsSolution s ∧ b' ⊆ s) ↔ (IsSolution s ∧ b ⊆ s) := by
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, subset_trans sub h⟩
  · rintro ⟨⟨f, hf, hfs⟩, h⟩
    exact ⟨⟨f, hf, hfs⟩,
      (subset_iff_extends hfs).mpr (complete f hf ((subset_iff_extends hfs).mp h))⟩

/-- A dead board has no solutions above it. -/
theorem isEmpty_of_dead {b : B} (h : ∀ f, P.is_valid f → ¬ Extends b f) :
    IsEmpty (SubSolutions b) :=
  ⟨fun ⟨_, ⟨f, hf, hfs⟩, hsub⟩ => h f hf ((subset_iff_extends hfs).mp hsub)⟩

end Refined

structure Strategy (B : Type) (P : Puzzle) [Board B P] where
  unassigned : B → Option P.Domain
  unassigned_find_some : ∀ b, (unassigned b).isNone ↔ is_complete b
  unassigned_spec : ∀ b k, unassigned b = some k → (get? b k).isNone
  /-- Heuristic run at every search node before branching. It may iterate internally
  (see `Refined.iterate`); `search` calls it once per node. -/
  refine : (b : B) → Refined b := Refined.rfl

end Board

inductive Outcome (α : Type)
| solution : Unique α → Outcome α
| no_solution : IsEmpty α → Outcome α
| multiple : Nontrivial α → Outcome α

namespace Outcome

variable {α β : Type}

/-- The three cases are mutually exclusive, so there is at most one outcome. -/
instance : Subsingleton (Outcome α) := ⟨by
  intro a b
  cases a with
  | solution u =>
    cases b with
    | solution u' => rw [Subsingleton.elim u u']
    | no_solution e => exact (e.false u.default).elim
    | multiple n =>
      obtain ⟨x, y, hxy⟩ := n.exists_pair_ne
      exact (hxy ((u.uniq x).trans (u.uniq y).symm)).elim
  | no_solution e =>
    cases b with
    | solution u => exact (e.false u.default).elim
    | no_solution e' => rfl
    | multiple n => exact (e.false n.exists_pair_ne.choose).elim
  | multiple n =>
    cases b with
    | solution u =>
      obtain ⟨x, y, hxy⟩ := n.exists_pair_ne
      exact (hxy ((u.uniq x).trans (u.uniq y).symm)).elim
    | no_solution e => exact (e.false n.exists_pair_ne.choose).elim
    | multiple n' => rfl⟩

/-- Transport an outcome along an equivalence. -/
def map (e : α ≃ β) : Outcome α → Outcome β
| solution u => have := u; solution e.symm.unique
| no_solution h => have := h; no_solution e.symm.isEmpty
| multiple h => have := h; multiple e.symm.nontrivial

/-- Transport an outcome along equivalent predicates. -/
def ofIff {p q : α → Prop} (h : ∀ a, p a ↔ q a) : Outcome {a // p a} → Outcome {a // q a} :=
  map (Equiv.subtypeEquivRight h)

/-- Combine the outcomes of two disjoint parts. -/
def union {p q : α → Prop} (hd : ∀ a, p a → q a → False) :
    Outcome {a // p a} → Outcome {a // q a} → Outcome {a // p a ∨ q a}
| multiple h, _ => multiple (by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := h.exists_pair_ne
    exact ⟨⟨x, .inl hx⟩, ⟨y, .inl hy⟩, by simpa [Subtype.ext_iff] using hxy⟩)
| _, multiple h => multiple (by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := h.exists_pair_ne
    exact ⟨⟨x, .inr hx⟩, ⟨y, .inr hy⟩, by simpa [Subtype.ext_iff] using hxy⟩)
| no_solution e₁, no_solution e₂ =>
  no_solution ⟨fun ⟨a, h⟩ => h.elim (fun hp => e₁.false ⟨a, hp⟩) (fun hq => e₂.false ⟨a, hq⟩)⟩
| solution u, no_solution e =>
  solution ⟨⟨⟨u.default.1, .inl u.default.2⟩⟩, fun ⟨a, h⟩ => Subtype.ext (by
    rcases h with hp | hq
    · show a = u.default.1
      exact congrArg Subtype.val (u.uniq ⟨a, hp⟩)
    · exact (e.false ⟨a, hq⟩).elim)⟩
| no_solution e, solution u =>
  solution ⟨⟨⟨u.default.1, .inr u.default.2⟩⟩, fun ⟨a, h⟩ => Subtype.ext (by
    rcases h with hp | hq
    · exact (e.false ⟨a, hp⟩).elim
    · show a = u.default.1
      exact congrArg Subtype.val (u.uniq ⟨a, hq⟩))⟩
| solution u₁, solution u₂ =>
  multiple ⟨⟨u₁.default.1, .inl u₁.default.2⟩, ⟨u₂.default.1, .inr u₂.default.2⟩,
    fun h => hd _ u₁.default.2 ((congrArg Subtype.val h) ▸ u₂.default.2)⟩

/-- Aggregate the outcomes of pairwise disjoint parts `p v`, one per element of a list. -/
def collect {V : Type} {p : V → α → Prop} (hd : ∀ v w a, p v a → p w a → v = w)
    (f : ∀ v, Outcome {a // p v a}) :
    (l : List V) → l.Nodup → Outcome {a // ∃ v ∈ l, p v a}
| [], _ => no_solution ⟨fun ⟨_, _, hv, _⟩ => by simp at hv⟩
| v :: l, hl =>
  have hl' := List.nodup_cons.mp hl
  ofIff (fun a => by simp)
    (union (p := p v) (q := fun a => ∃ w ∈ l, p w a)
      (fun a hv ⟨w, hw, hpw⟩ => hl'.1 (hd v w a hv hpw ▸ hw))
      (f v) (collect hd f l hl'.2))

/-- Aggregate the outcomes of pairwise disjoint parts `p v`, one per element of a finset. -/
def collectFinset {V : Type} {p : V → α → Prop} (hd : ∀ v w a, p v a → p w a → v = w)
    (f : ∀ v, Outcome {a // p v a}) (s : Finset V) : Outcome {a // ∃ v ∈ s, p v a} :=
  Quotient.recOnSubsingleton
    (motive := fun m : Multiset V => m.Nodup → Outcome {a // ∃ v ∈ m, p v a})
    s.val (fun l hl => ofIff (fun a => by simp) (collect hd f l (by simpa using hl))) s.nodup

end Outcome

namespace Board

variable {B : Type} {P : Puzzle}

/-- A complete board is its own only candidate: it is a solution iff it is valid. -/
def outcomeOfComplete [Board B P] (b : B) (hc : is_complete b) : Outcome (SubSolutions b) :=
  if hv : P.is_valid (total b hc) then
    .solution ⟨⟨⟨b, ⟨total b hc, hv, fun k => by simp [total]⟩, subset_of_le fun _ _ h => h⟩⟩,
      fun ⟨x, _, hx⟩ => Subtype.ext (eq_of_complete_le hc (le_of_subset hx))⟩
  else
    .no_solution ⟨fun ⟨x, ⟨f, hf, hx⟩, hbx⟩ => hv (by
      obtain rfl := eq_of_complete_le hc (le_of_subset hbx)
      have : total x hc = f := funext fun k => by simp [total, hx k]
      rwa [this])⟩

/-- Result of running the heuristic once: either the answer is already known, or a
(not necessarily strictly) larger board with exactly the same solutions. -/
inductive StepResult [Board B P] (b : B) : Type
  | outcome : Outcome (SubSolutions b) → StepResult b
  | board (b' : B) (sub : b ⊆ b') (same : ∀ s, (IsSolution s ∧ b' ⊆ s) ↔ (IsSolution s ∧ b ⊆ s))

/-- Run the strategy's heuristic on `b` without branching. -/
def refineStep [Board B P] (st : Strategy B P) (b : B) : StepResult b :=
  match st.refine b with
  | .dead h => .outcome (.no_solution (Refined.isEmpty_of_dead h))
  | .board b' hsub hcomp =>
    have same := Refined.subSolutions_iff hsub hcomp
    match hk : st.unassigned b' with
    | none =>
      .outcome (Outcome.ofIff same (outcomeOfComplete b' ((st.unassigned_find_some b').mp (by simp [hk]))))
    | some _ => .board b' hsub same

/-- Brute force with a heuristic: refine the board with the strategy, then pick an
unassigned key, try every value for it, and aggregate the outcomes. -/
def search [Board B P] (st : Strategy B P) (b : B) : Outcome (SubSolutions b) :=
  match st.refine b with
  | .dead h => .no_solution (Refined.isEmpty_of_dead h)
  | .board b' hsub hcomp =>
    Outcome.ofIff (Refined.subSolutions_iff hsub hcomp) <|
      match hk : st.unassigned b' with
      | none => outcomeOfComplete b' ((st.unassigned_find_some b').mp (by simp [hk]))
      | some k =>
        have hn : (get? b' k).isNone := st.unassigned_spec b' k hk
        Outcome.ofIff
          (p := fun s => ∃ v ∈ Finset.univ, IsSolution s ∧ update b' k hn v ⊆ s)
          (fun s => by
            constructor
            · rintro ⟨v, -, hs, hsub⟩
              exact ⟨hs, subset_of_le fun k' w h => le_of_subset hsub k' w (le_update b' k hn v k' w h)⟩
            · rintro ⟨⟨f, hf, hfs⟩, hsub⟩
              refine ⟨f k, Finset.mem_univ _, ⟨f, hf, hfs⟩, subset_of_le fun k' w h => ?_⟩
              by_cases hkk : k = k'
              · subst hkk
                rw [get?_update_self] at h
                cases h
                exact hfs k
              · rw [get?_update_ne _ _ _ _ _ hkk] at h
                exact le_of_subset hsub _ _ h)
          (Outcome.collectFinset
            (p := fun v s => IsSolution s ∧ update b' k hn v ⊆ s)
            (fun v w s h₁ h₂ => Option.some.inj <|
              (le_of_subset h₁.2 k v (get?_update_self ..)).symm.trans
                (le_of_subset h₂.2 k w (get?_update_self ..)))
            (fun v => search st (update b' k hn v))
            Finset.univ)
termination_by unassignedCount b
decreasing_by
  exact lt_of_lt_of_le (unassignedCount_update_lt b' k hn v) (unassignedCount_le_of_subset hsub)

end Board

def solve {B : Type} {P : Puzzle} [Board B P] (st : Board.Strategy B P) : Outcome (Board.Solution (B := B)) :=
  let empty : B := Board.empty
  let ans := Board.search st empty
  Board.SubSolution_of_empty (B := B) ▸ ans
