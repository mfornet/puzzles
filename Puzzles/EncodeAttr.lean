module

public meta import Lean.Meta.Tactic.Simp
public import Mathlib.Init

/-! The `encode_simps` simp set: lemmas that `encode` uses to present the re-encoded goal,
typically `(someEmbedding …).toFun = …`. Tag them with `@[encode_simps]`. -/

register_simp_attr encode_simps
