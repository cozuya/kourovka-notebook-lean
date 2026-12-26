module
public import Mathlib
public import Answer

@[expose] public section

open scoped Pointwise

universe u

/-- Kourovka Notebook 16.21. In the matrix monoid, `IsConj` uses all invertible
matrices over `F` as conjugators. The pointwise power takes exactly `n` factors. -/
theorem kourovka_16_21 {F : Type u} [Field F] {n : ℕ} (hn : 2 < n)
    (α β : Matrix.SpecialLinearGroup (Fin n) F)
    (hα : α ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F))
    (hβ : β ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) :
    β.val ∈ {A : Matrix (Fin n) (Fin n) F | IsConj α.val A} ^ n := by
  exact KV.sl_cover hn α β hα hβ
