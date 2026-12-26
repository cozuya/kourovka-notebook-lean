module
public import Mathlib
public import Kourovka1623

@[expose] public section

namespace Verification

theorem restatement :
    ∀ r : ℕ, ∃ X : Matrix.GeneralLinearGroup (Fin 3) (Polynomial ℂ),
      X ∈ Subgroup.closure {g : Matrix.GeneralLinearGroup (Fin 3) (Polynomial ℂ) |
        ∃ i j : Fin 3, i ≠ j ∧ ∃ s : Polynomial ℂ, g.val = Matrix.transvection i j s} ∧
      Ideal.span ({X.val 1 0, X.val 2 0} : Set (Polynomial ℂ)) = ⊤ ∧
      (∀ I : Ideal (Polynomial ℂ), I ≠ ⊤ → ∀ d : (Polynomial ℂ) ⧸ I,
        X.val.map (Ideal.Quotient.mk I) ≠ Matrix.scalar (Fin 3) d) ∧
      ¬ ∃ l : List (Matrix.GeneralLinearGroup (Fin 3) (Polynomial ℂ) ×
                    Matrix.GeneralLinearGroup (Fin 3) (Polynomial ℂ)),
        l.length ≤ r ∧ (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = X :=
  Kourovka1623.kourovka_16_23

theorem joint_witness : ∃ _r : ℕ, True := ⟨0, trivial⟩

end Verification
