module

public import Kourovka1035

/-!
# Kourovka Notebook 10.35

The upper right matrix unit has indices (0,7) in Fin 8. One fixed element
is killed in every torsion-free image over the algebraic closure of ℚ.
In particular d = 8 gives the negative answer to the residuality question.
-/

@[expose] public section

theorem kourovka_10_35_restatement :
    ∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 8) ℂ)) (g : G),
      Group.FG G ∧ IsMulTorsionFree G ∧ g ≠ 1 ∧ g ∈ Subgroup.center G ∧
      g.val.val = 1 + Matrix.single 0 7 1 ∧
      ∀ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) (AlgebraicClosure ℚ)),
        IsMulTorsionFree ρ.range → ρ g = 1 ∧ IsCyclic ρ.range :=
  Kourovka1035.answer

end
