module

public import Kourovka21128

/-!
# Kourovka Notebook 21.128

The Artin groups A[F₄] and A[H₄] are written out as presented groups on four
generators, one relation for each pair. No finite-index subgroup of the first is
isomorphic to a finite-index subgroup of the second; the two indices are independent.
-/

@[expose] public section

theorem kourovka_21_128_restatement :
    let w := fun (n : ℕ) (i j : Fin 4) =>
      (FreeGroup.of i * FreeGroup.of j) ^ (n / 2) * (FreeGroup.of i) ^ (n % 2)
    let r := fun (n : ℕ) (i j : Fin 4) => w n i j * (w n j i)⁻¹
    let f : Set (FreeGroup (Fin 4)) :=
      {r 3 0 1, r 4 1 2, r 3 2 3, r 2 0 2, r 2 0 3, r 2 1 3}
    let h : Set (FreeGroup (Fin 4)) :=
      {r 5 0 1, r 3 1 2, r 3 2 3, r 2 0 2, r 2 0 3, r 2 1 3}
    ¬ ∃ (U : Subgroup (PresentedGroup f)) (V : Subgroup (PresentedGroup h)),
      U.FiniteIndex ∧ V.FiniteIndex ∧ Nonempty (U ≃* V) :=
  Kourovka21128.artin_F4_H4_not_commensurable

end
