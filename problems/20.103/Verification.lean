module
public import Mathlib
public import Base
public import Boxes
public import Rank
public import Transfer
public import Walk
public import Bridge
public import Difference
public import Words
public import Relation
public import Lamp
public import Palette
public import Board
public import Links
public import Flow
public import Evaluation
public import Finish
public import Kourovka20103

@[expose] public section

namespace Verification

theorem restatement :
    let Γ : SimpleGraph (Fin 19) := SimpleGraph.fromRel fun i j =>
      (i < 8 ∧ j < 8) ∨
      (i = 8 ∧ (j = 0 ∨ j = 1 ∨ j = 4)) ∨
      (i = 9 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨
      (i = 12 ∧ (j = 0 ∨ j = 1 ∨ j = 6)) ∨
      (i = 13 ∧ (j = 2 ∨ j = 3 ∨ j = 7)) ∨
      (i = 16 ∧ j < 12) ∨
      (i = 17 ∧ (j < 8 ∨ (12 ≤ j ∧ j < 16))) ∨
      (i = 18 ∧ 8 ≤ j ∧ j < 16)
    let R : Set (FreeGroup (Fin 19)) :=
      {r | ∃ i j : Fin 19, Γ.Adj i j ∧
        r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹}
    let F := PresentedGroup R
    let S := F ⧸ derivedSeries F 3
    let π : F →* S := QuotientGroup.mk' (derivedSeries F 3)
    (∀ i j : Fin 19, i ≠ j →
      (Commute (π (PresentedGroup.of i)) (π (PresentedGroup.of j)) ↔ Γ.Adj i j)) ∧
    derivedSeries S 3 = ⊥ ∧
    ∃ w : F, w ∈ derivedSeries F 2 ∧ π w ∈ derivedSeries S 2 ∧ orderOf (π w) = 2 :=
  Kourovka20103.counterexample

end Verification
