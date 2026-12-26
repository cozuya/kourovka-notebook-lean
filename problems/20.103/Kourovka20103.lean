module
public import Mathlib
public import Finish

@[expose] public section

namespace Kourovka20103

/-
The clique D consists of D₁ = {0,1}, D₂ = {2,3} and p₁,p₂,q₁,q₂ = 4,5,6,7.
The vertices x₁ through x₄ are 8 through 11, and y₁ through y₄ are 12 through 15.
The last three vertices 16,17,18 are t_X,t_Y,t_Z, respectively.
-/
def graph : SimpleGraph (Fin 19) :=
  SimpleGraph.fromRel fun i j =>
    (i < 8 ∧ j < 8) ∨
    (i = 8 ∧ (j = 0 ∨ j = 1 ∨ j = 4)) ∨
    (i = 9 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨
    (i = 12 ∧ (j = 0 ∨ j = 1 ∨ j = 6)) ∨
    (i = 13 ∧ (j = 2 ∨ j = 3 ∨ j = 7)) ∨
    (i = 16 ∧ j < 12) ∨
    (i = 17 ∧ (j < 8 ∨ (12 ≤ j ∧ j < 16))) ∨
    (i = 18 ∧ 8 ≤ j ∧ j < 16)

def edgeRelators : Set (FreeGroup (Fin 19)) :=
  {r | ∃ i j : Fin 19, graph.Adj i j ∧
    r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹}

/-- The right-angled Artin group on the specified graph. -/
abbrev A := PresentedGroup edgeRelators

/-- The same presentation in the variety of soluble groups of length at most three. -/
abbrev G := A ⧸ derivedSeries A 3

def project : A →* G := QuotientGroup.mk' (derivedSeries A 3)

def gen (i : Fin 19) : G := project (PresentedGroup.of i)

/-- The commutations between distinct generators are exactly the edges.
The third derived subgroup vanishes, but the second contains an element
of order two represented by a word in the second derived subgroup of A. -/
theorem counterexample :
    (∀ i j : Fin 19, i ≠ j → (Commute (gen i) (gen j) ↔ graph.Adj i j)) ∧
    derivedSeries G 3 = ⊥ ∧
    ∃ w : A, w ∈ derivedSeries A 2 ∧
      project w ∈ derivedSeries G 2 ∧ orderOf (project w) = 2 := by
  exact ⟨K20.generator, K20.g_three, K20.torsion⟩

end Kourovka20103
