module

public import Kourovka1995

/-!
# Restatement of Kourovka Notebook 19.95

The universal property describes the graph group with only the two edges
xa and xb in the variety of groups of derived length at most three.
-/

@[expose] public section

open Subgroup

universe u

theorem kourovka_19_95_restatement :
    ∃ (G : Type) (_ : Group G) (x a b z : G),
      derivedSeries G 3 = ⊥ ∧ derivedSeries G 2 ≠ ⊥ ∧
      Commute x a ∧ Commute x b ∧ closure ({x,a,b,z} : Set G) = ⊤ ∧
      (∀ (H : Type u) [Group H], derivedSeries H 3 = ⊥ →
        ∀ X A B Z : H, Commute X A → Commute X B →
          ∃! f : G →* H, f x = X ∧ f a = A ∧ f b = B ∧ f z = Z) ∧
      ∃ w : G, w ∈ derivedSeries G 2 ∧ Commute x w ∧
        w ∉ closure ({x,a,b} : Set G) :=
  Kourovka1995.counterexample.{u}

end
