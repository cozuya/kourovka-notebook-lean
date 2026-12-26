module
public import Kourovka.Problem21107

@[expose] public section

/-- The counterexample, stated solely with Lean and Mathlib types and predicates. -/
theorem kourovka_21_107_restatement :
    let C (k : ℕ) : Set (Finset ℕ) := {x | padicValNat 2 (x.card + 1) = k}
    ∃ (D : Ultrafilter ℕ) (g : AddCommGroup (Finset ℕ))
      (t : TopologicalSpace (Finset ℕ)) (U : Set ℕ → AddSubgroup (Finset ℕ)),
      (∀ A : Set ℕ, A ∈ D → A.Infinite) ∧
      Countable (Finset ℕ) ∧ Infinite (Finset ℕ) ∧
      (0 : Finset ℕ) = ∅ ∧ (∀ x : Finset ℕ, -x = x) ∧
      (∀ x y : Finset ℕ, x + y = (x \ y) ∪ (y \ x)) ∧
      @IsTopologicalAddGroup (Finset ℕ) t g.toAddGroup ∧ T2Space (Finset ℕ) ∧
      (∀ A ∈ D, ∀ x : Finset ℕ, x ∈ U A ↔ (x : Set ℕ) ⊆ A) ∧
      (∀ V : Set (Finset ℕ), IsOpen V ↔
        ∀ x ∈ V, ∃ A ∈ D, ∀ y ∈ U A, x + y ∈ V) ∧
      (Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        (⋃ k, C k) = Set.univ ∧ ∀ k, (C k).Nonempty ∧ Dense (C k)) ∧
      ∀ F : ℕ → Finset (Finset ℕ), Pairwise (fun i j => Disjoint (F i) (F j)) →
        ∃ A ∈ D, IsOpen (U A : Set (Finset ℕ)) ∧ (0 : Finset ℕ) ∈ U A ∧
          ∀ m : ℕ, ∃ n > m, ∀ x ∈ F n, x ∉ U A := by
  exact kourovka_21_107
