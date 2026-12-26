module
public import Mathlib
public import Rows
public import Moves
public import BinaryRows
public import Splitting
public import Kourovka1759

@[expose] public section

/-- Kourovka 17.59 with all class maps and predicates expanded. -/
theorem verification :
    (Subgroup.closure {τ : Equiv.Perm ℤ |
      ∃ r m s n : ℤ, 0 ≤ r ∧ r < m ∧ 0 ≤ s ∧ s < n ∧
        Disjoint (Set.range (fun k : ℤ => r + m * k)) (Set.range (fun k : ℤ => s + n * k)) ∧
        (∀ k : ℤ, τ (r + m * k) = s + n * k) ∧
        (∀ k : ℤ, τ (s + n * k) = r + m * k) ∧
        ∀ z : ℤ, z ∉ Set.range (fun k : ℤ => r + m * k) →
          z ∉ Set.range (fun k : ℤ => s + n * k) → τ z = z} : Set (Equiv.Perm ℤ)) =
      {g : Equiv.Perm ℤ |
        (∃ m : ℤ, 0 < m ∧ ∀ r : ℤ, 0 ≤ r → r < m →
          ∃ a b c : ℤ, c ≠ 0 ∧ ∀ k : ℤ, c * g (r + m * k) = a * (r + m * k) + b) ∧
        g '' Set.Ici (0 : ℤ) = Set.Ici 0} := by
  exact Kourovka1759.ct_eq_rcwa_stabilizer
