module
public import Mathlib
public import Kourovka749

public section

open Filter
open scoped Pointwise Topology

namespace Verification

-- B T n: products of n factors from T, its inverses and 1. `limit v`: the n-th roots of v n tend
-- to 1. `slow G`: this holds for the ball sizes of every finite generating set of G.
theorem restatement :
    let B {G : Type} [Group G] (T : Finset G) (n : ℕ) : Set G :=
      (insert 1 ((T : Set G) ∪ (T : Set G)⁻¹)) ^ n
    let limit (v : ℕ → ℕ) : Prop :=
      Tendsto (fun n : ℕ => (v n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (1 : ℝ))
    let slow (G : Type) [Group G] : Prop :=
      ∀ T : Finset G, Subgroup.closure (T : Set G) = ⊤ → limit (fun n => (B T n).ncard)
    ∀ p : ℕ, Nat.Prime p →
      ∃ (G : Type) (_ : Group G) (N : Subgroup G),
        Group.FG G ∧ slow G ∧
        Infinite N ∧ (∀ x y : N, x * y = y * x) ∧ (∀ x : N, x ^ p = 1) ∧
        N.Normal ∧ N ≠ ⊥ ∧
        (∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → M = N) ∧
        ∀ T : Finset G, Subgroup.closure (T : Set G) = ⊤ →
          let v := fun n => ((N : Set G) ∩ B T n).ncard
          limit v ∧
            ¬ ∃ c a : ℝ, 0 < c ∧ 1 < a ∧
              ∀ᶠ n : ℕ in atTop, c * a ^ n ≤ (v n : ℝ) :=
  Kourovka749.counterexamples

-- The leading parameter and hypothesis can hold together.
theorem jointWitness : ∃ (p : ℕ) (_ : Nat.Prime p), True :=
  ⟨2, Nat.prime_two, trivial⟩

end Verification
