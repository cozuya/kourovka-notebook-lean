module
public import Mathlib
public import Kourovka2026

@[expose] public section

universe u

theorem kourovka_20_26_mathlib
    (a : ℝ) (ha : 0 < a) :
    let N : ℕ → ℕ := fun n => 3 * (n + 3) + Nat.choose n 2
    let eligible : ℕ → ℕ → Prop := fun n p =>
      3 ≤ n ∧ 64 / a < (n : ℝ) ∧ p.Prime ∧ (N n) ^ 2 < p
    (∃ n p : ℕ, eligible n p) ∧
      ∀ n p : ℕ, eligible n p →
        let i := (N n) ^ 2
        let j := i - 1
        ∃ (G : Type u) (_ : Group G),
          Finite G ∧ IsPGroup p G ∧ Group.IsNilpotent G ∧
          Nat.card G = p ^ ((N n) ^ 3) ∧
          Nat.card (MulAut G) ≤ p ^ i * n.factorial * p ^ ((9 * n + 18) * j) ∧
          (Nat.card (MulAut G) : ℝ) < (Nat.totient (Nat.card G) : ℝ) ^ a := by
  exact kourovka_20_26.{u} a ha

theorem kourovka_20_26_joint_witness : ∃ a : ℝ, ∃ _ha : 0 < a, True :=
  ⟨1, zero_lt_one, trivial⟩
