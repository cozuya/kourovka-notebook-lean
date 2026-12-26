module
public import Kourovka.Board
public import Kourovka.Exchange
public import Kourovka.Extension
public import Kourovka.Frame
public import Kourovka.Glue
public import Kourovka.Grid
public import Kourovka.Lift
public import Kourovka.Local
public import Kourovka.Orbit
public import Kourovka.Parallel
public import Kourovka.Patch
public import Kourovka.Paths
public import Kourovka.Problem559
public import Kourovka.Rank
public import Kourovka.Rewire
public import Kourovka.Sample
public import Kourovka.Separate
public import Kourovka.Start
public import Kourovka.Switch
public import Kourovka.Tower
public import Kourovka.Voltage

@[expose] public section
universe u v

theorem kourovka_5_59_restatement (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (H₀ : Type u) [Group H₀] [Finite H₀] :
    ∃ (G : Type v) (_ : Group G),
      Countable G ∧
      (∀ s : Set G, s.Finite → ∃ K : Subgroup G, Finite K ∧ s ⊆ (K : Set G)) ∧
      (∃ f : H₀ →* G, Function.Injective f) ∧
      ∃ A B : Subgroup G, IsPGroup p A ∧ IsPGroup q B ∧
        ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  exact kourovka_5_59 p q hp hq hpq H₀

theorem kourovka_5_59_joint_witness :
    ∃ p : ℕ, ∃ q : ℕ, ∃ _hp : p.Prime, ∃ _hq : q.Prime, ∃ _hpq : p ≠ q,
      ∃ H₀ : Type u, ∃ _grp : Group H₀, ∃ _fin : Finite H₀, True := by
  exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, PUnit.{u+1},
    inferInstance, inferInstance, trivial⟩
