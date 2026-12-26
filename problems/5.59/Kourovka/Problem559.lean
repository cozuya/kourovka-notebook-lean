module
public import Mathlib
public import Kourovka.Extension

@[expose] public section

universe u v

/-- Kourovka Notebook 5.59. Taking H₀ cyclic of a third prime order gives
an element of that order in G, so G need not be a {p,q}-group. -/
theorem kourovka_5_59 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (H₀ : Type u) [Group H₀] [Finite H₀] :
    ∃ (G : Type v) (_ : Group G),
      Countable G ∧
      (∀ s : Set G, s.Finite → ∃ K : Subgroup G, Finite K ∧ s ⊆ (K : Set G)) ∧
      (∃ f : H₀ →* G, Function.Injective f) ∧
      ∃ A B : Subgroup G, IsPGroup p A ∧ IsPGroup q B ∧
        ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  exact K559.Stage.of_extension (K559.Stage.extension hpq) H₀
