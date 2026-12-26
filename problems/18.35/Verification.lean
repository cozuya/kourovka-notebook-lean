module
public import Laurent
public import Affine
public import Model
public import Denominators
public import Specialize
public import Kourovka1835

public section

universe u

theorem verification :
    ∃ (M : Type) (_g : Group M) (b₀ b₁ : M),
      Countable M ∧
      (∀ a ∈ commutator M, ∀ b ∈ commutator M, Commute a b) ∧
      ¬ Group.FG M ∧
      (∀ t : M, t ≠ 1 → ∀ x y : M, Commute x t → Commute y t → Commute x y) ∧
      b₀ ≠ 1 ∧ b₁ ≠ 1 ∧ b₀ ≠ b₁ ∧
      ∀ (G : Type u) [Group G],
        ((∀ a ∈ commutator G, ∀ b ∈ commutator G, Commute a b) ∧
          ∃ x y : G, Subgroup.closure ({x, y} : Set G) = ⊤ ∧
            ∀ (H : Type u) [Group H],
              (∀ a ∈ commutator H, ∀ b ∈ commutator H, Commute a b) → ∀ a b : H,
                ∃! f : G →* H, f x = a ∧ f y = b) →
        (∀ t : M, t ≠ 1 → ∃ f : M →* G, Function.Surjective f ∧ f t ≠ 1) ∧
        (∀ f : M →* G, Function.Surjective f → f b₀ = 1 ∨ f b₁ = 1) ∧
        ¬ ∃ F : Set (M →* G), (∀ f ∈ F, Function.Surjective f) ∧
          ∀ s : Finset M, (∀ t ∈ s, t ≠ 1) → ∃ f ∈ F, ∀ t ∈ s, f t ≠ 1 := by
  exact Kourovka1835.counterexample.{u}
