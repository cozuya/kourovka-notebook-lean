module
public import Mathlib
public import Power
public import FreeStage
public import Coordinates
public import Assembly
public import Counting
public import Kourovka1559

@[expose] public section
open Filter Topology TopologicalSpace

/-- The existence result, with the basis and inverse limit conditions
written entirely in terms of topological groups, homomorphisms and filters. -/
theorem verification.{u,v} :
    ∃ G : ProfiniteGrp.{u},
      (¬ ∃ (X : Type u) (b : X → G),
        Tendsto b cofinite (𝓝 (1 : G)) ∧
        ∀ (T : ProfiniteGrp.{v}) (a : X → T), Tendsto a cofinite (𝓝 (1 : T)) →
          ∃! f : ContinuousMonoidHom G T, ∀ x, f (b x) = a x) ∧
      (¬ FirstCountableTopology G) ∧
      ∃ (I : Type u) (N : I → Subgroup G) (_hN : ∀ i, (N i).Normal),
        Nonempty I ∧
        (∀ i, IsClosed (N i : Set G)) ∧
        (∀ i j, ∃ k, N k ≤ N i ∧ N k ≤ N j) ∧
        (∃ r : I → ℕ,
          (∀ i, 0 < r i ∧ ∃ b : Fin (r i) → G ⧸ N i,
            Tendsto b cofinite (𝓝 (1 : G ⧸ N i)) ∧
            ∀ (T : ProfiniteGrp.{v}) (a : Fin (r i) → T), Tendsto a cofinite (𝓝 (1 : T)) →
              ∃! f : ContinuousMonoidHom (G ⧸ N i) T, ∀ x, f (b x) = a x) ∧
          ∀ n : ℕ, ∃ i, n < r i) ∧
        (let p (i j : I) (h : N i ≤ N j) : G ⧸ N i →* G ⧸ N j :=
           QuotientGroup.map (N i) (N j) (MonoidHom.id G) (fun _ hx => h hx)
         let L : Subgroup ((i : I) → G ⧸ N i) := {
           carrier := {x | ∀ (i j : I) (h : N i ≤ N j), p i j h (x i) = x j}
           one_mem' := fun i j h => map_one (p i j h)
           mul_mem' := fun {x y} hx hy i j h =>
             (map_mul (p i j h) (x i) (y i)).trans
               (congrArg₂ (· * ·) (hx i j h) (hy i j h))
           inv_mem' := fun {x} hx i j h =>
             (map_inv (p i j h) (x i)).trans (congrArg (·⁻¹) (hx i j h)) }
         ∃ e : G ≃* L, Continuous e ∧ Continuous e.symm ∧
           ∀ (g : G) (i : I), (e g).val i = QuotientGroup.mk' (N i) g) := by
  exact Kourovka1559.exists_nonfree_limit.{u,v}
