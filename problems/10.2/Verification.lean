module
public import Mathlib
public import Mixed
public import Chains
public import Encoding
public import Stages
public import Kourovka102

@[expose] public section

universe u

theorem restatement
    (h :
      ∃ (A : (Σ V : Type u, V → V → Prop) → AddCommGrpCat.{u})
         (F : ∀ X Y : (Σ V : Type u, V → V → Prop), RelHom X.2 Y.2 → (A X →+ A Y)),
         (∀ X, F X X (RelHom.id X.2) = AddMonoidHom.id (A X)) ∧
         (∀ (X Y Z : (Σ V : Type u, V → V → Prop)) (f : RelHom X.2 Y.2) (g : RelHom Y.2 Z.2),
           F X Z (g.comp f) = (F Y Z g).comp (F X Y f)) ∧
         ∀ X Y, Function.Bijective (FreeAbelianGroup.lift (F X Y))) :
    (∃ K : Set GrpCat.{u},
      ((∀ G H : GrpCat.{u}, G ∈ K → ∀ f : G →* H, Function.Surjective f → H ∈ K) ∧
       (∀ (I : Type u) (G : I → GrpCat.{u}),
          (∀ i, G i ∈ K) → GrpCat.of ((i : I) → G i) ∈ K) ∧
       (∀ G : GrpCat.{u}, G ∈ K → ∀ (I : Type u) (S : Subgroup (I → G)),
          (∀ g : G, (fun _ : I => g) ∈ S) → GrpCat.of S ∈ K)) ∧
      ¬ (∃ (C : Type u) (W : Set (FreeGroup (C ⊕ ℕ))),
          ∀ G : GrpCat.{u}, G ∈ K ↔
            ∃ c : C → G, ∀ w ∈ W, ∀ x : ℕ → G, FreeGroup.lift (Sum.elim c x) w = 1)) ↔
    (∃ X : Ordinal.{u} → (Σ V : Type u, V → V → Prop),
      ∀ α β : Ordinal.{u}, α < β →
        Nonempty (RelHom (X β).2 (X α).2) ∧ ¬ Nonempty (RelHom (X α).2 (X β).2)) := by
  exact Kourovka102.existence_iff_descending_graphs h

/-- The sole leading hypothesis is precisely the cited functor theorem. -/
theorem jointWitness :
    (∃ _h :
      (∃ (A : (Σ V : Type u, V → V → Prop) → AddCommGrpCat.{u})
         (F : ∀ X Y : (Σ V : Type u, V → V → Prop), RelHom X.2 Y.2 → (A X →+ A Y)),
         (∀ X, F X X (RelHom.id X.2) = AddMonoidHom.id (A X)) ∧
         (∀ (X Y Z : (Σ V : Type u, V → V → Prop)) (f : RelHom X.2 Y.2) (g : RelHom Y.2 Z.2),
           F X Z (g.comp f) = (F Y Z g).comp (F X Y f)) ∧
         ∀ X Y, Function.Bijective (FreeAbelianGroup.lift (F X Y))), True) →
    (∃ _h :
      (∃ (A : (Σ V : Type u, V → V → Prop) → AddCommGrpCat.{u})
         (F : ∀ X Y : (Σ V : Type u, V → V → Prop), RelHom X.2 Y.2 → (A X →+ A Y)),
         (∀ X, F X X (RelHom.id X.2) = AddMonoidHom.id (A X)) ∧
         (∀ (X Y Z : (Σ V : Type u, V → V → Prop)) (f : RelHom X.2 Y.2) (g : RelHom Y.2 Z.2),
           F X Z (g.comp f) = (F Y Z g).comp (F X Y f)) ∧
         ∀ X Y, Function.Bijective (FreeAbelianGroup.lift (F X Y))), True) := by
  exact fun h => h
