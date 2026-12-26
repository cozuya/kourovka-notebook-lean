module
public import Mathlib
public import Chains
public import Encoding
public import Stages

@[expose] public section

namespace Kourovka102

universe u

abbrev Digraph := Σ V : Type u, V → V → Prop

abbrev GraphMap (X Y : Digraph.{u}) := RelHom X.2 Y.2

def HasAlmostFullFunctor : Prop :=
  ∃ (A : Digraph.{u} → AddCommGrpCat.{u})
    (F : ∀ X Y : Digraph.{u}, GraphMap X Y → (A X →+ A Y)),
    (∀ X, F X X (RelHom.id X.2) = AddMonoidHom.id (A X)) ∧
    (∀ (X Y Z : Digraph.{u}) (f : GraphMap X Y) (g : GraphMap Y Z),
      F X Z (g.comp f) = (F Y Z g).comp (F X Y f)) ∧
    ∀ X Y, Function.Bijective (FreeAbelianGroup.lift (F X Y))

def HasDescendingGraphs : Prop :=
  ∃ X : Ordinal.{u} → Digraph.{u},
    ∀ α β : Ordinal.{u}, α < β →
      Nonempty (GraphMap (X β) (X α)) ∧ ¬ Nonempty (GraphMap (X α) (X β))

def IsMixedVariety (K : Set GrpCat.{u}) : Prop :=
  ∃ (C : Type u) (W : Set (FreeGroup (C ⊕ ℕ))),
    ∀ G : GrpCat.{u}, G ∈ K ↔
      ∃ c : C → G, ∀ w ∈ W, ∀ x : ℕ → G, FreeGroup.lift (Sum.elim c x) w = 1

def HasClosures (K : Set GrpCat.{u}) : Prop :=
  (∀ G H : GrpCat.{u}, G ∈ K → ∀ f : G →* H, Function.Surjective f → H ∈ K) ∧
  (∀ (I : Type u) (G : I → GrpCat.{u}),
    (∀ i, G i ∈ K) → GrpCat.of ((i : I) → G i) ∈ K) ∧
  (∀ G : GrpCat.{u}, G ∈ K → ∀ (I : Type u) (S : Subgroup (I → G)),
    (∀ g : G, (fun _ : I => g) ∈ S) → GrpCat.of S ∈ K)

open Mixed102

theorem obtain_graphs {K : Set GrpCat.{u}} (hk : HasClosures K) (hn : ¬ IsMixedVariety K) :
    HasDescendingGraphs.{u} := by
  obtain ⟨P, hp⟩ := descending hk hn
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Option (Label ⊕ ℕ))
  let X (i : Ordinal.{u}) : Digraph.{u} := ⟨_, Encoding102.graph e (Holds (P i))⟩
  have hm (i j) : Nonempty (GraphMap (X i) (X j)) ↔ Reaches (P i) (P j) :=
    Encoding102.graph_iff (A := Holds (P i)) (B := Holds (P j)) he
  refine ⟨X, fun i j h => ?_⟩
  rw [hm, hm]
  exact hp i j h

def point : Digraph.{u} := ⟨PUnit, fun _ _ => False⟩

def loopPoint : Digraph.{u} := ⟨PUnit, fun _ _ => True⟩

def atVertex (X : Digraph.{u}) (x : X.1) : GraphMap point X :=
  ⟨fun _ => x, fun h => False.elim h⟩

def toLoop (X : Digraph.{u}) : GraphMap X loopPoint :=
  ⟨fun _ => PUnit.unit, fun _ => trivial⟩

theorem obtain_class (hf : HasAlmostFullFunctor.{u}) (hg : HasDescendingGraphs.{u}) :
    ∃ K : Set GrpCat.{u}, HasClosures K ∧ ¬ IsMixedVariety K := by
  obtain ⟨A, F, _, comp, bij⟩ := hf
  obtain ⟨X, hx⟩ := hg
  have hne (i : Ordinal.{u}) : Nonempty (X i).1 := by
    by_contra h
    apply (hx i _ (Order.lt_succ i)).2
    exact ⟨⟨fun v => (h ⟨v⟩).elim, fun {v} _ => (h ⟨v⟩).elim⟩⟩
  obtain ⟨t, ht⟩ := mark_exists (F point loopPoint) (bij point loopPoint) (toLoop point)
  let d (Y : Digraph.{u}) (v : Y.1) := F point Y (atVertex Y v) t
  have natural (Y Z : Digraph.{u}) (g : GraphMap Y Z) (v : Y.1) :
      F Y Z g (d Y v) = d Z (g v) := by
    exact (DFunLike.congr_fun (comp point Y Z (atVertex Y v) g) t).symm
  have common (Y : Digraph.{u}) (v : Y.1) :
      F Y loopPoint (toLoop Y) (d Y v) = F point loopPoint (toLoop point) t := by
    exact (DFunLike.congr_fun (comp point Y loopPoint (atVertex Y v) (toLoop Y)) t).symm
  apply union_example (fun i => Stage (d (X i))) (fun _ => stage_stable _)
  · intro i j hij
    obtain ⟨g⟩ := (hx i j hij).1
    exact stage_mono _ _ (F _ _ g) (fun v => ⟨g v, natural _ _ g v⟩)
  · intro i j hij
    have hi := hne i
    have hj := hne j
    exact separate (d (X j)) (d (X i))
      (zero_hom _ (bij (X i) (X j)) (hx i j hij).2)
      (F _ _ (toLoop (X j))) _ ht (common (X j))

theorem existence_iff_descending_graphs (h : HasAlmostFullFunctor.{u}) :
    (∃ K : Set GrpCat.{u}, HasClosures K ∧ ¬ IsMixedVariety K) ↔
      HasDescendingGraphs.{u} := by
  exact ⟨fun ⟨_, hk, hn⟩ => obtain_graphs hk hn, obtain_class h⟩

end Kourovka102
