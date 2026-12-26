module
public import Mathlib

/-!
Free stages. We take the profinite completion of an abstract free group.
To allow targets in a different universe, we first transport finite
assignments, then use a closed embedding into a product of finite groups.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace Kourovka1559
universe u v

variable {X G : Type*} [Group G] [TopologicalSpace G]

def Generates (b : X → G) : Prop :=
  ∀ L : Subgroup G, IsClosed (L : Set G) → (∀ x, b x ∈ L) → ∀ g : G, g ∈ L

theorem Generates.ext {b : X → G} (hb : Generates b)
    {T : Type*} [Group T] [TopologicalSpace T] [T2Space T]
    {f g : G →ₜ* T} (he : ∀ x, f (b x) = g (b x)) : f = g := by
  apply ContinuousMonoidHom.ext
  exact hb (f.toMonoidHom.eqLocus g.toMonoidHom)
    (isClosed_eq (show Continuous f from f.continuous_toFun)
      (show Continuous g from g.continuous_toFun)) he

structure Stage (X : Type u) where
  D : ProfiniteGrp.{u}
  b : X → D
  gen : Generates b
  extend : ∀ (T : ProfiniteGrp.{u}) (a : X → T), ∃ f : D →ₜ* T, ∀ x, f (b x) = a x

namespace Stage
open ProfiniteGrp ProfiniteGrp.ProfiniteCompletion

def make (X : Type u) : Stage X where
  D := completion (GrpCat.of (FreeGroup X))
  b x := etaFn (GrpCat.of (FreeGroup X)) (FreeGroup.of x)
  gen := by
    let A := GrpCat.of (FreeGroup X)
    intro L hc hb g
    refine (denseRange A).induction_on (p := fun t => t ∈ L) g hc ?_
    let f := (eta A).hom
    have h : Subgroup.closure (Set.range (FreeGroup.of (α := X))) ≤ L.comap f := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      exact hb x
    rw [FreeGroup.closure_range_of] at h
    exact fun y => h (Subgroup.mem_top y)
  extend := by
    intro T a
    let f := GrpCat.ofHom (FreeGroup.lift a)
    refine ⟨(ProfiniteCompletion.lift (P := T) f).hom, fun x => ?_⟩
    have he := DFunLike.congr_fun (congrArg GrpCat.Hom.hom
      (ProfiniteCompletion.lift_eta (P := T) f)) (FreeGroup.of x)
    exact he.trans FreeGroup.lift_apply_of

variable {X : Type u} (S : Stage X)

theorem extendFinite (T : Type v) [Group T] [Finite T] [TopologicalSpace T] [DiscreteTopology T]
    (a : X → T) : ∃ f : S.D →ₜ* T, ∀ x, f (S.b x) = a x := by
  let B := Shrink.{u} T
  let m : B ≃* T := Shrink.mulEquiv
  have : Finite B := Finite.of_injective m m.injective
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : IsTopologicalGroup B := {}
  obtain ⟨f, hf⟩ := S.extend (ProfiniteGrp.of B) (fun x => m.symm (a x))
  let g : B →ₜ* T := ⟨m.toMonoidHom, continuous_of_discreteTopology⟩
  refine ⟨g.comp f, fun x => ?_⟩
  rw [ContinuousMonoidHom.comp_toFun, hf]
  exact m.apply_symm_apply _

theorem liftAlong (T : ProfiniteGrp.{v}) {P : Type*} [Group P] [TopologicalSpace P]
    [T2Space P] (j : T →* P) (hc : Continuous j) (hj : Function.Injective j)
    (a : X → T) (f : S.D →* P) (hf : Continuous f) (he : ∀ x, f (S.b x) = j (a x)) :
    ∃ g : S.D →ₜ* T, ∀ x, g (S.b x) = a x := by
  have hh : ∀ z, ∃ t, j t = f z :=
    S.gen (j.range.comap f) (hc.isClosedMap.isClosed_range.preimage hf)
      (fun x => ⟨a x, (he x).symm⟩)
  choose g hg using hh
  have cg : Continuous g := (hc.isClosedEmbedding hj).isEmbedding.continuous_iff.mpr
    (show Continuous (j ∘ g) from (funext hg : j ∘ g = f).symm ▸ hf)
  let k : S.D →ₜ* T :=
    { toFun := g
      map_one' := hj (by rw [hg, map_one, map_one])
      map_mul' := fun x y => hj (by rw [hg, map_mul, map_mul, hg, hg])
      continuous_toFun := cg }
  exact ⟨k, fun x => hj ((hg _).trans (he x))⟩

theorem free (T : ProfiniteGrp.{v}) (a : X → T) :
    ∃ g : S.D →ₜ* T, ∀ x, g (S.b x) = a x := by
  let Q (U : OpenNormalSubgroup T) := T ⧸ U.toSubgroup
  let q (U : OpenNormalSubgroup T) : T →* Q U := QuotientGroup.mk' U.toSubgroup
  let j : T →* ((U : OpenNormalSubgroup T) → Q U) := MonoidHom.pi q
  have hc : Continuous j := continuous_pi fun _ => QuotientGroup.continuous_mk
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_one]
    intro t h
    by_contra hn
    obtain ⟨U, hu⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one
      isOpen_compl_singleton (Set.mem_compl_singleton_iff.mpr (Ne.symm hn))
    exact hu ((QuotientGroup.eq_one_iff (N := U.toSubgroup) t).mp (congrFun h U)) rfl
  choose g hg using fun U => S.extendFinite (Q U) (fun x => q U (a x))
  let f := MonoidHom.pi (fun U => (g U).toMonoidHom)
  exact S.liftAlong T j hc hj a f (continuous_pi fun U => (g U).continuous_toFun)
    (fun x => funext fun U => hg U x)

end Stage
end Kourovka1559
