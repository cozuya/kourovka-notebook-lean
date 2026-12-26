module
public import Frame
@[expose] public section
noncomputable section

/-
Finite presentability of the whole group. Lift the diagonal group and the
finite scalar elementary group separately. For each root, commutation with
the duplicated diagonal subgroup only needs testing on a finite generating
family. Transfer those tests and combine the two lifts using solveFrame.
-/
namespace K745
open SemidirectProduct MulAut MonoidAlgebra Filter
open scoped commutatorElement
variable {G : Type} [Group G]

theorem fpFin [Finite G] : FP G := by
  refine ⟨G,inferInstance,id,fun _ f => f,?_⟩
  intro I l H _ F
  have m : ∀ᶠ i in l, ∀ x y, F.f i (x*y) = F.f i x * F.f i y :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => F.mul _ _
  filter_upwards [m,F.one] with i e h
  exact ⟨⟨⟨F.f i,h.symm⟩,e⟩,fun _ => rfl⟩

theorem finiteEL {T : Type} [Ring T] [Finite T] : Finite (EL T) := Finite.of_injective _ injM

def pushRoots (f : EL K →* G) : ST Idx K G where
  x i j a := f (rt i j a)
  add := by
    intro i j ij a b
    exact (congrArg f ((roots K).add ij a b)).trans (map_mul ..)
  cm h k p q a b := ((roots K).cm h k p q a b).map f
  br := by
    intro i j k ij jk ik a b
    exact (map_commutatorElement f _ _).symm.trans (congrArg f ((roots K).br ij jk ik a b))

def seed : EL K →* Big := inl.comp (via singleOneRingHom)

theorem seed_rt {i j} (ij : i ≠ j) (a : K) : seed (rt i j a) = inl (rt i j (atom 1 a)) := by
  rw [seed,MonoidHom.comp_apply,via_rt _ ij]; rfl

theorem fixes {i j} (ij : i ≠ j) (a : K) (d : D) :
    Commute (inr (dup i j d)) (seed (rt i j a)) := by
  rw [seed_rt ij,← cj_iff,conj_apply,← map_inv,← inl_aut,sigma_rt _ _ ij,map_one,mul_one,
    dup_eq ij,mul_inv_cancel]

theorem transfer {I : Type} {l : Filter I} {H : I → Type} [∀ i, Group (H i)]
    (F : Approx Big l H) (u : ∀ i, D →* H i) (v : ∀ i, EL K →* H i)
    (hu : ∀ d, F.Track (inr d) (fun i => u i d)) (hv : ∀ x, F.Track (seed x) (fun i => v i x)) :
    ∀ᶠ i in l, Fixed (pushRoots (v i)) (u i) := by
  obtain ⟨X,_,x,hx,_⟩ := fpD
  have ev : ∀ᶠ i in l, ∀ j k, j ≠ k → ∀ a b, Commute (u i (dup j k (x b))) (v i (rt j k a)) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun jk =>
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => (hu _).cm (hv _) (fixes jk _ _)
  filter_upwards [ev] with i hi
  intro j k jk a d
  change Commute (u i (dup j k d)) (v i (rt j k a))
  induction hx.cl d using Subgroup.closure_induction with
  | mem _ h => obtain ⟨b,rfl⟩ := h; apply hi _ _ jk
  | one => rw [map_one,map_one]; exact Commute.one_left _
  | mul _ _ _ _ p q => rw [map_mul,map_mul]; exact p.mul_left q
  | inv _ _ p => rw [map_inv,map_inv]; exact p.inv_left

abbrev RootsIndex := {ij : Idx × Idx // ij.1 ≠ ij.2} × K
def origin (x : RootsIndex) : E V := rt x.1.val.1 x.1.val.2 (atom 1 x.2)

theorem origin_gen (S : Subgroup (E V)) (h : ∀ d x, sigma τ d (origin x) ∈ S) (b : E V) : b ∈ S := by
  refine (roots _).ind (P := fun a => a ∈ S) (allEl b) S.one_mem ?_
  intro i j ij _ a g hg
  refine S.mul_mem (rootInd ij (· ∈ S) S.one_mem (fun _ _ => S.mul_mem) ?_ a) hg
  intro v t
  have e := h (co i v) (⟨(i,j),ij⟩,t)
  change sigma τ (co i v) (rt i j (atom 1 t)) ∈ S at e
  rw [sigma_rt _ _ ij,map_one,mul_one] at e
  change rt i j (atom (place i v i * (place i v j)⁻¹) t) ∈ S at e
  rwa [place_eq,place_ne ij.symm,inv_one,mul_one] at e

theorem fpBig : FP Big := by
  refine semiFP (sigma τ) fpD origin origin_gen ?_
  intro I l H _ F u hu
  have : Finite (EL K) := finiteEL
  obtain ⟨v,hv⟩ := fpFin.extend F seed
  have agree : ∀ᶠ i in l, ∀ x : RootsIndex, v i (rt x.1.val.1 x.1.val.2 x.2) = F.f i (inl (origin x)) := by
    refine eventually_all.mpr fun x => ?_
    have w := hv (rt x.1.val.1 x.1.val.2 x.2)
    rw [seed_rt x.1.property] at w
    exact w
  filter_upwards [transfer F u v hu hv,agree] with i hi he
  obtain ⟨g,hg,hc⟩ := solveFrame hi
  exact ⟨g,fun x => (hg _ _ x.1.property _).trans (he x),hc⟩
