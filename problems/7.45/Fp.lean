module
public import Roots
@[expose] public section
noncomputable section

/-
A finite-presentation criterion using eventual equalities.

An Approx preserves each fixed multiplication eventually along a filter.
FP asks for a finite generating family on which such maps eventually agree
with genuine homomorphisms. To see that this gives an ordinary presentation,
take the free group and the directed system of quotients by finite sets of
true relators. At a sufficiently large stage the quotient map factors through
the desired group on every generator, hence everywhere. That stage suffices.

This formulation allows finite families of relations to be transferred
without coding the corresponding relators by hand. The semidirect product
criterion only requires a finite family generating the normal factor under
the action of the other factor.
-/
namespace K745
open Filter MulAut SemidirectProduct
open scoped commutatorElement
variable {I G N X W : Type} [Group G] [Group N] [Group W] {l : Filter I}
  {H : I → Type} [∀ i, Group (H i)]

structure Approx (G : Type) [Group G] {I : Type} (l : Filter I) (H : I → Type) [∀ i, Group (H i)] where
  f : ∀ i, G → H i
  mul : ∀ a b, ∀ᶠ i in l, f i (a*b) = f i a * f i b

namespace Approx
variable {F : Approx G l H} {a b : G} {x y : ∀ i, H i}

def Track (F : Approx G l H) (a : G) (x : ∀ i, H i) := ∀ᶠ i in l, x i = F.f i a

theorem atG (F : Approx G l H) (a : G) : F.Track a (fun i => F.f i a) := Eventually.of_forall fun _ => rfl

theorem one (F : Approx G l H) : F.Track 1 (fun _ => 1) := by
  unfold Track; filter_upwards [F.mul 1 1] with i h
  rw [one_mul] at h; exact mul_left_cancel (by rw [mul_one,← h])

theorem Track.mul (u : F.Track a x) (v : F.Track b y) : F.Track (a*b) (fun i => x i*y i) := by
  unfold Track at *; filter_upwards [u,v,F.mul a b] with i p q e; rw [p,q,e]

theorem Track.inv (u : F.Track a x) : F.Track a⁻¹ (fun i => (x i)⁻¹) := by
  have v := F.one
  unfold Track at *; filter_upwards [u,v,F.mul a a⁻¹] with i p q e
  rw [mul_inv_cancel,← q] at e; rw [p,inv_eq_iff_mul_eq_one,← e]

theorem Track.cj (u : F.Track a x) (v : F.Track b y) :
    F.Track (conj a b) (fun i => conj (x i) (y i)) := (u.mul v).mul u.inv

theorem Track.br (u : F.Track a x) (v : F.Track b y) :
    F.Track ⁅a,b⁆ (fun i => ⁅x i,y i⁆) := (u.cj v).mul v.inv

theorem Track.eq (u : F.Track a x) (v : F.Track b y) (e : a = b) : ∀ᶠ i in l, x i = y i := by
  subst b; unfold Track at *; filter_upwards [u,v] with i p q; rw [p,q]

theorem Track.cm (u : F.Track a x) (v : F.Track b y) (h : Commute a b) : ∀ᶠ i in l, Commute (x i) (y i) :=
  (u.mul v).eq (v.mul u) h.eq

theorem Track.cube (u : F.Track a x) (h : a*a*a = 1) : ∀ᶠ i in l, x i ^ 3 = 1 := by
  simpa only [pow_succ,pow_zero,one_mul] using ((u.mul u).mul u).eq F.one h

end Approx

def Gen (x : X → G) := ∀ S : Subgroup G, (∀ i, x i ∈ S) → ∀ a, a ∈ S

def FP (G : Type) [Group G] := ∃ (X : Type) (_ : Finite X) (x : X → G), Gen x ∧
  ∀ {I : Type} (l : Filter I) (H : I → Type) [∀ i, Group (H i)] (F : Approx G l H),
  ∀ᶠ i in l, ∃ f : G →* H i, ∀ a, f (x a) = F.f i (x a)

theorem Gen.cl {x : X → G} (h : Gen x) (g : G) : g ∈ Subgroup.closure (Set.range x) :=
  h (Subgroup.closure (Set.range x)) (fun i => Subgroup.subset_closure ⟨i,rfl⟩) g

theorem FP.extend (h : FP G) (F : Approx W l H) (f : G →* W) :
    ∃ φ : ∀ i, G →* H i, ∀ g, F.Track (f g) (fun i => φ i g) := by
  classical
  obtain ⟨X,_,x,hx,ext⟩ := h
  let B : Approx G l H := ⟨fun i a => F.f i (f a),fun a b => by rw [map_mul]; exact F.mul _ _⟩
  let p (i : I) := ∃ g : G →* H i, ∀ a, g (x a) = B.f i (x a)
  let φ (i : I) := if e : p i then e.choose else (1 : G →* H i)
  refine ⟨φ,?_⟩
  intro g; change B.Track g (fun i => φ i g)
  induction hx.cl g using Subgroup.closure_induction with
  | mem _ ha =>
    obtain ⟨a,rfl⟩ := ha
    exact (ext l H B).mono fun i hi => by change p i at hi; dsimp only [φ]; rw [dite_eq_left hi]; exact hi.choose_spec a
  | one => simpa only [map_one] using B.one
  | mul _ _ _ _ ha hb => simpa only [map_mul] using ha.mul hb
  | inv _ _ ha => simpa only [map_inv] using ha.inv

theorem FP.presented (h : FP G) : Group.IsFinitelyPresented G := by
  classical
  obtain ⟨X,_,x,hx,ext⟩ := h
  let A := FreeGroup X
  let f : A →* G := FreeGroup.lift x
  have fe (i : X) : f (FreeGroup.of i) = x i := FreeGroup.lift_apply_of
  have sur : Function.Surjective f := fun g => hx f.range (fun i => ⟨_,fe i⟩) g
  have su := sur; choose b hb using su
  let L := Finset (↥f.ker)
  let S (u : L) : Set A := Subtype.val '' (u : Set (↥f.ker))
  let H (u : L) := A ⧸ Subgroup.normalClosure (S u)
  let q (u : L) : A →* H u := QuotientGroup.mk' _
  have eq (a b : A) (e : f a = f b) : ∀ᶠ u in atTop, q u a = q u b := by
    let c : f.ker := ⟨a⁻¹*b,by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]⟩
    filter_upwards [eventually_ge_atTop ({c} : L)] with u hu
    exact (QuotientGroup.eq).mpr (Subgroup.subset_normalClosure ⟨c,hu (Finset.mem_singleton_self c),rfl⟩)
  let F : Approx G atTop H := ⟨fun u g => q u (b g),fun a d => by
    simpa only [map_mul] using eq (b (a*d)) (b a*b d) (by rw [map_mul,hb,hb,hb])⟩
  have same : ∀ᶠ u in atTop, ∀ i, q u (b (x i)) = q u (FreeGroup.of i) :=
    eventually_all.mpr fun i => eq _ _ ((hb _).trans (fe i).symm)
  obtain ⟨u,⟨g,hg⟩,e⟩ := ((ext _ _ F).and same).exists
  have hq : g.comp f = q u := by
    apply FreeGroup.ext_hom; intro i; rw [MonoidHom.comp_apply,fe,hg]; exact e i
  apply Group.IsFinitelyPresented.of_surjective f sur
  refine ⟨S u,(Finset.finite_toSet u).image _,le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_⟩
  · rintro _ ⟨a,_,rfl⟩; exact a.2
  intro a ha
  apply (QuotientGroup.eq_one_iff _).mp
  change q u a = 1; rw [← hq,MonoidHom.comp_apply,show f a = 1 from ha,map_one]

theorem semiFP (φ : G →* MulAut N) (fp : FP G) [Finite X] (x : X → N)
    (gen : ∀ S : Subgroup N, (∀ g a, φ g (x a) ∈ S) → ∀ b, b ∈ S)
    (lift : ∀ {I : Type} (l : Filter I) (H : I → Type) [∀ i, Group (H i)]
      (F : Approx (SemidirectProduct N G φ) l H) (u : ∀ i, G →* H i),
      (∀ p, F.Track (inr p) (fun i => u i p)) →
      ∀ᶠ i in l, ∃ v : N →* H i, (∀ a, v (x a) = F.f i (inl (x a))) ∧
        ∀ p b, v (φ p b) = conj (u i p) (v b)) : FP (SemidirectProduct N G φ) := by
  obtain ⟨Y,fy,y,hy,_⟩ := (show FP G from fp)
  refine ⟨X ⊕ Y,inferInstance,Sum.elim (fun i => inl (x i)) (fun i => inr (y i)),?_,?_⟩
  · intro S h d
    have a (p : G) : inr p ∈ S := hy (S.comap inr) (fun i => h (.inr i)) p
    have b (n : N) : inl n ∈ S := by
      refine gen (S.comap inl) ?_ n
      intro p i; change inl (φ p (x i)) ∈ S
      rw [inl_aut]; exact S.mul_mem (S.mul_mem (a p) (h (.inl i))) (a _)
    rw [← inl_left_mul_inr_right d]; exact S.mul_mem (b _) (a _)
  intro I l H _ F
  obtain ⟨u,hu⟩ := fp.extend F inr
  have h : ∀ᶠ i in l, ∀ a, u i (y a) = F.f i (inr (y a)) := eventually_all.mpr fun a => hu _
  filter_upwards [lift l H F u hu,h] with i e he
  obtain ⟨v,hv,hc⟩ := e
  refine ⟨SemidirectProduct.lift v (u i) (fun g => DFunLike.ext _ _ (hc g)),?_⟩
  rintro (a|a)
  · exact (lift_inl _ _ _ _).trans (hv a)
  · exact (lift_inr _ _ _ _).trans (he a)

variable {J : Type} [DecidableEq J]
def place (i : J) : G →* J → G := MonoidHom.mulSingle (fun _ => G) i

theorem place_eq (i : J) (a : G) : place i a i = a := Pi.mulSingle_eq_same (M := fun _ => G) i a
theorem place_ne {i j : J} (h : j ≠ i) (a : G) : place i a j = 1 := Pi.mulSingle_eq_of_ne (M := fun _ => G) h a

theorem place_cm {i j : J} (h : i ≠ j) (a b : G) : Commute (place i a) (place j b) := by
  show _ * _ = _ * _
  funext k; rw [Pi.mul_apply,Pi.mul_apply]
  by_cases ki : k = i
  · subst k; rw [place_ne h,one_mul,mul_one]
  rw [place_ne ki,one_mul,mul_one]

omit [DecidableEq J] in
def join [Fintype J] (f : J → N →* G) (h : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :=
  MonoidHom.noncommPiCoprod (N := fun _ : J => N) f (fun i j => h i j)

theorem join_place [Fintype J] (f : J → N →* G) (h : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (i : J) (a : N) : join f h (place i a) = f i a :=
  MonoidHom.noncommPiCoprod_mulSingle (N := fun _ : J => N) (hcomm := fun i j => h i j) f i a

theorem place_gen [Fintype J] (S : Subgroup (J → G)) (h : ∀ i g, place i g ∈ S) (a : J → G) : a ∈ S := by
  let f := MonoidHom.noncommPiCoprod (N := fun _ : J => G) place (fun _ _ ne => place_cm ne)
  have e : f = MonoidHom.id _ := MonoidHom.pi_ext (fun i x => join_place (N := G) (G := J → G) (fun j => place j) (fun _ _ ne => place_cm ne) i x)
  have t : f a ∈ S := by
    unfold f; erw [MonoidHom.noncommPiCoprod_apply]
    exact Finset.noncommProd_induction _ _ _ (· ∈ S) (fun _ _ => S.mul_mem) (S.one_mem) (fun i _ => h _ _)
  rwa [e,MonoidHom.id_apply] at t

open Multiplicative in
theorem fpFree [Fintype J] : FP (J → Multiplicative ℤ) := by
  let x (j : J) := place j (ofAdd (1 : ℤ))
  refine ⟨J,inferInstance,x,?_,?_⟩
  · intro S h
    refine place_gen S ?_
    intro i a
    have k := S.zpow_mem (h i) a.toAdd
    simpa [x,← map_zpow,← ofAdd_zsmul] using k
  intro I l H _ F
  have ev : ∀ᶠ i in l, ∀ j k, Commute (F.f i (x j)) (F.f i (x k)) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (F.atG _).cm (F.atG _) (Commute.all _ _)
  filter_upwards [ev] with i hi
  let g (j) : Multiplicative ℤ →* H i :=
    { toFun := fun t => F.f i (x j) ^ t.toAdd
      map_one' := zpow_zero _
      map_mul' := fun _ _ => zpow_add .. }
  refine ⟨join g
    (fun a b _ s t => ((hi a b).zpow_left _).zpow_right _),?_⟩
  intro j; unfold x; rw [join_place]
  exact zpow_one _
