module
public import Action
@[expose] public section
noncomputable section

/-
Finite specializations. After clearing denominators, choose a finite extension
field large enough to avoid the roots of the numerator times the denominator.
Apply this to the product of the nonzero differences needed on a finite set.
The group algebra map then preserves a nonzero coefficient in a given support.
-/
namespace K745
open Polynomial SemidirectProduct MonoidAlgebra

theorem notroot (p : A) (hp : p ≠ 0) :
    ∃ (F : Type) (_ : Field F) (g : A →+* F), Finite F ∧ g p ≠ 0 := by
  classical
  let n := p.natDegree + 1
  let F := GaloisField 3 n
  let _ := Fintype.ofFinite F
  let g : Z →+* F := ZMod.castHom (dvd_refl 3) F
  have card : (p.map g).roots.toFinset.card < (Finset.univ : Finset F).card := by
    apply lt_of_le_of_lt (Multiset.toFinset_card_le _)
    apply lt_of_le_of_lt (card_roots' _)
    rw [natDegree_map,Finset.card_univ,← Nat.card_eq_fintype_card,GaloisField.card _ n (Nat.succ_ne_zero _)]
    exact lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide))
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card card
  refine ⟨F,inferInstance,eval₂RingHom g x,inferInstance,?_⟩
  intro e; apply hx; rw [Multiset.mem_toFinset,mem_roots (map_ne_zero hp),IsRoot.def,eval_map]; exact e

theorem separateR (r : R) (hr : r ≠ 0) :
    ∃ (F : Type) (_ : Field F) (f : R →+* F), Finite F ∧ f r ≠ 0 := by
  obtain ⟨m,p,hp⟩ := IsLocalization.Away.surj denom r
  change r * am denom ^ m = am p at hp
  have ne : p ≠ 0 := by
    intro h
    rw [h,map_zero] at hp
    exact hr (((IsLocalization.Away.algebraMap_isUnit (S := R) denom).pow m).mul_left_cancel (by
      rw [mul_zero,mul_comm]; exact hp))
  obtain ⟨F,_,g,hF,e⟩ := notroot _ (mul_ne_zero dne ne)
  rw [map_mul] at e
  have h : IsUnit (g denom) := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul e)
  let f : R →+* F := IsLocalization.Away.lift denom h
  refine ⟨F,inferInstance,f,hF,?_⟩
  intro he; apply right_ne_zero_of_mul e
  rw [← IsLocalization.Away.lift_eq (S := R) denom h p]
  change f (am p) = 0; rw [← hp,map_mul,he,zero_mul]

theorem injset (s : Set R) (hs : s.Finite) :
    ∃ (F : Type) (_ : Field F) (f : R →+* F), Finite F ∧ s.InjOn f := by
  classical
  let _ : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers denom) R (by
    rintro _ ⟨n,rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ dne))
  let U := ((hs.image2 (· - ·) hs).sdiff (t := {0})).toFinset
  have e : (∏ a ∈ U, a) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intro a ha; simp only [U,Set.Finite.mem_toFinset,Set.mem_sdiff,Set.mem_singleton_iff] at ha; exact ha.2)
  obtain ⟨F,_,f,hF,h⟩ := separateR _ e
  refine ⟨F,inferInstance,f,hF,?_⟩
  intro x hx y hy e
  by_contra ne
  apply h; rw [map_prod]
  have m : x-y ∈ U := Set.Finite.mem_toFinset _ |>.mpr ⟨⟨x,hx,y,hy,rfl⟩,sub_ne_zero.mpr ne⟩
  exact Finset.prod_eq_zero m (by rw [map_sub,e,sub_self])

variable {F : Type} [Field F]

theorem injV (s : Set V) (hs : s.Finite) :
    ∃ (F : Type) (_ : Field F) (f : R →+* F), Finite F ∧ s.InjOn (Tri.map f) := by
  obtain ⟨F,_,f,hF,h⟩ := injset _ (((hs.image Tri.x).union (hs.image Tri.y)).union (hs.image Tri.z))
  refine ⟨F,inferInstance,f,hF,?_⟩
  intro a ha b hb e
  exact Tri.ext (h (.inl (.inl ⟨a,ha,rfl⟩)) (.inl (.inl ⟨b,hb,rfl⟩)) (congrArg Tri.x e))
    (h (.inl (.inr ⟨a,ha,rfl⟩)) (.inl (.inr ⟨b,hb,rfl⟩)) (congrArg Tri.y e))
    (h (.inr ⟨a,ha,rfl⟩) (.inr ⟨b,hb,rfl⟩) (congrArg Tri.z e))

theorem sepB (b : B V) (hb : b ≠ 0) : ∃ (F : Type) (_ : Field F) (f : R →+* F),
    Finite F ∧ mapDomainRingHom K (Tri.map f) b ≠ 0 := by
  classical
  obtain ⟨F,_,f,hF,h⟩ := injV _ b.coeff.support.finite_toSet
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr (show b.coeff ≠ 0 from fun e => hb (coeff_injective e))
  refine ⟨F,inferInstance,f,hF,?_⟩
  intro e
  have a := congrArg (fun b : B (Tri F) => b.coeff (Tri.map f x)) e
  change b.coeff.mapDomain (Tri.map f) (Tri.map f x) = 0 at a
  rw [Finsupp.mapDomain_apply,Finsupp.sum,Finset.sum_eq_single_of_mem x hx,Finsupp.single_eq_same] at a
  · exact Finsupp.mem_support_iff.mp hx a
  · intro y hy ne
    exact Finsupp.single_eq_of_ne (fun e => ne (h hy hx e.symm))
