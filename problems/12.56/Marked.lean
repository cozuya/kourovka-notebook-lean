module
public import CosetTest
public import Center
public import Encode

@[expose] public section
namespace Kourovka1256.Mark
noncomputable section

variable {A G : Type} [Group G]
abbrev Key (A : Type) := A ⊕ Bool

def z : Key A := .inr false
def t : Key A := .inr true

def rels (w : FreeGroup A) : Set (FreeGroup (Key A)) :=
  {(FreeGroup.of z)⁻¹ * FreeGroup.map Sum.inl w, FreeGroup.of t * FreeGroup.of t,
    FreeGroup.of z * FreeGroup.of t * (FreeGroup.of t * FreeGroup.of z)⁻¹}

abbrev M (w : FreeGroup A) := PresentedGroup (rels w)

def X (w : FreeGroup A) := (PresentedGroup.mk (rels w)).comp (FreeGroup.map (Sum.inl : A → Key A))

def T (w : FreeGroup A) : M w := PresentedGroup.of t

theorem zval (w : FreeGroup A) : (PresentedGroup.of z : M w) = X w w := by
  have h := PresentedGroup.one_of_mem (rels := rels w)
    (x := (FreeGroup.of z)⁻¹ * FreeGroup.map Sum.inl w) (by simp [rels])
  rw [map_mul,map_inv,inv_mul_eq_one] at h
  exact h

theorem ord (w : FreeGroup A) : T w * T w = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels w)
    (x := FreeGroup.of t * FreeGroup.of t) (by simp [rels])
  rw [map_mul] at h; exact h

theorem comm (w : FreeGroup A) : X w w * T w = T w * X w w := by
  have h := PresentedGroup.one_of_mem (rels := rels w)
    (x := FreeGroup.of z * FreeGroup.of t * (FreeGroup.of t * FreeGroup.of z)⁻¹) (by simp [rels])
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul] at h
  rw [← zval]; exact h

theorem ext (w : FreeGroup A) (f g : M w →* G)
    (h : ∀ x, f (X w x) = g (X w x)) (ht : f (T w) = g (T w)) : f = g := by
  apply PresentedGroup.ext
  rintro (x|(_|_))
  · exact h (FreeGroup.of x)
  · rw [show (Sum.inr false : Key A) = z from rfl,zval]; exact h _
  · exact ht

theorem assign (w : FreeGroup A) (h : FreeGroup A →* G) (v : G)
    (hv : v * v = 1) (hc : h w * v = v * h w) :
    ∃ g : M w →* G, (∀ x, g (X w x) = h x) ∧ g (T w) = v := by
  let f : Key A → G := Sum.elim (fun a => h (FreeGroup.of a)) (fun b => if b then v else h w)
  have he (x : FreeGroup A) : FreeGroup.lift f (FreeGroup.map Sum.inl x) = h x := by
    have h' : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) = h := by
      apply FreeGroup.ext_hom
      intro a
      rw [MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.lift_apply_of]; rfl
    exact DFunLike.congr_fun h' x
  have hr : ∀ u ∈ rels w, FreeGroup.lift f u = 1 := by
    simp only [rels, Set.forall_mem_insert, Set.forall_mem_singleton,map_mul,map_inv,
      FreeGroup.lift_apply_of,he]
    change (h w)⁻¹ * h w = 1 ∧ v*v = 1 ∧ h w * v * (v*h w)⁻¹ = 1
    exact ⟨inv_mul_cancel _,hv,mul_inv_eq_one.mpr hc⟩
  obtain ⟨g,hg⟩ := Center.induces _ hr
  exact ⟨g,fun x => (hg _).trans (he x), (hg _).trans FreeGroup.lift_apply_of⟩

def retract (w : FreeGroup A) : M w →* FreeGroup A :=
  (assign w (MonoidHom.id _) 1 (one_mul 1) (by simp)).choose

theorem retr_X (w x : FreeGroup A) : retract w (X w x) = x :=
  (assign w (MonoidHom.id _) 1 (one_mul 1) (by simp)).choose_spec.1 x

theorem retr_T (w : FreeGroup A) : retract w (T w) = 1 :=
  (assign w (MonoidHom.id _) 1 (one_mul 1) (by simp)).choose_spec.2

theorem factors {w : FreeGroup A} (f : M w →* G) (h : f (T w) = 1) (x : M w) :
    f (X w (retract w x)) = f x := by
  have he : (f.comp (X w)).comp (retract w) = f := by
    apply ext <;> simp [retr_X,retr_T,h]
  exact DFunLike.congr_fun he x

theorem kills {w : FreeGroup A} (f : M w →* FreeGroup A) : f (T w) = 1 := by
  apply pow_left_injective (by decide : (2:ℕ) ≠ 0)
  simp only [pow_two,← map_mul,ord,map_one,one_mul]

variable {u w : FreeGroup A}

def inducedHom (e : M u ≃* M w) := (retract w).comp (e.toMonoidHom.comp (X u))

theorem induced_spec (e : M u ≃* M w) (x : M u) :
    inducedHom e (retract u x) = retract w (e x) :=
  factors ((retract w).comp e.toMonoidHom) (kills _) x

theorem roundtrip (e : M u ≃* M w) :
    (inducedHom e.symm).comp (inducedHom e) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  change inducedHom e.symm (retract w (e (X u x))) = x
  rw [induced_spec,e.symm_apply_apply,retr_X]

def induced (e : M u ≃* M w) : FreeGroup A ≃* FreeGroup A :=
  MonoidHom.toMulEquiv _ _ (roundtrip e) (roundtrip e.symm)

open CosetTest SemidirectProduct

theorem recover (e : M u ≃* M w) :
    ∃ (φ : FreeGroup A ≃* FreeGroup A) (k : ℕ) (m : ℤ), 0 < k ∧ φ u ^ k = w ^ m := by
  obtain ⟨g,hx,ht⟩ := assign w (inr (φ := shift (FreeGroup A) (Places w))) (lamp w)
    (lamp_order w) (lamp_fixed w)
  have he : rightHom.comp g = retract w := by
    apply ext <;> simp [hx,ht,retr_X,retr_T,lamp]
  have hn : g (e (T u)) ≠ 1 := by
    intro h
    have hf' := factors (g.comp e.toMonoidHom) h (e.symm (T w))
    have h0 : retract u (e.symm (T w)) = 1 := kills ((retract u).comp e.symm.toMonoidHom)
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,h0,map_one,e.apply_symm_apply,ht] at hf'
    exact lamp_ne w hf'.symm
  have hc := congrArg (g.comp e.toMonoidHom) (comm u)
  rw [map_mul,map_mul] at hc
  have h0 : (g (e (T u))).right = 1 :=
    (DFunLike.congr_fun he _).trans (kills ((retract w).comp e.toMonoidHom))
  obtain ⟨c,k,m,hk,hm⟩ := detects _ (g (e (X u u))) hn h0 hc
  have hr : (g (e (X u u))).right = induced e u := DFunLike.congr_fun he _
  rw [hr] at hm
  refine ⟨(induced e).trans (MulAut.conj c⁻¹), k,m,hk,?_⟩
  rw [MulEquiv.trans_apply,← map_pow,MulAut.conj_apply,inv_inv,hm]

open Raw

def presentation (v : Text A) : List (Text (Key A)) :=
  [(z,false)::transcribe Sum.inl v,[(t,true),(t,true)],[(z,true),(t,true),(z,false),(t,false)]]

theorem rel_list (v : Text A) :
    FreeGroup.mk '' {u | u ∈ presentation v} = rels (FreeGroup.mk v) := by
  have h : FreeGroup.of (z : Key A) * FreeGroup.of t * (FreeGroup.of t * FreeGroup.of z)⁻¹ =
      FreeGroup.mk [(z,true),(t,true),(z,false),(t,false)] := rfl
  rw [rels,h]
  have he : (FreeGroup.of z)⁻¹ * FreeGroup.map (Sum.inl : A → Key A) (FreeGroup.mk v) =
      FreeGroup.mk ((z,false)::transcribe Sum.inl v) := rfl
  rw [he, show FreeGroup.of (t : Key A) * FreeGroup.of t = FreeGroup.mk [(t,true),(t,true)] by rfl]
  ext
  simp [presentation,eq_comm]

theorem realizes_mark {r : ℕ} (v : FinW r) :
    ∃ (s : ℕ) (S : Finset (FinW s)), s + (∑ w ∈ S, w.length) ≤ r + v.length + 9 ∧
      (∀ w ∈ S, FreeGroup.IsCyclicallyReduced w) ∧
      Nonempty (M (FreeGroup.mk v) ≃* PresentedGroup (FreeGroup.mk '' (S : Set (FinW s)))) := by
  let e := Fintype.equivFin (Key (Fin r))
  let L := (presentation v).map (transcribe e)
  have he : FreeGroup.freeGroupCongr e '' rels (FreeGroup.mk v) = FR L := by
    rw [← rel_list,Set.image_image]
    ext
    simp [FR,L,FreeGroup.freeGroupCongr_apply,FreeGroup.map.mk,transcribe]
  have hf := PresentedGroup.equivPresentedGroup (rels (FreeGroup.mk v)) e
  rw [he] at hf
  obtain ⟨S,hS,hred,⟨h⟩⟩ := realizes L
  obtain ⟨g⟩ := raw_iso L
  refine ⟨_,S,?_,hred,⟨hf.trans (g.symm.trans h)⟩⟩
  simp [L,presentation,transcribe,Key] at hS ⊢
  omega

end
end Kourovka1256.Mark
