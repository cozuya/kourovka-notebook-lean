module
public import Match
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  {U : Type w} [AddCommGroup U] [Module F U]

def Slot (j : U →ₗ[F] V) : Prop := Function.Injective j ∧ Hyp j.range ⊤

def Extends (T : End F V) (j : U →ₗ[F] V) (C : End F U) := ∀ x, T (j x) = j (C x)

def Avoids (T : End F V) (a : F) := Function.Injective (T - a • (1 : End F V))

def block (C : End F U) (a : F) (y : U) : End F (U × F) where
  toFun x := (C x.1 + x.2 • y, a * x.2)
  map_add' x z := by simp [add_smul,mul_add]; abel
  map_smul' t x := by simp [smul_add,mul_smul,mul_left_comm]

@[simp] theorem block_apply (C : End F U) (a : F) (y x : U) (b : F) :
    block C a y (x,b) = (C x + b • y,a*b) := rfl

variable {j : U →ₗ[F] V} {C : End F U} {A T : End F V} {H : Submodule F V} {a : F}

theorem slot_sub (h : Hyp H ⊤) : Slot H.subtype :=
  ⟨H.subtype_injective,by rwa [range_subtype]⟩

theorem Extends.inj (h : Extends T j C) (hj : Function.Injective j) (ht : Function.Injective T) :
    Function.Injective C := fun x y e => hj (ht (by rw [h,h,e]))

theorem ext_sub (h : Stable A H) : Extends A H.subtype (A.restrict h) := fun _ => rfl

theorem Slot.comp (h : Slot j) (E : U ≃ₗ[F] U) : Slot (j.comp E.toLinearMap) := by
  refine ⟨h.1.comp E.injective,?_⟩
  rw [range_comp,range_eq_top.mpr E.surjective,Submodule.map_top]
  exact h.2

variable [FiniteDimensional F V] [FiniteDimensional F U]

theorem det_ne (ht : Function.Injective T) : det T ≠ 0 :=
  isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det T).mp (as_unit ht))

omit [FiniteDimensional F V] [FiniteDimensional F U] in
theorem Slot.dim (h : Slot j) : finrank F U + 1 = finrank F V := by
  have e := (LinearEquiv.ofInjective j h.1).finrank_eq
  rw [e,h.2.2,finrank_top]

theorem slot_at (h : Hyp H ⊤) (hd : finrank F U + 1 = finrank F V) :
    ∃ j : U →ₗ[F] V, Slot j ∧ range j = H := by
  have he := h.2
  rw [finrank_top] at he
  let e := LinearEquiv.ofFinrankEq (R := F) U H (show finrank F U = finrank F H by omega)
  have hr : range (H.subtype.comp e.toLinearMap) = H := by
    rw [range_comp,range_eq_top.mpr e.surjective,Submodule.map_top,range_subtype]
  exact ⟨_,⟨H.subtype_injective.comp e.injective,hr.symm ▸ h⟩,hr⟩

omit [FiniteDimensional F U] in
theorem Slot.coords (h : Slot j) {v : V} (hv : v ∉ range j) :
    ∃ e : (U × F) ≃ₗ[F] V, ∀ x b, e (x,b) = j x + b • v := by
  let m := j.coprod (LinearMap.id.smulRight v : F →ₗ[F] V)
  obtain ⟨f,hf,hk⟩ := sep hv
  have hi : Function.Injective m := by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨x,b⟩ hx
    change j x + b • v = 0 at hx
    have h0 : f (j x) = 0 := hk (mem_range_self j x)
    have hb : b = 0 := by simpa [hf,h0] using congrArg f hx
    subst b
    have hx' : x = 0 := h.1 (by simpa using hx)
    simp [hx']
  have hs : Function.Surjective m := by
    intro y
    have hy : y ∈ range j ⊔ F ∙ v := by rw [h.2.add mem_top hv]; trivial
    obtain ⟨z,⟨x,rfl⟩,w,hw,rfl⟩ := mem_sup.mp hy
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hw
    exact ⟨(x,b),rfl⟩
  exact ⟨LinearEquiv.ofBijective m ⟨hi,hs⟩,fun _ _ => rfl⟩

omit [FiniteDimensional F V] in
theorem det_block (hc : Function.Injective C) (a : F) (y : U) :
    det (block C a y) = det C * a := by
  obtain ⟨x,rfl⟩ := (injective_iff_surjective.mp hc) y
  have he : block C a (C x) = (C.prodMap (a • (1 : End F F))) *
      transvection (LinearMap.snd F U F) (x,0) := by
    ext <;> simp [transvection.apply]
  rw [he,detmul,det_prodMap,det_smul,transvection.det]
  simp

omit [FiniteDimensional F V] [FiniteDimensional F U] in
theorem det_inter {B : End F U} (e : U ≃ₗ[F] V) (h : ∀ x, A (e x) = e (B x)) : det A = det B := by
  have he : A = e.toLinearMap.comp (B.comp e.symm.toLinearMap) := by
    ext x; simpa using h (e.symm x)
  rw [he,det_conj]

omit [FiniteDimensional F V] [FiniteDimensional F U] in
theorem block_formula (h : Extends T j C) {v : V} {y : U} (hv : T v = j y + a • v)
    {e : (U × F) ≃ₗ[F] V} (he : ∀ x b, e (x,b) = j x + b • v) :
    ∀ x, T (e x) = e (block C a y x) := by
  rintro ⟨x,b⟩
  simp [he,h x,hv,smul_add,mul_comm a,mul_smul,add_assoc]

theorem Extends.last (h : Extends T j C) (hj : Slot j) (hc : Function.Injective C)
    (hd : det T = det C * a) {v : V} (hv : v ∉ range j) : ∃ y, T v = j y + a • v := by
  obtain ⟨e,he⟩ := hj.coords hv
  obtain ⟨⟨y,b⟩,hb⟩ := e.surjective (T v)
  rw [he] at hb
  have ht := det_inter e (block_formula h hb.symm he)
  rw [det_block hc,hd] at ht
  exact ⟨y,by rwa [mul_left_cancel₀ (det_ne hc) ht,eq_comm]⟩

theorem Extends.shape (h : Extends T j C) (hj : Slot j) (hc : Function.Injective C)
    (hd : det T = det C * a) (ha : Avoids C a) :
    ∃ e : (U × F) ≃ₗ[F] V, ∀ x, T (e x) = e (block C a 0 x) := by
  obtain ⟨v,_,hv⟩ := hj.2.out
  obtain ⟨y,hy⟩ := h.last hj hc hd hv
  obtain ⟨x,hx⟩ := (injective_iff_surjective.mp ha) y
  have hv' : v - j x ∉ range j := fun hm => hv (by simpa using (range j).add_mem hm (mem_range_self j x))
  obtain ⟨e,he⟩ := hj.coords hv'
  refine ⟨e,block_formula h ?_ he⟩
  change C x - a • x = y at hx
  rw [map_sub,hy,h,← hx,map_sub,map_smul,map_zero,smul_sub]; abel

theorem same_shape {i : U →ₗ[F] V} (h : Extends T j C) (h' : Extends A i C)
    (hj : Slot j) (hi : Slot i) (hc : Function.Injective C)
    (hd : det T = det C * a) (hd' : det A = det C * a) (ha : Avoids C a) : IsConj T A := by
  obtain ⟨e,he⟩ := h.shape hj hc hd ha
  obtain ⟨p,hp⟩ := h'.shape hi hc hd' ha
  apply similar (E := (e.symm.trans p).toLinearMap) (e.symm.trans p).injective
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  simp [he,hp]

omit [FiniteDimensional F V] in
theorem clear_agree (hc : Clear T H (⊥ : Submodule F V)) (he : ∀ x ∈ H, A x = T x) : Clear A H ⊥ := by
  intro L hl hs
  exact hc L hl (fun x hx => by rw [← he x (hl hx)]; exact hs _ hx)

omit [FiniteDimensional F V] in
theorem stable_line {x : V} (he : T x = a • x) : Stable T (F ∙ x) := by
  intro z hz
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  rw [map_smul,he]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_span_singleton_self _))

omit [FiniteDimensional F V] in
theorem clear_eig (hc : Clear T H ⊥) {x : V} (hx : x ∈ H) (he : T x = a • x) : x = 0 :=
  hc _ ((span_singleton_le_iff_mem _ _).mpr hx) (stable_line he) (mem_span_singleton_self x)

omit [FiniteDimensional F V] in
theorem avoids_iff : Avoids T a ↔ ∀ x, T x = a • x → x = 0 := by
  rw [Avoids, ← ker_eq_bot, eq_bot_iff]
  exact ⟨fun h x he => h (show x ∈ ker (T - a • (1 : End F V)) by simp [he]),
    fun h x hx => h x (by simpa [sub_eq_zero] using hx)⟩

theorem reg_adjust (hi : Function.Injective T) (hh : Hyp H ⊤) (hc : Clear T H ⊥)
    (hn : 1 < finrank F V) (a : F) : ∃ A : End F V, Reg A ∧ det A = det T ∧ Avoids A a := by
  by_cases ha : Avoids T a
  · exact ⟨T,⟨hi,H,hh,hc⟩,rfl,ha⟩
  rw [avoids_iff] at ha
  push Not at ha
  obtain ⟨v,hv,hv'⟩ := ha
  obtain ⟨f,hf,hker⟩ := hh.form (mem_top (x := v)) (fun hm => hv' (clear_eig hc hm hv))
  let Z := H.map (T - a • (1 : End F V))
  have hnz : ¬ H.map T ≤ Z := by
    intro he
    have he' : H.map T = Z := eq_of_le_of_finrank_le he (by rw [dim_map hi]; exact finrank_map_le _ _)
    have ha0 : a ≠ 0 := by rintro rfl; exact hv' (hi (by simpa using hv))
    have hs : Stable T H := by
      have hle : H ≤ H.map T := by
        intro x hx
        have h1 : T x - a • x ∈ H.map T := by rw [he']; exact mem_map_of_mem hx
        have h2 : T x ∈ H.map T := mem_map_of_mem hx
        exact ((H.map T).smul_mem_iff ha0).mp (by simpa using (H.map T).sub_mem h2 h1)
      exact stable_iff.mpr (eq_of_le_of_finrank_eq hle (dim_map hi H).symm).ge
    have e := (eq_bot_iff.mpr (hc H le_rfl hs))
    have hd := hh.2
    rw [e,finrank_bot,finrank_top] at hd; omega
  obtain ⟨_,⟨u,hu,rfl⟩,hu'⟩ := IsConcreteLE.not_le_iff_exists.mp hnz
  let A := T * transvection f u
  have hd : det A = det T := by rw [detmul,transvection.det,(hker _ mem_top).mpr hu]; simp
  refine ⟨A,⟨inj_unit (unit_det (hd.trans_ne (det_ne hi))),H,hh,
    clear_agree hc (by intro x hx; simp [A,transvection.apply,(hker _ mem_top).mpr hx])⟩,
    hd,avoids_iff.mpr ?_⟩
  intro x hx
  have htx : T x + f x • T u = a • x := by simpa [A,transvection.apply] using hx
  by_cases hz : f x = 0
  · exact clear_eig hc ((hker _ mem_top).mp hz) (by simpa [hz] using htx)
  have hz' : x - f x • v ∈ H := (hker _ mem_top).mp (by simp [hf])
  apply (hu' _).elim
  apply (Z.smul_mem_iff (neg_ne_zero.mpr hz)).mp
  refine mem_map.mpr ⟨_,hz',?_⟩
  rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul,hv,smul_sub,
    ← htx,smul_comm a]; module

theorem reg_exists (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 1 < finrank F V) (a d : F) (hd : d ≠ 0) :
    ∃ A : End F V, Reg A ∧ det A = d ∧ Avoids A a := by
  obtain ⟨H,hh,_⟩ := extendHyp (F := F) (V := V) bot_le (U := ⊤) (Z := ⊥)
    (by rw [finrank_bot,finrank_top]; omega)
  obtain ⟨T,hi,_,hc,_⟩ := together (A := 1) (B := 1) hh bot_le Function.injective_id Function.injective_id
  rw [one_mul] at hc
  obtain ⟨x,hx,hx'⟩ := hh.out
  obtain ⟨f,hf,hk⟩ := sep hx'
  let D := T * transvection f ((d / det T - 1) • x)
  have hD : det D = d := by
    rw [detmul,transvection.det,map_smul,hf,smul_eq_mul,mul_one,add_sub_cancel]
    exact mul_div_cancel₀ _ (det_ne hi)
  have hc' : Clear D H ⊥ := clear_agree hc (by
    intro z hz; simp [D,transvection.apply,show f z = 0 from hk hz])
  obtain ⟨A,ha,he,hav⟩ := reg_adjust (inj_unit (unit_det (hD.trans_ne hd))) hh hc' hn a
  exact ⟨A,ha,he.trans hD,hav⟩
