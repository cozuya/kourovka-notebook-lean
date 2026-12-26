module
public import Split
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  {U : Type w} [AddCommGroup U] [Module F U]
variable {j : U →ₗ[F] V} {C D : End F U} {A B T : End F V} {H : Submodule F V} {a : F}
variable [FiniteDimensional F V] [FiniteDimensional F U]

theorem reg_inv (h : Reg A) {T : End F V} (hi : A * T = 1)  : Reg T := by
  obtain ⟨_,H,hh,hc⟩ := h
  have ht := inj_unit (IsUnit.of_mul_eq_one_right _ hi)
  refine ⟨ht,H,hh,?_⟩
  intro L hl hs
  apply hc L hl
  have e := eq_of_le_of_finrank_eq (stable_iff.mp hs) (dim_map ht L)
  rw [stable_iff,← e, ← Submodule.map_comp]
  change Submodule.map (A * T) L ≤ _
  rw [hi,e]
  change Submodule.map LinearMap.id L ≤ L
  rw [map_id]

omit [FiniteDimensional F U] in
theorem det_sim (h : IsConj A B) : det A = det B := by
  obtain ⟨e,he⟩ := h
  apply mul_left_cancel₀ (det_ne (inj_unit e.isUnit))
  rw [← detmul,show (e : End F V) * A = B * ↑e from he,detmul,mul_comm]

theorem inj_sim (h : IsConj A B) (ha : Function.Injective A) : Function.Injective B :=
  inj_unit (unit_det ((det_sim h).symm.trans_ne (det_ne ha)))

theorem inv_sim (h : IsConj A B) {X Y : End F V} (ha : A * X = 1) (hb : B * Y = 1) :
    IsConj X Y := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,?_⟩
  unfold SemiconjBy at *
  apply (IsUnit.of_mul_eq_one _ hb).mul_left_cancel
  rw [← mul_assoc,← he, mul_assoc,ha,mul_one,← mul_assoc,hb,one_mul]

omit [FiniteDimensional F V] in
theorem Slot.change (hj : Slot j) (he : IsConj C D) (h : Extends T j D) :
    ∃ k : U →ₗ[F] V, Slot k ∧ Extends T k C ∧ k.range = j.range := by
  obtain ⟨e,he⟩ := he
  let p := LinearEquiv.ofInjectiveEndo (e : End F U) (inj_unit e.isUnit)
  refine ⟨j.comp p.toLinearMap,hj.comp p,?_,?_⟩
  · intro x
    rw [comp_apply,comp_apply,h]
    exact congrArg j (congrArg (fun z : End F U => z x) (Eq.symm he))
  · rw [range_comp,range_eq_top.mpr p.surjective,Submodule.map_top]

theorem compression (hj : Slot j) (ht : Function.Injective T) (hn : ¬Stable T (range j)) :
    ∃ (p : V →ₗ[F] U) (f : Dual F V), (∀ x, p (j x) = x) ∧ (∀ x, f (j x) = 0) ∧
      Function.Injective (p.comp (T.comp j)) ∧ f.comp (T.comp j) ≠ 0 := by
  have he : ∃ v : V, v ∉ range j ∧ v ∉ (range j).map T := by
    by_contra! h
    have hl : ¬(range j).map T ≤ range j := fun hl => hn (stable_iff.mpr hl)
    have hm : ¬range j ≤ (range j).map T := fun he => hl (eq_of_le_of_finrank_eq he (dim_map ht _).symm).ge
    obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hl
    obtain ⟨y,hy,hy'⟩ := IsConcreteLE.not_le_iff_exists.mp hm
    apply hy'
    simpa using ((range j).map T).sub_mem (h (x+y) (fun e => hx'
      (by simpa using (range j).sub_mem e hy))) hx
  obtain ⟨v,hv,hv'⟩ := he
  obtain ⟨e,he⟩ := hj.coords hv
  let p := (LinearMap.fst F U F).comp e.symm.toLinearMap
  let f := (LinearMap.snd F U F).comp e.symm.toLinearMap
  have hdec : ∀ x, j (p x) + f x • v = x := fun x => (he _ _).symm.trans (e.apply_symm_apply x)
  have he' : ∀ x, e (x,0) = j x := by simp [he]
  refine ⟨p,f,fun x => by simp [p,← he'],fun x => by simp [f,← he'],?_,?_⟩
  · apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    change p (T (j x)) = 0 at hx
    have ht' := hdec (T (j x))
    rw [hx,map_zero,zero_add] at ht'
    by_cases hz : f (T (j x)) = 0
    · rw [hz,zero_smul] at ht'
      exact (mem_bot F).mpr ((ht.comp hj.1) (by simpa using ht'.symm))
    exfalso
    apply hv'
    exact (((range j).map T).smul_mem_iff hz).mp (ht'.symm ▸ mem_map_of_mem (mem_range_self j x))
  · intro h0
    apply hn
    rintro _ ⟨x,rfl⟩
    have hh := hdec (T (j x))
    have hz : f (T (j x)) = 0 := congrArg (fun z : Dual F U => z x) h0
    rw [hz,zero_smul,add_zero] at hh
    exact ⟨_,hh⟩

theorem moving_hyp (h : NS A) : ∃ H, Hyp H ⊤ ∧ ¬Stable A H := by
  obtain ⟨v,hv⟩ := h.move
  have he : A v ∉ F ∙ v := fun hh => by
    obtain ⟨a,ha⟩ := mem_span_singleton.mp hh
    exact hv a (by simp [ha])
  obtain ⟨f,hf,hk⟩ := sep he
  exact ⟨ker f,hyp_kernel (by rintro rfl; simp at hf),fun hs => one_ne_zero
    (hf.symm.trans (hs _ (hk (mem_span_singleton_self v))))⟩

omit [FiniteDimensional F V] [FiniteDimensional F U] in
theorem clear_comp (_hj : Slot j) {p : V →ₗ[F] U} {f : Dual F V} (hp : ∀ x, p (j x) = x)
    (hf : ∀ x, f (j x) = 0) (hi : Function.Injective C)
    (hcl : Clear (C * p.comp (T.comp j)) (ker (f.comp (T.comp j))) ⊥)
    (he : ∀ x, A (j x) = T (j (C x))) : Clear A j.range ⊥ := by
  intro L hl hs
  let M := L.comap j
  have hx : ∀ x ∈ M, ∃ y ∈ M, T (j (C x)) = j y := by
    intro x hx
    obtain ⟨y,hy⟩ := hl (hs (j x) hx)
    exact ⟨y,show j y ∈ L by rw [hy]; exact hs _ hx, (he x).symm.trans hy.symm⟩
  have h1 : M.map C ≤ ker (f.comp (T.comp j)) := by
    rintro _ ⟨x,hx',rfl⟩
    obtain ⟨y,_,hy⟩ := hx x hx'
    change f (T (j (C x))) = 0
    rw [hy,hf]
  have h2 : Stable (C * p.comp (T.comp j)) (M.map C) := by
    rintro _ ⟨x,hx',rfl⟩
    obtain ⟨y,hy',hy⟩ := hx x hx'
    change C (p (T (j (C x)))) ∈ M.map C
    rw [hy,hp]
    exact mem_map_of_mem hy'
  intro z hz
  obtain ⟨x,rfl⟩ := hl hz
  have hz0 : C x = 0 := hcl _ h1 h2 (mem_map_of_mem (show x ∈ M from hz))
  rw [hi (hz0.trans (map_zero _).symm),map_zero]
  exact zero_mem _

theorem fit_product (ht : Function.Injective T) (hns : NS T) (ha : Reg A) (hc : Reg C)
    (hd : finrank F U + 1 = finrank F V) :
    ∃ B ∈ cl A, ∃ j : U →ₗ[F] V, Slot j ∧ ¬Stable T j.range ∧ ∀ x, B (j x) = T (j (C x)) := by
  obtain ⟨H,hh,hns'⟩ := moving_hyp hns
  obtain ⟨j,hj,rfl⟩ := slot_at hh hd
  obtain ⟨p,f,hp,hf,hi,hn⟩ := compression hj ht hns'
  obtain ⟨D,hD,hcl⟩ := reg_change hc hi (hyp_kernel hn)
  have hdi := inj_sim hD hc.1
  have hnsj : Function.Injective ((T.comp j).comp D) := (ht.comp hj.1).comp hdi
  let e := LinearEquiv.ofInjective j hj.1
  let g := LinearEquiv.ofInjective ((T.comp j).comp D) hnsj
  obtain ⟨k,hk⟩ := exists_linearEquiv_restrict_eq (e.symm.trans g)
  have hh' : ∀ x, k (j x) = T (j (D x)) := by
    intro x
    have hke := hk (e x)
    rw [LinearEquiv.trans_apply, e.symm_apply_apply] at hke
    exact hke.symm
  obtain ⟨B,hB,hbe⟩ := ha.fit (B := k.toLinearMap) k.injective hh (clear_comp hj hp hf hdi hcl hh')
  obtain ⟨c,heq⟩ := (show IsConj C D from hD)
  let l := LinearEquiv.ofInjectiveEndo (c : End F U) (inj_unit c.isUnit)
  refine ⟨B,hB,j.comp l.toLinearMap,hj.comp l,?_,?_⟩
  · rw [range_comp,range_eq_top.mpr l.surjective,Submodule.map_top]; exact hns'
  intro x
  have he : D (l x) = l (C x) := congrArg (fun z : End F U => z x) (Eq.symm heq)
  change B (j (l x)) = T (j (l (C x)))
  rw [hbe _ (mem_range_self j _),LinearEquiv.coe_coe,hh',he]

def back (T : End F V) : End F V := by
  classical
  exact if h : IsUnit T then ↑h.unit⁻¹ else 0

theorem back_left (h : Function.Injective A) : back A * A = 1 := by
  rw [back,dite_eq_left (as_unit h),(as_unit h).val_inv_mul]

theorem back_right (h : Function.Injective A) : A * back A = 1 := by
  rw [back,dite_eq_left (as_unit h),(as_unit h).mul_val_inv]

theorem back_inj (h : Function.Injective A) : Function.Injective (back A) :=
  inj_unit (IsUnit.of_mul_eq_one _ (back_left h))

theorem NS.back_ns (h : NS A) (ha : Function.Injective A) : NS (back A) := by
  intro b hb
  have he := back_left ha
  rw [hb,smul_mul_assoc,one_mul] at he
  by_cases hz : b = 0
  · rw [hz,zero_smul] at he
    apply h 0; rw [zero_smul]; exact (mul_one A).symm.trans (by rw [← he,mul_zero])
  exact h b⁻¹ (by rw [← he,inv_smul_smul₀ hz])

theorem split_cover (hj : Slot j) (hs : Extends A j C) (hd : det A = det C * a)
    (hc : Reg C) (ha : Avoids C a) (hb : Reg B) (ht : NS T) (hti : Function.Injective T)
    (htd : det T = det A * det B) : T ∈ cl A * cl B := by
  have hr := reg_inv hb (back_right hb.1)
  obtain ⟨D,hD,k,hk,_,he⟩ := fit_product (back_inj hti) (ht.back_ns hti) hr hc hj.dim
  have hi := inj_sim hD hr.1
  have hdet : det (T*D) = det C * a := by
    rw [detmul,htd,← det_sim hD,mul_assoc,← detmul B,back_right hb.1,← hd]
    simp
  have he' : Extends (T*D) k C := by
    intro x
    rw [End.mul_apply,he,← End.mul_apply,back_right hti]; rfl
  refine Set.mem_mul.mpr ⟨_,same_shape hs he' hj hk hc.1 hd hdet ha,back D,
    inv_sim hD (back_left hb.1) (back_right hi),?_⟩
  rw [mul_assoc,back_right hi,mul_one]

omit [FiniteDimensional F V] in
theorem reg_ns (ha : Reg A) (hn : 1 < finrank F V) : NS A := by
  obtain ⟨_,H,hh,hc⟩ := ha
  rintro a rfl
  have he := eq_bot_iff.mpr (hc H le_rfl (fun x hx => H.smul_mem a hx))
  have hd := hh.2
  rw [he,finrank_bot,finrank_top] at hd; omega

omit [FiniteDimensional F V] [FiniteDimensional F U] in
theorem Extends.dual_zero (hs : Extends A j C) (ha : Avoids C a) {f : Dual F V}
    (hf : ∀ x, f (A x) = a * f x) [FiniteDimensional F U] : ∀ x, f (j x) = 0 := by
  intro x
  obtain ⟨y,rfl⟩ := (injective_iff_surjective.mp ha) x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply,map_sub,map_smul,← hs y,hf,smul_eq_mul,sub_self]

theorem vanish_hyper {f : Dual F V} (hh : Hyp H ⊤) (hle : H ≤ ker f) (hn : f ≠ 0) : H = ker f := by
  have hd := (hyp_kernel hn).2
  have hd' := hh.2
  exact eq_of_le_of_finrank_eq hle (by omega)
