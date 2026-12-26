module
public import Join
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A B C T P X R : End F V} {H W : Submodule F V} {n k : ℕ} {a s : F} {f : Dual F V}

def Covers (A : End F V) (n : ℕ) := ∀ T : End F V, NS T → Function.Injective T →
  det T = det A ^ n → Strong A n T

theorem NS.pair (h : NS A) : ∃ x : V, x ≠ 0 ∧ A x ∉ F ∙ x := by
  obtain ⟨x,hx⟩ := h.move
  refine ⟨x,by intro he; exact hx 0 (by simp [he]),?_⟩
  intro hm
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hm
  exact hx a (by simp [ha])

variable [FiniteDimensional F V]

theorem fit_two {x y z w : V} (hx : x ≠ 0) (hz : z ≠ 0) (hy : y ∉ F ∙ x) (hw : w ∉ F ∙ z) :
    ∃ E : End F V, Function.Injective E ∧ E x = z ∧ E y = w := by
  obtain ⟨e,he⟩ := send (F := F) hx hz
  have hm : w ∉ (F ∙ x).map (e : End F V) := by rwa [Submodule.map_span,Set.image_singleton,he]
  obtain ⟨D,hD,hD',hDy⟩ := extend_one (inj_unit e.isUnit) hy hm
  exact ⟨D,hD,(hD' _ (mem_span_singleton_self _)).trans he,hDy⟩

theorem factor_ns (ha : NS A) (ht : NS T) :
    ∃ R ∈ cl A, ∀ X : End F V, X * R = T → NS X := by
  obtain ⟨x,hx,hax⟩ := ha.pair
  obtain ⟨y,hy,hty⟩ := ht.pair
  obtain ⟨P,hp,h1,h2⟩ := fit_two hx hy hax (show T y + y ∉ F ∙ y from
    fun hh => hty (by simpa using (F ∙ y).sub_mem hh (mem_span_singleton_self _)))
  refine ⟨_,conjugated hp,?_⟩
  intro X he a ha
  have h : T y = a • (T y + y) := by
    have hp0 : (P * A * back P) y = T y + y := by
      rw [← h2,End.mul_apply,← h1,back_apply hp]; rfl
    calc
      _ = (X * (P * A * back P)) y := by rw [he]
      _ = _ := by rw [End.mul_apply,hp0,ha]; rfl
  by_cases ha1 : a = 1
  · rw [ha1,one_smul] at h; exact hy (by simpa using h.symm)
  apply hty
  apply ((F ∙ y).smul_mem_iff (sub_ne_zero.mpr (Ne.symm ha1))).mp
  rw [sub_smul,one_smul,sub_eq_iff_eq_add.mpr (show T y = a • y + a • T y by
    simpa [smul_add,add_comm] using h)]
  exact Submodule.smul_mem _ _ (mem_span_singleton_self _)

theorem Covers.step (h : Covers A n) (ha : NS A) (hi : Function.Injective A) : Covers A (n+1) := by
  intro T ht hit hd
  obtain ⟨R,hr,hns⟩ := factor_ns ha ht
  have hir := inj_sim hr hi
  have he : T * back R * R = T := by rw [mul_assoc,back_left hir,mul_one]
  have hd' : det (T * back R) = det A ^ n := by
    apply mul_right_cancel₀ (det_ne hir)
    rw [← detmul,he,hd,← det_sim hr,pow_succ]
  have h' := h _ (hns _ he) (hit.comp (back_inj hir)) hd'
  exact he ▸ h'.more hr

theorem Covers.grow (h : Covers A n) (ha : NS A) (hi : Function.Injective A) (hk : n ≤ k) : Covers A k := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih.step ha hi

theorem reg_cover (ha : Reg A) (hn : 2 < finrank F V) : Covers A (finrank F V) :=
  Covers.grow (n := 3) (fun _ => triple_cover ha hn) (reg_ns ha (by omega)) ha.1 hn

theorem long_noeig (ha : Function.Injective A) (hne : NoEig A) (hns : NS A)
    (hn : 6 ≤ finrank F V) : Covers A (finrank F V) := by
  obtain ⟨B,hB,hreg⟩ := pair_reg ha hne (by omega)
  have h : Covers A (2*3) := by
    intro T ht hit hd
    obtain ⟨l,hl⟩ := word_of_mem hB
    rw [pow_mul,← hl.det_eq] at hd
    exact strong_expand (triple_cover hreg (by omega) ht hit hd) hB
  exact h.grow hns ha hn

theorem dual_realize (D : End F (Dual F V)) (hi : Function.Injective D) :
    ∃ P : End F V, Function.Injective P ∧ ∀ (f : Dual F V) (x : V), f (P x) = D f x := by
  let e := Module.evalEquiv F V
  let P := e.symm.toLinearMap.comp (D.dualMap.comp e.toLinearMap)
  have he : Function.Injective P := e.symm.injective.comp
    ((dualMap_injective_iff.mpr (injective_iff_surjective.mp hi)).comp e.injective)
  refine ⟨P,he,?_⟩
  intro f x
  exact congrArg (fun z : Dual F (Dual F V) => z f) (e.apply_symm_apply (D.dualMap (e x)))

omit [FiniteDimensional F V] in
theorem dual_not_span (h : ¬ Stable A (ker f)) : A.dualMap f ∉ F ∙ f := by
  intro hm
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hm
  apply h
  intro x hx
  change (A.dualMap f) x = 0
  rw [← hc,LinearMap.smul_apply,show f x = 0 from hx,smul_zero]

theorem align (ha : NS A) (hf : f ≠ 0) (ht : ¬Stable T (ker f)) (hs : s ≠ 0) :
    ∃ R ∈ cl A, ∀ x, f (T x) = s * f (R x) := by
  obtain ⟨H,hH,hn⟩ := moving_hyp ha
  obtain ⟨g,hg,rfl⟩ := hH.dual
  obtain ⟨D,hd,h1,h2⟩ := fit_two hg hf (dual_not_span hn)
    (show s⁻¹ • T.dualMap f ∉ F ∙ f from fun h =>
      dual_not_span ht (((F ∙ f).smul_mem_iff (inv_ne_zero hs)).mp h))
  obtain ⟨P,hp,he⟩ := dual_realize D hd
  refine ⟨back P*A*P,similar (back_inj hp) (by intro; simp [apply_back hp]),?_⟩
  intro x
  have hq : f (back P (A (P x))) = g (A (P x)) := by
    simpa only [apply_back hp,h1] using (he g (back P (A (P x)))).symm
  have hy : g (A (P x)) = s⁻¹ * f (T x) := (he (A.dualMap g) x).trans
    (congrArg (fun q : Dual F V => q x) h2)
  rw [End.mul_apply,End.mul_apply,hq,hy,mul_inv_cancel_left₀ hs]

theorem align_ns (hn : 2 < finrank F V) (ha : NS A) (hi : Function.Injective A)
    (hf : f ≠ 0) (ht : ¬Stable T (ker f)) (hit : Function.Injective T) (hs : s ≠ 0) :
    ∃ R ∈ cl A, (∀ x, f (T x) = s * f (R x)) ∧
      ∀ b : F, ¬∀ x, f (R x) = 0 → T x = b • R x := by
  obtain ⟨R,hr,he⟩ := align ha hf ht hs
  have hir := inj_sim hr hi
  by_cases h0 : ∀ b : F, ¬∀ x, f (R x) = 0 → T x = b • R x
  · exact ⟨R,hr,he,h0⟩
  push Not at h0
  obtain ⟨b,hb⟩ := h0
  have hnR : ¬Stable R (ker f) := fun hh => ht (fun x hx => by
    change f (T x) = 0; rw [he,show f (R x) = 0 from hh x hx,mul_zero])
  have hm : ¬ker (f.comp R) ≤ ker f := by
    intro h
    have h1 : f.comp R ≠ 0 := by
      intro e
      exact hnR (fun x _ => show f.comp R x = 0 by rw [e]; rfl)
    exact hnR (fun x hx => (vanish_hyper (hyp_kernel h1) h hf).ge hx)
  obtain ⟨v,hv,hv'⟩ := IsConcreteLE.not_le_iff_exists.mp hm
  change f (R v) = 0 at hv
  change f v ≠ 0 at hv'
  obtain ⟨u,hu,hu',huz⟩ : ∃ u : V, f u = 0 ∧ f (R u) = 0 ∧ u ≠ 0 := by
    have h1 := (hyp_kernel hf).2
    have h2 : f.comp R ≠ 0 := by intro e; exact hnR (fun x _ => show f.comp R x = 0 by rw [e]; rfl)
    have h3 := (hyp_kernel h2).2
    rw [finrank_top] at h1 h3
    have hd := finrank_sup_add_finrank_inf_eq (ker f) (ker (f.comp R))
    have hl := (ker f ⊔ ker (f.comp R) : Submodule F V).finrank_le
    obtain ⟨u,hu,hu'⟩ := IsConcreteLE.not_le_iff_exists.mp (show ¬(ker f ⊓ ker (f.comp R)) ≤ ⊥ from
      fun he => by have := finrank_mono he; rw [finrank_bot] at this; omega)
    exact ⟨u,hu.1,hu.2,hu'⟩
  let D := transvection f u
  have hd : Function.Injective D := (LinearEquiv.transvection hu).injective
  let Y := D * R * back D
  have hy : IsConj A Y := IsConj.trans hr (conjugated hd)
  have hyd : ∀ x, Y (D x) = D (R x) := by intro x; simp [Y,back_apply hd]
  have hfe : ∀ x, f (D x) = f x := by intro x; simp [D,transvection.apply,hu]
  refine ⟨Y,hy,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := injective_iff_surjective.mp hd x
    rw [he,hyd,hfe]
    simp [D,transvection.apply,hu']
  · intro c hc
    have hb' := hb u hu'
    have hu0 : D u = u := by simp [D,transvection.apply,hu]
    have hru : D (R u) = R u := by simp [D,transvection.apply,hu']
    have hx := hc (D u) (by rw [hyd,hfe,hu'])
    rw [hyd,hru,hu0,hb'] at hx
    have hru0 : R u ≠ 0 := fun e => huz (hir (e.trans (map_zero _).symm))
    have heq : b = c := by
      by_contra hne
      exact (smul_ne_zero (sub_ne_zero.mpr hne) hru0) (by rw [sub_smul,hx,sub_self])
    have hyv := hc (D v) (by rw [hyd,hfe,hv])
    have hh : D (R v) = R v := by simp [D,transvection.apply,hv]
    rw [hyd,hh,← heq,← hb v hv] at hyv
    have hm' := hit hyv
    exact (smul_ne_zero hv' huz) (by simpa [D,transvection.apply] using hm')

theorem factor_hyp (hn : 2 < finrank F V) (ha : NS A) (hi : Function.Injective A)
    (ht : NS T) (hit : Function.Injective T) (hs : s ≠ 0) :
    ∃ R ∈ cl A, ∃ (X : End F V) (H : Submodule F V) (B : End F H), X * R = T ∧
      Hyp H ⊤ ∧ ¬Stable R H ∧ Extends X H.subtype B ∧ NS B ∧ det X = det B * s := by
  obtain ⟨H,hh,hns⟩ := moving_hyp ht
  obtain ⟨f,hf,rfl⟩ := hh.dual
  obtain ⟨R,hr,he,hns'⟩ := align_ns hn ha hi hf hns hit hs
  have hri := inj_sim hr hi
  let X := T * back R
  have heq : X * R = T := by rw [show X = _ from rfl,mul_assoc,back_left hri,mul_one]
  have hx : Function.Injective X := hit.comp (back_inj hri)
  have hfX : ∀ x, f (X x) = s * f x := by intro x; rw [End.mul_apply,he,apply_back hri]
  have hst : Stable X (ker f) := by
    intro x hx; change f (X x) = 0; rw [hfX,show f x = 0 from hx,mul_zero]
  let B := X.restrict hst
  refine ⟨R,hr,X,ker f,B,heq,hh,?_,ext_sub hst,?_,?_⟩
  · intro hh
    exact hns (fun x hx => by change f (T x) = 0; rw [he,show f (R x) = 0 from hh _ hx,mul_zero])
  · intro b hb
    apply hns' b
    intro x hx
    rw [← heq,End.mul_apply]
    exact congrArg (fun z : End F (ker f) => (z ⟨R x,hx⟩ : V)) hb
  · obtain ⟨v,_,hv⟩ := hh.out
    have hj := slot_sub hh
    obtain ⟨e,he⟩ := hj.coords (v := v) (by rwa [range_subtype])
    let y : ker f := ⟨X v - s • v,by simp [hfX]⟩
    rw [det_inter e (block_formula (ext_sub hst) (y := y) (a := s) (v := v)
      (sub_add_cancel (X v) (s • v)).symm he),det_block ((ext_sub hst).inj _ hx)]
    exact (ker f).subtype_injective
