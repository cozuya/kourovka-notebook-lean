module
public import Avoid
public import Dilation
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open scoped Pointwise
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A B T E : End F V} {H K W U U' : Submodule F V}

theorem map_agree (h : ∀ x ∈ W, A x = B x) : W.map A = W.map B := by
  ext y
  simp only [mem_map]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

theorem stable_iff : Stable A W ↔ W.map A ≤ W := by
  rw [map_le_iff_le_comap]; rfl

variable [FiniteDimensional F V]
theorem inj_unit (h : IsUnit T) : Function.Injective T := ker_eq_bot.mp ((isUnit_iff_ker_eq_bot _).mp h)

theorem as_unit (h : Function.Injective T) : IsUnit T := (isUnit_iff_ker_eq_bot _).mpr (ker_eq_bot.mpr h)

theorem similar (he : Function.Injective E) (h : ∀ x, E (A x) = B (E x)) : IsConj A B :=
  ⟨(as_unit he).unit, show E * A = B * E from LinearMap.ext h⟩

omit [FiniteDimensional F V] in
theorem commute_span {x : V} (h : ∀ y ∈ W, A y = B y) (hx : A x = B x) :
    ∀ y ∈ W ⊔ F ∙ x, A y = B y := by
  intro y hy
  obtain ⟨z,hz,t,ht,rfl⟩ := mem_sup.mp hy
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp ht
  simp [h z hz,hx]


theorem move_one {x y : V} (hx : x ∉ W) (hy : y ∉ W) :
    ∃ e : End F V, Function.Injective e ∧ (∀ z ∈ W, e z = z) ∧ e x = y := by
  obtain ⟨f,hf,hk⟩ := sep hx
  obtain ⟨g,hg,hl⟩ := sep hy
  have he : ∃ p : Dual F V, p x = 1 ∧ p y ≠ 0 ∧ W ≤ ker p := by
    by_cases h : f y = 0
    · by_cases h' : g x = 0
      · exact ⟨f+g,by simp [hf,h'],by simp [h,hg],fun z hz =>
          show (f+g) z = 0 by rw [LinearMap.add_apply,show f z = 0 from hk hz,show g z = 0 from hl hz,add_zero]⟩
      exact ⟨(g x)⁻¹ • g,by simp [h'],by simp [hg,h'],fun z hz => by simp [show g z = 0 from hl hz]⟩
    exact ⟨f,hf,h,hk⟩
  obtain ⟨p,hpx,hpy,hpw⟩ := he
  refine ⟨transvection p (y-x),inj_unit (unit_det ?_),?_,by simp [transvection.apply,hpx]⟩
  · rwa [transvection.det,map_sub,hpx,add_sub_cancel]
  · intro z hz; simp [transvection.apply,show p z = 0 from hpw hz]

theorem extend_one {x y : V} (he : Function.Injective E) (hx : x ∉ W) (hy : y ∉ W.map E) :
    ∃ D : End F V, Function.Injective D ∧ (∀ z ∈ W, D z = E z) ∧ D x = y := by
  have hx' : E x ∉ W.map E := by
    rintro ⟨z,hz,heq⟩; exact hx (he heq ▸ hz)
  obtain ⟨e,h1,h2,h3⟩ := move_one hx' hy
  exact ⟨e * E,h1.comp he,fun z hz => h2 _ (mem_map_of_mem hz),h3⟩

theorem Hyp.map_eq (h : Hyp H U) (h' : Hyp K U') (he : H.map E = K) {x : V} (hx : x ∈ U)
    (hx' : x ∉ H) (hy : E x ∈ U') (hy' : E x ∉ K) : U.map E = U' := by
  rw [← h.add hx hx',Submodule.map_sup,Submodule.map_span,Set.image_singleton,he,h'.add hy hy']

theorem match_slice (ha : Function.Injective A) (hb : Function.Injective B)
    (hh : Hyp H U) (hk : Hyp K U') (heq : finrank F H = finrank F K)
    (hau : H.map A ≤ U) (hbu : K.map B ≤ U') (hw : W ≤ H) (hw' : W ≤ K)
    (hs : Stable A W) (hs' : Stable B W) (hag : ∀ x ∈ W, A x = B x)
    (hc : Clear A H W) (hc' : Clear B K W) :
    ∃ E : End F V, Function.Injective E ∧ (∀ x ∈ W, E x = x) ∧ H.map E = K ∧
      U.map E = U' ∧ ∀ x ∈ H, E (A x) = B (E x) := by
  induction d : finrank F H using Nat.strong_induction_on generalizing H K U U' with
  | h _ ih =>
    by_cases h : W = H
    · have h' := eq_of_le_of_finrank_eq hw' (by rw [h,heq])
      subst H K
      obtain ⟨x,hx,hx'⟩ := hh.out
      obtain ⟨y,hy,hy'⟩ := hk.out
      obtain ⟨e,hi,hf,he⟩ := move_one hx' hy'
      have hm : W.map e = W := by rw [map_agree (B := LinearMap.id) hf,map_id]
      exact ⟨e,hi,hf,hm,hh.map_eq hk hm hx hx' (he.symm ▸ hy) (he.symm ▸ hy'),
        fun z hz => by rw [hf z hz,hf _ (hs z hz),hag z hz]⟩
    have h1 := hh.cut ha hau (fun hs0 => h (le_antisymm hw (hc H le_rfl hs0)))
    have h2 := hk.cut hb hbu (fun hs0 => h (eq_of_le_of_finrank_eq hw (by
      rw [heq, le_antisymm hw' (hc' K le_rfl hs0)])))
    have hv := h1.2; have hv' := h2.2
    obtain ⟨E,hi,hf,he,hm,ho⟩ := ih _ (by omega : finrank F (Cut A H) < _) h1 h2
      (by omega) (map_le_iff_le_comap.mpr inf_le_right) (map_le_iff_le_comap.mpr inf_le_right)
      (fun x hx => ⟨hw hx,hw (hs x hx)⟩) (fun x hx => ⟨hw' hx,hw' (hs' x hx)⟩)
      (fun L hl => hc L (hl.trans inf_le_left)) (fun L hl => hc' L (hl.trans inf_le_left)) rfl
    obtain ⟨x,hx,hx'⟩ := h1.out
    have hy : E x ∈ K := hm ▸ mem_map_of_mem hx
    have hy' : B (E x) ∉ K := by
      intro hmem
      have hmem' : E x ∈ (Cut A H).map E := he.symm ▸ (show E x ∈ Cut B K from ⟨hy,hmem⟩)
      obtain ⟨z,hz,hxz⟩ := hmem'
      exact hx' (hi hxz ▸ hz)
    have hax : A x ∉ H := fun e => hx' ⟨hx,e⟩
    obtain ⟨D,hD,hDH,hDx⟩ := extend_one hi hax (by rwa [hm] : B (E x) ∉ H.map E)
    have hmk := (map_agree hDH).trans hm
    refine ⟨D,hD,fun z hz => (hDH z (hw hz)).trans (hf z hz),hmk,
      hh.map_eq hk hmk (hau (mem_map_of_mem hx)) hax (hDx.symm ▸ hbu (mem_map_of_mem hy))
        (hDx.symm ▸ hy'),?_⟩
    rw [← h1.add hx hx']
    exact commute_span (A := D * A) (B := B * D)
      (fun z hz => by rw [End.mul_apply,End.mul_apply,hDH z hz.1,hDH (A z) hz.2,ho z hz])
      (by rw [End.mul_apply,End.mul_apply,hDH x hx,hDx])

def Reg (T : End F V) : Prop := Function.Injective T ∧ ∃ H, Hyp H ⊤ ∧ Clear T H ⊥

omit [FiniteDimensional F V] in
theorem stable_bot (T : End F V) : Stable T ⊥ := by intro x hx; simp_all

theorem Reg.fit (ha : Reg A) (hb : Function.Injective B) (hh : Hyp H ⊤) (hc : Clear B H ⊥) :
    ∃ D ∈ cl A, ∀ x ∈ H, D x = B x := by
  obtain ⟨hi,K,hK,hc'⟩ := ha
  obtain ⟨e,he,_,hm,_,ho⟩ := match_slice hi hb hK hh (by have := hK.2; have := hh.2; omega)
    le_top le_top bot_le bot_le (stable_bot A) (stable_bot B) (by simp) hc' hc
  let p := LinearEquiv.ofInjectiveEndo e he
  refine ⟨e * A * p.symm.toLinearMap,similar he (fun x => ?_),?_⟩
  · change _ = e (A (p.symm (p x)))
    rw [p.symm_apply_apply]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := (show x ∈ K.map e by rwa [hm])
  change e (A (p.symm (p z))) = _
  rw [p.symm_apply_apply,ho z hz]

omit [FiniteDimensional F V] in
theorem clear_shift (ha : Function.Injective A) (h : Clear (A * B) (H.map A) ⊥) :
    Clear (B * A) H ⊥ := by
  intro L hl hs x hx
  have hq : Stable (A * B) (L.map A) := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_map_of_mem (hs z hz)
  have ha0 : A x = 0 := h _ (map_mono hl) hq (mem_map_of_mem hx)
  exact (mem_bot F).mpr (ha (ha0.trans (map_zero _).symm))

theorem reg_change (ha : Reg A) (hb : Function.Injective B) (hh : Hyp H ⊤) :
    ∃ D ∈ cl A, Clear (D * B) H ⊥ := by
  have hh' : Hyp (H.map B) ⊤ := ⟨le_top,by rw [dim_map hb,hh.2]⟩
  obtain ⟨D,hd,_,h1,h2⟩ := together hh' bot_le (A := 1) (Function.injective_id) hb
  rw [one_mul] at h1
  obtain ⟨E,he,hE⟩ := ha.fit hd hh' h1
  refine ⟨E,he,clear_shift hb ?_⟩
  intro L hl hs
  apply h2 L hl
  intro x hx
  rw [End.mul_apply, ← hE x (hl hx)]
  exact hs x hx
