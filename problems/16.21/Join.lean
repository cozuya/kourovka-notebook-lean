module
public import Words
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  {U : Type w} [AddCommGroup U] [Module F U]
variable {A B D P : End F V} {H L : Submodule F V} {C : End F U}

def Esc (A : End F V) (C : End F U) (i : U →ₗ[F] V) :=
  ∀ M : Submodule F U, (∀ x ∈ M, ∃ y ∈ M, A (i (C x)) = i y) → M ≤ ⊥

def NoEig (A : End F V) := ∀ a : F, Avoids A a

theorem NoEig.restricts {i : U →ₗ[F] V} (h : NoEig A) (hi : Function.Injective i)
    (he : Extends A i C) : NoEig C := by
  intro a
  apply avoids_iff.mpr
  intro x hx
  apply hi
  rw [map_zero]
  exact avoids_iff.mp (h a) _ (by rw [he x,hx,map_smul])

variable [FiniteDimensional F V]

theorem extend_inj {j : L →ₗ[F] V} (hi : Function.Injective j) :
    ∃ e : End F V, Function.Injective e ∧ ∀ x : L, e x = j x := by
  obtain ⟨e,he⟩ := exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective j hi)
  exact ⟨e.toLinearMap,e.injective,fun x => (he x).symm⟩

theorem back_apply (h : Function.Injective A) (x : V) : back A (A x) = x := by
  rw [← End.mul_apply,back_left h]; rfl

theorem apply_back (h : Function.Injective A) (x : V) : A (back A x) = x := by
  rw [← End.mul_apply,back_right h]; rfl

theorem conjugated (h : Function.Injective P) : IsConj A (P * A * back P) :=
  similar h (by intro x; simp [back_apply h])

theorem esc_restrict (hs : Stable A L) {j : L →ₗ[F] V} (he : Esc B (A.restrict hs) j)
    (hp : Function.Injective P) (hpj : ∀ x : L, P x = j x) :
    Clear (back P * B * P * A) L ⊥ := by
  intro M hm hst x hx
  suffices hh : M.comap L.subtype ≤ ⊥ by
    have hz := (mem_bot F).mp (hh (show (⟨x,hm hx⟩ : L) ∈ M.comap L.subtype from hx))
    exact (mem_bot F).mpr (congrArg Subtype.val hz)
  apply he
  intro y hy
  have ht := hst (y : V) hy
  refine ⟨⟨_,hm ht⟩,ht,?_⟩
  rw [← hpj,← hpj]
  simp [apply_back hp]
  rfl

theorem weave (ha : Function.Injective A) (hb : Function.Injective B) (hp : Function.Injective P)
    (hh : Hyp H ⊤) (hl : L ≤ H) (hs : Stable A L) (hc : Clear A H L)
    (he : Clear (back P * B * P * A) L ⊥) :
    ∃ E : End F V, Function.Injective E ∧ Clear (back E * B * E * A) H ⊥ := by
  let R := back P * B * P
  have hr : Function.Injective R := ((back_inj hp).comp hb).comp hp
  obtain ⟨D,hd,hfix,h1,h2⟩ := together (A := A) (B := R*A) hh hl ha (hr.comp ha)
  have hs' : Stable (A*D) L := by intro x hx; rw [End.mul_apply,hfix x hx]; exact hs x hx
  have hx : ∀ x ∈ L, A x = (A*D) x := fun x hx => by rw [End.mul_apply,hfix x hx]
  obtain ⟨Q,hq,_,hm,_,ho⟩ := match_slice ha (A := A) (B := A*D) (ha.comp hd) hh hh rfl
    le_top le_top hl hl hs hs' hx hc h1
  let E := P*Q
  have hi : Function.Injective E := hp.comp hq
  refine ⟨E,hi,?_⟩
  intro M hM hst x hx
  have hle : M.map Q ≤ H := (map_mono hM).trans hm.le
  have hst' : Stable (R*A*D) (M.map Q) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨_,hst z hz,?_⟩
    apply hp
    change E (back E (B (E (A z)))) = P (back P (B (P ((A * D) (Q z)))))
    rw [apply_back hi,apply_back hp,← ho z (hM hz)]; rfl
  have low := h2 _ hle hst'
  have hst'' : Stable (R*A) (M.map Q) := by
    intro z hz
    have := hst' z hz
    rwa [End.mul_apply,hfix z (low hz)] at this
  have h0 : Q x = 0 := he _ low hst'' (mem_map_of_mem hx)
  exact (mem_bot F).mpr (hq (h0.trans (map_zero _).symm))

omit [FiniteDimensional F V] in
theorem dim_range {i : U →ₗ[F] V} (hi : Function.Injective i) : finrank F i.range = finrank F U :=
  (LinearEquiv.ofInjective i hi).finrank_eq.symm

theorem slice_exists (hAi : Function.Injective A) (n : ℕ) (hn : n ≤ finrank F V) :
    ∃ H : Submodule F V, finrank F H = n ∧ (Stable A H ∨ Hyp (Cut A H) H) := by
  have aux : ∃ H : Submodule F V, finrank F H = n ∧
      ∃ y : V, H.map A ≤ H ⊔ F ∙ y := by
    induction n with
    | zero => exact ⟨⊥,by simp,0,by simp⟩
    | succ n ih =>
      obtain ⟨H,hH,y,hy⟩ := ih (by omega)
      have h : ∃ x : V, x ∉ H ∧ H.map A ≤ H ⊔ F ∙ x := by
        by_cases hh : y ∈ H
        · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hh)] at hy
          obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (show H < ⊤ from lt_top_iff_ne_top.mpr
            (by intro e; rw [e,finrank_top] at hH; omega))
          exact ⟨x,hx,hy.trans le_sup_left⟩
        · exact ⟨y,hh,hy⟩
      obtain ⟨x,hx,hx'⟩ := h
      refine ⟨H ⊔ F ∙ x,(finrank_sup_span_singleton hx).trans (by omega), A x,?_⟩
      rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton]
      exact sup_le_sup_right hx' _
  obtain ⟨H,hH,y,hy⟩ := aux
  refine ⟨H,hH,?_⟩
  by_cases hst : Stable A H
  · exact Or.inl hst
  have hn : y ∉ H := fun h => hst (stable_iff.mpr (by
    rwa [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)] at hy))
  exact Or.inr ((show Hyp H (H ⊔ F ∙ y) from ⟨le_sup_left,(finrank_sup_span_singleton hn).symm⟩).cut
    (by assumption) hy hst)

variable [FiniteDimensional F U]

omit [FiniteDimensional F V] in
theorem realize {j : U →ₗ[F] V} (ha : Function.Injective A) (hj : Function.Injective j)
    (H : Submodule F U) (he : ∀ x ∈ H, A (j x) ∈ j.range) :
    ∃ D : End F U, Function.Injective D ∧ ∀ x ∈ H, A (j x) = j (D x) := by
  let k := ((A.comp j).comp H.subtype).codRestrict j.range (fun x => he x x.property)
  let e := LinearEquiv.ofInjective j hj
  let p := e.symm.toLinearMap.comp k
  have hp : ∀ x : H, j (p x) = A (j x) := by
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply (k x))
  have hi : Function.Injective p := by
    intro x y hy
    apply Subtype.ext
    apply hj
    apply ha
    rw [← hp,← hp,hy]
  obtain ⟨D,hD,hD'⟩ := extend_inj hi
  exact ⟨D,hD,fun x hx => by rw [hD' ⟨x,hx⟩]; exact (hp ⟨x,hx⟩).symm⟩

omit [FiniteDimensional F V] in
theorem esc_cut {j : U →ₗ[F] V} (hj : Function.Injective j) (hC : Function.Injective C)
    (hcut : Hyp (Cut A (range j)) (range j)) (ha : Function.Injective A)
    (hn : NoEig A) (ih : ∀ (L : Submodule F U) (D : End F L), finrank F L < finrank F U →
      Function.Injective D → NoEig D → ∃ k : L →ₗ[F] U, Function.Injective k ∧ Esc C D k) :
    ∃ i : U →ₗ[F] V, Function.Injective i ∧ Esc A C i := by
  let H := (range j).comap (A.comp j)
  have hm : H.map j = Cut A (range j) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨mem_range_self j y,hy⟩
    · rintro ⟨⟨y,rfl⟩,hy⟩
      exact ⟨y,hy,rfl⟩
  have hh : Hyp H ⊤ := ⟨le_top, by
    have hd := hcut.2
    rw [← hm,dim_map hj,dim_range hj] at hd
    rw [finrank_top,hd]⟩
  obtain ⟨D,hd,hd'⟩ := realize ha hj H (fun _ hx => hx)
  obtain ⟨L,hl,hs,hcl⟩ := core_exists hh D
  have hn' : NoEig (D.restrict hs) := hn.restricts (hj.comp L.subtype_injective)
    (i := j.comp L.subtype) (fun x => hd' _ (hl x.property))
  have hdL := finrank_mono hl
  have hdim := hh.2
  rw [finrank_top] at hdim
  obtain ⟨k,hk,hke⟩ := ih L _ (by omega) ((ext_sub hs).inj L.subtype_injective hd) hn'
  obtain ⟨P,hp,hpj⟩ := extend_inj hk
  obtain ⟨E,hE,hesc⟩ := weave hd hC hp hh hl hs hcl (esc_restrict hs hke hp hpj)
  let J := (back E) * C
  have hi : Function.Injective J := (back_inj hE).comp hC
  refine ⟨j.comp (back E),hj.comp (back_inj hE),?_⟩
  intro M hM
  have h1 : M.map J ≤ H := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,_,hy⟩ := hM _ hx
    exact (show A (j (J x)) ∈ range j from ⟨_,hy.symm⟩)
  have h2 : Stable (back E * C * E * D) (M.map J) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hy'⟩ := hM _ hx
    have he := hj ((hd' (J x) (h1 (mem_map_of_mem hx))).symm.trans hy')
    change D (J x) = back E y at he
    refine ⟨y,hy,?_⟩
    change J y = J (E (D (J x)))
    rw [he,apply_back hE]
  intro x hx
  exact (mem_bot F).mpr (hi ((show J x = 0 from hesc _ h1 h2 (mem_map_of_mem hx)).trans (map_zero _).symm))

omit [FiniteDimensional F V] [FiniteDimensional F U] in
theorem tilt {j : U →ₗ[F] V} {f : Dual F U} {v : V}
    (hj : Function.Injective j) (hC : Function.Injective C) (hv : v ∉ range j)
    (hv' : ∀ a : F, A v - a • v ∉ range j) {D : End F U}
    (hd : Extends A j D) (hc : Clear (C * D) (ker f) ⊥) :
    ∃ i : U →ₗ[F] V, Function.Injective i ∧ Esc A C i := by
  let i := j + f.smulRight v
  have hzero : ∀ a : F, a • v ∈ range j → a = 0 := fun a ha => by_contradiction fun hn =>
    hv (((range j).smul_mem_iff hn).mp ha)
  have hi : Function.Injective i := by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    change j x + f x • v = 0 at hx
    have hz := hzero (f x) ((eq_neg_of_add_eq_zero_right hx).symm ▸ (range j).neg_mem (mem_range_self j x))
    exact (mem_bot F).mpr (hj (by simpa [hz] using hx))
  refine ⟨i,hi,?_⟩
  intro M hM
  have h1 : ∀ x ∈ M, f (C x) = 0 ∧ D (C x) ∈ M := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hM x hx
    change A (j (C x) + f (C x) • v) = j y + f y • v at he
    rw [map_add,map_smul,hd] at he
    have hm : f (C x) • A v - f y • v ∈ range j := by
      rw [eq_sub_of_add_eq' he,add_sub_right_comm,add_sub_cancel_right]
      exact (range j).sub_mem (mem_range_self _ _) (mem_range_self _ _)
    have hz : f (C x) = 0 := by
      by_contra hn
      apply hv' (f y / f (C x))
      apply ((range j).smul_mem_iff hn).mp
      rwa [smul_sub,smul_smul,mul_div_cancel₀ _ hn]
    rw [hz,zero_smul,zero_sub] at hm
    have hz' := hzero _ ((range j).neg_mem_iff.mp hm)
    rw [hz,hz',zero_smul,zero_smul,add_zero,add_zero] at he
    exact ⟨hz,hj he ▸ hy⟩
  have hle : M.map C ≤ ker f := by rintro _ ⟨x,hx,rfl⟩; exact (h1 x hx).1
  have hs : Stable (C*D) (M.map C) := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_map_of_mem (h1 x hx).2
  intro x hx
  exact (mem_bot F).mpr (hC ((show C x = 0 from hc _ hle hs (mem_map_of_mem hx)).trans (map_zero _).symm))

theorem join_ih (ha : Function.Injective A) (hn : NoEig A) (hb : Function.Injective B)
    (hd : 0 < finrank F V)
    (ih : ∀ (L : Submodule F V) (D : End F L), finrank F L < finrank F V →
      Function.Injective D → NoEig D → ∃ k : L →ₗ[F] V, Function.Injective k ∧ Esc B D k) :
    ∃ (E : End F V) (f : Dual F V), Function.Injective E ∧ f ≠ 0 ∧
      Clear (back E * B * E * A) (ker f) ⊥ := by
  obtain ⟨H,hh,_⟩ := extendHyp (U := (⊤ : Submodule F V)) (Z := ⊥) bot_le
    (by rwa [finrank_bot,finrank_top])
  obtain ⟨L,hl,hs,hc⟩ := core_exists hh A
  obtain ⟨j,hj,he⟩ := ih L (A.restrict hs) (finrank_lt_finrank_of_lt (hl.trans_lt hh.lt) |>.trans_eq
    (finrank_top _ _)) ((ext_sub hs).inj L.subtype_injective ha) (hn.restricts L.subtype_injective (ext_sub hs))
  obtain ⟨P,hp,hpj⟩ := extend_inj hj
  obtain ⟨E,hE,hc'⟩ := weave ha hb hp hh hl hs hc (esc_restrict hs he hp hpj)
  obtain ⟨f,hf,rfl⟩ := hh.dual
  exact ⟨E,f,hE,hf,hc'⟩

theorem Avoids.outside {a : F} (ha : Avoids A a) (hs : Stable A H) {x : V} (hx : x ∉ H) :
    A x - a • x ∉ H := by
  let P := A - a • (1 : End F V)
  have he : H.map P = H := eq_of_le_of_finrank_eq (stable_iff.mp (fun y hy =>
    H.sub_mem (hs _ hy) (H.smul_mem a hy))) (dim_map ha H)
  intro hz
  obtain ⟨y,hy,he'⟩ := (show P x ∈ H.map P by rw [he]; exact hz)
  exact hx (ha he' ▸ hy)

theorem esc_stable {j : U →ₗ[F] V} (hj : Function.Injective j) (hC : Function.Injective C)
    (hs : Stable A (range j)) (ha : Function.Injective A) (hn : NoEig A)
    (hd : finrank F U < finrank F V) (hpos : 0 < finrank F U)
    (ih : ∀ (L : Submodule F U) (D : End F L), finrank F L < finrank F U →
      Function.Injective D → NoEig D → ∃ k : L →ₗ[F] U, Function.Injective k ∧ Esc C D k) :
    ∃ i : U →ₗ[F] V, Function.Injective i ∧ Esc A C i := by
  obtain ⟨D,hi,h⟩ := realize ha hj ⊤ (fun x _ => hs _ (mem_range_self j x))
  have he : Extends A j D := fun x => h x mem_top
  obtain ⟨E,f,hE,_,hc⟩ := join_ih hi (hn.restricts hj he) hC hpos ih
  obtain ⟨v,_,hv⟩ := IsConcreteLE.exists_of_lt (show range j < ⊤ from lt_top_iff_ne_top.mpr (by
    intro e; rw [← dim_range hj,e,finrank_top] at hd; omega))
  have hi' : Function.Injective (back E * C * E) := ((back_inj hE).comp hC).comp hE
  obtain ⟨i,hii,hiE⟩ := tilt hj hi' hv (fun a => (hn a).outside hs hv) he hc
  refine ⟨i.comp (back E),hii.comp (back_inj hE),?_⟩
  intro M hM
  have hm : M.map (back E) ≤ ⊥ := by
    apply hiE
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hM _ hx
    exact ⟨_,mem_map_of_mem hy,by rw [End.mul_apply,apply_back hE]; exact he⟩
  intro x hx
  exact (mem_bot F).mpr (back_inj hE ((show back E x = 0 from hm (mem_map_of_mem hx)).trans (map_zero _).symm))

omit [FiniteDimensional F V] [FiniteDimensional F U] in
theorem escape {V U : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {A : End F V} {C : End F U}
    (ha : Function.Injective A) (hn : NoEig A) (hc : Function.Injective C) (hnc : NoEig C)
    (hd : finrank F U < finrank F V) :
    ∃ i : U →ₗ[F] V, Function.Injective i ∧ Esc A C i := by
  induction d : finrank F U using Nat.strong_induction_on generalizing V U with
  | h n ih =>
    obtain ⟨Y,hY,hcY⟩ := slice_exists ha _ hd.le
    let e := LinearEquiv.ofFinrankEq (R := F) U Y hY.symm
    let j := Y.subtype.comp e.toLinearMap
    have hj : Function.Injective j := Y.subtype_injective.comp e.injective
    have he : range j = Y := by
      rw [range_comp,range_eq_top.mpr e.surjective,Submodule.map_top,range_subtype]
    by_cases hp : 0 < finrank F U
    · have hf : ∀ (L : Submodule F U) (D : End F L), finrank F L < finrank F U →
          Function.Injective D → NoEig D → ∃ k : L →ₗ[F] U, Function.Injective k ∧ Esc C D k :=
        fun L D hl hi hne => ih _ (hl.trans_eq d) hc hnc hi hne hl rfl
      rw [← he] at hcY
      exact hcY.elim (fun hs => esc_stable hj hc hs ha hn hd hp hf) (fun hcut => esc_cut hj hc hcut ha hn hf)
    exact ⟨j,hj,fun M _ => (Submodule.finrank_eq_zero.mp (by have := M.finrank_le; omega)).le⟩

theorem pair_reg (ha : Function.Injective A) (hn : NoEig A) (hd : 0 < finrank F V) :
    ∃ X ∈ cl A ^ 2, Reg X := by
  obtain ⟨E,f,he,hf,hc⟩ := join_ih ha hn ha hd (fun _ _ hl hi hn' => escape ha hn hi hn' hl)
  have ht : IsConj A (back E * A * E) := similar (back_inj he) (by intro x; simp [apply_back he])
  rw [pow_two]
  exact ⟨_,Set.mul_mem_mul (show _ ∈ cl A from ht) (show A ∈ cl A from IsConj.refl A),
    (inj_sim ht ha).comp ha,_,hyp_kernel hf,hc⟩
