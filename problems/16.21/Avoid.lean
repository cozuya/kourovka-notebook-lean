module
public import Levels
public import Count
@[expose] public section
noncomputable section
namespace KV
open Module LinearMap Submodule Filter
open scoped Pointwise Classical
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {f : Dual F V} {T A B : End F V} {H W : Submodule F V} {k : ℕ} {x : V}

def PF (a : F → F) := ∃ p : Polynomial F, ∀ t, p.eval t = a t

theorem PF.add {a b : F → F} (ha : PF a) (hb : PF b) : PF fun t => a t + b t := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p+q,fun t => by simp [hp,hq]⟩

theorem PF.sub {a b : F → F} (ha : PF a) (hb : PF b) : PF fun t => a t - b t := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p-q,fun t => by simp [hp,hq]⟩

theorem PF.mul {a b : F → F} (ha : PF a) (hb : PF b) : PF fun t => a t * b t := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p*q,fun t => by simp [hp,hq]⟩

theorem PF.ne {a : F → F} (ha : PF a) (h : a 0 ≠ 0) : ∀ᶠ t in cofinite, a t ≠ 0 := by
  obtain ⟨p,hp⟩ := ha
  simp_rw [← hp]
  exact Polynomial.eventually_eval_ne_zero_cofinite (by rintro rfl; simp [← hp] at h)

def PV (x : F → V) := ∀ g : Dual F V, PF fun t => g (x t)

variable {R : F → End F V}

def PE (R : F → End F V) := ∀ x : F → V, PV (F := F) x → PV (F := F) (fun t => R t (x t))

theorem PE.iter (hr : PE R) (n : ℕ) {v : F → V} (hv : PV (F := F) v) (g : Dual F V) :
    PF (fun t => g (((R t)^n) (v t))) := by
  induction n generalizing g with
  | zero => exact hv g
  | succ n ih => simp_rw [pow_succ', End.mul_apply]; exact hr _ ih g

theorem PE.adapt (hr : PE R) {x : V} (hx : x ∈ Lev f (R 0) k) (hk : Tall f (R 0) k) :
    ∃ v : F → V, PV (F := F) v ∧ v 0 = x ∧ ∀ t, v t ∈ Lev f (R t) k := by
  induction k generalizing x with
  | zero => exact ⟨fun _ => x, fun g => ⟨Polynomial.C (g x),by simp⟩,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,hny⟩ := hk.prev
    obtain ⟨v,hv,hv0,hvp⟩ := ih (lev_succ_iff.mp hx).1 hk.prev
    obtain ⟨w,hw,hw0,hwp⟩ := ih hy hk.prev
    let a := fun t => f ((R t ^ k) (v t))
    let b := fun t => f ((R t ^ k) (w t))
    have h1 : a 0 = 0 := by simpa [a,hv0] using (lev_succ_iff.mp hx).2
    have h2 : b 0 ≠ 0 := by simpa [b,hw0]
    refine ⟨fun t => (b 0)⁻¹ • (b t • v t - a t • w t), ?_, by simp [h1,hv0,inv_smul_smul₀ h2],?_⟩
    · intro g
      have hc : PF (fun _ : F => (b 0)⁻¹) := ⟨Polynomial.C ((b 0)⁻¹),by simp⟩
      simp only [map_smul,map_sub,smul_eq_mul]
      exact hc.mul (((hr.iter k hw f).mul (hv g)).sub ((hr.iter k hv f).mul (hw g)))
    · intro t
      refine lev_succ_iff.mpr ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (hvp t)) (Submodule.smul_mem _ _ (hwp t))),?_⟩
      simp [a,b,mul_comm]

theorem PE.tall (hr : PE R) (hk : Tall f (R 0) k) : ∀ᶠ t in cofinite, Tall f (R t) k := by
  obtain ⟨x,hx,hx'⟩ := hk
  obtain ⟨v,hv,hv0,hvp⟩ := hr.adapt hx ⟨x,hx,hx'⟩
  filter_upwards [(hr.iter k hv f).ne (by simpa [hv0])] with t ht
  exact ⟨v t,hvp t,ht⟩

theorem pe_shear (C : End F V) (g : Dual F V) (v : V) :
    PE (fun t : F => C * transvection (t • g) v) := by
  intro x hx l
  have hp : PF (fun t : F => t) := ⟨Polynomial.X,by simp⟩
  have hc : PF (fun _ : F => l (C v)) := ⟨Polynomial.C (l (C v)),by simp⟩
  simp only [End.mul_apply,transvection.apply,map_add,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact (hx (l.comp C)).add ((hp.mul (hx g)).mul hc)

theorem tall_more (ha : Function.Injective A) [FiniteDimensional F V]
    (h : ¬Clear A (ker f) W) (hk : Tall f A k)  :
    ∃ (g : Dual F V) (v : V), W ≤ ker g ∧ ∀ t : F, t ≠ 0 → Tall f (A * transvection (t • g) v) (k+1) := by
  unfold Clear at h
  push Not at h
  obtain ⟨L,hL,hl,hn⟩ := h
  obtain ⟨z,hz,hz'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  obtain ⟨g,hg,hgw⟩ := sep hz'
  obtain ⟨x,hx,hx'⟩ := hk
  obtain ⟨v,hv⟩ := (injective_iff_surjective.mp ha) x
  refine ⟨g,v,hgw,?_⟩
  intro t ht
  let C := A * transvection (t • g) v
  have he : ∀ i ≤ k, ∀ y, f ((C ^ i) y) = f ((A ^ i) y) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      intro y
      rw [pow_succ,End.mul_apply,ih (by omega),pow_succ,End.mul_apply (A ^ i) A]
      have hc : C y = A y + (t • g) y • x := by simp [C,transvection.apply,hv]
      rw [hc,map_add,map_smul,map_add,map_smul,hx i (by omega),smul_zero,add_zero]
  have h0 : f ((A ^ (k+1)) z) = 0 := hL (hl.iter hz _)
  refine ⟨z,?_,?_⟩
  · intro i hi
    rw [he i (by omega)]
    exact hL (hl.iter hz _)
  · rw [pow_succ,End.mul_apply] at h0 ⊢
    rw [he k le_rfl]
    simp [transvection.apply,hv,h0,hg,ht,hx']

variable [FiniteDimensional F V]

theorem increase [Infinite F] {k l : ℕ} (ha : Function.Injective A)
    (h : ¬Clear A (ker f) W) (hk : Tall f A k) (hl : Tall f B l) :
    ∃ D : End F V, Function.Injective D ∧ (∀ x ∈ W, D x = x) ∧
      Tall f (A * D) (k+1) ∧ Tall f (B * D) l := by
  obtain ⟨g,v,hg,hstep⟩ := tall_more ha h hk
  have hb : ∀ᶠ t : F in cofinite, Tall f (B * transvection (t • g) v) l :=
    (pe_shear B g v).tall (by simpa)
  have hp : PF fun t : F => 1 + t * g v :=
    ⟨1 + Polynomial.X * Polynomial.C (g v),by simp; exact fun t => mul_comm _ t⟩
  have hh := (hb.and (hp.ne (by simp))).and (show ∀ᶠ t : F in cofinite, t ≠ 0 from
    by rw [eventually_cofinite]; simp)
  obtain ⟨t,⟨ht,ht'⟩,h0⟩ := hh.exists
  have hd := unit_det (show LinearMap.det (transvection (t • g) v) ≠ 0 by
    simpa [transvection.det] using ht')
  refine ⟨_,ker_eq_bot.mp ((isUnit_iff_ker_eq_bot _).mp hd),?_,hstep t h0,ht⟩
  intro x hx
  have : g x = 0 := hg hx
  simp [transvection.apply,this]

theorem together_inf [Infinite F] (hf : f ≠ 0) (W : Submodule F V)
    (ha : Function.Injective A) (hb : Function.Injective B) :
    ∃ D : End F V, Function.Injective D ∧ (∀ x ∈ W, D x = x) ∧
      Clear (A * D) (ker f) W ∧ Clear (B * D) (ker f) W := by
  suffices aux : ∀ k l : ℕ, Tall f A k → Tall f B l → ∃ D : End F V, Function.Injective D ∧
      (∀ x ∈ W, D x = x) ∧ Clear (A * D) (ker f) W ∧ Clear (B * D) (ker f) W from
    aux _ _ (tall_zero hf) (tall_zero hf)
  intro k l hk hl
  induction d : 2 * finrank F V - (k+l) using Nat.strong_induction_on generalizing A B k l with
  | h _ ih =>
    have := hk.lt; have := hl.lt
    by_cases h1 : Clear A (ker f) W
    · by_cases h2 : Clear B (ker f) W
      · exact ⟨1,Function.injective_id,fun _ _ => rfl,by simpa using And.intro h1 h2⟩
      obtain ⟨D,hd,hw,hb',ha'⟩ := increase hb h2 hl hk
      obtain ⟨E,he,hew,hc,hc'⟩ := ih _ (by omega : 2 * finrank F V - (k+(l+1)) < _)
        (A := A * D) (B := B * D) (ha.comp hd) (hb.comp hd) k (l+1) ha' hb' rfl
      exact ⟨D*E,hd.comp he, fun x hx => by simp [hew x hx,hw x hx], by rwa [← mul_assoc],by rwa [← mul_assoc]⟩
    obtain ⟨D,hd,hw,ha',hb'⟩ := increase ha h1 hk hl
    obtain ⟨E,he,hew,hc,hc'⟩ := ih _ (by omega : 2 * finrank F V - (k+1+l) < _)
      (A := A * D) (B := B * D) (ha.comp hd) (hb.comp hd) (k+1) l ha' hb' rfl
    exact ⟨D*E,hd.comp he, fun x hx => by simp [hew x hx,hw x hx], by rwa [← mul_assoc],by rwa [← mul_assoc]⟩

def options [Finite F] (W : Submodule F V) : Finset (End F V) := by
  letI := Module.finite_of_finite F (M := V)
  letI := Module.finite_of_finite F (M := End F V)
  letI := Fintype.ofFinite (End F V)
  exact Finset.univ.filter fun D : End F V => Function.Injective D ∧ ∀ x ∈ W, D x = x

theorem options_iff [Finite F] {D : End F V} : D ∈ options W ↔ Function.Injective D ∧ ∀ x ∈ W, D x = x := by
  simp [options]

theorem count_good [Finite F] (h : Hyp H ⊤) (hw : W ≤ H) (ha : Function.Injective A) :
    (options W).card < 2 * ((options W).filter fun D => Clear (A * D) H W).card := by
  let X : End F V → End F V := fun D => A * D
  let s := options W
  have hne : 1 ∈ s := options_iff.mpr ⟨Function.injective_id, fun _ _ => rfl⟩
  have hs : Spread s X W H ⊤ := by
    refine ⟨hw,fun _ _ => le_top,fun i hi => ha.comp (options_iff.mp hi).1,?_,?_⟩
    · intro i hi j hj x hx
      simp [X,(options_iff.mp hi).2 x hx,(options_iff.mp hj).2 x hx]
    intro i hi f v _ hv hf
    let e := LinearEquiv.ofInjectiveEndo A ha
    let p : End F V → End F V := fun D => e.symm.toLinearMap * transvection f v * X D
    have happ : ∀ D x, X (p D) x = transvection f v (X D x) :=
      fun D x => e.apply_symm_apply _
    refine ⟨p,?_,?_⟩
    · intro j _ l _ hje
      ext x
      apply ha
      apply (LinearEquiv.transvection hv).injective
      change transvection f v (X j x) = transvection f v (X l x)
      rw [← happ,hje,happ]
    · intro j hj
      refine ⟨options_iff.mpr ⟨e.symm.injective.comp
        ((LinearEquiv.transvection hv).injective.comp (ha.comp (options_iff.mp hj).1)),?_⟩,
        fun x _ => happ j x⟩
      intro x hx
      apply ha
      change X (p j) x = _
      have hx0 : f (X i x) = 0 := hf (mem_map_of_mem hx)
      simp [X,(options_iff.mp hi).2 x hx] at hx0
      rw [happ]
      simp [X,(options_iff.mp hj).2 x hx,transvection.apply,hx0]
  let k := finrank F H - finrank F W
  have hc := hs.count h k (by have := finrank_mono hw; unfold k; omega)
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨_,hne⟩
  let a := (s.filter fun i => Clear (X i) H W).card
  have hh : 0 < 2^k * s.card := by positivity
  have hg : 0 < a := Nat.pos_of_ne_zero (by
    intro he
    change 2^k * s.card ≤ _ * a at hc
    simp [he] at hc
    exact (not_le_of_gt hh) (by simpa using hc))
  change s.card < 2 * a
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ k)
  rw [← mul_assoc, ← pow_succ]
  exact lt_of_le_of_lt hc (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) hg)

theorem together (h : Hyp H ⊤) (hw : W ≤ H) (ha : Function.Injective A) (hb : Function.Injective B) :
    ∃ D : End F V, Function.Injective D ∧ (∀ x ∈ W, D x = x) ∧
      Clear (A * D) H W ∧ Clear (B * D) H W := by
  rcases finite_or_infinite F with hF|hF
  · let s := (options W).filter fun D => Clear (A * D) H W
    let t := (options W).filter fun D => Clear (B * D) H W
    have hst : (s ∪ t).card ≤ (options W).card := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hs : (options W).card < 2 * s.card := count_good h hw ha
    have ht : (options W).card < 2 * t.card := count_good h hw hb
    have := Finset.card_union_add_card_inter s t
    obtain ⟨D,hD⟩ := Finset.card_pos.mp (show 0 < (s ∩ t).card by omega)
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hD
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp h1
    exact ⟨D,(options_iff.mp hi).1,(options_iff.mp hi).2,hj,(Finset.mem_filter.mp h2).2⟩
  · obtain ⟨f,hf,rfl⟩ := h.dual
    exact together_inf hf W ha hb
