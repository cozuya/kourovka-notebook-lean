module
public import Mathlib

@[expose] public section
noncomputable section
namespace KV
open Module LinearMap Submodule
open scoped Pointwise
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

def NS (T : End F V) := ∀ a : F, T ≠ a • (1 : End F V)

def Moving (T : End F V) (W : Submodule F V) := ∃ v, ∀ a : F, T v - a • v ∉ W

theorem NS.move {T : End F V} (h : NS T) : Moving T ⊥ := by
  by_contra! h'
  unfold Moving at h'
  push Not at h'
  obtain ⟨a, ha⟩ := T.exists_eq_smul_id_of_forall_notLinearIndependent (by
    intro v hv
    obtain ⟨c, hc⟩ := h' v
    rw [mem_bot, sub_eq_zero] at hc
    rw [LinearIndependent.pair_iff] at hv
    simpa using (hv (-c) 1 (by simp [hc])).2)
  exact h a ha

theorem sep {W : Submodule F V} {v : V} (hv : v ∉ W) :
    ∃ f : Dual F V, f v = 1 ∧ W ≤ ker f := by
  obtain ⟨f,hf,h⟩ := exists_dual_map_eq_bot_of_notMem hv inferInstance
  refine ⟨(f v)⁻¹ • f, by simp [hf], fun x hx => ?_⟩
  have h0 : f x = 0 := (mem_bot F).mp (h ▸ mem_map_of_mem (f := f) hx)
  simp [h0]

theorem scalar_mod {W : Submodule F V} {T : End F V} (hw : W ≠ ⊤)
    (h : ¬ Moving T W) : ∃ a : F, ∀ v, T v - a • v ∈ W := by
  unfold Moving at h
  push Not at h
  obtain ⟨v,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hw)
  obtain ⟨f,hf,hW⟩ := sep hv.2
  obtain ⟨a,ha⟩ := h v
  have hh : ∀ x, f x ≠ 0 → T x - a • x ∈ W := by
    intro x hx
    obtain ⟨b,hb⟩ := h x
    by_cases he : b = a
    · rwa [he] at hb
    obtain ⟨c,hc⟩ := h (x - f x • v)
    have hz : f (T v - a • v) = 0 := hW ha
    have hz' : f (T x - b • x) = 0 := hW hb
    have hz'' : f (T (x - f x • v) - c • (x - f x • v)) = 0 := hW hc
    simp only [map_sub, map_smul, smul_eq_mul, hf, mul_one, sub_self, mul_zero, sub_zero,
      sub_eq_zero] at hz hz' hz''
    exact (he (mul_right_cancel₀ hx (by rw [← hz', hz'', hz, mul_comm]))).elim
  refine ⟨a, fun x => ?_⟩
  by_cases hx : f x ≠ 0
  · exact hh x hx
  have hq := W.sub_mem (hh (x + v) (by simp [not_ne_iff.mp hx,hf])) ha
  rw [map_add, smul_add, add_sub_add_comm, add_sub_cancel_right] at hq
  exact hq

variable [FiniteDimensional F V]
open LinearMap (det)
omit [FiniteDimensional F V] in

theorem detmul (A B : End F V) : LinearMap.det (A * B) = LinearMap.det A * LinearMap.det B := det_comp A B

theorem unit_det {T : End F V} (h : LinearMap.det T ≠ 0) : IsUnit T :=
  (isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr h)

theorem hyper_step {W : Submodule F V} {T : End F V} {v : V} (hv : v ∉ W)
    (hd : finrank F W + 1 = finrank F V) (ht : ∀ x ∈ W, T x = x) :
    ∃ f : Dual F V, T = transvection f (T v - v) := by
  obtain ⟨f,hf,h⟩ := sep hv
  have he : W ⊔ F ∙ v = ⊤ := eq_top_of_finrank_eq ((finrank_sup_span_singleton hv).trans hd)
  refine ⟨f, ?_⟩
  ext x
  obtain ⟨w,hw,y,hy,rfl⟩ := mem_sup.mp (show x ∈ W ⊔ F ∙ v by rw [he]; trivial)
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  have h0 : f w = 0 := h hw
  simp [transvection.apply, ht w hw, h0, hf, smul_sub, add_assoc]

omit [FiniteDimensional F V] in
theorem move_not_mem {T : End F V} {W : Submodule F V} {v : V}
    (ht : ∀ x ∈ W, T x = x) (h : ∀ a : F, T v - a • v ∉ W) : v ∉ W := by
  intro hv
  exact h 0 (by simpa [ht v hv] using hv)

theorem tilting {W : Submodule F V} {u : V} (hu : u ∉ W)
    (hd : finrank F W + 1 < finrank F V) {S : End F V} (hs : IsUnit S)
    (h : ¬Moving S W) :
    ∃ g : Dual F V, W ≤ ker g ∧ g u = 0 ∧ Moving (transvection g u * S) W := by
  have he : W ⊔ F ∙ u ≠ ⊤ := by
    intro he
    rw [← finrank_sup_span_singleton hu, he, finrank_top] at hd
    exact hd.false
  obtain ⟨g,hg,hgW⟩ := exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr he) inferInstance
  have hker : W ⊔ F ∙ u ≤ ker g := fun _ hx => (mem_bot F).mp (hgW ▸ mem_map_of_mem (f := g) hx)
  have hw : W ≠ ⊤ := fun he => hu (he.symm ▸ mem_top)
  have hu0 : g u = 0 := hker (mem_sup_right (mem_span_singleton_self u))
  have hW : W ≤ ker g := le_sup_left.trans hker
  refine ⟨g,hW,hu0,?_⟩
  obtain ⟨a,ha⟩ := scalar_mod hw h
  by_contra h'
  obtain ⟨b,hb⟩ := scalar_mod hw h'
  have hu1 : g (S u) = 0 := by
    have h0 : g (S u - a • u) = 0 := hW (ha u)
    simpa [hu0] using h0
  have hab : a = b := by
    have hh := W.sub_mem (hb u) (ha u)
    simp only [End.mul_apply, transvection.apply, hu1, zero_smul, add_zero, sub_sub_sub_cancel_left,
      ← sub_smul] at hh
    by_contra hne
    exact hu ((W.smul_mem_iff (sub_ne_zero.mpr hne)).mp hh)
  subst b
  apply hg
  ext x
  let y := (↑hs.unit⁻¹ : End F V) x
  have hy : S y = x := by change (S * _) x = x; rw [hs.mul_val_inv]; rfl
  have hh := W.sub_mem (hb y) (ha y)
  rw [End.mul_apply, transvection.apply, hy, sub_sub_sub_cancel_right, add_sub_cancel_left] at hh
  by_contra hne
  exact hu ((W.smul_mem_iff (show g x ≠ 0 from hne)).mp hh)

omit [FiniteDimensional F V] in
theorem pivot_form {W : Submodule F V} {u v : V} (hv : v ∉ W)
    (hu : u ∉ W ⊔ F ∙ v) (d : F) : ∃ f : Dual F V, W ≤ ker f ∧ f v = 1 ∧ f u = d - 1 := by
  obtain ⟨f,hf,h⟩ := sep hv
  obtain ⟨g,hg,k⟩ := sep hu
  have gv : g v = 0 := k (mem_sup_right (mem_span_singleton_self v))
  refine ⟨f + (d - 1 - f u) • g, ?_, by simp [hf,gv], by simp [hg]⟩
  intro x hx
  have a : f x = 0 := h hx
  have b : g x = 0 := k (mem_sup_left hx)
  simp [a,b]

def Dilation (d : F) (V : Type v) [AddCommGroup V] [Module F V] : Set (End F V) :=
  {A | ∃ (f : Dual F V) (u : V), 1 + f u = d ∧ A = transvection f u}

theorem strip {W : Submodule F V} {T : End F V} {d : F} (hd : d ≠ 0)
    (ht : ∀ x ∈ W, T x = x) (h : Moving T W)
    (_hw : finrank F W + 1 < finrank F V) (htd : det T ≠ 0) :
    ∃ (R S : End F V) (L : Submodule F V), R ∈ Dilation d V ∧ R * S = T ∧
      finrank F L = finrank F W + 1 ∧ (∀ x ∈ L, S x = x) ∧
      (finrank F L + 1 < finrank F V → Moving S L) := by
  obtain ⟨v,hv⟩ := h
  let u := T v - v
  let L := W ⊔ F ∙ v
  have hv0 := move_not_mem ht hv
  have hl : finrank F L = finrank F W + 1 := finrank_sup_span_singleton hv0
  have hu : u ∉ L := by
    intro h'
    obtain ⟨w,h1,z,h2,h3⟩ := mem_sup.mp h'
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp h2
    apply hv (a + 1)
    convert h1 using 1
    dsimp [u] at h3
    rw [add_smul, one_smul]
    rw [add_comm, ← sub_sub, ← h3, add_sub_cancel_right]
  obtain ⟨f,hf,hv1,hu1⟩ := pivot_form hv0 hu d
  let R := transvection f u
  have hr : det R = d := by simp [R,transvection.det,hu1]
  have hr' := unit_det (hr ▸ hd : det R ≠ 0)
  let S : End F V := ↑hr'.unit⁻¹ * T
  have hrs : R * S = T := by rw [show S = _ from rfl, ← mul_assoc, hr'.mul_val_inv, one_mul]
  have hs : IsUnit S := (hr'.unit⁻¹).isUnit.mul (unit_det htd)
  have hfix : ∀ x ∈ L, S x = x := by
    intro x hx
    have hh : R x = T x := by
      obtain ⟨w,h1,z,h2,rfl⟩ := mem_sup.mp hx
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp h2
      have hf0 : f w = 0 := hf h1
      simp [R,transvection.apply,hf0,hv1,ht w h1,u,smul_sub,add_assoc]
    change ((↑hr'.unit⁻¹ : End F V) (T x)) = x
    rw [← hh, ← End.mul_apply, hr'.val_inv_mul]; rfl
  by_cases hb : finrank F L + 1 < finrank F V ∧ ¬Moving S L
  · obtain ⟨g,hg,hgu,hgs⟩ := tilting hu hb.1 hs hb.2
    refine ⟨transvection (f - d • g) u, transvection g u * S, L,
      ⟨_,_,by simp [hu1,hgu],rfl⟩, ?_, hl, ?_, fun _ => hgs⟩
    · rw [← mul_assoc, ← hrs]
      congr 1
      ext x
      simp [R,transvection.apply,hgu,hu1,smul_eq_mul]
      module
    · intro x hx
      have hx0 : g x = 0 := hg hx
      simp [transvection.apply,hfix x hx,hx0]
  · exact ⟨R,S,L,⟨f,u,by rw [hu1]; abel,rfl⟩,hrs,hl,hfix,
      fun h' => by_contradiction fun hn => hb ⟨h',hn⟩⟩

theorem pivot_product {d : F} (hd : d ≠ 0) (k : ℕ) {W : Submodule F V} {T : End F V}
    (hk : finrank F W + k = finrank F V) (ht : ∀ x ∈ W, T x = x)
    (h : 1 < k → Moving T W) (htd : det T = d ^ k) : T ∈ Dilation d V ^ k := by
  induction k generalizing W T with
  | zero =>
    have hw : W = ⊤ := eq_top_of_finrank_eq hk
    have : T = 1 := by ext x; exact ht x (by rw [hw]; trivial)
    simp [this]
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      obtain ⟨v,_,hv⟩ := IsConcreteLE.exists_of_lt (show W < ⊤ from lt_top_iff_ne_top.mpr (by
        intro e; rw [e,finrank_top] at hk; omega))
      obtain ⟨f,hf⟩ := hyper_step hv hk ht
      rw [pow_one] at htd ⊢
      rw [hf, transvection.det] at htd
      exact ⟨f,_,htd,hf⟩
    obtain ⟨R,S,L,hr,hrs,hl,hfix,hmove⟩ := strip hd ht (h (by omega)) (by omega)
      (by rw [htd]; exact pow_ne_zero _ hd)
    have hr' : det R = d := by
      obtain ⟨f,u,hfu,rfl⟩ := hr
      rwa [transvection.det]
    rw [← hrs, detmul, hr', pow_succ'] at htd
    rw [← hrs, pow_succ']
    exact Set.mul_mem_mul hr (ih (by omega) hfix (fun _ => hmove (by omega)) (mul_left_cancel₀ hd htd))

end KV
