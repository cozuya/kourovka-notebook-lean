module
public import Pivot
@[expose] public section
noncomputable section
namespace KV
open Module LinearMap Submodule
open LinearMap (det)
open scoped Pointwise
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

def cl {M : Type*} [Monoid M] (x : M) := {y | IsConj x y}

theorem common {X : Type*} [AddCommGroup X] {g h : X →+ F}
    (hg : ∃ x, g x ≠ 0) (hh : ∃ x, h x ≠ 0) : ∃ x, g x ≠ 0 ∧ h x ≠ 0 := by
  obtain ⟨x,hx⟩ := hg
  obtain ⟨y,hy⟩ := hh
  by_cases a : h x = 0
  · by_cases b : g y = 0
    · exact ⟨x+y, by simpa [b], by simpa [a]⟩
    · exact ⟨y,b,hy⟩
  · exact ⟨x,hx,a⟩

variable [FiniteDimensional F V]

theorem send {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) : ∃ e : (End F V)ˣ, (e : End F V) u = v := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F hu
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one F hv
  obtain ⟨h,ha,hb⟩ := common (g := (Dual.eval F V u).toAddMonoidHom)
    (h := (Dual.eval F V v).toAddMonoidHom) ⟨f, show f u ≠ 0 by simp [hf]⟩
      ⟨g, show g v ≠ 0 by simp [hg]⟩
  change h u ≠ 0 at ha
  change h v ≠ 0 at hb
  let p := (h u)⁻¹ • h
  have pu : p u = 1 := by simp [p,ha]
  have pv : p v ≠ 0 := by simp [p,ha,hb]
  have e := unit_det (show det (transvection p (v-u)) ≠ 0 by
    rwa [transvection.det,map_sub,pu,add_sub_cancel])
  exact ⟨e.unit, by rw [e.unit_spec,transvection.apply,pu,one_smul,add_sub_cancel]⟩

theorem conj_dil {u v : V} {f g : Dual F V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f u = g v) : IsConj (transvection f u) (transvection g v) := by
  obtain ⟨e,he⟩ := send (F := F) hu hv
  let k := g.comp (e : End F V)
  have hk : k ≠ 0 := by
    intro h
    apply hg
    ext x
    have a : g ((e : End F V) ((↑e⁻¹ : End F V) x)) = 0 := by
      change k _ = 0; rw [h]; rfl
    rw [← End.mul_apply, Units.mul_inv] at a
    exact a
  obtain ⟨x,h1,h2⟩ := common (g := f.toAddMonoidHom) (h := k.toAddMonoidHom)
    (by by_contra! h; exact hf (LinearMap.ext h)) (by by_contra! h; exact hk (LinearMap.ext h))
  change f x ≠ 0 at h1
  change k x ≠ 0 at h2
  let z := (k x)⁻¹ • x
  have hz : k z = 1 := by simp [z,h2]
  have hz' : f z ≠ 0 := by simp [z,h1,h2]
  have ez := unit_det (show det (transvection (f-k) z) ≠ 0 by
    rwa [transvection.det,LinearMap.sub_apply,hz,add_sub_cancel])
  let p := (e : End F V) * ↑ez.unit
  have pu : p u = v := by
    simp [p,transvection.apply,k,he,hfg]
  have gp : ∀ x, g (p x) = f x := by
    intro t
    change k ((↑ez.unit : End F V) t) = _
    simp [transvection.apply,hz]
  refine ⟨e * ez.unit, show p * _ = _ * p from ?_⟩
  ext y
  simp [transvection.apply,pu,gp]

theorem dilation_mem {R A : End F V} {d : F} (ha : A ∈ Dilation d V) (hr : R ∈ Dilation d V)
    (hna : A ≠ 1) (hnr : R ≠ 1) : R ∈ cl A := by
  obtain ⟨f,u,hu,rfl⟩ := ha
  obtain ⟨g,v,hv,rfl⟩ := hr
  refine conj_dil ?_ ?_ ?_ ?_ (add_left_cancel (hu.trans hv.symm))
  · rintro rfl; exact hna (transvection.of_right_eq_zero f)
  · rintro rfl; exact hnr (transvection.of_right_eq_zero g)
  · rintro rfl; exact hna (transvection.of_left_eq_zero u)
  · rintro rfl; exact hnr (transvection.of_left_eq_zero v)

theorem split_trans {f : Dual F V} {u : V} (hn : 2 < finrank F V)
    (hu : u ≠ 0) (hf : f ≠ 0) (h : f u = 0) :
    transvection f u ∈ cl (transvection f u) * cl (transvection f u) := by
  have hdim : ¬ ker f ≤ F ∙ u := by
    intro he
    have h' := finrank_mono he
    rw [finrank_span_singleton hu] at h'
    have h1 := f.finrank_range_add_finrank_ker
    have h2 := (range f).finrank_le
    rw [finrank_self] at h2
    omega
  obtain ⟨v,hv,hv'⟩ := IsConcreteLE.not_le_iff_exists.mp hdim
  have h0 : f v = 0 := hv
  have h1 : v ≠ 0 := by rintro rfl; exact hv' (zero_mem _)
  have h2 : u - v ≠ 0 := by
    intro hh
    rw [sub_eq_zero] at hh
    exact hv' (hh ▸ mem_span_singleton_self u)
  refine Set.mem_mul.mpr ⟨transvection f v,conj_dil hu h1 hf hf (h.trans h0.symm),
    transvection f (u-v),conj_dil hu h2 hf hf (by simp [h,h0]),?_⟩
  change transvection f v ∘ₗ _ = _
  rw [transvection.comp_of_left_eq (show f (u-v) = 0 by simp [h,h0]),add_sub_cancel]

omit [FiniteDimensional F V] in
theorem conj_prod {M : Type*} [Monoid M] {a b : M} {k : ℕ} (h : b ∈ cl a ^ k)
    {c : M} (hbc : IsConj b c) : c ∈ cl a ^ k := by
  obtain ⟨e,he⟩ := hbc
  change (e : M) * b = c * (e : M) at he
  have h' : ∀ y ∈ cl a ^ k, (e : M) * y * ↑e⁻¹ ∈ cl a ^ k := by
    clear h he
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      intro y hy
      obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_mul.mp hy
      have hz' : (e : M) * z * ↑e⁻¹ ∈ cl a :=
        IsConj.trans hz ⟨e,by simp [SemiconjBy,mul_assoc]⟩
      simpa [mul_assoc] using Set.mul_mem_mul (ih x hx) hz'
  simpa [he,mul_assoc] using h' b h

omit [FiniteDimensional F V] in
theorem lengthen {M : Type*} [Monoid M] {a : M} (ha : a ∈ cl a * cl a) {k : ℕ} (hk : 0 < k) :
    cl a ^ k ⊆ cl a ^ (k+1) := by
  have hsub : cl a ⊆ cl a * cl a := by
    intro b hb
    rw [← pow_two] at ha ⊢
    exact conj_prod ha hb
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ, pow_succ, pow_succ, mul_assoc]
  exact Set.mul_subset_mul (Set.Subset.refl _) hsub

theorem exact_length {d : F} {A T : End F V} (hn : 2 < finrank F V)
    (ha : A ∈ Dilation d V) (ha1 : A ≠ 1) (k : ℕ) (h : T ∈ Dilation d V ^ k)
    (ht : T ≠ 1) : T ∈ cl A ^ k := by
  have ha' : d = 1 → A ∈ cl A * cl A := by
    rintro rfl
    obtain ⟨f,u,hfu,rfl⟩ := ha
    exact split_trans hn (by rintro rfl; exact ha1 (transvection.of_right_eq_zero f))
      (by rintro rfl; exact ha1 (transvection.of_left_eq_zero u)) (by simpa using hfu)
  have h1 : 1 ∈ Dilation d V → d = 1 := by
    rintro ⟨f,u,hfu,h0⟩
    rw [← transvection.det, ← h0] at hfu
    simpa using hfu.symm
  by_cases hd : d = 1
  · have hstep := ha' hd
    induction k generalizing T with
    | zero => simp_all
    | succ k ih =>
      rw [pow_succ] at h
      obtain ⟨X,hX,Y,hY,rfl⟩ := Set.mem_mul.mp h
      by_cases hx : X = 1
      · subst X
        rw [one_mul] at ht ⊢
        have hy := dilation_mem ha hY ha1 ht
        have hmon : ∀ j : ℕ, Y ∈ cl A ^ (j+1) := by
          intro j
          induction j with
          | zero => simpa using hy
          | succ j hj => exact lengthen hstep (by omega) hj
        exact hmon k
      by_cases hy : Y = 1
      · subst Y
        rw [mul_one]
        exact lengthen hstep (by by_contra! hn'; have := Nat.eq_zero_of_le_zero hn'; simp_all) (ih hX hx)
      rw [pow_succ]
      exact Set.mul_mem_mul (ih hX hx) (dilation_mem ha hY ha1 hy)
  · have hsub : Dilation d V ⊆ cl A := fun x hx =>
      dilation_mem ha hx ha1 (by rintro rfl; exact hd (h1 hx))
    suffices hh : Dilation d V ^ k ⊆ cl A ^ k from hh h
    clear h ht
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ]; exact Set.mul_subset_mul ih hsub

theorem dilation_cover {d : F} {A T : End F V} (hn : 2 < finrank F V)
    (ha : A ∈ Dilation d V) (ha1 : A ≠ 1) (hd : d ≠ 0) (ht : NS T)
    (hdet : det T = d ^ finrank F V) : T ∈ cl A ^ finrank F V := by
  refine exact_length hn ha ha1 _ ?_ (by simpa using ht 1)
  exact pivot_product hd _ (W := ⊥) (by simp) (by simp) (fun _ => ht.move) hdet

omit [FiniteDimensional F V] in
theorem scale_word {A T : End F V} {k : ℕ} (a : F) (h : T ∈ cl A ^ k) :
    a ^ k • T ∈ cl (a • A) ^ k := by
  induction k generalizing T with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨X,hX,Y,⟨e,he⟩,rfl⟩ := Set.mem_mul.mp h
    have hy : a • Y ∈ cl (a • A) := ⟨e,by
      unfold SemiconjBy at *; rw [mul_smul_comm, smul_mul_assoc, he]⟩
    rw [pow_succ, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact Set.mul_mem_mul (ih hX) hy

theorem scaled_cover {A T : End F V} (hn : 2 < finrank F V) (ha : NS A) (ht : NS T)
    (hdet : det T = det A ^ finrank F V) (hda : det A ≠ 0) {a : F} (ha0 : a ≠ 0)
    {f : Dual F V} {u : V} (hr : A = a • transvection f u) : T ∈ cl A ^ finrank F V := by
  let B := transvection f u
  let b := (a ^ finrank F V)⁻¹
  have hb : b ≠ 0 := inv_ne_zero (pow_ne_zero _ ha0)
  have hns : NS (b • T) := by
    intro c hc
    exact ht (b⁻¹ * c) (by rw [mul_smul, ← hc, inv_smul_smul₀ hb])
  have hd : det A = a ^ finrank F V * det B := by rw [hr, det_smul]
  have hd' : det (b • T) = det B ^ finrank F V := by
    rw [det_smul, hdet, ← mul_pow, hd, show b = _ from rfl, inv_mul_cancel_left₀ (pow_ne_zero _ ha0)]
  have hB : B ≠ 1 := fun he => ha a (hr.trans (congrArg (a • ·) he))
  have hB' : det B ≠ 0 := fun he => hda (by rw [hd,he,mul_zero])
  have hm := scale_word a (dilation_cover hn (A := B) ⟨f,u,(transvection.det f u).symm,rfl⟩
    hB hB' hns hd')
  rw [show a • B = A from hr.symm, show b = _ from rfl, smul_inv_smul₀ (pow_ne_zero _ ha0)] at hm
  exact hm

end KV
