module
public import Layers

@[expose] public section
namespace Kourovka20112.Big
universe u
open Subgroup

def noT : Subgroup Big.{u} where
  carrier := {x | x.t = 0}
  one_mem' := rfl
  mul_mem' := by intro x y h k; change (x*y).t = 0; rw [mul_t,h,k,mul_zero,add_zero]
  inv_mem' := by intro x h; change (x⁻¹).t = 0; rw [inv_t,h,mul_zero,neg_zero]

lemma tPow (x : Big.{u}) (h : x.a = 0) (n : ℕ) : (x^n).t = n * x.t ∧ (x^n).a = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, h, ih, add_mul]

lemma phi_t (x : Big.{u}) (hx : x ∈ frattini _) : x.t = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_contra h
  let H := noT ⊔ frattini Big.{u}
  have le : noT ≤ H := le_sup_left
  let w := x * five (-x.a)
  have hw : w ∈ H := H.mul_mem ((show frattini Big.{u} ≤ H from le_sup_right) hx) (le (show five (-x.a) ∈ noT.{u} from rfl))
  have ha : w.a = 0 := by simp [w,five]
  have ht : w.t = x.t := by simp [w,five]
  have ht' : H = ⊤ := by
    apply top_le_iff.mp
    intro y _
    let m := (y.t / x.t).val
    have he : (w^m).t = y.t := by
      rw [(tPow w ha m).1,ht,show (m : K) = y.t/x.t from ZMod.natCast_zmod_val _,div_mul_cancel₀ _ h]
    have hk : (w^m)⁻¹ * y ∈ noT := by
      change ((w^m)⁻¹ * y).t = 0
      simp [he]
    simpa using H.mul_mem (H.pow_mem hw m) (le hk)
  have hh : noT = (⊤ : Subgroup Big.{u}) := frattini_nongenerating ht'
  exact h (show x ∈ noT from hh.symm ▸ mem_top _)

def noV : Subgroup Big.{u} where
  carrier := {x | ∀ i, x.v i = 0}
  one_mem' := fun _ => rfl
  mul_mem' := by rintro x y h k i; change (x*y).v i = 0; rw [mul_v,h,k,add_zero]
  inv_mem' := by rintro x h i; change (x⁻¹).v i = 0; rw [inv_v,h,neg_zero]

/-- Translations visible in the vector projection of a subgroup. -/
def HasVec (H : Subgroup Big.{u}) (v : I → K) : Prop :=
  ∃ x ∈ H, x.s = 1 ∧ ∀ i, x.v i = v i

variable {H : Subgroup Big.{u}} {v w : I → K}

lemma HasVec.add (hv : HasVec H v) (hw : HasVec H w) : HasVec H (fun i => v i + w i) := by
  obtain ⟨x,hx,h,k⟩ := hv
  obtain ⟨y,hy,h',k'⟩ := hw
  exact ⟨x*y,H.mul_mem hx hy,by simp [h,h'],fun i => by simp [h,k,k']⟩

lemma HasVec.sub (hv : HasVec H v) (hw : HasVec H w) : HasVec H (fun i => v i - w i) := by
  obtain ⟨x,hx,h,k⟩ := hv
  obtain ⟨y,hy,h',k'⟩ := hw
  exact ⟨x*y⁻¹,H.mul_mem hx (H.inv_mem hy),by simp [h,h'],fun i => by simp [h,h',k,k',sub_eq_add_neg]⟩

lemma HasVec.mul (hv : HasVec H v) (a : K) : HasVec H (fun i => a * v i) := by
  have hm : ∀ m : ℕ, HasVec H (fun i => (m : K) * v i) := by
    intro m
    induction m with
    | zero => exact ⟨1,H.one_mem,rfl,fun i => by simp⟩
    | succ m ih => simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add hv
  simpa using hm a.val

lemma HasVec.swap (hv : HasVec H v) (h : noV ≤ H) (a b : I) :
    HasVec H (fun i => v (Equiv.swap a b i)) := by
  let s := Equiv.swap a b
  obtain ⟨x,hx,h',k⟩ := hv
  have hp : perm s ∈ H := h (show perm s ∈ noV.{u} from fun _ => rfl)
  exact ⟨perm s * x * (perm s)⁻¹,H.mul_mem (H.mul_mem hp hx) (H.inv_mem hp),
    by simp [perm,h'],fun i => by simp [perm,k,s]⟩

def diff (j : I) (c : K) (i : I) := (if i = j then c else 0) - (if i = 3 then c else 0)

/-- Subtracting a transposed vector gives a nonzero multiple of a difference
of coordinate vectors. Permuting and rescaling gives any required difference. -/
lemma vec_diff (hv : HasVec H v) (h : noV ≤ H) {j : I} (hj : v j ≠ v 3)
    (k : I) (hk : k ≠ 3) (c : K) : HasVec H (diff k c) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hj' : j ≠ 3 := by rintro rfl; contradiction
  have he : (fun i => v i - v (Equiv.swap j 3 i)) = diff j (v j - v 3) := by
    funext i
    by_cases hij : i = j
    · subst i; simp [diff,hj']
    by_cases hi : i = 3
    · subst i; simp [diff,hj'.symm]
    simp [Equiv.swap_apply_def,hi,hij,diff]
  have hu := hv.sub (hv.swap h j 3)
  rw [he] at hu
  have hw := (hu.swap h j k).mul (c / (v j - v 3))
  convert hw using 1
  funext i
  have hk' : Equiv.swap j k i = j ↔ i = k := by
    exact ⟨fun h => (Equiv.swap j k).injective (h.trans (Equiv.swap_apply_right j k).symm),
      fun h => h.symm ▸ Equiv.swap_apply_right j k⟩
  have hi' : Equiv.swap j k i = 3 ↔ i = 3 := by
    have he' : Equiv.swap j k 3 = 3 := by simp [Equiv.swap_apply_def,hj'.symm,hk.symm]
    exact ⟨fun h => (Equiv.swap j k).injective (h.trans he'.symm),fun h => h.symm ▸ he'⟩
  unfold diff
  rw [mul_sub]
  simp [hk',hi',mul_ite,div_mul_cancel₀ _ (sub_ne_zero.mpr hj)]

lemma vec_generate (hv : HasVec H v) (h : noV ≤ H) {j : I} (hj : v j ≠ v 3)
    (y : Big.{u}) : y ∈ H := by
  have hv' := ((vec_diff hv h hj 0 (by decide) (y.v 0)).add
    (vec_diff hv h hj 1 (by decide) (y.v 1))).add (vec_diff hv h hj 2 (by decide) (y.v 2))
  obtain ⟨x,hx,hs,hex⟩ := hv'
  have he : ∀ i, x.v i = y.v i := by
    intro i
    have ht := y.hv
    rw [Fin.sum_univ_four] at ht
    rw [hex]
    fin_cases i <;> norm_num [diff]
    linear_combination -ht
  have hm : x⁻¹ * y ∈ noV := by
    intro i
    simp [hs,he]
  simpa using H.mul_mem hx (h hm)

lemma phi_v (x : Big.{u}) (hx : x ∈ frattini _) : ∀ i, x.v i = 0 := by
  have h4 : (4 : K) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_cases he : ∀ i, x.v i = x.v 3
  · have ht := x.hv
    rw [Fin.sum_univ_four,he 0,he 1,he 2] at ht
    have ht' : (4 : K)*x.v 3 = 0 := by linear_combination ht
    intro i
    exact (he i).trans ((mul_eq_zero.mp ht').resolve_left h4)
  push Not at he
  obtain ⟨j,hj⟩ := he
  let H := noV ⊔ frattini Big.{u}
  have h : noV ≤ H := le_sup_left
  have hp : perm x.s⁻¹ ∈ H := h (show perm x.s⁻¹ ∈ noV.{u} from fun _ => rfl)
  have hv : HasVec H x.v := ⟨x * perm x.s⁻¹,H.mul_mem ((show frattini Big.{u} ≤ H from le_sup_right) hx) hp,
    by simp [perm],fun i => by simp [perm]⟩
  have ht : H = ⊤ := top_le_iff.mp (fun y _ => vec_generate hv h hj y)
  have hh : noV = (⊤ : Subgroup Big.{u}) := frattini_nongenerating ht
  exact show x ∈ noV from hh.symm ▸ mem_top _

def testVec : V := ⟨![0,1,2,8], by rw [Fin.sum_univ_four]; decide⟩
lemma testVec_inj : Function.Injective testVec.1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- After excluding translations by nongeneration, conjugate by translations to
test the scalar and permutation components. One vector with distinct entries suffices. -/
lemma phi_le_deep : frattini Big.{u} ≤ deep := by
  intro x hx
  have ht := phi_t x hx
  have hv := phi_v x hx
  refine mem_deep.mpr ⟨ht,hv,?_,?_⟩
  · have hc := phi_t _ ((show (frattini Big.{u}).Normal from inferInstance).conj_mem x hx (tick 1))
    apply scale_eq_one
    symm; simpa [tick,ht,← sub_eq_add_neg,sub_eq_zero] using hc
  · have hc := phi_v _ ((show (frattini Big.{u}).Normal from inferInstance).conj_mem x hx (shift testVec))
    apply inv_eq_one.mp
    ext i : 1
    apply testVec_inj
    symm; simpa [shift,hv,← sub_eq_add_neg,sub_eq_zero] using hc i

lemma phi_eq : frattini Big.{u} = deep := le_antisymm phi_le_deep deep_le_frattini

end Kourovka20112.Big
