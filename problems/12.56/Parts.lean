module
public import Mathlib

@[expose] public section
namespace Kourovka1256
open Real Finset

/-- Binary decomposition of allowed multiplicities. -/
theorem split_multiplicity {x : ℝ} (hx : 0 < x) (hx' : x < 1) (d : ℕ) (hd : 1 ≤ d) :
    (∑ j ∈ range (d+1), x ^ j) ≤ exp x * ∑ j ∈ range d, (x^2) ^ j := by
  calc
    _ ≤ (x+1) * ∑ j ∈ range d, (x^2) ^ j := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hx')
      rw [mul_neg_geom_sum, ← mul_assoc, show (1-x)*(x+1) = 1-x^2 by ring,
        mul_neg_geom_sum, ← pow_mul]
      exact sub_le_sub_left (pow_le_pow_of_le_one hx.le hx'.le (by omega)) _
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp x) (by positivity)

theorem sum_exp_bound (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (∑ k ∈ Icc 1 m, exp (-a * (k : ℝ))) ≤ 1 / a := by
  rw [le_div_iff₀ ha, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, sum_mul]
  calc
    _ ≤ ∑ i ∈ range m, (exp (-a * (i : ℝ)) - exp (-a * ((i : ℝ)+1))) := by
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp a) (exp_pos (-a*(1+(i : ℝ)))).le
      rw [← exp_add, show -a*(1+(i : ℝ))+a = -a*i by ring, add_comm (1:ℝ)] at h
      rw [add_comm (1:ℝ)]
      linarith
    _ ≤ 1 := by
      have h := sum_range_sub' (fun i : ℕ => exp (-a*(i : ℝ))) m
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, exp_zero] at h
      rw [h]
      exact sub_le_self _ (exp_pos _).le

theorem partition_product (m d : ℕ) {a : ℝ} (ha : 0 < a) :
    (∏ k ∈ Icc 1 m, ∑ j ∈ range (d+1), exp (-a * (k : ℝ)) ^ j) ≤ exp (2/a) := by
  induction d generalizing a with
  | zero => simp [one_le_exp_iff.mpr (by positivity : 0 ≤ 2/a)]
  | succ d ih =>
    calc
      _ ≤ ∏ k ∈ Icc 1 m, exp (exp (-a * (k : ℝ))) *
          (∑ j ∈ range (d+1), exp (-(2*a) * (k : ℝ)) ^ j) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) ?_
        intro k hk
        have h : 0 < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        have hx : exp (-a*k) < 1 := exp_lt_one_iff.mpr (by nlinarith)
        rw [show -(2*a)*(k : ℝ) = ↑(2:ℕ)*(-a*k) by push_cast; ring, exp_nat_mul]
        exact split_multiplicity (exp_pos _) hx _ (by omega)
      _ ≤ _ := by
        rw [prod_mul_distrib, ← exp_sum]
        have hh := ih (a := 2*a) (by positivity)
        refine (mul_le_mul (exp_le_exp.mpr (sum_exp_bound m ha)) hh
          (by positivity) (exp_pos _).le).trans ?_
        rw [← exp_add, show 1/a + 2/(2*a) = 2/a by ring]

open Nat.Partition in
theorem partition_bound_aux (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (Fintype.card (Nat.Partition m) : ℝ) ≤ exp (2/a + (m:ℝ)*a) := by
  classical
  let S := Icc 1 m
  let c (p : Nat.Partition m) (i : ↥S) := p.parts.count i.val
  have cs (p : Nat.Partition m) : ∑ i ∈ S, p.parts.count i * i = m :=
    (mem_finsuppAntidiag.mp p.toFinsuppAntidiag_mem_finsuppAntidiag).1
  have ci : Function.Injective c := by
    intro p q hp
    apply Nat.Partition.ext
    ext k
    by_cases h : k ∈ S
    · exact congrFun hp ⟨k,h⟩
    have h0 (u : Nat.Partition m) : u.parts.count k = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hk
      exact h (mem_Icc.mpr ⟨u.parts_pos hk, le_of_mem_parts hk⟩)
    rw [h0, h0]
  let wt (v : ↥S → ℕ) := ∏ i : ↥S, exp (-a * (i.val : ℝ)) ^ v i
  have hw (p : Nat.Partition m) : wt (c p) = exp (-(m:ℝ)*a) := by
    unfold wt
    simp_rw [← exp_nat_mul, ← exp_sum]
    congr 1
    have h : ∑ i : ↥S, (c p i : ℝ) * i.val = (m:ℝ) := by
      exact_mod_cast (show ∑ i : ↥S, c p i * i.val = m from
        (sum_attach S (fun i => p.parts.count i * i)).trans (cs p))
    simp_rw [show ∀ i : ↥S, (c p i : ℝ) * (-a * i.val) = ((c p i : ℝ)*i.val)*(-a)
      from fun _ => by ring, ← sum_mul, h]
    ring
  rw [exp_add, ← div_inv_eq_mul, ← exp_neg, le_div_iff₀ (exp_pos _), neg_mul_eq_neg_mul]
  calc
    _ = ∑ p : Nat.Partition m, wt (c p) := by simp [hw, neg_mul]
    _ = ∑ u ∈ univ.image c, wt u := (sum_image ci.injOn).symm
    _ ≤ ∑ u ∈ Fintype.piFinset (fun _ : ↥S => range (m+1)), wt u := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro v hv
        obtain ⟨p, _, rfl⟩ := mem_image.mp hv
        apply Fintype.mem_piFinset.mpr
        intro i
        apply mem_range.mpr
        apply Nat.lt_succ_of_le
        have hk := (mem_Icc.mp i.property).1
        exact (Nat.le_mul_of_pos_right _ hk).trans
          ((single_le_sum (f := fun j => p.parts.count j * j) (fun _ _ => Nat.zero_le _)
            i.property).trans (cs p).le)
      · intros; unfold wt; positivity
    _ ≤ _ := by
      unfold wt
      rw [← prod_univ_sum (fun _ : ↥S => range (m+1))
        (fun i j => exp (-a * (i.val : ℝ)) ^ j)]
      exact (prod_attach S (fun i => ∑ j ∈ range (m+1), exp (-a*(i : ℝ)) ^ j)).le.trans
        (partition_product m m ha)

theorem partition_bound {m n : ℕ} (hm : m ≤ n) (hn : 0 < n) :
    (Fintype.card (Nat.Partition m) : ℝ) ≤ exp (3 * √(n:ℝ)) := by
  have hs : 0 < √(n:ℝ) := by positivity
  apply (partition_bound_aux m (one_div_pos.mpr hs)).trans
  apply exp_le_exp.mpr
  have h : (m:ℝ)*(1 / √(n:ℝ)) ≤ √(n:ℝ) := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hs, mul_self_sqrt (by positivity)]
    exact_mod_cast hm
  rw [one_div] at h ⊢
  rw [div_inv_eq_mul]
  linarith

theorem partition_rough {m n : ℕ} (hm : m ≤ n) :
    (Fintype.card (Nat.Partition m) : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
  have h := Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := m))
  rw [composition_card] at h
  exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right hm 1))

end Kourovka1256
