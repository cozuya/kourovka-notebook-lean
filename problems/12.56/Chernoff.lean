module
public import Repair

@[expose] public section
namespace Kourovka1256.Tally
open Finset Real Kourovka1256.Tree
noncomputable section
variable {r l d D : ℕ} {q t : ℝ}

theorem moment (a : ℝ) (i : Fin r) :
    ∑ g : Pattern r l, exp (a * deg g i) = ((r:ℝ) + (exp a - 1))^l := by
  have h1 (g : Pattern r l) : exp (a * deg g i) = ∏ j, exp (a * hit (g j = i)) := by
    rw [deg,Nat.cast_sum,Finset.mul_sum,exp_sum]
  have h2 : ∑ x : Fin r, exp (a * hit (x = i)) = (r:ℝ) + (exp a - 1) := by
    have he (x) : exp (a * hit (x = i)) = 1 + if x = i then exp a - 1 else 0 := by
      by_cases h : x=i <;> simp [h]
    simp_rw [he]
    rw [sum_add_distrib]; simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (κ := fun _ : Fin l => Fin r) (fun _ x => exp (a * hit (x = i)))]
  simp only [h2,prod_const,card_univ,Fintype.card_fin]

theorem shifted_moment (hl : (l:ℝ) = r*q) (a b : ℝ) (i : Fin r) :
    ∑ g : Pattern r l, exp (a * deg g i + b) ≤ (r:ℝ)^l * exp ((exp a-1)*q+b) := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by have := i.isLt; omega)
  have hr' : 0 < (r:ℝ) := by linarith
  simp_rw [exp_add]
  rw [← sum_mul,moment,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have he : (exp a-1)*q = l * ((exp a-1)/r) := by rw [hl]; field_simp
  rw [he,exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (by linarith [exp_pos a])
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((exp a-1)/r)) hr'.le
  rw [mul_add,mul_div_cancel₀ _ hr'.ne'] at h
  linarith

theorem tilt_upper : exp (14/100) ≤ 1151/1000 := by
  have h := Real.exp_bound' (x := 14/100) (by norm_num) (by norm_num) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem tilt_lower : exp (-16/100) ≤ 853/1000 := by
  have h := (abs_le.mp (Real.exp_bound (x := -16/100) (by norm_num) (n := 4) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem deficit (d k : ℕ) : ((d-k:ℕ):ℝ) ≤ 10 * exp ((-16/100)*k + (16/100)*d) := by
  by_cases h : k ≤ d
  · rw [Nat.cast_sub h]
    linarith [add_one_le_exp ((-16/100)*k + (16/100)*d),show (k:ℝ) ≤ d by exact_mod_cast h]
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]; positivity

theorem excess (D k : ℕ) : ((k-D:ℕ):ℝ) ≤ 10 * exp ((14/100)*k + (-14/100)*D) := by
  by_cases h : D ≤ k
  · rw [Nat.cast_sub h]
    linarith [add_one_le_exp ((14/100)*k + (-14/100)*D),show (D:ℝ) ≤ k by exact_mod_cast h]
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]; positivity

theorem penalty_mean (hl : (l:ℝ) = r*q) (ht : 2000 ≤ t) (hq : 195/100*t ≤ q)
    (hd : (d:ℝ) ≤ 84/100*q+1) (hD : 116/100*q-1 ≤ (D:ℝ)) (i : Fin r) :
    ∑ g : Pattern r l, (penalty d D (deg g i):ℝ) ≤ 20 * (r:ℝ)^l * exp (-t/50) := by
  let f (g : Pattern r l) := exp ((-16/100)*deg g i + (16/100)*d)
  let g' (g : Pattern r l) := exp ((14/100)*deg g i + (-14/100)*D)
  have h1 (g : Pattern r l) : (penalty d D (deg g i):ℝ) ≤ 10*f g + 10*g' g := by
    rw [penalty,Nat.cast_add]
    exact add_le_add (deficit _ _) (excess _ _)
  have h2 : ∑ g, f g ≤ (r:ℝ)^l * exp (-t/50) := by
    refine (shifted_moment hl _ _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    linarith [mul_le_mul_of_nonneg_right tilt_lower (show 0 ≤ q by linarith)]
  have h3 : ∑ g, g' g ≤ (r:ℝ)^l * exp (-t/50) := by
    refine (shifted_moment hl _ _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    linarith [mul_le_mul_of_nonneg_right tilt_upper (show 0 ≤ q by linarith)]
  apply le_trans (sum_le_sum fun g _ => h1 g)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith

theorem total_gap (hl : (l:ℝ) = r*q) (ht : 2000 ≤ t) (hq : 195/100*t ≤ q)
    (hd : (d:ℝ) ≤ 84/100*q+1) (hD : 116/100*q-1 ≤ (D:ℝ)) :
    ∑ g : Pattern r l, (gap d D g:ℝ) ≤ 20 * r * exp (-t/50) * (r:ℝ)^l := by
  simp only [gap,Nat.cast_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum fun i _ => penalty_mean hl ht hq hd hD i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem markov_gap (hl : (l:ℝ) = r*q) (ht : 2000 ≤ t) (hq : 195/100*t ≤ q)
    (hd : (d:ℝ) ≤ 84/100*q+1) (hD : 116/100*q-1 ≤ (D:ℝ)) (hr : 0 < r) :
    (r:ℝ)^l ≤ 2 * mass (fun g : Pattern r l => gap d D g ≤ ⌊40 * r * exp (-t/50)⌋₊) := by
  let c := 40 * r * exp (-t/50)
  have hc : 0 < c := by unfold c; positivity
  have h (g : Pattern r l) : c ≤ c * flag (gap d D g ≤ ⌊c⌋₊) + (gap d D g:ℝ) := by
    by_cases he : gap d D g ≤ ⌊c⌋₊
    · simp [he]
    rw [eq_false he,flag_false,mul_zero,zero_add]
    exact le_of_lt ((Nat.floor_lt hc.le).mp (by omega))
  have hh := sum_le_sum (s := univ) fun g _ => h g
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    show Fintype.card (Pattern r l) = r^l by simp [Pattern]] at hh
  push_cast at hh
  apply le_of_mul_le_mul_left _ hc
  unfold mass
  unfold c at hh ⊢
  linarith only [hh,total_gap hl ht hq hd hD]

end
end Kourovka1256.Tally
