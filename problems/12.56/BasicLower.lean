module
public import Regular

@[expose] public section
namespace Kourovka1256.Tally
open Real Rates

variable {n N : ℕ}

theorem ten_size : 21500 ≤ exp 10 := by
  rw [show (10:ℝ) = (10:ℕ)*1 by norm_num,exp_nat_mul]
  exact le_trans (b := (2718/1000:ℝ)^10) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

theorem small_comp {x r : ℝ} (hx : 21500 ≤ x) (ht : 10 ≤ log x) (hsm : log x ≤ 201)
    (hr : 175 ≤ r) (hr1 : r*121 ≤ x) (hr2 : x ≤ r*121+130) :
    x*log x - x*log (log x) - 6*x ≤ (r*120-r)*log (2*r) - r*(1/2*log 120) - (120+2*log x+6) := by
  have hx' : 0 < x := by linarith
  have hr' : 0 < r := by linarith
  have ht' : 0 < log x := by linarith
  have h1 : log x ≤ x/1000 := by
    have hh := log_tan hx' (by norm_num : (0:ℝ) < 2^14)
    rw [log_pow] at hh; push_cast at hh
    linarith [log_two_lt_d9]
  have h2 : log 120 ≤ 5 := by
    have hh := log_le_log (by norm_num) (by norm_num : (120:ℝ) ≤ 2^7)
    rw [log_pow] at hh; push_cast at hh
    linarith [log_two_lt_d9]
  have h3 : log x - log (log x) - 2 ≤ log (2*r) := by
    have h4 := log_le_log hx' (show x ≤ 2^6*(2*r) by linarith)
    rw [log_mul (by norm_num) (by positivity),log_pow] at h4
    have h5 := log_tan (show 0 < (2:ℝ)^3 by norm_num) (by norm_num : (0:ℝ) < 10)
    rw [log_pow] at h5
    push_cast at h4 h5
    linarith [log_le_log (by norm_num) ht,log_two_lt_d9]
  have h4 := log_le_log (show 0 < 2*r by positivity) (show 2*r ≤ x by linarith)
  have h5 : 0 ≤ log (2*r) := log_nonneg (by linarith)
  have h6 : x - (r*120-r) ≤ 2*r+130 := by linarith
  have h7 := mul_le_mul_of_nonneg_right h6 h5
  have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*r+130 by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 hx'.le, mul_le_mul_of_nonneg_left h2 hr'.le,
    mul_le_mul_of_nonneg_left hsm hr'.le]

theorem Lower.small (h : Lower n N) (hn : exp 10 ≤ (n:ℝ)) (hsm : log n ≤ 201) :
    n*log n - n*log (log n) - 6*(n:ℝ) ≤ log N := by
  have hn' : 21500 ≤ (n:ℝ) := ten_size.trans hn
  have hn'' : 21500 ≤ n := by exact_mod_cast hn'
  let r := (n-9)/121
  have h1 : 175 ≤ r := by unfold r; omega
  have h2 : r*121+9 ≤ n := by unfold r; omega
  have h3 : n ≤ r*121+130 := by unfold r; omega
  have h4 := h.regular h1 (le_refl 120) h2
  push_cast at h4
  exact le_trans (small_comp (r := r) hn' ((le_log_iff_exp_le (by positivity)).mpr hn) hsm
    (by exact_mod_cast h1) (by exact_mod_cast (show r*121 ≤ n by omega)) (by exact_mod_cast h3)) h4

theorem cubic {x : ℝ} (hx : 0 < x) (ht : 201 ≤ log x) : 1000*(log x)^3 ≤ x := by
  have ht' : 0 < log x := by linarith
  apply (log_le_log_iff (by positivity) hx).mp
  rw [log_mul (by norm_num) (by positivity),log_pow]
  have h1 := log_le_log (by norm_num) (by norm_num : (1000:ℝ) ≤ 2^10)
  rw [log_pow] at h1
  push_cast at h1 ⊢
  linarith [(log_large ht).2,log_two_lt_d9]

theorem sharp_rank {x t d r : ℝ} (ht : 201 ≤ t) (hx : 1000*t^3 ≤ x)
    (hd : 2*t ≤ d+1) (hd' : d ≤ 2*t) (hr : 0 ≤ r)
    (hr1 : r*(d+1)+9 ≤ x) (hr2 : x ≤ r*(d+1)+(d+1)+9) :
    175 ≤ r ∧ 2*r*t ≤ x ∧ x ≤ 2*r*(t+3/4) ∧ x ≤ r*(d+1)+3*t := by
  have h1 : 100*t^2 ≤ x := by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have h2 : x ≤ r*(2*t+1)+3*t := by nlinarith
  have h3 : 10*t ≤ r := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_right hh (show 0 < 2*t+1 by linarith)]
  exact ⟨by linarith,by nlinarith,by linarith,by linarith⟩

theorem log_rank {x t r : ℝ} (hx : 0 < x) (ht : 201 ≤ t) (he : t = log x)
    (hr : 175 ≤ r) (hr1 : 2*r*t ≤ x) (hr2 : x ≤ 2*r*(t+3/4)) :
    t - log t - 3/(4*t) ≤ log (2*r) ∧ log (2*r) ≤ t - log t := by
  have hr' : 0 < r := by linarith
  have ht' : 0 < t := by linarith
  have h1 := log_le_log (by positivity) hr1
  rw [log_mul (by positivity) ht'.ne',← he] at h1
  have h2 := log_le_log hx hr2
  rw [log_mul (by positivity) (by positivity),← he] at h2
  have h3 := log_tan (show 0 < t+3/4 by positivity) ht'
  rw [show (t+3/4)/t = 1+3/(4*t) by field_simp] at h3
  exact ⟨by linarith,by linarith⟩

theorem sharp_comp {x t d r : ℝ} (ht : 201 ≤ t) (he : t = log x) (hxp : 0 < x)
    (hx : 1000*t^3 ≤ x) (hd : 2*t ≤ d+1) (hd' : d ≤ 2*t) (hr : 0 ≤ r)
    (hr1 : r*(d+1)+9 ≤ x) (hr2 : x ≤ r*(d+1)+(d+1)+9) :
    x*t-x*log t-x+1/2*(x*log t/t) ≤ (r*d-r)*log (2*r) - r*(1/2*log d) - (d+2*t+6) := by
  obtain ⟨hr',hu,hv,hw⟩ := sharp_rank ht hx hd hd' hr hr1 hr2
  obtain ⟨h1,h2⟩ := log_rank hxp ht he hr' hu hv
  have ht' : 0 < t := by linarith
  have hd0 : 0 < d := by linarith
  have hl : 0 ≤ log (2*r) := log_nonneg (by linarith)
  have hdlog := log_le_log hd0 hd'
  rw [log_mul (by norm_num) ht'.ne'] at hdlog
  have h3 : (r*d-r)*log (2*r) ≥ x*log (2*r) - 2*r*(t-log t) - 3*t*t := by
    linarith [mul_le_mul_of_nonneg_right hw hl,mul_le_mul_of_nonneg_left h2 hr,
      mul_le_mul_of_nonneg_left (show log (2*r) ≤ t by linarith [(log_large ht).1]) ht'.le]
  have h4 := mul_le_mul_of_nonneg_left h1 ht'.le
  rw [mul_sub,mul_div_assoc',show t*3/(4*t) = 3/4 by field_simp] at h4
  have h5 : 24/5 ≤ log t := by
    have hh := log_le_log (by norm_num) (show (2:ℝ)^7 ≤ t by linarith)
    rw [log_pow] at hh; push_cast at hh
    linarith [log_two_gt_d9]
  have h6 : 2*r*t*(t-log t) ≤ x*(t-log t) :=
    mul_le_mul_of_nonneg_right hu (by linarith [(log_large ht).2])
  have h7 : 2*r*t*(log t+1) ≤ x*(log t+1) := mul_le_mul_of_nonneg_right hu (by linarith)
  have h8 : (d+2*t+6)*t + 3*t^3 ≤ x/10 := by
    have hq := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right hd' ht'.le]
  apply le_of_mul_le_mul_right _ ht'
  rw [add_mul,mul_assoc (1/2:ℝ),div_mul_cancel₀ _ ht'.ne']
  linarith only [hxp,h6,h7,h8,mul_le_mul_of_nonneg_right h3 ht'.le,
    mul_le_mul_of_nonneg_left h4 hxp.le,mul_le_mul_of_nonneg_left h5 hxp.le,
    mul_le_mul_of_nonneg_left (show log d ≤ log t+1 by linarith [log_two_lt_d9]) (mul_nonneg hr ht'.le)]

theorem Lower.sharp (h : Lower n N) (hn : exp 201 ≤ (n:ℝ)) :
    n*log n - n*log (log n) - n + 1/2*(n*log (log n)/log n) ≤ log N := by
  let t := log n
  have hx : 0 < (n:ℝ) := lt_of_lt_of_le (exp_pos _) hn
  have ht : 201 ≤ t := (le_log_iff_exp_le hx).mpr hn
  have hn' : 21500 ≤ (n:ℝ) := ten_size.trans ((exp_le_exp.mpr (by norm_num : (10:ℝ) ≤ 201)).trans hn)
  have hn'' : 21500 ≤ n := by exact_mod_cast hn'
  let d := ⌊2*t⌋₊
  let r := (n-9)/(d+1)
  have hd : (d:ℝ) ≤ 2*t := Nat.floor_le (by linarith)
  have hd' : 2*t ≤ (d:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hd0 : 120 ≤ d := by exact_mod_cast (show 120 ≤ (d:ℝ) by linarith)
  have hr1 : r*(d+1)+9 ≤ n := by
    have hh : r*(d+1) ≤ n-9 := Nat.div_mul_le_self _ _
    omega
  have hr2 : n ≤ r*(d+1)+(d+1)+9 := by
    have h1 := Nat.mod_add_div (n-9) (d+1)
    have h2 := Nat.mod_lt (n-9) (by omega : 0 < d+1)
    unfold r
    rw [mul_comm _ (d+1)]; omega
  have hp : (r:ℝ)*(d+1)+9 ≤ n := by exact_mod_cast hr1
  have hq : (n:ℝ) ≤ (r:ℝ)*(d+1)+(d+1)+9 := by exact_mod_cast hr2
  have hc := cubic hx ht
  have h0 := Nat.cast_nonneg (α := ℝ) r
  have hr : 175 ≤ r := by exact_mod_cast (sharp_rank ht hc hd' hd h0 hp hq).1
  exact (sharp_comp ht rfl hx hc hd' hd h0 hp hq).trans (h.regular hr hd0 hr1)

theorem Lower.rough (h : Lower n N) (hn : exp 10 ≤ (n:ℝ)) :
    n*log n - n*log (log n) - 6*(n:ℝ) ≤ log N := by
  rcases le_total (log n) 201 with ht|ht
  · exact h.small hn ht
  have hx : 0 < (n:ℝ) := lt_of_lt_of_le (exp_pos _) hn
  have ht' : 0 < log n := by linarith
  have ht'' : 0 < log (log n) := by linarith [(log_large ht).1]
  linarith [h.sharp ((le_log_iff_exp_le hx).mp ht),show 0 ≤ (n:ℝ)*log (log n)/log n by positivity]

end Kourovka1256.Tally
