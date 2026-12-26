module
public import CountGood

@[expose] public section
namespace Kourovka1256.Tally
open Finset Real Rates

variable {r l d D n N : ℕ}

def Lower (n N : ℕ) := ∀ r l d D : ℕ, Window r l d D → r+l+9 ≤ n →
    patterns r l d D * 2^l ≤ 16 * 2^loss D * (N * ((r.factorial : ℝ) * 2^r * (2*l)))

theorem log_fact_le {k : ℕ} (hk : 0 < k) :
    log k.factorial ≤ k*log k - k + (1/2)*log k + 1 := by
  have h : log (Stirling.stirlingSeq k) ≤ log (Stirling.stirlingSeq 1) := by
    cases k with
    | zero => omega
    | succ k => exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.log_stirlingSeq_formula,Stirling.stirlingSeq_one,log_div (exp_pos 1).ne' (by positivity),
    log_exp,log_sqrt (by norm_num),log_mul (by norm_num) (by positivity),
    log_div (by positivity) (exp_pos 1).ne',log_exp] at h
  linarith

theorem log_fact_ge {k : ℕ} (hk : 0 < k) : (k:ℝ)*log k - k ≤ log k.factorial := by
  have h : log ((k:ℝ)^k / k.factorial) ≤ k :=
    (log_le_iff_le_exp (by positivity)).mpr (pow_div_factorial_le_exp _ (by positivity) k)
  rw [log_div (by positivity) (by positivity),log_pow] at h
  linarith

theorem Lower.logbound (h : Lower n N) (hw : Window r l d D) (hn : r+l+9 ≤ n)
    {E : ℝ} (hp : 0 < patterns r l d D) (hc : l*log r - E ≤ log (patterns r l d D)) :
    ((l:ℝ)-r)*log (2*r) + r - E - (D+2*log n+6) ≤ log N := by
  have hb := hw.basic
  have hl : 0 < l := by omega
  have hr : 0 < r := by omega
  have ht := log_le_log (by positivity) (h r l d D hw hn)
  have hN : 0 < N := by
    by_contra! hz
    have he := h r l d D hw hn
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_mul,mul_zero] at he
    exact (not_lt.mpr he) (by positivity)
  rw [log_mul hp.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,log_pow,show (16:ℝ) = 2^4 by norm_num,log_pow] at ht
  push_cast at ht
  rw [log_mul (by norm_num) (by positivity)]
  have h1 := log_le_log (show 0 < (l:ℝ) by positivity) (show (l:ℝ) ≤ n by exact_mod_cast (by omega : l ≤ n))
  have h2 := log_le_log (show 0 < (r:ℝ) by positivity) (show (r:ℝ) ≤ n by exact_mod_cast (by omega : r ≤ n))
  have h3 : 5*(loss D:ℝ) ≤ 6*D := by exact_mod_cast (by unfold loss; omega : 5*loss D ≤ 6*D)
  have h4 : 0 ≤ log r := log_nonneg (by exact_mod_cast hr)
  linarith [log_fact_le hr,log_two_lt_d9,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (loss D)),
    Nat.cast_nonneg (α := ℝ) D]

end Kourovka1256.Tally
