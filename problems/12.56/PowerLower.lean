module
public import Budget
public import Chernoff

@[expose] public section
namespace Kourovka1256.Tally
open Real

variable {n N l r d D : ℕ} {w q : ℝ}

theorem Point.cost_per_edit (h : Point n w r l q) :
    log ((l:ℝ)*r+1) ≤ 3*log n := by
  have hx := h.pos
  have h1 : 1 < (n:ℝ) := (log_pos_iff hx.le).mp (by linarith [h.large])
  have hr := h.positive.1
  have h2 : (l:ℝ)*r+1 ≤ 2*(n:ℝ)^2 := by
    nlinarith [mul_le_mul h.within.2.1 h.within.1 hr.le hx.le]
  have ht := log_le_log (by positivity) h2
  rw [log_mul (by norm_num) (by positivity),log_pow] at ht
  push_cast at ht
  linarith [log_two_lt_d9,h.large]

theorem Point.total_cost (h : Point n w r l q) :
    (⌊40 * r * exp (-log n/50)⌋₊:ℝ) * log ((l:ℝ)*r+1) ≤ 120*n*exp (-log n/50) := by
  have hr := h.positive.1
  have ht : 0 < log n := by linarith [h.large]
  have h1 : (r:ℝ)*log n ≤ n := by
    linarith [h.within.2.1,h.mean,mul_le_mul_of_nonneg_left h.min hr.le,mul_pos hr ht]
  apply le_trans (mul_le_mul (Nat.floor_le (by positivity)) h.cost_per_edit (log_nonneg (by simp; positivity)) (by positivity))
  linarith [mul_le_mul_of_nonneg_right h1 (exp_pos (-log n/50)).le]

theorem Point.count (h : Point n w r l q) (hd : (d:ℝ) ≤ 84/100*q+1)
    (hD : 116/100*q-1 ≤ (D:ℝ)) :
    0 < patterns r l d D ∧
    l*log r - (120*n*exp (-log n/50)+1) ≤ log (patterns r l d D) := by
  have hr := h.positive.1
  have hq : 3900 ≤ q := by linarith [h.min,h.large]
  have h1 : r*d < l := by
    have h' : (r:ℝ)*d < l := by rw [h.mean]; exact mul_lt_mul_of_pos_left (by linarith) hr
    exact_mod_cast h'
  have h2 : l < r*D := by
    have h' : (l:ℝ) < r*D := by rw [h.mean]; exact mul_lt_mul_of_pos_left (by linarith) hr
    exact_mod_cast h'
  have h3 : d ≤ D := by exact_mod_cast (show (d:ℝ) ≤ D by linarith)
  have h4 := markov_gap h.mean h.large h.min hd hD (by exact_mod_cast hr)
  have h5 := h4.trans (mul_le_mul_of_nonneg_left (repair_mass h3 h1 h2 _) (by norm_num : (0:ℝ) ≤ 2))
  have hp : 0 < patterns r l d D := by
    have hpos := lt_of_lt_of_le (by positivity) h5
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hpos (by norm_num)) (by positivity)
  have h6 := log_le_log (by positivity) h5
  rw [log_pow,log_mul (by norm_num) (by positivity),log_mul hp.ne' (by positivity),log_pow] at h6
  exact ⟨hp,by linarith [h.total_cost,log_two_lt_d9]⟩

theorem Point.choice (h : Point n w r l q) : ∃ d D,
    Window r l d D ∧ (d:ℝ) ≤ 84/100*q+1 ∧ 116/100*q-1 ≤ (D:ℝ) ∧ (D:ℝ) ≤ 4*log n := by
  have hq : 3900 ≤ q := by linarith [h.min,h.large]
  let d := ⌈84/100*q⌉₊
  let D := ⌊116/100*q⌋₊
  have hd : 84/100*q ≤ (d:ℝ) := Nat.le_ceil _
  have hd' : (d:ℝ) ≤ 84/100*q+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hD : (D:ℝ) ≤ 116/100*q := Nat.floor_le (by positivity)
  have hD' : 116/100*q < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : Params q d D r := ⟨by exact_mod_cast h.rank,by linarith,hd,hD,by linarith,.inr h.many⟩
  exact ⟨d,D,⟨q,h.mean,hp⟩,hd',by linarith,by linarith [h.max]⟩

theorem Lower.power (h : Lower n N) (hn : exp 2000 ≤ (n:ℝ)) (hw : 1 < w)
    (he : w+log w = log n+1/2) :
    n*(w+1/w-3/2) - (n:ℝ)^(79/80:ℝ) ≤ log N := by
  obtain ⟨r,l,q,hp⟩ := point_exists hn hw he
  obtain ⟨d,D,hwin,hd,hD,hD'⟩ := hp.choice
  obtain ⟨h1,h2⟩ := hp.count hd hD
  have h3 := h.logbound hwin hp.cost.le h1 h2
  linarith [hp.compare hw he,saving hp.pos hp.large,hp.large]

end Kourovka1256.Tally
