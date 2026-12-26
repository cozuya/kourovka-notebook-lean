module
public import Rates

@[expose] public section
namespace Kourovka1256.Tally
open Real Rates

/-- Mean multiplicity, lower and upper multiplicity, and rank. -/
structure Params (q d D r : ℝ) : Prop where
  rank : 175 ≤ r
  large : 120 ≤ q
  low : 84/100*q ≤ d
  high : D ≤ 116/100*q
  range : d ≤ D
  extra : (d = q ∧ D = q) ∨ 100 ≤ log r

variable {q d D r s j v : ℝ}

theorem Params.dp (h : Params q d D r) : 0 < d := by linarith [h.low,h.large]
theorem Params.qp (h : Params q d D r) : 0 < q := by linarith [h.large]
theorem Params.rp (h : Params q d D r) : 0 < r := by linarith [h.rank]

theorem ratio_log (h : Params q d D r) (hs : 2 ≤ s) (hv : 0 < v)
    (hu : 2*v ≤ s*D+(2*D-d)) :
    log (r/s)-1 ≤ log ((r*q+v)/(2*v)) := by
  have h1 : 2*v ≤ 2*s*q := by
    linarith [mul_le_mul_of_nonneg_left h.high (show 0 ≤ s by linarith),h.high,h.low,
      mul_le_mul_of_nonneg_right hs h.qp.le]
  have h2 : 0 < s := by linarith
  have h3 := h.rp
  have h4 := h.qp
  have h5 : (r/s)/2 ≤ (r*q+v)/(2*v) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]
  have h6 := log_le_log (by positivity) h5
  rw [log_div (by positivity) (by norm_num)] at h6
  linarith [log_two_lt_d9]

theorem regular_ratio (h : Params q q q r) (hs : 2 ≤ s) (hv : 0 < v)
    (hu : 2*v ≤ s*q+(2*q-q)) :
    log (r/s)-1/2 ≤ log ((r*q+v)/(2*v)) := by
  have hs' : 0 < s := by linarith
  have hr := h.rp
  have hq := h.qp
  have h1 : 2*v ≤ 3/2*(s*q) := by nlinarith
  have h2 : (r/s)/(3/2) ≤ (r*q+v)/(2*v) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]
  have h3 := log_le_log (by positivity) h2
  rw [log_div (by positivity) (by norm_num)] at h3
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]

theorem far_ratio (h : Params q d D r) (hs : 48 ≤ s) (hsr : s ≤ r) (hv : 0 < v)
    (hu : 2*v ≤ s*D+(2*D-d)) :
    18/100+1/20*log (r/s) ≤ log ((r*q+v)/(2*v)) := by
  have h1 : 5*v ≤ 3*r*q := by
    linarith [h.high,h.low,mul_le_mul_of_nonneg_left h.high (show 0 ≤ s by linarith),
      mul_le_mul_of_nonneg_right hs h.qp.le,mul_le_mul_of_nonneg_right hsr h.qp.le]
  have h2 : 4/3 ≤ (r*q+v)/(2*v) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 := log_le_log (by norm_num) h2
  have h4 := log_tan (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<4/3)
  rw [log_one] at h4
  linarith [ratio_log h (by linarith : 2 ≤ s) hv hu]

theorem scaled {x t b : ℝ} (h : Params q d D r)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hj : t*q ≤ j) (hx' : x ≤ b)
    : t*x*q ≤ j*b := by
  have hj' : 0 ≤ j := le_trans (mul_nonneg ht h.qp.le) hj
  linarith [mul_le_mul_of_nonneg_right hj hx,
    mul_le_mul_of_nonneg_left hx' hj']

theorem far_estimate (h : Params q d D r) (hs : 48 ≤ s) (hsr : s ≤ r) (hv : 0 < v)
    (hu : 2*v ≤ s*D+(2*D-d)) (hj : s*d-(2*D-d) ≤ 2*j) :
    (s+2)*log (r/s)+3*s+21/10*q ≤ j*log ((r*q+v)/(2*v)) := by
  have hs' : 0 < s := by linarith
  have ha := log_nonneg ((one_le_div hs').mpr hsr)
  have ht : 2/5*s*q ≤ j := by
    linarith [h.qp,h.high,h.low,mul_le_mul_of_nonneg_left h.low hs'.le,mul_le_mul_of_nonneg_right hs h.qp.le]
  have he := scaled h (by positivity) (by positivity) ht
    (far_ratio h hs hsr hv hu)
  have h1 : (s+2)*log (r/s) ≤ 1/50*s*log (r/s)*q := by
    linarith [mul_le_mul_of_nonneg_right h.large (mul_nonneg hs'.le ha),
      mul_le_mul_of_nonneg_right hs ha]
  linarith [mul_le_mul_of_nonneg_left h.large hs'.le, mul_le_mul_of_nonneg_right hs h.qp.le]

theorem wide_estimate (h : Params q d D r) (hs : 2 ≤ s) (hsm : s < 48) (hl : 100 ≤ log r) (hv : 0 < v)
    (hu : 2*v ≤ s*D+(2*D-d)) (hj : s*d-(2*D-d) ≤ 2*j) :
    (s+2)*log (r/s)+3*s+21/10*q ≤ j*log ((r*q+v)/(2*v)) := by
  have hs' : 0 < s := by linarith
  have ha : 80 ≤ log (r/s) := by rw [log_div h.rp.ne' hs'.ne']; linarith [log_easy hs']
  have ht : 1/20*s*q ≤ j := by
    linarith [h.high,h.low,mul_le_mul_of_nonneg_left h.low hs'.le,mul_le_mul_of_nonneg_right hs h.qp.le]
  have he := scaled h (by positivity) (by linarith) ht
    (ratio_log h hs hv hu)
  have ha' : 0 ≤ log (r/s) := by linarith
  linarith [mul_le_mul_of_nonneg_right h.large (mul_nonneg hs'.le ha'),
    mul_le_mul_of_nonneg_right hs ha',mul_le_mul_of_nonneg_right hs h.qp.le,
    mul_le_mul_of_nonneg_left h.large hs'.le,mul_le_mul_of_nonneg_right ha (mul_nonneg hs'.le h.qp.le)]

theorem reg_coefficient (hr : 175 ≤ r) (hs : 2 ≤ s) (hsm : s < 48) (hsi : s = 2 ∨ 3 ≤ s) :
    81/50+s/40 ≤ (s-1)/2*(23/25*log (r/s)-1/2) := by
  have hs' : 0 < s := by linarith
  by_cases h1 : s = 2
  · subst s
    have h2 : 175/2 ≤ r/2 := by linarith
    have h3 := log_tan (show 0 < (2:ℝ)^6 by norm_num) (by norm_num : (0:ℝ)<175/2)
    rw [log_pow] at h3; push_cast at h3
    linarith [log_le_log (by norm_num) h2,log_two_gt_d9]
  have hs3 : 3 ≤ s := hsi.resolve_left h1
  by_cases h2 : s ≤ 10
  · have h3 : 2^(4:ℕ) ≤ r/s := (le_div_iff₀ hs').mpr (by linarith)
    have h4 := log_le_log (by norm_num) h3
    rw [log_pow] at h4; push_cast at h4
    have h5 : 27/10 ≤ log (r/s) := by linarith [log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ s-1 by linarith)]
  have h3 : 175/48 ≤ r/s := (le_div_iff₀ hs').mpr (by linarith)
  have h4 := log_tan (show 0 < (2:ℝ)^2 by norm_num) (by norm_num : (0:ℝ)<175/48)
  rw [log_pow] at h4; push_cast at h4
  have h5 : 5/4 ≤ log (r/s) := by linarith [log_le_log (by norm_num) h3,log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ s-1 by linarith)]

theorem reg_estimate (h : Params q q q r) (hs : 2 ≤ s) (hsm : s < 48) (hsi : s = 2 ∨ 3 ≤ s)
    (hv : 0 < v) (hu : 2*v ≤ s*q+(2*q-q)) (hj : s*q-(2*q-q) ≤ 2*j) :
    (s+2)*log (r/s)+3*s+81/50*q ≤ j*log ((r*q+v)/(2*v)) := by
  have hs' : 0 < s := by linarith
  have ha : log 2 ≤ log (r/s) := log_le_log (by norm_num) ((le_div_iff₀ hs').mpr (by linarith [h.rank]))
  have ha' : 0 ≤ log (r/s) := by linarith [log_two_gt_d9]
  have ht : (s-1)/2*q ≤ j := by linarith
  have he := scaled h (by linarith) (by linarith [log_two_gt_d9]) ht (regular_ratio h hs hv hu)
  have h1 := reg_coefficient h.rank hs hsm hsi
  linarith [mul_le_mul_of_nonneg_right h1 h.qp.le,
    mul_le_mul_of_nonneg_right h.large (mul_nonneg (show 0 ≤ s-1 by linarith) ha'),
    mul_le_mul_of_nonneg_right hs ha',mul_le_mul_of_nonneg_left h.large hs'.le]

theorem log_mean (hq : 120 ≤ q) : log q ≤ q/20 := by
  have h := log_tan (show 0 < q by linarith) (show 0 < (2:ℝ)^7 by norm_num)
  rw [log_pow] at h; push_cast at h
  linarith [log_two_lt_d9]

theorem full_estimate (h : Params q d D r) (hs : 2 ≤ s) (hsr : s ≤ r) (hsi : s = 2 ∨ 3 ≤ s)
    (hv : 0 < v) (hu : 2*v ≤ s*D+(2*D-d)) (hj : s*d-(2*D-d) ≤ 2*j)
    {K : ℝ} (hK : 0 ≤ K) (hK' : K ≤ 6/5*D) :
    log 16 + log (r*q) + log r + s*(log (r/s)+2) + (K+(2*D-d))*log 2 ≤
      j*log ((r*q+v)/(2*v)) := by
  have hs' : 0 < s := by linarith
  have h1 : log 16 + log (r*q) + log r + s*(log (r/s)+2) ≤
      (s+2)*log (r/s)+3*s+8/100*q := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow,log_mul h.rp.ne' h.qp.ne',log_div h.rp.ne' hs'.ne']
    push_cast
    linarith [log_mean h.large,log_easy hs',log_two_lt_d9,h.large]
  have h2 : (K+(2*D-d))*log 2 ≤ (K+(2*D-d))*(7/10) :=
    mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by linarith [h.range,h.dp])
  have h3 : (K+(2*D-d))*(7/10) ≤ 202/100*q := by linarith [h.low,h.high,h.qp]
  by_cases he : 48 ≤ s
  · linarith [far_estimate h he hsr hv hu hj]
  rcases h.extra with ⟨rfl,rfl⟩ | hh
  · linarith [reg_estimate h hs (by linarith) hsi hv hu hj]
  · linarith [wide_estimate h hs (by linarith) hh hv hu hj]

theorem log_choose {r s : ℕ} (hs : 2 ≤ s) (hsr : s ≤ r) :
    log ((2*r).choose s) ≤ (s:ℝ) * (log (r/s)+2) := by
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hs' : (0:ℝ) < s := by positivity
  have hc : 0 < ((2*r).choose s:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h : ((s:ℝ)/r)^s * ((2*r).choose s:ℝ) ≤ (s/r+1:ℝ)^(2*r) := by
    rw [add_pow]
    simpa using (Finset.single_le_sum (s := Finset.range (2*r+1))
      (f := fun i => (s/r:ℝ)^i * (1:ℝ)^(2*r-i) * ↑((2*r).choose i)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (show s < 2*r+1 by omega)))
  have h1 := log_le_log (by positivity) h
  rw [log_mul (by positivity) hc.ne',log_pow,log_pow,log_div hs'.ne' hr.ne'] at h1
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < (s:ℝ)/r+1)) hr.le
  rw [add_sub_cancel_right,mul_div_cancel₀ _ hr.ne'] at h2
  rw [log_div hr.ne' hs'.ne']
  linarith

def loss (D : ℕ) := 6*D/5

structure Window (r l d D : ℕ) : Prop where
  params : ∃ q : ℝ, (l:ℝ) = r*q ∧ Params q d D r

variable {r l d D : ℕ}

theorem Window.basic (h : Window r l d D) : 175 ≤ r ∧ 100 ≤ l ∧ 0 < d ∧ d ≤ D := by
  obtain ⟨q,hq,h⟩ := h.params
  have hl : 100 ≤ (l:ℝ) := by nlinarith [h.rank,h.large]
  exact ⟨by exact_mod_cast h.rank,by exact_mod_cast hl,by exact_mod_cast h.dp,by exact_mod_cast h.range⟩

theorem Window.tail_factor (h : Window r l d D) {s j v : ℕ} (hs : 2 ≤ s) (hsr : s ≤ r)
    (hv : 0 < v) (hu : 2*v ≤ s*D+(2*D-d)) (hj : s*d ≤ 2*j+(2*D-d)) :
    16 * (2:ℝ)^loss D * l * r * ((2*r).choose s) * 2^(2*D-d) ≤ (((l:ℝ)+v)/(2*v))^j := by
  have hb := h.basic
  have hr : 0 < r := by omega
  have hl : 0 < l := by omega
  have hc : 0 < ((2*r).choose s:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨q,hq,hp⟩ := h.params
  have hu' : 2*(v:ℝ) ≤ (s:ℝ)*D+(2*D-d) := by
    have h' : 2*(v:ℝ)+d ≤ (s:ℝ)*D+2*D := by exact_mod_cast (show 2*v+d ≤ s*D+2*D by omega)
    linarith
  have hj' : (s:ℝ)*d-(2*D-d) ≤ 2*j := by
    have h' : (s:ℝ)*d + d ≤ 2*j + 2*D := by exact_mod_cast (show s*d+d ≤ 2*j+2*D by omega)
    linarith
  have hk : (loss D:ℝ) ≤ 6/5*D := by
    have h' : 5*(loss D:ℝ) ≤ 6*D := by exact_mod_cast (show 5*loss D ≤ 6*D by unfold loss; omega)
    linarith
  have he := full_estimate hp (s := s) (v := v) (by exact_mod_cast hs) (by exact_mod_cast hsr)
    (by rcases show s = 2 ∨ 3 ≤ s from by omega with h1|h1 <;> [left;right] <;> exact_mod_cast h1)
    (by positivity) hu' hj' (by positivity) hk
  rw [← hq] at he
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hc.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow,log_pow,
    Nat.cast_sub (by omega)]
  push_cast
  linarith [log_choose hs hsr]

end Kourovka1256.Tally
