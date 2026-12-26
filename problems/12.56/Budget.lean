module
public import BasicLower

@[expose] public section
namespace Kourovka1256.Tally
open Real Rates

variable {n N l r : ℕ} {x t w q : ℝ}

structure Point (n : ℕ) (w : ℝ) (r l : ℕ) (q : ℝ) : Prop where
  large : 2000 ≤ log n
  pos : 0 < (n:ℝ)
  rank : 175 ≤ r
  many : 100 ≤ log r
  cost : r+l+9 = n
  mean : (l:ℝ) = r*q
  min : 195/100*log n ≤ q
  max : q ≤ 3*log n
  left : 2*(r:ℝ)*w ≤ n
  right : (n:ℝ) ≤ 2*((r:ℝ)+1)*w

theorem near_root (ht : 2000 ≤ t) (hw : 1 < w) (he : w+log w=t+1/2) :
    99/100*t ≤ w ∧ w ≤ t := by
  have ht' : 0 < t := by linarith
  have hw' : 0 < w := by linarith
  have hw1 : w ≤ t+1/2 := by linarith [log_pos hw]
  have h1 := log_tan hw' (show (0:ℝ) < 2^10 by norm_num)
  rw [log_pow] at h1; push_cast at h1
  have h2 : 99/100*t ≤ w := by linarith [log_two_lt_d9]
  exact ⟨h2,by linarith [log_le_log (by norm_num) (show 2 ≤ w by linarith),log_two_gt_d9]⟩

theorem rank_floor {a : ℝ} (ht : 2000 ≤ t) (he : t = log x)
    (hx : 1000*t^3 ≤ x) (hw : 99/100*t ≤ w) (hw' : w ≤ t)
    (ha : 0 ≤ a) (hl : 2*a*w ≤ x) (hu : x ≤ 2*(a+1)*w) :
    175 ≤ a ∧ 100 ≤ log a ∧ 195/100*t*a ≤ x-a-9 ∧ x-a-9 ≤ 3*t*a := by
  have ht' : 0 < t := by linarith
  have h1 : 1000*t^2 ≤ x := by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have h2 : x ≤ 2*(a+1)*t := by nlinarith
  have h3 : 100*t ≤ a := by
    by_contra! hn
    nlinarith [mul_lt_mul_of_pos_right hn ht']
  have ha' : 0 < a := by linarith
  have h4 : x ≤ a*(4*t) := by nlinarith
  have hx' : 0 < x := by nlinarith
  have h5 := log_le_log hx' h4
  rw [log_mul ha'.ne' (by positivity),log_mul (by norm_num) ht'.ne',← he] at h5
  have h6 : 100 ≤ log a := by linarith [log_mean (show 120 ≤ t by linarith),log_easy (show (0:ℝ) < 4 by norm_num)]
  refine ⟨by linarith,h6,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hw ha]
  · nlinarith

theorem point_exists (hn : exp 2000 ≤ (n:ℝ)) (hw : 1 < w) (he : w+log w = log n+1/2) :
    ∃ r l q, Point n w r l q := by
  have hn' : 0 < (n:ℝ) := (exp_pos _).trans_le hn
  have ht := (le_log_iff_exp_le hn').mpr hn
  obtain ⟨hw1,hw2⟩ := near_root ht hw he
  have hw' : 0 < w := by linarith
  let r := ⌊(n:ℝ)/(2*w)⌋₊
  have hr1 : 2*(r:ℝ)*w ≤ n := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*w)).mp (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/(2*w)))
    unfold r; linarith
  have hr2 : (n:ℝ) ≤ 2*((r:ℝ)+1)*w := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2*w)).mp (Nat.lt_floor_add_one ((n:ℝ)/(2*w)))
    unfold r; linarith
  obtain ⟨hr,hm,h1,h2⟩ := rank_floor ht rfl (cubic hn' (by linarith)) hw1 hw2 (by positivity) hr1 hr2
  have hr' : 0 < (r:ℝ) := by linarith
  have hcost : r+9 ≤ n := by
    have : (r:ℝ)+9 ≤ n := by nlinarith
    exact_mod_cast this
  let l := n-(r+9)
  have hl : (l:ℝ) = n - (r:ℝ) - 9 := by unfold l; rw [Nat.cast_sub hcost]; push_cast; ring
  refine ⟨r,l,(l:ℝ)/r,ht,hn',by exact_mod_cast hr,hm,by unfold l; omega,
    (mul_div_cancel₀ _ hr'.ne').symm,?_,?_,hr1,hr2⟩
  · rwa [le_div_iff₀ hr',hl]
  · rwa [div_le_iff₀ hr',hl]

theorem Point.positive (h : Point n w r l q) : 0 < (r:ℝ) ∧ 0 < (l:ℝ) ∧ 0 < q := by
  have hq : 0 < q := by linarith [h.min,h.large]
  have hr : 0 < (r:ℝ) := by have := h.rank; positivity
  exact ⟨hr,by rw [h.mean]; positivity,hq⟩

theorem Point.within (h : Point n w r l q) : (r:ℝ) ≤ n ∧ (l:ℝ) ≤ n ∧
    (n:ℝ) ≤ r * (4*log n) := by
  have he : (r:ℝ)+l+9 = n := by exact_mod_cast h.cost
  have h1 : (175:ℝ) ≤ r := by exact_mod_cast h.rank
  have h2 := mul_le_mul_of_nonneg_left h.max h.positive.1.le
  rw [← h.mean] at h2
  exact ⟨by linarith [h.positive.2.1],by linarith,by nlinarith [h.large]⟩

theorem Point.compare (h : Point n w r l q) (hw : 1 < w) (he : w+log w = log n+1/2) :
    n*(w+1/w-3/2) - 14*log n ≤ ((l:ℝ)-r)*log (2*r)+r := by
  have hw' : 0 < w := by linarith
  have hx := h.pos
  have hr := h.positive.1
  have hr' : 175 ≤ (r:ℝ) := by exact_mod_cast h.rank
  have hc : (r:ℝ)+l+9 = n := by exact_mod_cast h.cost
  let s := (n:ℝ)/w
  have hs : 0 < s := by unfold s; positivity
  have hleft : 2*(r:ℝ) ≤ s := (le_div_iff₀ hw').mpr h.left
  have hright : s ≤ 2*((r:ℝ)+1) := (div_le_iff₀ hw').mpr h.right
  have heq : curve n s = n*(w+1/w-3/2) := by
    have hlog : log s = w-1/2 := by rw [log_div hx.ne' hw'.ne']; linarith
    unfold curve
    rw [hlog]
    unfold s; field_simp; ring
  have h0 : 0 ≤ log (2*r) := log_nonneg (by linarith)
  have h1 := log_le_log (show 0 < (2:ℝ)*r by positivity) hleft
  have h2 : log (2*r) ≤ log n := log_le_log (by positivity) (by
    have ht : 2*(r:ℝ) ≤ 2*r*w := by nlinarith
    exact ht.trans h.left)
  have h3 : (n:ℝ)*log s ≤ n*log (2*r)+4*log n := by
    have ht := log_tan hs (by positivity : 0 < (2:ℝ)*r)
    have hu : s/(2*r) ≤ 1+1/r := by
      rw [div_le_iff₀ (by positivity)]
      field_simp; linarith
    have hv := mul_le_mul_of_nonneg_left (show log s ≤ log (2*r)+1/r by linarith) hx.le
    rw [mul_add,mul_one_div] at hv
    have hb : (n:ℝ)/r ≤ 4*log n := (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact h.within.2.2)
    linarith
  rw [← heq,curve]
  linarith [mul_le_mul hleft h1 h0 hs.le, congrArg (fun z => z * log (2*r)) hc,h.large]

theorem saving (hx : 0 < x) (ht : 2000 ≤ log x) :
    120*x*exp (-log x/50) + 21*log x + 8 ≤ x^(79/80:ℝ) := by
  have ht' : 0 < log x := by linarith
  have he : 240 ≤ exp (log x*(79/80) - (log x + -log x/50)) := by
    apply le_trans (b := (2:ℝ)^8) (by norm_num)
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [log_pow]; push_cast; linarith [log_two_lt_d9]
  have h1 := mul_le_mul_of_nonneg_right he (exp_pos (log x + -log x/50)).le
  rw [← exp_add,sub_add_cancel,exp_add,exp_log hx] at h1
  have h2 : 42*log x + 16 ≤ exp (log x * (79/80)) := by
    have h := pow_div_factorial_le_exp (log x*(79/80)) (by positivity) 2
    norm_num [Nat.factorial] at h
    nlinarith
  rw [rpow_def_of_pos hx]; linarith

end Kourovka1256.Tally
