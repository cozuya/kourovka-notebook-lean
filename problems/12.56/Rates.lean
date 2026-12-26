module
public import Parts

@[expose] public section
namespace Kourovka1256.Rates
open Real

noncomputable def valAt (n r : ℕ) :=
  log ((2 * (r : ℝ)) ^ (n - r) / ((2 : ℝ) ^ r * (r.factorial : ℝ)))

noncomputable def curve (n s : ℝ) := (n-s) * log s + s/2

theorem val_le_curve {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    valAt n r ≤ curve n (2*r) := by
  have hp : 0 < (r : ℝ) := by positivity
  have h : log ((r:ℝ)^r / r.factorial) ≤ r :=
    (log_le_iff_le_exp (by positivity)).mpr (pow_div_factorial_le_exp _ hp.le r)
  rw [log_div (by positivity) (by positivity), log_pow] at h
  unfold valAt curve
  rw [log_div (by positivity) (by positivity), log_pow, log_mul (by positivity : (2:ℝ)^r ≠ 0)
    (by positivity), log_pow, Nat.cast_sub hrn, log_mul (by norm_num) hp.ne']
  linarith

theorem log_tan {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x/y - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith

theorem log_easy {x : ℝ} (hx : 0 < x) : log x ≤ (3/8)*x := by
  have h := (log_le_iff_le_exp (by norm_num : 0 < (8/3:ℝ))).mpr
    (by linarith [exp_one_gt_d9] : (8/3:ℝ) ≤ exp 1)
  linarith [log_tan hx (by norm_num : (0:ℝ) < 8/3)]

theorem log_easy' {x : ℝ} (hx : 0 < x) : log x ≤ (5/8)*x - 1/2 := by
  have h : (8/5:ℝ) ≤ exp (1/2) := by
    have he : exp (1/2) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_gt_d9, exp_pos (1/2)]
  linarith [(log_le_iff_le_exp (by norm_num : (0:ℝ) < 8/5)).mpr h,
    log_tan hx (by norm_num : (0:ℝ) < 8/5)]

theorem curve_rough {n s : ℝ} (hn : 1 < n) (hs : 2 ≤ s) :
    curve n s ≤ n * log n - n * log (log n) := by
  have hs' : 0 < s := by linarith
  have hn' : 0 < n := by linarith
  have ht := log_pos hn
  have hlog : 1/2 ≤ log s := by linarith [log_le_log (by norm_num) hs,log_two_gt_d9]
  unfold curve
  have hh : log s - (log n - log (log n)) = log (s * log n / n) := by
    rw [log_div (by positivity) hn'.ne', log_mul hs'.ne' ht.ne']; ring
  by_cases h : log s ≤ log n - log (log n)
  · nlinarith [mul_le_mul_of_nonneg_left h hn'.le]
  have hz : (3/8)*log n + 1/2 ≤ log s := by linarith [log_easy' ht]
  have hcomp := log_easy (by positivity : 0 < s*log n/n)
  rw [← hh] at hcomp
  have hr := mul_le_mul_of_nonneg_right hcomp hn'.le
  rw [mul_assoc, div_mul_cancel₀ _ hn'.ne'] at hr
  nlinarith [mul_le_mul_of_nonneg_left hz hs'.le]

theorem rough_budget {n : ℕ} (hn : 3 ≤ n) :
    3 * log ((n:ℝ)+1) + log ((2:ℝ)^(n-1)) ≤ 2*n := by
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  rw [log_pow, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith [log_tan (by positivity : 0 < (n:ℝ)+1) (by norm_num : (0:ℝ) < 4), log_two_lt_d9]

/-- The logarithmic equation avoids a dependency on a special function library. -/
theorem root {n : ℝ} (hn : 0 < n) (hl : 1 ≤ log n) :
    ∃ w : ℝ, 1 < w ∧ w + log w = log n + 1/2 ∧
      (∀ v : ℝ, 1 < v → v + log v = log n + 1/2 → v = w) ∧
      w * exp w = n * √(exp 1) := by
  let u := log n + 1/2
  have hu : 1 < u := by unfold u; linarith
  have hc : ContinuousOn (fun x : ℝ => x + log x) (Set.Icc 1 u) := by
    apply continuousOn_id.add
    exact continuousOn_log.mono (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hu.le hc
    (show u ∈ Set.Icc (1 + log 1) (u + log u) from
      ⟨by simpa using hu.le, le_add_of_nonneg_right (log_nonneg hu.le)⟩)
  change w + log w = log n + 1/2 at he
  have hw' : 1 < w := by
    rcases hw.1.eq_or_lt with hw | h
    · subst w; rw [log_one] at he; linarith
    · exact h
  refine ⟨w,hw',he,?_,?_⟩
  · intro v hv he'
    rcases lt_trichotomy v w with h|h|h
    · linarith [log_lt_log (by linarith : 0 < v) h]
    · exact h
    · linarith [log_lt_log (by linarith : 0 < w) h]
  · apply log_injOn_pos (by exact mul_pos (by linarith) (exp_pos _)) (show 0 < n * √(exp 1) by positivity)
    rw [log_mul (by linarith) (exp_pos _).ne', log_exp, log_mul hn.ne' (by positivity),
      log_sqrt (exp_pos _).le, log_exp]
    linarith

theorem curve_max {n s w : ℝ} (hn : 0 < n) (hs : 0 < s) (hw : 1 < w)
    (he : w + log w = log n + 1/2) :
    curve n s ≤ n*(w + 1/w - 3/2) := by
  have hw' : 0 < w := by linarith
  have ha : 0 < n/w := by positivity
  have hlog : log (n/w) = w - 1/2 := by rw [log_div hn.ne' hw'.ne']; linarith
  have h1 := mul_le_mul_of_nonneg_left (log_tan hs ha) hn.le
  have h2 := mul_le_mul_of_nonneg_left (log_tan ha hs) hs.le
  rw [hlog, mul_sub, mul_add, show n * (s / (n/w)) = s*w by field_simp] at h1
  rw [hlog, mul_sub, mul_sub, mul_add, mul_div_cancel₀ _ hs.ne'] at h2
  unfold curve
  rw [mul_sub, mul_add, mul_one_div]
  linarith

theorem log_large {t : ℝ} (ht : 201 ≤ t) : 4 ≤ log t ∧ log t ≤ t/10 := by
  have ht' : 0 < t := by linarith
  have h4 : exp 4 ≤ t := by
    have he : exp 4 = (exp 1)^4 := by rw [← exp_nat_mul]; norm_num
    rw [he]
    exact (pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 4).trans
      (by linarith)
  have h10 : log 10 ≤ 4 := by
    have h := log_le_log (show (0:ℝ)<10 by norm_num) (by norm_num : (10:ℝ) ≤ 2^4)
    rw [log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  refine ⟨(le_log_iff_exp_le ht').mpr h4, ?_⟩
  have h100 : log 100 = 2*log 10 := by
    rw [show (100:ℝ)=10^2 by norm_num, log_pow]; norm_num
  linarith [log_tan ht' (by norm_num : (0:ℝ)<100)]

theorem root_estimate {t w : ℝ} (ht : 201 ≤ t) (hw : 1 < w) (he : w + log w = t + 1/2) :
    w + 1/w - 3/2 ≤ t - log t - 1 + (3/2)*log t / t := by
  have ht' : 0 < t := by linarith
  have hw' : 0 < w := by linarith
  obtain ⟨h1,h2⟩ := log_large ht
  have hwt : w ≤ t := by
    by_contra! h; linarith [log_lt_log ht' h]
  have hl := log_le_log hw' hwt
  have hwlo : 9/10*t ≤ w := by linarith
  have h3 : (t - w + 1)/w ≤ 3/2*log t / t := by
    rw [div_le_div_iff₀ hw' ht']
    nlinarith [mul_le_mul_of_nonneg_right (show t-w+1 ≤ log t + 1/2 by linarith) ht'.le,
      mul_le_mul_of_nonneg_right h1 ht'.le,
      mul_le_mul_of_nonneg_left hwlo (by linarith : 0 ≤ log t)]
  rw [add_div, sub_div, div_self hw'.ne'] at h3
  linarith [log_tan ht' hw']

theorem sqrt_budget {n : ℝ} (hn : 0 < n) (ht : 201 ≤ log n) :
    3 * log (n+1) ≤ √n ∧ 4 * √n ≤ 1/2 * (n * log (log n) / log n) := by
  have ht' : 0 < log n := by linarith
  have h8 : 8 * log n ≤ √n := by
    have h := pow_div_factorial_le_exp (log n / 2) (by positivity) 2
    rw [← log_sqrt hn.le, exp_log (by positivity), log_sqrt hn.le] at h
    norm_num [Nat.factorial] at h
    nlinarith
  constructor
  · have hl := log_le_log (by positivity : 0 < n + 1)
      (show n+1 ≤ 2*n by linarith [(log_pos_iff hn.le).mp ht'])
    rw [log_mul (by norm_num) hn.ne'] at hl
    linarith [log_two_lt_d9]
  · rw [← mul_div_assoc, le_div_iff₀ ht']
    have h := mul_le_mul_of_nonneg_left h8 (sqrt_nonneg n)
    rw [mul_self_sqrt hn.le] at h
    nlinarith [mul_le_mul_of_nonneg_left (log_large ht).1 hn.le]

def Majorizes (n : ℕ) (y : ℝ) :=
  ∀ A B : ℝ, 0 ≤ B →
    (∀ l ≤ n, (Fintype.card (Nat.Partition l) : ℝ) ≤ exp A) →
    (∀ s : ℕ, 1 ≤ s → s ≤ n → valAt n s ≤ B) →
    y ≤ 3 * log ((n:ℝ) + 1) + A + B

variable {n : ℕ} {y : ℝ}

theorem small_upper (h : Majorizes n y) (hn : 3 ≤ n) :
    y ≤ n * log n - n * log (log n) + 2 * (n:ℝ) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hl := log_pos hn'
  have hb : 0 ≤ n * log n - n * log (log n) := by
    rw [← mul_sub]
    exact mul_nonneg (by positivity) (by linarith [log_le_sub_one_of_pos hl])
  have he := h (log ((2:ℝ)^(n-1))) _ hb (fun _ hm => by
    rw [exp_log (by positivity)]; exact partition_rough hm)
    (fun r hs hsn => (val_le_curve hs hsn).trans (curve_rough hn' (by
      have : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hs
      linarith)))
  linarith [rough_budget hn]

theorem max_phi (hn : 3 ≤ n) : ∃ M, IsGreatest (valAt n '' Set.Icc 1 n) M ∧ 0 ≤ M := by
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image _ (valAt n) ⟨_,h1⟩
  refine ⟨valAt n m, ⟨⟨m, Finset.mem_Icc.mp hm, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨i,hi,rfl⟩; exact hmax i (Finset.mem_Icc.mpr hi)
  · apply le_trans _ (hmax _ h1)
    apply log_nonneg
    simp only [Nat.cast_one, mul_one, pow_one, Nat.factorial_one]
    rw [le_div_iff₀ (by norm_num), one_mul]
    exact le_self_pow₀ (by norm_num) (by omega)

theorem tight_upper (h : Majorizes n y) (hn : exp 201 ≤ (n:ℝ)) :
    ∃ w : ℝ, 1 < w ∧ w + log w = log n + 1/2 ∧
      (∀ v : ℝ, 1 < v → v + log v = log n + 1/2 → v = w) ∧
      w * exp w = n * √(exp 1) ∧
      ∃ M, IsGreatest (valAt n '' Set.Icc 1 n) M ∧ y ≤ M + 4 * √(n:ℝ) ∧
        M ≤ n*(w+1/w-3/2) := by
  have hn' := lt_of_lt_of_le (exp_pos _) hn
  have h3 : 3 ≤ n := by
    exact_mod_cast (show (3:ℝ) ≤ n by linarith [add_one_le_exp 201])
  have ht := (le_log_iff_exp_le hn').mpr hn
  obtain ⟨w,hw,he,huniq,hprod⟩ := root hn' (by linarith)
  obtain ⟨M,hM,hMpos⟩ := max_phi h3
  refine ⟨w,hw,he,huniq,hprod,M,hM,?_,?_⟩
  · have h' := h (3*√(n:ℝ)) _ hMpos (fun _ hl => partition_bound hl (by omega))
      (fun i hi hin => hM.2 ⟨i,⟨hi,hin⟩,rfl⟩)
    linarith [(sqrt_budget hn' ht).1]
  · obtain ⟨r,⟨hr,hrn⟩,rfl⟩ := hM.1
    exact (val_le_curve hr hrn).trans (curve_max hn' (by positivity) hw he)

theorem large_upper (h : Majorizes n y) (hn : exp 201 ≤ (n:ℝ)) :
    y ≤ n * log n - n * log (log n) - n + 2*(n * log (log n) / log n) := by
  have hn' := lt_of_lt_of_le (exp_pos _) hn
  have ht := (le_log_iff_exp_le hn').mpr hn
  obtain ⟨w,hw,he,_,_,M,_,h1,h2⟩ := tight_upper h hn
  have h3 := mul_le_mul_of_nonneg_left (root_estimate ht hw he) hn'.le
  rw [mul_add, ← mul_div_assoc, show (n:ℝ) * (3/2*log (log n)) / log n = (3/2)*(n * log (log n) / log n) by ring] at h3
  linarith [(sqrt_budget hn' ht).2]

theorem refined (h : Majorizes n y) (hn : exp 2000 ≤ (n:ℝ))
    (low : ∀ w : ℝ, 1 < w → w + log w = log n + 1/2 →
      (n:ℝ)*(w+1/w-3/2) - (n:ℝ)^(79/80 : ℝ) ≤ y) :
    (∃ w : ℝ, 1 < w ∧ w + log w = log n + 1/2 ∧
      (∀ v : ℝ, 1 < v → v + log v = log n + 1/2 → v = w) ∧
      w * exp w = n * √(exp 1) ∧
      (n:ℝ)*(w+1/w-3/2) - (n:ℝ)^(79/80 : ℝ) ≤ y ∧
      y ≤ (n:ℝ)*(w+1/w-3/2) + 4 * √(n:ℝ)) ∧
    ∃ M, IsGreatest (valAt n '' Set.Icc 1 n) M ∧ |y-M| ≤ (n:ℝ)^(79/80 : ℝ) := by
  obtain ⟨w,hw,he,huniq,hprod,M,hM,h1,h2⟩ := tight_upper h
    ((exp_le_exp.mpr (by norm_num : (201:ℝ) ≤ 2000)).trans hn)
  have hn' := lt_of_lt_of_le (exp_pos _) hn
  have ht := (le_log_iff_exp_le hn').mpr hn
  have hs : 4*√(n:ℝ) ≤ (n:ℝ)^(79/80 : ℝ) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hn', rpow_def_of_pos hn',
      ← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (exp_pos _).ne', log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h3 := low w hw he
  exact ⟨⟨w,hw,he,huniq,hprod,h3,by linarith⟩, M,hM,abs_le.mpr ⟨by linarith,by linarith⟩⟩

open Asymptotics Filter Topology

theorem consequences {f : ℕ → ℕ} (hf : ∀ n, 0 < f n)
    (h : ∀ n : ℕ, exp 201 ≤ (n:ℝ) →
      n * log n - n * log (log n) - n + (1/2)*(n * log (log n) / log n) ≤ log (f n) ∧
      log (f n) ≤ n * log n - n * log (log n) - n + 2*(n * log (log n) / log n)) :
    IsBigO atTop (fun n : ℕ => log (f n) - (n * log n - n * log (log n) - n))
      (fun n : ℕ => n * log (log n) / log n) ∧
    IsEquivalent atTop (fun n : ℕ => (f n:ℝ)^(1/(n:ℝ)))
      (fun n : ℕ => (n:ℝ)/(exp 1 * log n)) := by
  have hn : ∀ᶠ n : ℕ in atTop, exp 201 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  constructor
  · refine isBigO_iff.mpr ⟨2,?_⟩
    filter_upwards [hn] with n h201
    obtain ⟨hl,hu⟩ := h n h201
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    have h1 := le_abs_self ((n:ℝ)*log (log n)/log n)
    have h2 := neg_le_abs ((n:ℝ)*log (log n)/log n)
    constructor <;> linarith
  · let g (n : ℕ) := log (f n) / n - (log n - log (log n) - 1)
    have hlog : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hg : Tendsto g atTop (𝓝 0) := by
      have ha := hlog.const_mul (1/2)
      have hb := hlog.const_mul 2
      rw [mul_zero] at ha hb
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
      · filter_upwards [hn] with n h201
        have hpos := lt_of_lt_of_le (exp_pos _) h201
        unfold g
        rw [le_sub_iff_add_le, le_div_iff₀ hpos]
        have hh := (h _ h201).1
        rw [mul_div_assoc] at hh
        linarith
      · filter_upwards [hn] with n h201
        have hpos := lt_of_lt_of_le (exp_pos _) h201
        unfold g
        rw [sub_le_iff_le_add, div_le_iff₀ hpos]
        have hh := (h _ h201).2
        rw [mul_div_assoc] at hh
        linarith
    apply isEquivalent_of_tendsto_one
    have hgexp := hg.rexp
    rw [Real.exp_zero] at hgexp
    refine hgexp.congr' ?_
    filter_upwards [hn] with n h201
    have hpos := lt_of_lt_of_le (exp_pos _) h201
    have hl : 0 < log n := by linarith [(le_log_iff_exp_le hpos).mpr h201]
    have hf' : 0 < (f n : ℝ) := by exact_mod_cast hf n
    change exp (g n) = (f n:ℝ)^(1/(n:ℝ)) / ((n:ℝ)/(exp 1 * log n))
    unfold g
    rw [rpow_def_of_pos hf', mul_one_div, exp_sub, exp_sub, exp_sub, exp_log hpos, exp_log hl]
    ring

end Kourovka1256.Rates
