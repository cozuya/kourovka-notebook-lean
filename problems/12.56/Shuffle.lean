module
public import Mass

@[expose] public section
namespace Kourovka1256.Tally
open Finset Equiv
noncomputable section
variable {l : ℕ}

abbrev Order (l : ℕ) := Equiv.Perm (Fin l)

def lands (S V : Finset (Fin l)) (p : Order l) := ∀ i ∈ S, p i ∈ V

theorem lands_step (S V : Finset (Fin l)) {i : Fin l} (hi : i ∉ S) :
    l * mass (lands (insert i S) V) ≤ (#V : ℝ) * mass (lands S V) := by
  have h (j : Fin l) : mass (lands (insert i S) V) ≤ mass (lands (insert j S) V) := by
    by_cases hj : j ∈ S
    · rw [insert_eq_of_mem hj]
      exact mass_mono fun p hp k hk => hp k (mem_insert_of_mem hk)
    apply le_of_eq
    apply mass_map (Equiv.mulRight (Equiv.swap i j))
    intro p
    have he (x) (hx : x ∈ S) : Equiv.swap i j x = x := swap_apply_of_ne_of_ne
      (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    change lands (insert i S) V p ↔ lands (insert j S) V (p * Equiv.swap i j)
    simp only [lands,forall_mem_insert,Equiv.Perm.mul_apply,swap_apply_right]
    exact and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx => by rw [he x hx]
  have h1 (j : Fin l) (p : Order l) :
      flag (lands (insert j S) V p) = flag (p j ∈ V) * flag (lands S V p) := by
    simp [lands,flag_and]
  have h2 (p : Order l) : ∑ j, flag (p j ∈ V) = (#V:ℝ) := by
    rw [Equiv.sum_comp p (fun i => flag (i ∈ V))]
    change mass (fun i => i ∈ V) = _
    rw [mass_eq]; simp
  have ht := sum_le_sum (s := univ) fun j _ => h j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mass,h1] at ht
  rw [sum_comm] at ht
  simp_rw [← Finset.sum_mul,h2,← Finset.mul_sum] at ht
  simpa only [mass,h1] using ht

theorem lands_mass (S V : Finset (Fin l)) (hl : 0 < (l:ℝ)) :
    mass (lands S V) ≤ ((#V : ℝ)/l)^#S * Fintype.card (Order l) := by
  induction S using Finset.induction_on with
  | empty => simp [mass,lands]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm]
    exact lands_step S V hi

def arrivals (U V : Finset (Fin l)) (p : Order l) := #{i ∈ U | p i ∈ V}

theorem arrivals_prod (U V : Finset (Fin l)) (p : Order l) (c : ℝ) :
    (1+c)^arrivals U V p = ∑ S ∈ U.powerset, c^#S * flag (lands S V p) := by
  have h : (1+c)^arrivals U V p = ∏ i ∈ U, (1 + c * flag (p i ∈ V)) := by
    rw [show (fun i => (1 + c * flag (p i ∈ V))) =
      fun i => if p i ∈ V then 1+c else 1 by funext i; by_cases h : p i ∈ V <;> simp [h]]
    rw [Finset.prod_ite (fun _ => 1+c) (fun _ => 1)]
    simp [arrivals]
  rw [h,prod_one_add]
  apply sum_congr rfl
  intro S _
  rw [prod_mul_distrib,prod_const]
  by_cases he : lands S V p
  · rw [eq_true he,flag_true,prod_eq_one (fun i hi => by simp [he _ hi])]
  · have hn := he
    unfold lands at hn; push Not at hn
    obtain ⟨i,hi,hv⟩ := hn
    rw [eq_false he,flag_false,prod_eq_zero hi (by simp [hv])]

theorem exponential (U V : Finset (Fin l)) (hl : 0 < (l:ℝ)) (c : ℝ) (hc : 0 ≤ c) :
    ∑ p : Order l, (1+c)^arrivals U V p ≤ (1+c*(#V/l:ℝ))^#U * Fintype.card (Order l) := by
  simp_rw [arrivals_prod U V _ c]
  rw [sum_comm]
  have h : (1+c*(#V/l:ℝ))^#U = ∑ S ∈ U.powerset, (c*(#V/l:ℝ))^#S := by
    simpa only [prod_const] using (prod_one_add (f := fun _ => c*(#V/l:ℝ)) U)
  rw [h,sum_mul]
  apply sum_le_sum
  intro S _
  rw [← mul_sum,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lands_mass S V hl) (by positivity)

theorem tail (U V : Finset (Fin l)) (hl : 0 < (l:ℝ)) (hv : 0 < (#V:ℝ)) (j b : ℕ)
    (hu : #U ≤ j+b) :
    mass (fun p => j ≤ arrivals U V p) * (((l:ℝ)+#V)/(2*#V))^j ≤
      2^b * (Fintype.card (Order l) : ℝ) := by
  have h := exponential U V hl (l/#V) (by positivity)
  rw [show (1+(l:ℝ)/#V*(#V/l)) = 2 by field_simp; ring] at h
  have h1 : mass (fun p => j ≤ arrivals U V p) * (1+(l:ℝ)/#V)^j ≤
      ∑ p : Order l, (1+(l:ℝ)/#V)^arrivals U V p := by
    unfold mass
    rw [sum_mul]
    apply sum_le_sum
    intro p _
    dsimp only
    by_cases h2 : j ≤ arrivals U V p
    · rw [eq_true h2,flag_true,one_mul]
      exact pow_le_pow_right₀ (by simp; positivity) h2
    rw [eq_false h2,flag_false,zero_mul]; positivity
  have h2 := h1.trans (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu) (by positivity)))
  rw [show ((l:ℝ)+#V)/(2*#V) = (1+(l:ℝ)/#V)/2 by field_simp; ring,div_pow,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [pow_add] at h2
  convert h2 using 1
  ring

end
end Kourovka1256.Tally
