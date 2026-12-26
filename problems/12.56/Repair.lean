module
public import Lower

@[expose] public section
namespace Kourovka1256.Tally
open Finset Kourovka1256.Tree
noncomputable section
variable {l r d D : ℕ}

def penalty (d D k : ℕ) := d-k + (k-D)

def gap (d D : ℕ) (g : Pattern r l) := ∑ i, penalty d D (deg g i)

theorem deg_sum (g : Pattern r l) : ∑ i, deg g i = l := by
  unfold deg
  rw [sum_comm]
  have he (x : Fin r) (i) : hit (x = i) = if x = i then 1 else 0 := by by_cases h : x=i <;> simp [h]
  simp [he]

theorem update_deg (g : Pattern r l) (j : Fin l) (x i : Fin r) :
    deg (Function.update g j x) i + hit (g j = i) = deg g i + hit (x = i) := by
  unfold deg
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ (fun t => hit (g t = i)) (mem_univ j)]
  have he (t) (ht : t ∈ univ.erase j) : hit (Function.update g j x t = i) = hit (g t = i) := by
    rw [Function.update_of_ne (mem_erase.mp ht).1]
  rw [sum_congr rfl he, Function.update_self,add_right_comm]

theorem lower_gap {g : Pattern r l} (h : d ≤ D) (a b : Fin r) (ha : d < deg g a) (hb : deg g b < D)
    (he : D < deg g a ∨ deg g b < d) :
    ∃ j, gap d D (Function.update g j b) < gap d D g := by
  have hne : a ≠ b := by rintro rfl; omega
  have hm : 0 < #{j | g j = a} := by rw [← hit_sum]; exact lt_of_le_of_lt (Nat.zero_le d) ha
  obtain ⟨j,hj⟩ := card_pos.mp hm
  have hj' := (mem_filter.mp hj).2
  let f := Function.update g j b
  have h1 : deg f a + 1 = deg g a := by simpa [hj',hne.symm] using update_deg g j b a
  have h2 : deg f b = deg g b + 1 := by simpa [hj',hne] using update_deg g j b b
  refine ⟨j,?_⟩
  change gap d D f < _
  unfold gap penalty
  apply sum_lt_sum
  · intro i _
    by_cases hi : a = i
    · subst i; omega
    by_cases hi' : b = i
    · subst i; omega
    have hi'' : deg f i = deg g i := by simpa [hj',hi,hi'] using update_deg g j b i
    rw [hi'']
  · rcases he with h'|h'
    · exact ⟨a,mem_univ _,by omega⟩
    · exact ⟨b,mem_univ _,by omega⟩

theorem repair_step {g : Pattern r l} (h : d ≤ D) (hl : r*d < l) (hu : l < r*D)
    (hg : ¬fits d D g) : ∃ j b, gap d D (Function.update g j b) < gap d D g := by
  have hd : ∃ a, d < deg g a := by
    by_contra! hh
    have h1 := sum_le_sum (s := univ) fun i _ => hh i
    rw [deg_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h1
    omega
  have hb : ∃ b, deg g b < D := by
    by_contra! hh
    have h1 := sum_le_sum (s := univ) fun i _ => hh i
    rw [deg_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h1
    omega
  have hn : ∃ i, deg g i < d ∨ D < deg g i := by
    by_contra! hf
    exact hg hf
  obtain ⟨i,h1|h1⟩ := hn
  · obtain ⟨a,ha⟩ := hd
    obtain ⟨j,hj⟩ := lower_gap h a i ha (by omega) (Or.inr h1)
    exact ⟨j,i,hj⟩
  · obtain ⟨b,hb'⟩ := hb
    obtain ⟨j,hj⟩ := lower_gap h i b (by omega) hb' (Or.inl h1)
    exact ⟨j,b,hj⟩

def restore (g : Pattern r l) : Option (Fin l × Fin r) → Pattern r l
  | none => g
  | some (j,b) => Function.update g j b

theorem repair_mass (h : d ≤ D) (hl : r*d < l) (hu : l < r*D) (k : ℕ) :
    mass (fun g : Pattern r l => gap d D g ≤ k) ≤ patterns r l d D * ((l:ℝ)*r+1)^k := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one]
    apply mass_mono
    intro g hg
    by_contra hn
    obtain ⟨j,b,hj⟩ := repair_step h hl hu hn
    omega
  | succ k ih =>
    let W (i : ℕ) := {g : Pattern r l // gap d D g ≤ i}
    let R := Option (Fin l × Fin r)
    have he (a : W (k+1)) : ∃ b : W k × R, restore b.1.val b.2 = a.val := by
      by_cases ha : gap d D a.val ≤ k
      · exact ⟨(⟨a.val,ha⟩,none),rfl⟩
      have hn : ¬fits d D a.val := by
        intro hf
        apply ha
        have h0 (i) : penalty d D (deg a.val i) = 0 := by have := hf i; unfold penalty; omega
        simp [gap,h0]
      obtain ⟨j,b,hj⟩ := repair_step h hl hu hn
      refine ⟨(⟨_,show gap d D (Function.update a.val j b) ≤ k by have := a.property; omega⟩,some (j,a.val j)),?_⟩
      simp [restore]
    choose f hf using he
    have hi : Function.Injective f := fun a b hab => Subtype.ext (by rw [← hf a,← hf b,hab])
    have hc := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_prod,show Nat.card R = l*r+1 by simp [R,Nat.card_eq_fintype_card]] at hc
    rw [pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [mass_card,mass_card]
    exact_mod_cast hc

end
end Kourovka1256.Tally
