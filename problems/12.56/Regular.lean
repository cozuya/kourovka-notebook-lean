module
public import Lower

@[expose] public section
namespace Kourovka1256.Tally
open Finset Real Rates Kourovka1256.Tree
variable {r l d n N : ℕ}

theorem base_pattern (he : l = r*d) : ∃ g : Pattern r l, ∀ i, deg g i = d := by
  obtain ⟨e⟩ := Fintype.card_eq.mp (show Fintype.card (Fin l) = Fintype.card (Fin r × Fin d) by simp [he])
  refine ⟨Prod.fst ∘ e,fun i => ?_⟩
  change (∑ j, hit ((e j).1 = i)) = d
  rw [Equiv.sum_comp e (fun j => hit (j.1 = i)),Fintype.sum_prod_type]
  have h (j : Fin r) : hit (j = i) = if j = i then 1 else 0 := by by_cases h : j = i <;> simp [h]
  simp [h]

theorem regular_count (he : l = r*d) : (l.factorial:ℝ) ≤ patterns r l d d * d.factorial^r := by
  classical
  obtain ⟨g,hg⟩ := base_pattern he
  have hf : fits d d g := fun i => by simp [hg]
  let W := {f : Pattern r l // fits d d f}
  let T := {p : Order l // g ∘ p = g}
  let enc (p : Order l) : W := ⟨_,hf.comp p⟩
  let get := Function.invFun enc
  have h1 (p : Order l) : g ∘ (p * (get (enc p))⁻¹) = g := by
    have h2 : g ∘ get (enc p) = g ∘ p := congrArg Subtype.val (Function.invFun_eq (f := enc) ⟨p,rfl⟩)
    funext i
    change (g ∘ p) ((get (enc p))⁻¹ i) = _
    rw [← h2]; simp
  let f (p : Order l) : W × T := (enc p,⟨_,h1 p⟩)
  have hi : Function.Injective f := by
    intro p q h
    have h2 : enc p = enc q := congrArg Prod.fst h
    have h3 : p * (get (enc p))⁻¹ = q * (get (enc q))⁻¹ := congrArg (fun u => u.2.val) h
    rw [h2] at h3
    exact mul_right_cancel h3
  have hc : Nat.card T = d.factorial^r := by
    change Nat.card {p : Equiv.Perm (Fin l) // g ∘ p = g} = _
    rw [Nat.card_eq_fintype_card,DomMulAct.stabilizer_card]
    have h2 (i : Fin r) : Fintype.card {x // g x = i} = d := by
      rw [Fintype.card_subtype,← hit_sum]; exact hg i
    simp [h2]
  have h3 := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,hc,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at h3
  rw [patterns,mass_card]
  exact_mod_cast h3

theorem regular_patterns (hr : 0 < r) (hd : 0 < d) (he : l = r*d) :
    0 < patterns r l d d ∧ l*log r - r*(1/2*log d + 1) ≤ log (patterns r l d d) := by
  have hl : 0 < l := he.symm ▸ Nat.mul_pos hr hd
  have h := regular_count he
  have hp : 0 < patterns r l d d := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h) (by positivity)
  have h1 := log_le_log (by positivity) h
  have h2 := log_fact_ge hl
  rw [log_mul hp.ne' (by positivity),log_pow] at h1
  rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity)] at h2
  rw [he] at h1
  refine ⟨hp,?_⟩
  rw [he,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left (log_fact_le hd) (Nat.cast_nonneg (α := ℝ) r)]

theorem Lower.regular (h : Lower n N) (hr : 175 ≤ r) (hd : 120 ≤ d) (he : r*(d+1)+9 ≤ n) :
    ((r:ℝ)*d-r)*log (2*r) - r*(1/2*log d) - (d+2*log n+6) ≤ log N := by
  have hw : Window r (r*d) d d := by
    refine ⟨d,by push_cast; rfl,by exact_mod_cast hr,by exact_mod_cast hd,?_,?_,le_rfl,Or.inl ⟨rfl,rfl⟩⟩ <;>
      linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨hp,hc⟩ := regular_patterns (r := r) (d := d) (by omega) (by omega) rfl
  rw [Nat.mul_add,Nat.mul_one,add_comm (r*d)] at he
  have h1 := h.logbound hw he hp hc
  rw [Nat.cast_mul] at h1
  linarith

end Kourovka1256.Tally
