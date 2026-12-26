module
public import Cuts

@[expose] public section
namespace Kourovka1256.Tally
open Finset Kourovka1256.Tree
noncomputable section

variable {l r d D : ℕ}
abbrev Pattern (r l : ℕ) := Fin l → Fin r
abbrev Bits (l : ℕ) := Fin l → Bool

def signed (g : Pattern r l) (t : Bits l) : Signed r l := fun i => (g i,t i)

def collisions (g : Pattern r l) := univ.filter fun i => g i = g (finRotate l i)

theorem collisions_sum (g : Pattern r l) :
    (#(collisions g):ℝ) = ∑ i, flag (g i = g (finRotate l i)) := by
  rw [← mass, mass_eq]; rfl

theorem same_index (g : Pattern r l) (h : fits d D g) (i : Fin l) (p : Order l) :
    ∑ j, flag (g (p i) = g (p j)) ≤ (D:ℝ) := by
  rw [Equiv.sum_comp p (fun j => flag (g (p i) = g j))]
  simp only [flag,← Nat.cast_sum,eq_comm (a := g (p i))]
  exact_mod_cast (h (g (p i))).2

theorem one_collision (g : Pattern r l) (h : fits d D g) (i a : Fin l) (ha : a ≠ i) :
    ((l:ℝ)-1) * mass (fun p : Order l => g (p i) = g (p a)) ≤ D * (Fintype.card (Order l):ℝ) := by
  have he (j : Fin l) (hj : j ≠ i) : mass (fun p : Order l => g (p i) = g (p a)) =
      mass (fun p : Order l => g (p i) = g (p j)) := by
    apply mass_map (Equiv.mulRight (Equiv.swap a j))
    intro p
    change _ ↔ g ((p * Equiv.swap a j) i) = g ((p * Equiv.swap a j) j)
    simp [Equiv.swap_apply_of_ne_of_ne ha.symm hj.symm]
  have hc : (#(univ.erase i):ℝ) = l-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ j ∈ univ.erase i, mass (fun p : Order l => g (p i) = g (p j)) :=
      sum_congr rfl fun j hj => he j (mem_erase.mp hj).1
    _ ≤ ∑ j, mass (fun p : Order l => g (p i) = g (p j)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mass_pos _)
    _ ≤ _ := by
      unfold mass
      rw [sum_comm]
      simpa [mul_comm] using sum_le_sum (s := univ) fun p _ => same_index g h i p

theorem expected_collisions {g : Pattern r l} (h : fits d D g) (hl : 100 ≤ l) :
    ∑ p : Order l, (#(collisions (g ∘ p)):ℝ) ≤ 21/20*D * (Fintype.card (Order l):ℝ) := by
  have hl' : 100 ≤ (l:ℝ) := by exact_mod_cast hl
  have he (i : Fin l) : finRotate l i ≠ i := by
    have hs := support_finRotate_of_le (show 2 ≤ l by omega)
    exact Equiv.Perm.mem_support.mp (by rw [hs]; simp)
  simp_rw [collisions_sum,Function.comp_apply]
  rw [sum_comm]
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ)-1 by linarith)
  rw [mul_sum]
  apply le_trans (sum_le_sum fun i _ => one_collision g h i _ (he i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right hl' (show 0 ≤ (D:ℝ) * Fintype.card (Order l) by positivity),
    show 0 ≤ (D:ℝ)*Fintype.card (Order l) by positivity]

def codeBits (g : Pattern r l) (t : Bits l) (i : ↥(collisions g)) := xor (t i) (t (finRotate l i))

theorem xor_aux (a b c d : Bool) (h : xor a b = xor c d) : xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem clean_count (g : Pattern r l) :
    (2:ℝ)^l ≤ 2^#(collisions g) * mass (fun t => clean (signed g t)) := by
  classical
  let pick := Function.invFun (codeBits g)
  let mix (t : Bits l) := fun i => xor (t i) (pick (codeBits g t) i)
  have hm (t) : clean (signed g (mix t)) := by
    intro i hi
    have h : g i = g (finRotate l i) := congrArg Prod.fst hi
    have hc := congrFun (Function.invFun_eq (f := codeBits g) (show ∃ v, codeBits g v = codeBits g t from ⟨_,rfl⟩))
      (⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩ : ↥(collisions g))
    have he : mix t i = mix t (finRotate l i) := xor_aux _ _ _ _ hc.symm
    have he' : (!(mix t i)) = mix t (finRotate l i) := congrArg Prod.snd hi
    rw [← he] at he'
    simp at he'
  let W := {t : Bits l // clean (signed g t)}
  let f (t : Bits l) : (↥(collisions g) → Bool) × W := (codeBits g t,⟨mix t,hm t⟩)
  have hi : Function.Injective f := by
    intro t u he
    have h1 : codeBits g t = codeBits g u := congrArg Prod.fst he
    have h2 : mix t = mix u := congrArg (fun x => x.2.val) he
    funext i
    have h3 := congrFun h2 i
    unfold mix at h3
    rw [h1] at h3
    generalize pick (codeBits g u) i = a at h3
    cases a <;> simpa using h3
  rw [mass_card]
  have hcard := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod] at hcard
  have hh : Nat.card (Bits l) = 2^l := by simp [Bits,Nat.card_eq_fintype_card]
  have hj : Nat.card (↥(collisions g) → Bool) = 2^#(collisions g) := by simp [Nat.card_eq_fintype_card]
  rw [hh,hj] at hcard
  exact_mod_cast hcard

theorem few (g : Pattern r l) (hl : 100 ≤ l) (h : fits d D g) (hd : 0 < D) :
    (Fintype.card (Order l):ℝ) ≤ 8 * mass (fun p : Order l => #(collisions (g ∘ p)) ≤ loss D) := by
  have he (p : Order l) : 6*(D:ℝ) ≤ 6*D*flag (#(collisions (g ∘ p)) ≤ loss D) + 5*#(collisions (g ∘ p)) := by
    by_cases h1 : #(collisions (g ∘ p)) ≤ loss D
    · simp [h1]
    rw [eq_false h1,flag_false,mul_zero,zero_add]
    exact_mod_cast (show 6*D ≤ 5*#(collisions (g ∘ p)) by unfold loss at h1; omega)
  have h1 := sum_le_sum (s := univ) (fun p _ => he p)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at h1
  unfold mass
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ) by positivity)
  linarith [expected_collisions h hl]

end
end Kourovka1256.Tally
