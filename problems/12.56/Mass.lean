module
public import Turns

@[expose] public section
namespace Kourovka1256.Tally
open Kourovka1256.Tree Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def flag (p : Prop) : ℝ := hit p
@[simp] theorem flag_true : flag True = 1 := by simp [flag]
@[simp] theorem flag_false : flag False = 0 := by simp [flag]

theorem flag_pos (p : Prop) : 0 ≤ flag p := Nat.cast_nonneg _
theorem flag_le (p : Prop) : flag p ≤ 1 := by by_cases h : p <;> simp [h]

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [hp,h hp]
  simpa [hp] using flag_pos q

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by by_cases h : p <;> simp [h]

def mass (p : I → Prop) : ℝ := ∑ i, flag (p i)

theorem mass_eq (p : I → Prop) [DecidablePred p] : mass p = #{i | p i} := by
  simp only [mass,flag,← Nat.cast_sum,hit_sum p]

theorem mass_card (p : I → Prop) : mass p = Nat.card {i // p i} := by
  classical
  rw [mass_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem mass_const (h : I → Prop) (ht : ∀ i, h i) : mass h = Fintype.card I := by simp [mass,ht]

theorem mass_mono {p q : I → Prop} (h : ∀ i, p i → q i) : mass p ≤ mass q :=
  sum_le_sum fun i _ => flag_mono (h i)

theorem mass_map (e : I ≃ J) {p : I → Prop} {q : J → Prop} (h : ∀ i, p i ↔ q (e i)) :
    mass p = mass q := by
  unfold mass
  simp_rw [h]
  exact Equiv.sum_comp e (fun j => flag (q j))

theorem mass_bounded (p : I → Prop) (q : J → Prop) (f : I → J) (hi : Function.Injective f)
    (h : ∀ i, p i → q (f i)) : mass p ≤ mass q := by
  rw [mass_card,mass_card]
  exact_mod_cast Nat.card_le_card_of_injective (fun x : {i // p i} => (⟨f x,h x x.property⟩ : {j // q j}))
    (by intro a b he; exact Subtype.ext (hi (congrArg Subtype.val he)))

theorem mass_prod (p : I → Prop) (q : J → Prop) :
    mass (fun a : I × J => p a.1 ∧ q a.2) = mass p * mass q := by
  simp only [mass,Fintype.sum_prod_type,flag_and,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]

theorem mass_pos (p : I → Prop) : 0 ≤ mass p := sum_nonneg fun _ _ => flag_pos _

omit [Fintype J] in
theorem mass_union {p : I → Prop} (s : Finset J) (q : J → I → Prop)
    (h : ∀ i, p i → ∃ j ∈ s, q j i) : mass p ≤ ∑ j ∈ s, mass (q j) := by
  unfold mass
  rw [sum_comm (s := s)]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : p i
  · obtain ⟨j,hj,hji⟩ := h i hi
    exact (flag_mono (fun _ => hji)).trans (single_le_sum (f := fun j => flag (q j i)) (fun _ _ => flag_pos _) hj)
  · simpa [hi] using sum_nonneg (s := s) (f := fun j => flag (q j i)) fun _ _ => flag_pos _

end
end Kourovka1256.Tally
