module
public import Cyclic
public import Rigidity

@[expose] public section
namespace Kourovka1256.Tally
open Finset Kourovka1256.Tree
noncomputable section

variable {r l d D : ℕ}

def pre {A : Type} (p : Order l) : Equiv.Perm (Fin l → A) :=
  Equiv.arrowCongr p.symm (Equiv.refl _)

theorem available {g : Pattern r l} (h : Window r l d D) (hf : fits d D g) :
    (2:ℝ)^l * Fintype.card (Order l) ≤ 8 * 2^loss D *
      ∑ p : Order l, mass (fun t => clean (signed g t ∘ p)) := by
  have he (p : Order l) :
      (2:ℝ)^l * flag (#(collisions (g ∘ p)) ≤ loss D) ≤ 2^loss D * mass (fun t => clean (signed g t ∘ p)) := by
    by_cases hc : #(collisions (g ∘ p)) ≤ loss D
    · rw [eq_true hc,flag_true,mul_one]
      have h1 : mass (fun t => clean (signed g t ∘ p)) = mass (fun t => clean (signed (g ∘ p) t)) :=
        mass_map (pre p) (fun _ => Iff.rfl)
      rw [h1]
      exact (clean_count _).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hc) (mass_pos _))
    rw [eq_false hc,flag_false,mul_zero]
    exact mul_nonneg (by positivity) (mass_pos _)
  have h1 := sum_le_sum (s := univ) fun p _ => he p
  rw [← Finset.mul_sum,← Finset.mul_sum] at h1
  have hb := h.basic
  have h2 := mul_le_mul_of_nonneg_left (few g hb.2.1 hf (by omega)) (show (0:ℝ) ≤ 2^l by positivity)
  unfold mass at h2
  linarith

theorem plenty {g : Pattern r l} (h : Window r l d D) (hf : fits d D g) :
    (2:ℝ)^l * Fintype.card (Order l) ≤ 16 * 2^loss D *
      ∑ p : Order l, mass (fun t => Good d D (signed g t ∘ p)) := by
  have hb (t : Bits l) := tail_all (f := signed g t) h hf
  have h1 := sum_le_sum (s := univ) fun t _ => hb t
  rw [← Finset.mul_sum,sum_const, card_univ, nsmul_eq_mul,
    show Fintype.card (Bits l) = 2^l by simp [Bits]] at h1
  push_cast at h1
  change 16*(2:ℝ)^loss D * (∑ t : Bits l, ∑ p : Order l, flag (lacks d D (signed g t ∘ p))) ≤ _ at h1
  rw [sum_comm] at h1
  have he (p : Order l) (t : Bits l) : flag (clean (signed g t ∘ p)) ≤
      flag (Good d D (signed g t ∘ p)) + flag (lacks d D (signed g t ∘ p)) := by
    by_cases hh : lacks d D (signed g t ∘ p)
    · rw [eq_true hh,flag_true]; exact (flag_le _).trans (le_add_of_nonneg_left (flag_pos _))
    rw [eq_false hh,flag_false,add_zero]
    exact flag_mono fun hc => ⟨hc,hf.comp p,fun S hs ht => lt_of_not_ge (fun h' => hh ⟨S,hs,ht,h'⟩)⟩
  have h2 := sum_le_sum (s := univ) fun p _ => sum_le_sum (s := univ) fun t _ => he p t
  simp only [sum_add_distrib] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 16*2^loss D by positivity)
  have h4 := available h hf
  unfold mass at h4 ⊢
  linarith only [h1,h3,h4]

def patterns (r l d D : ℕ) : ℝ := mass (fun g : Pattern r l => fits d D g)

def goods (r l d D : ℕ) : ℝ := mass (fun f : Signed r l => Good d D f)

def joinEquiv (p : Order l) : (Pattern r l × Bits l) ≃ Signed r l where
  toFun a := signed a.1 a.2 ∘ p
  invFun f := (Prod.fst ∘ f ∘ p.symm,Prod.snd ∘ f ∘ p.symm)
  left_inv a := by ext <;> simp [signed]
  right_inv f := by funext i; simp [signed]

theorem lower_goods (h : Window r l d D) :
    patterns r l d D * 2^l ≤ 16 * 2^loss D * goods r l d D := by
  have he (g : Pattern r l) : flag (fits d D g) * ((2:ℝ)^l * Fintype.card (Order l)) ≤
      16 * 2^loss D * ∑ p : Order l, mass (fun t => Good d D (signed g t ∘ p)) := by
    by_cases hf : fits d D g
    · rw [eq_true hf,flag_true,one_mul]; exact plenty h hf
    rw [eq_false hf,flag_false,zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => mass_pos _)
  have h1 := sum_le_sum (s := univ) fun g _ => he g
  rw [← sum_mul,← Finset.mul_sum,sum_comm (s := univ) (t := univ)] at h1
  have h2 (p : Order l) : (∑ g : Pattern r l, mass (fun t => Good d D (signed g t ∘ p))) =
      goods r l d D := by
    unfold goods
    rw [← mass_map (joinEquiv p) (p := fun a => Good d D (signed a.1 a.2 ∘ p)) (fun _ => Iff.rfl)]
    simp only [mass,Fintype.sum_prod_type]
  simp_rw [h2] at h1
  rw [sum_const,card_univ,nsmul_eq_mul] at h1
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card (Order l):ℝ) by positivity)
  unfold patterns goods mass
  unfold goods mass at h1
  linarith only [h1]

theorem class_count (h : Window r l d D) {X : Type} [Finite X] (a : Signed r l → X)
    (ha : ∀ f g, a f = a g → Nonempty (Mark.M (spelled f) ≃* Mark.M (spelled g))) :
    goods r l d D ≤ (Nat.card X:ℝ) * ((r.factorial:ℝ) * 2^r * (2*l)) := by
  classical
  let W := {f : Signed r l // Good d D f}
  have hb := h.basic
  by_cases he : Nonempty W
  · let b (f : W) := a f.val
    let get := Function.invFun b
    have hx (f : W) : ∃ t, List.ofFn f.val = view (get (b f)).val t := by
      obtain ⟨iso⟩ := ha f.val (get (b f)).val (Function.invFun_eq (f := b) ⟨f,rfl⟩).symm
      exact rigid (by omega) (by omega) f.property (get (b f)).property iso
    choose t ht using hx
    have hi : Function.Injective (fun f => (b f,t f)) := by
      intro f g hfg
      obtain ⟨h1,h2⟩ := Prod.mk.inj hfg
      apply Subtype.ext
      apply List.ofFn_injective
      rw [ht f,ht g,h1,h2]
    have h1 := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_prod,show Nat.card (Ticket r l) = r.factorial * 2^r * (2*l) by
      simp [Ticket,Rank.Label,Nat.card_eq_fintype_card,Fintype.card_perm]] at h1
    rw [goods,mass_card]
    exact_mod_cast h1
  · have : IsEmpty W := not_nonempty_iff.mp he
    rw [goods,mass_card,show Nat.card W = 0 by simp]
    simp only [Nat.cast_zero]; positivity

end
end Kourovka1256.Tally
