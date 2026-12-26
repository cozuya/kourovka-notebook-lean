module
public import TailEstimate
public import Shuffle

@[expose] public section
namespace Kourovka1256.Tally
open Finset Kourovka1256.Tree
noncomputable section

variable {l r d D : ℕ}
abbrev Signed (r l : ℕ) := Fin l → L (Fin r)
abbrev Letters (r : ℕ) := Finset (L (Fin r))

def fits (d D : ℕ) (g : Fin l → Fin r) := ∀ i, d ≤ deg g i ∧ deg g i ≤ D

theorem fits.comp {g : Fin l → Fin r} (h : fits d D g) (p : Order l) : fits d D (g ∘ p) := by
  intro i
  have he : deg (g ∘ p) i = deg g i := Equiv.sum_comp p (fun j => hit (g j = i))
  rw [he]; exact h i

def incoming (f : Signed r l) (S : Letters r) := univ.filter fun i => rev (f i) ∈ S
def outgoing (f : Signed r l) (S : Letters r) := univ.filter fun i => f i ∈ S

theorem ends (f : Signed r l) (S : Letters r) :
    #(incoming f S) + #(outgoing f S) = ∑ a ∈ S, deg (Prod.fst ∘ f) a.1 := by
  have he (x : L (Fin r)) (a : L (Fin r)) : hit (x.1 = a.1) = hit (rev x = a) + hit (x = a) := by
    rcases x with ⟨i,u⟩; rcases a with ⟨j,v⟩
    by_cases h : i = j <;> cases u <;> cases v <;> simp [rev,h]
  have hh (x : L (Fin r)) : ∑ a ∈ S, hit (x = a) = hit (x ∈ S) := by
    have h (a) : hit (x = a) = if x = a then 1 else 0 := by by_cases h : x = a <;> simp [h]
    simp_rw [h]; by_cases h : x ∈ S <;> simp [h]
  unfold incoming outgoing deg
  simp only [Function.comp_apply,he]
  rw [← hit_sum,← hit_sum,sum_comm (s := S)]
  simp_rw [sum_add_distrib,hh]

theorem bounds {f : Signed r l} (h : fits d D (Prod.fst ∘ f)) (S : Letters r) :
    #S*d ≤ #(incoming f S) + #(outgoing f S) ∧ #(incoming f S) + #(outgoing f S) ≤ #S*D := by
  rw [ends]
  exact ⟨by simpa using sum_le_sum (s := S) fun a _ => (h a.1).1,
    by simpa using sum_le_sum (s := S) fun a _ => (h a.1).2⟩

def round (p : Order l) : Order l := p * finRotate l * p⁻¹

@[simp] theorem round_p (p : Order l) (i : Fin l) : round p (p i) = p (finRotate l i) := by
  simp [round]

theorem round_inj (i : Fin l) (hi : i.val = 0) :
    Function.Injective (fun p : Order l => (round p,p i)) := by
  intro p q h
  obtain ⟨he,hi'⟩ := Prod.mk.inj h
  ext j : 1
  cases l with
  | zero => exact j.elim0
  | succ l =>
    rcases j with ⟨j,hj⟩
    induction j with
    | zero => rwa [show (⟨0,hj⟩ : Fin (l+1)) = i from Fin.ext hi.symm]
    | succ j ih =>
      have h0 : j < l := by omega
      rw [← finRotate_of_lt h0,← round_p,← round_p q,he,ih (by omega)]

theorem round_cost (hl : 0 < l) (q : Order l → Prop) :
    mass (fun p => q (round p)) ≤ mass q * l := by
  have h := mass_bounded (fun p => q (round p)) (fun x : Order l × Fin l => q x.1 ∧ True)
    _ (round_inj ⟨0,hl⟩ rfl) (fun p hp => ⟨hp,trivial⟩)
  rw [mass_prod q (fun _ => True),mass_const _ (fun _ => trivial),Fintype.card_fin] at h
  exact h

theorem cap_count (f : Signed r l) (S : Letters r) (p : Order l) :
    cap (f ∘ p) S + 2 * arrivals (incoming f S) (outgoing f S) (round p) =
      #(incoming f S) + #(outgoing f S) := by
  have h (a b : L (Fin r)) : hit (diff S a b) + 2 * hit (a ∈ S ∧ b ∈ S) = hit (a ∈ S) + hit (b ∈ S) := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [diff,ha,hb]
  have h1 : arrivals (incoming f S) (outgoing f S) (round p) =
      ∑ i, hit (rev (f (p i)) ∈ S ∧ f (p (finRotate l i)) ∈ S) := by
    unfold arrivals incoming outgoing
    rw [filter_filter,← hit_sum,← Equiv.sum_comp p (fun i => hit (rev (f i) ∈ S ∧
      round p i ∈ univ.filter (fun j => f j ∈ S)))]
    simp
  rw [h1]
  unfold incoming outgoing cap turns
  rw [Finset.mul_sum,← sum_add_distrib,← hit_sum,← hit_sum]
  simp only [Function.comp_apply,h]
  rw [sum_add_distrib,Equiv.sum_comp p (fun i => hit (rev (f i) ∈ S)),
    Equiv.sum_comp (finRotate l) (fun i => hit (f (p i) ∈ S)),Equiv.sum_comp p (fun i => hit (f i ∈ S))]

theorem arrivals_le (U V : Finset (Fin l)) (p : Order l) : arrivals U V p ≤ #U ∧ arrivals U V p ≤ #V := by
  refine ⟨card_filter_le _ _,?_⟩
  unfold arrivals
  rw [← card_image_of_injective _ p.injective]
  exact card_le_card (by rintro _ h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2)

theorem tail_cut {f : Signed r l} (h : Window r l d D) (hf : fits d D (Prod.fst ∘ f))
    (S : Letters r) (hs : 2 ≤ #S) (hsr : #S ≤ r) :
    16 * (2:ℝ)^loss D * r * ((2*r).choose #S) * mass (fun p : Order l => cap (f ∘ p) S + d ≤ 2*D) ≤
      Fintype.card (Order l) := by
  let U := incoming f S
  let V := outgoing f S
  let b := 2*D-d
  let j := (#U+#V-b+1)/2
  have hb := h.basic
  have hl : 0 < l := by omega
  have h0 (p : Order l) : cap (f ∘ p) S + d ≤ 2*D → j ≤ arrivals U V (round p) := by
    have hh : cap (f ∘ p) S + 2 * arrivals U V (round p) = #U + #V := cap_count f S p
    unfold j b; omega
  let q := fun p => j ≤ arrivals U V p
  have hc := mass_mono (p := fun p : Order l => cap (f ∘ p) S + d ≤ 2*D) h0
  have hc' := hc.trans (round_cost hl q)
  by_cases hex : ∃ p, q p
  · obtain ⟨p,hp⟩ := hex
    change j ≤ arrivals U V p at hp
    have h1 := arrivals_le U V p
    have h2 : #S*d ≤ #U + #V ∧ #U + #V ≤ #S*D := bounds hf S
    have h3 : #S*d ≤ 2*j+b := by unfold j; omega
    have h4 : 2*#V ≤ #S*D + b := by unfold j at hp; omega
    have hu : #U ≤ j + b := by unfold j at *; omega
    have h5 : 0 < #V := by
      have h6 : 2*D-d < 2*d := by
        obtain ⟨q,_,hq⟩ := h.params
        have he : 2*(D:ℝ) < 3*d := by linarith [hq.low,hq.high,hq.qp]
        have he' : 2*D < 3*d := by exact_mod_cast he
        omega
      have := Nat.mul_le_mul_right d hs
      unfold b at *; omega
    have h7 := h.tail_factor hs hsr h5 h4 h3
    have h8 := tail U V (by positivity) (by positivity) j b hu
    apply le_trans (mul_le_mul_of_nonneg_left hc' (by positivity))
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^b by positivity)
    calc
      _ = (16 * (2:ℝ)^loss D * l * r * ((2*r).choose #S) * 2^b) * mass q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (mass_pos q)
      _ ≤ _ := by rw [mul_comm, mul_comm (Fintype.card (Order l) : ℝ)]; exact h8
  · have hz : mass q = 0 := by push Not at hex; simp [mass,hex]
    rw [hz,zero_mul] at hc'
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc').trans (by positivity)

def lacks (d D : ℕ) (f : Signed r l) :=
  ∃ S : Letters r, 2 ≤ #S ∧ 2 ≤ #Sᶜ ∧ cap f S + d ≤ 2*D

theorem tail_row {f : Signed r l} (h : Window r l d D) (hf : fits d D (Prod.fst ∘ f))
    (s : ℕ) (hs : 2 ≤ s) (hsr : s ≤ r) :
    16 * (2:ℝ)^loss D * r * mass (fun p : Order l => ∃ S : Letters r, #S = s ∧ cap (f ∘ p) S + d ≤ 2*D) ≤
      Fintype.card (Order l) := by
  let R := powersetCard s (univ : Letters r)
  have he : #R = (2*r).choose s := by simp [R,L,mul_comm]
  have ht := mass_union (p := fun p : Order l => ∃ S : Letters r, #S = s ∧ cap (f ∘ p) S + d ≤ 2*D)
    R (fun S p => cap (f ∘ p) S + d ≤ 2*D)
    (by rintro p ⟨S,hS,hp⟩; exact ⟨S,by simp [R,hS],hp⟩)
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Finset.mul_sum]
  have hpos : (0:ℝ) < #R := by rw [he]; exact_mod_cast Nat.choose_pos (by omega)
  apply le_trans (b := ∑ _S ∈ R, (Fintype.card (Order l) : ℝ)/#R)
  · apply sum_le_sum
    intro S hS
    have hs' := (mem_powersetCard.mp hS).2
    rw [le_div_iff₀ hpos,he,← hs']
    convert tail_cut h hf S (by omega) (by omega) using 1
    ring
  · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hpos.ne']

theorem tail_all {f : Signed r l} (h : Window r l d D) (hf : fits d D (Prod.fst ∘ f)) :
    16 * (2:ℝ)^loss D * mass (fun p : Order l => lacks d D (f ∘ p)) ≤ Fintype.card (Order l) := by
  let R := Icc 2 r
  have ht := mass_union (p := fun p : Order l => lacks d D (f ∘ p)) R
    (fun s p => ∃ S : Letters r, #S = s ∧ cap (f ∘ p) S + d ≤ 2*D) (by
      rintro p ⟨S,hS,hS',hp⟩
      by_cases he : #S ≤ r
      · exact ⟨_,mem_Icc.mpr ⟨hS,he⟩,S,rfl,hp⟩
      have hv := card_add_card_compl S
      rw [show Fintype.card (L (Fin r)) = r*2 by simp [L]] at hv
      exact ⟨_,mem_Icc.mpr ⟨hS',by omega⟩,Sᶜ,rfl,by rw [cap_compl]; exact hp⟩)
  have hr : 0 < (r:ℝ) := by have := h.basic; exact_mod_cast (show 0 < r by omega)
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply le_of_mul_le_mul_right _ hr
  rw [Finset.mul_sum,Finset.sum_mul]
  apply le_trans (b := ∑ _s ∈ R, (Fintype.card (Order l) : ℝ))
  · apply sum_le_sum
    intro s hs
    obtain ⟨hs1,hs2⟩ := mem_Icc.mp hs
    convert tail_row h hf s hs1 hs2 using 1
    ring
  · rw [sum_const,nsmul_eq_mul,mul_comm _ (r:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show #R ≤ r by simp [R,Nat.card_Icc])) (by positivity)

end
end Kourovka1256.Tally
