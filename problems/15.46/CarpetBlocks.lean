module
public import Mathlib

@[expose] public section

/-! A factorization in dimension three. Everything in this file takes place
in the matrix monoid over the parameter ring, before mapping into the field. -/

namespace CarpetBlocks

open Matrix

variable {S : Type} [CommRing S]

/-- The 2 by 2 block in coordinates `(i,1)`, with all other coordinates fixed. -/
def block (i : Fin 3) (a b c d : S) : Matrix (Fin 3) (Fin 3) S :=
  Matrix.of fun r s =>
    if r = i then (if s = i then a else if s = 1 then b else 0)
    else if r = 1 then (if s = i then c else if s = 1 then d else 0)
    else if r = s then 1 else 0

/-- Switch the supporting coordinate and remove one factor of `-x`
from the top right entry. The equality is written in reconstruction order. -/
theorem switch_block {i k : Fin 3} (hi : i ≠ 1) (hk : k ≠ 1) (hik : i ≠ k)
    (x y w c d : S) (hd : (1 + x*y) * d - (-(x*w)) * c = 1) :
    block i (1 + x*y) (-(x*w)) c d =
    transvection k i (-y) * (transvection 1 i c *
      (block k (1 + x*y) w (-(x*c)) d * transvection k 1 (-w))) *
      transvection i k x * transvection i 1 (-(x*w)) * transvection k i y *
      transvection 1 k (x*c) * transvection i k (-(x*d)) := by
  have cover : ∀ r : Fin 3, r = i ∨ r = 1 ∨ r = k := by omega
  ext r s
  rcases cover r with rfl | rfl | rfl <;> rcases cover s with rfl | rfl | rfl <;>
    simp [block, hi, hi.symm, hk, hk.symm, hik, hik.symm] <;> ring_nf
  linear_combination x * hd

lemma first_block (x y c d : S) (hd : (1 + x*y) * d - x * c = 1) :
    block 2 (1 + x*y) x c d = transvection 1 2 (c - d*y) * transvection 2 1 x *
      transvection 1 2 y := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [block, transvection, Matrix.mul_apply,
    Fin.sum_univ_succ, single_apply, one_apply] <;> ring_nf
  · linear_combination hd
  · linear_combination y * hd

/-- Start at the third coordinate for power one, and alternate. -/
def idx (n : ℕ) : Fin 3 := if n % 2 = 0 then 2 else 0

lemma idx_ne (n : ℕ) : idx n ≠ 1 := by
  unfold idx
  split <;> decide

lemma idx_step (n : ℕ) : idx (n+1) ≠ idx n := by
  unfold idx
  split_ifs <;> omega

variable (P : Submonoid (Matrix (Fin 3) (Fin 3) S)) (x : S)
    (hx : ∀ i j : Fin 3, i ≠ j → (i ≠ 0 ∨ j ≠ 1) → ∀ t : S,
      transvection i j (x*t) ∈ P)
    (hxx : ∀ i : Fin 3, i ≠ 1 → ∀ t : S, transvection i 1 (x*(x*t)) ∈ P)

include hx hxx in
lemma negative_entry (n : ℕ) : transvection (idx n) 1 (-(x * (-x)^n)) ∈ P := by
  cases n with
  | zero => simpa [idx] using hx 2 1 (by decide) (Or.inl (by decide)) (-1)
  | succ n =>
    rw [show -(x * (-x)^(n+1)) = x*(x*(-x)^n) by ring]
    exact hxx _ (idx_ne _) _

/- By induction the block, not just its first row, belongs to the monoid. -/
include hx hxx in
theorem power_block (n : ℕ) (y c d : S)
    (hd : (1 + x*(x*y)) * d - x*(-x)^n * (x*c) = 1) :
    block (idx n) (1 + x*(x*y)) (x*(-x)^n) (x*c) d ∈ P := by
  induction n generalizing c with
  | zero =>
    rw [pow_zero, mul_one] at hd ⊢
    rw [show idx 0 = 2 by rfl, first_block _ _ _ _ hd]
    have h := hx 1 2 (by decide) (Or.inl (by decide))
    refine P.mul_mem (P.mul_mem ?_ ?_) (h y)
    · rw [show x*c - d*(x*y) = x*(c - d*y) by ring]
      exact h _
    · simpa using hx 2 1 (by decide) (Or.inl (by decide)) 1
  | succ n ih =>
    have hi := idx_ne (n+1)
    have hk := idx_ne n
    have hik := idx_step n
    rw [show x*(-x)^(n+1) = -(x*(x*(-x)^n)) by ring] at hd ⊢
    rw [switch_block hi hk hik _ _ _ _ _ hd]
    have hm := ih (-(x*c)) (by linear_combination hd)
    rw [mul_neg] at hm
    have hki := hx _ _ hik.symm (Or.inr hi)
    have hik' := hx _ _ hik (Or.inr hk)
    refine P.mul_mem (P.mul_mem (P.mul_mem (P.mul_mem (P.mul_mem
      (P.mul_mem ?_ (P.mul_mem ?_ (P.mul_mem hm (negative_entry P x hx hxx n))))
      ?_) ?_) (hki y)) ?_) ?_
    · simpa only [mul_neg] using hki (-y)
    · exact hx _ _ hi.symm (Or.inr hi) c
    · simpa only [mul_one] using hik' 1
    · simpa only [mul_neg] using hxx _ hi (-((-x)^n))
    · exact hx _ _ hk.symm (Or.inr hk) (x*c)
    · simpa only [mul_neg] using hik' (-d)

variable [CharP S 3]

lemma cube (x : S) :
    (transvection 0 1 1 * transvection 1 0 x : Matrix (Fin 3) (Fin 3) S) ^ 3 =
      block 0 (1 + x*(x*(x-1))) (x+x^2) (x*(x+x^2)) (1+x^2) := by
  have h3 : (3 : S) = 0 := by simpa using CharP.cast_eq_zero S 3
  rw [pow_succ, pow_two]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [block, transvection, Matrix.mul_apply,
    Fin.sum_univ_succ, single_apply, one_apply] <;> ring_nf
  · linear_combination (2*x + 2*x^2) * h3
  · linear_combination (1+x) * h3
  · linear_combination (x+x^2) * h3
  · linear_combination x * h3

lemma cube_shear (x : S) :
    (transvection 0 1 1 * transvection 1 0 x : Matrix (Fin 3) (Fin 3) S) ^ 3 *
      transvection 0 1 (-(x*(1+x+x^2))) =
    block 0 (1 + x*(x*(x-1))) (x*(-x)^5) (x*(x+x^2))
      (1 + x^2 + x*(x+x^2) * (-(x*(1+x+x^2)))) := by
  rw [cube]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [block] <;> ring

include hx hxx in
lemma cube_shear_mem :
    (transvection 0 1 1 * transvection 1 0 x : Matrix (Fin 3) (Fin 3) S) ^ 3 *
      transvection 0 1 (-(x*(1+x+x^2))) ∈ P := by
  rw [cube_shear, ← show idx 5 = 0 by rfl]
  apply power_block P x hx hxx
  have h3 : (3 : S) = 0 := by simpa using CharP.cast_eq_zero S 3
  linear_combination -(x^4) * h3

include hx hxx in
theorem extra (hu : transvection 0 1 (-1) ∈ P) : transvection 0 1 (-x) ∈ P := by
  let T : Matrix (Fin 3) (Fin 3) S := transvection 0 1 1 * transvection 1 0 x
  let V : Matrix (Fin 3) (Fin 3) S := transvection 1 0 (-x) * transvection 0 1 (-1)
  have hV : V ∈ P := by
    apply P.mul_mem _ hu
    simpa using hx 1 0 (by decide) (Or.inl (by decide)) (-1)
  have hc : V * T = 1 := by
    unfold V T
    rw [mul_assoc, ← mul_assoc (transvection 0 1 (-1)),
      transvection_mul_transvection_same _ _ (by decide), neg_add_cancel,
      transvection_zero, one_mul, transvection_mul_transvection_same _ _ (by decide),
      neg_add_cancel, transvection_zero]
  have hpow : V ^ 3 * T ^ 3 = 1 := by
    rw [pow_succ, pow_succ' T, mul_assoc, ← mul_assoc V T, hc, one_mul,
      pow_two, pow_two, mul_assoc, ← mul_assoc V T, hc, one_mul, hc]
  have h := P.mul_mem (P.pow_mem hV 3) (cube_shear_mem P x hx hxx)
  change V ^ 3 * (T ^ 3 * transvection 0 1 (-(x*(1+x+x^2)))) ∈ P at h
  rw [← mul_assoc, hpow, one_mul] at h
  have h' := P.mul_mem h (hxx 0 (by decide) (1+x))
  rw [transvection_mul_transvection_same _ _ (by decide),
      show -(x*(1+x+x^2)) + x*(x*(1+x)) = -x by ring] at h'
  exact h'

end CarpetBlocks
