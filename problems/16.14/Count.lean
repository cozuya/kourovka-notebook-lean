module
public import GroupTrace

/-!
# Divisibility of the number of square roots of the identity

We work with the matrix blocks of the complex group algebra in place of
irreducible characters. The trace of linearized inversion counts the fixed
basis elements, i.e. the solutions of `x ^ 2 = 1` (`trace_inversion`).

* A block of size `a` contributes zero or `±a` to that trace (`wt_block_sq`).
* Group blocks with the same nonzero contribution `z`. Twisting by any sign
  character of `G/H` commutes with inversion, hence fixes the sum `b` of
  their central idempotents (`fiber_fixed`). Thus `b` is supported on `H`,
  since these characters separate the cosets (`separating_sign`).
* If there are `m` blocks in the fiber, left multiplication by `b` has
  rank `m * a ^ 2`. The support condition makes this a multiple of the
  index (`index_factor`). So the index also divides `(m * a) ^ 2`, giving
  the required power of two in each contribution `m * z` (`fiber_arith`).

This replaces the stabilizer estimate by a rank computation valid for all
finite groups. The assembly of the trace contributions is in `trace_split_dvd`.
-/
@[expose] public section
namespace Kourovka1614
open Module MonoidAlgebra
open LinearMap (trace mulLeft)

variable {G : Type*} [Group G]

theorem inv_of_two (h : ∀ x : G, x ^ 2 = 1) (x : G) : x⁻¹ = x :=
  inv_eq_iff_mul_eq_one.mpr (by rw [← sq, h])

abbrev commTwo (h : ∀ x : G, x ^ 2 = 1) : CommGroup G where
  mul_comm x y := by
    calc
      x * y = (x * y)⁻¹ := (inv_of_two h _).symm
      _ = y * x := by rw [mul_inv_rev, inv_of_two h, inv_of_two h]

theorem quotient_two (H : Subgroup G) [H.Normal] (hh : ∀ x : G, x ^ 2 ∈ H) :
    ∀ x : G ⧸ H, x ^ 2 = 1 := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (g ^ 2)).mpr (hh g)

/-- A sign character separating one coset from the identity. -/
theorem separating_sign [Finite G] (H : Subgroup G) [H.Normal] (hh : ∀ x : G, x ^ 2 ∈ H)
    (g : G) (hg : g ∉ H) : ∃ f : G →* ℂ,
      f g ≠ 1 ∧ (∀ x, f x * f x = 1) ∧ ∀ x, f x⁻¹ = f x := by
  let _ := commTwo (quotient_two H hh)
  have h : QuotientGroup.mk' H g ≠ 1 := mt (QuotientGroup.eq_one_iff g).mp hg
  have : NeZero (Monoid.exponent (G ⧸ H) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ H) ℂ h
  let ψ := (Units.coeHom ℂ).comp φ
  refine ⟨ψ.comp (QuotientGroup.mk' H), fun he ↦ hφ (Units.val_injective he), ?_, ?_⟩
  · intro x
    change ψ (QuotientGroup.mk' H x) * ψ (QuotientGroup.mk' H x) = 1
    rw [← sq, ← map_pow, quotient_two H hh, map_one]
  · intro x
    change ψ (QuotientGroup.mk' H x⁻¹) = ψ (QuotientGroup.mk' H x)
    rw [map_inv, inv_of_two (quotient_two H hh)]

section
variable (H : Subgroup G) [DecidablePred (· ∈ H)]

/-- Projection onto the coordinates of the subgroup. -/
noncomputable def mask : End ℂ (GA G) := scaleBy (fun g ↦ if g ∈ H then 1 else 0)

theorem mask_single (g : G) (a : ℂ) :
    mask H (single g a) = if g ∈ H then single g a else 0 := by
  rw [mask, scaleBy_single]
  split <;> simp

theorem mask_mask (x : GA G) : mask H (mask H x) = mask H x := by
  apply MonoidAlgebra.ext
  ext g
  rw [mask, scaleBy_coeff, scaleBy_coeff]
  split <;> simp

theorem mask_mul (b : GA G) (hb : ∀ g ∉ H, b.coeff g = 0) (x : GA G) :
    mask H (b * x) = b * mask H x := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | single g a =>
    rw [mask_single]
    apply MonoidAlgebra.ext
    ext y
    rw [mask, scaleBy_coeff, coeff_mul_single_apply]
    by_cases hg : g ∈ H
    · rw [ite_eq_left hg, coeff_mul_single_apply]
      split
      · rw [one_mul]
      · next hy => rw [hb _ (mt (H.mul_mem_cancel_right (H.inv_mem hg)).mp hy), zero_mul,
          zero_mul]
    · rw [ite_eq_right hg, mul_zero, coeff_zero, Finsupp.zero_apply]
      split
      · next hy =>
          have hn : y * g⁻¹ ∉ H := fun h ↦ hg (H.inv_mem_iff.mp ((H.mul_mem_cancel_left hy).mp h))
          rw [hb _ hn, zero_mul, mul_zero]
      · rw [zero_mul]

theorem trace_mask [Finite G] (b : GA G) :
    trace ℂ _ (mulLeft ℂ b ∘ₗ mask H) = (Nat.card H : ℂ) * b.coeff 1 := by
  classical
  let _ := Fintype.ofFinite G
  rw [group_trace]
  have h (g : G) : ((mulLeft ℂ b ∘ₗ mask H) (single g 1)).coeff g =
      if g ∈ H then b.coeff 1 else 0 := by
    rw [LinearMap.comp_apply, mask_single]
    split <;> simp
  simp only [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
  change _ = (Fintype.card {g : G // g ∈ H} : ℂ) * _
  rw [Fintype.card_subtype]
end

/-- Left multiplication by an idempotent supported on `H` has rank
`[G : H]` times the rank of its restriction to the subgroup algebra. -/
theorem index_factor [Finite G] (H : Subgroup G) (b : GA G) (he : b * b = b)
    (hb : ∀ g ∉ H, b.coeff g = 0) :
    ∃ k : ℕ, wt LinearMap.id b = ((H.index * k : ℕ) : ℂ) := by
  classical
  let P := mulLeft ℂ b ∘ₗ mask H
  have hp : IsIdempotentElem P := by
    change P * P = P
    apply LinearMap.ext
    intro x
    change b * mask H (b * mask H x) = b * mask H x
    rw [mask_mul H b hb, mask_mask, ← mul_assoc, he]
  refine ⟨finrank ℂ P.range, ?_⟩
  rw [trace_left, ← H.index_mul_card, Nat.cast_mul, Nat.cast_mul, mul_assoc,
    ← trace_mask H, (LinearMap.IsIdempotentElem.isProj_range P hp).trace]

/-- MacWilliams-type count for a finite group with an elementary
abelian quotient of order `2 ^ r`. -/
theorem two_count [Finite G] (H : Subgroup G) [H.Normal] (hh : ∀ x : G, x ^ 2 ∈ H)
    (r : ℕ) (hr : H.index = 2 ^ r) :
    2 ^ ((r + 1) / 2) ∣ Nat.card {x : G // x ^ 2 = 1} := by
  refine trace_split_dvd (inversion G) (inversion_inv G) inversion_mul r ?_ _ (trace_inversion G)
  intro b he hi
  rw [← hr]
  refine index_factor H b he ?_
  intro g hg
  obtain ⟨f, hn, h2, hc⟩ := separating_sign H hh g hg
  have h := hi (scaleBy f) (scaleBy_inv f h2) (scaleBy_mul f) (scaleBy_comm f hc)
  have hcoeff := congrArg (fun x : GA G ↦ x.coeff g) h
  change (scaleBy f b).coeff g = b.coeff g at hcoeff
  rw [scaleBy_coeff] at hcoeff
  by_contra hb
  exact hn (mul_right_cancel₀ hb (hcoeff.trans (one_mul _).symm))

end Kourovka1614
