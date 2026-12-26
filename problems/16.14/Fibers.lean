module
public import Blocks

/-! Group summands by trace. This coarsens the orbits under sign twists:
we need only that each fiber is invariant under them. -/
public section
namespace Kourovka1614
open Module LinearMap

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {n : ℕ} {d : Fin n → ℕ} (W : Split A d)

theorem wt_invariant (T S : End ℂ A) (hs : Function.Involutive S)
    (hm : ∀ x y, S (x * y) = S x * S y) (hc : ∀ x, S (T x) = T (S x)) (a : A) :
    wt T a = wt T (S a) := by
  apply trace_intertwine (LinearEquiv.ofInvolutive S hs)
  intro x
  change S (a * T x) = S a * T (S x)
  rw [hm, hc]

theorem fiber_fixed (hd : ∀ i, NeZero (d i)) (T S : End ℂ A) (hs : Function.Involutive S)
    (hm : ∀ x y, S (x * y) = S x * S y) (hc : ∀ x, S (T x) = T (S x)) (z : ℂ)
    (s : Finset (Fin n)) (h : ∀ i, i ∈ s ↔ wt T (block W i) = z) :
    S (∑ i ∈ s, block W i) = ∑ i ∈ s, block W i := by
  obtain ⟨p, hp, hp'⟩ := perm_blocks W hd S hs hm
  have hmem (i) (hi : i ∈ s) : p i ∈ s := by
    rw [h, ← hp', ← wt_invariant T S hs hm hc]
    exact (h i).mp hi
  rw [map_sum]
  exact Finset.sum_bij' (fun i _ ↦ p i) (fun i _ ↦ p i) hmem hmem
    (fun i _ ↦ hp i) (fun i _ ↦ hp i) (fun i _ ↦ hp' i)

theorem half_dvd_of_square {r m : ℕ} (h : 2 ^ r ∣ m ^ 2) : 2 ^ ((r + 1) / 2) ∣ m := by
  by_cases h0 : m = 0
  · simp [h0]
  rw [Nat.prime_two.pow_dvd_iff_le_factorization h0]
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero 2 h0), Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at h
  omega

theorem fiber_arith {m a k r : ℕ} {z : ℂ} (hz : z ^ 2 = (a : ℂ) ^ 2)
    (h : (m : ℂ) * z ^ 2 = ((2 ^ r * k : ℕ) : ℂ)) :
    ∃ b : ℤ, (m : ℂ) * z = ((2 ^ ((r + 1) / 2) : ℕ) : ℂ) * b := by
  have he : m * a ^ 2 = 2 ^ r * k := by
    apply (Nat.cast_inj (R := ℂ)).mp
    rw [Nat.cast_mul, Nat.cast_pow, ← hz, h]
  have hd : 2 ^ r ∣ (m * a) ^ 2 := by
    rw [mul_pow, sq m, mul_assoc, he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨c, hc⟩ := half_dvd_of_square hd
  have hc' := congrArg (Nat.cast : ℕ → ℂ) hc
  rw [Nat.cast_mul, Nat.cast_mul] at hc'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h'|h'
  · exact ⟨c, by rw [Int.cast_natCast, h', hc']⟩
  · exact ⟨-(c : ℤ), by rw [Int.cast_neg, Int.cast_natCast, h', mul_neg, hc', mul_neg]⟩

variable [FiniteDimensional ℂ A]

/-- It suffices that every idempotent invariant under the commuting
involutory automorphisms has rank divisible by `2 ^ r`. -/
theorem trace_split_dvd [IsSemisimpleRing A]
    (T : End ℂ A) (ht : Function.Involutive T) (hm : ∀ x y, T (x * y) = T y * T x)
    (r : ℕ) (hdiv : ∀ b : A, b * b = b →
      (∀ S : End ℂ A, Function.Involutive S → (∀ x y, S (x * y) = S x * S y) →
        (∀ x, S (T x) = T (S x)) → S b = b) →
        ∃ k : ℕ, wt LinearMap.id b = ((2 ^ r * k : ℕ) : ℂ))
    (t : ℕ) (htotal : trace ℂ A T = t) : 2 ^ ((r + 1) / 2) ∣ t := by
  classical
  obtain ⟨n, d, hd, ⟨W⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  let w (i : Fin n) := wt T (block W i)
  let s (z : ℂ) := Finset.univ.filter fun i ↦ w i = z
  have hs (z : ℂ) (i : Fin n) : i ∈ s z ↔ w i = z := by simp [s]
  have hw (i : Fin n) (hi : w i ≠ 0) : w i ^ 2 = (d i : ℂ) ^ 2 :=
    wt_block_sq W hd T ht hm i hi
  let q : ℕ := 2 ^ ((r + 1) / 2)
  have hf (z : ℂ) : ∃ b : ℤ, (∑ i ∈ s z, w i) = (q : ℂ) * b := by
    rw [Finset.sum_congr rfl (fun i hi ↦ (hs z i).mp hi), Finset.sum_const, nsmul_eq_mul]
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    by_cases he : (s z).Nonempty
    · obtain ⟨j, hj⟩ := he
      have hj' := (hs z j).mp hj
      have hz' : z ^ 2 = (d j : ℂ) ^ 2 := hj' ▸ hw j (by rwa [hj'])
      obtain ⟨k, hk⟩ := hdiv _ (sum_blocks_idem W (s z))
        (fun S hS hmS hcS ↦ fiber_fixed W hd T S hS hmS hcS z (s z) (hs z))
      have hwt (i) (hi : i ∈ s z) : wt LinearMap.id (block W i) = z ^ 2 := by
        have hi' := (hs z i).mp hi
        rw [wt_block_id, ← hw i (by rwa [hi']), hi']
      rw [wt_sum, Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul] at hk
      exact fiber_arith hz' hk
    · exact ⟨0, by simp [Finset.not_nonempty_iff_eq_empty.mp he]⟩
  choose b hb using hf
  let u := Finset.univ.image w
  have hu : ∀ i ∈ Finset.univ, w i ∈ u := fun i hi ↦ Finset.mem_image_of_mem w hi
  have ht' : (t : ℂ) = (q : ℂ) * (∑ z ∈ u, (b z : ℂ)) := by
    rw [Finset.mul_sum]
    calc
      (t : ℂ) = wt T 1 := by
        have h : mulLeft ℂ (1 : A) = LinearMap.id := LinearMap.ext fun x ↦ one_mul x
        rw [wt, h, id_comp, htotal]
      _ = ∑ i, w i := by rw [← sum_blocks W, wt_sum]
      _ = ∑ z ∈ u, ∑ i ∈ s z, w i := (Finset.sum_fiberwise_of_maps_to hu w).symm
      _ = _ := Finset.sum_congr rfl (fun z _ ↦ hb z)
  apply Int.ofNat_dvd.mp
  refine ⟨∑ z ∈ u, b z, ?_⟩
  apply (Int.cast_inj (α := ℂ)).mp
  rw [Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  exact ht'

end Kourovka1614
