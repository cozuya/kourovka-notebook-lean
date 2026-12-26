module
public import Flip

/-! Matrix summands of a split semisimple algebra. -/
@[expose] public section
noncomputable section
namespace Kourovka1614
open Module LinearMap

variable {A : Type*} [Ring A] [Algebra ℂ A]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Split {n : ℕ} (A : Type*) [Ring A] [Algebra ℂ A] (d : Fin n → ℕ) :=
  A ≃ₐ[ℂ] ((i : Fin n) → Mat (d i))

/-- For a central idempotent `a` this is the contribution to the trace
of `T` from the summand `aA`. -/
def wt (T : End ℂ A) (a : A) : ℂ := trace ℂ A (mulLeft ℂ a ∘ₗ T)

theorem wt_sum (T : End ℂ A) {ι : Type*} (s : Finset ι) (b : ι → A) :
    wt T (∑ i ∈ s, b i) = ∑ i ∈ s, wt T (b i) := by
  have h : mulLeft ℂ (∑ i ∈ s, b i) ∘ₗ T = ∑ i ∈ s, mulLeft ℂ (b i) ∘ₗ T := by
    ext x
    simp [LinearMap.sum_apply, Finset.sum_mul]
  unfold wt
  rw [h, map_sum]

theorem wt_id (a : A) : wt LinearMap.id a = trace ℂ A (mulLeft ℂ a) := rfl

variable {n : ℕ} {d : Fin n → ℕ} (W : Split A d)

def fromMat (i : Fin n) : Mat (d i) →ₗ[ℂ] A :=
  W.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun j ↦ Mat (d j)) i

def toMat (i : Fin n) : A →ₗ[ℂ] Mat (d i) :=
  LinearMap.proj i ∘ₗ W.toLinearMap

/-- Central idempotent cutting out the `i`th matrix factor. -/
def block (i : Fin n) : A := fromMat W i 1

theorem toMat_apply (i : Fin n) (x : A) : toMat W i x = W x i := rfl

theorem fromMat_apply (i : Fin n) (x : Mat (d i)) :
    W (fromMat W i x) = Pi.single i x := W.apply_symm_apply _

theorem toMat_fromMat (i : Fin n) (x : Mat (d i)) :
    toMat W i (fromMat W i x) = x := by
  rw [toMat_apply, fromMat_apply, Pi.single_eq_same]

theorem toMat_mul (i : Fin n) (x y : A) :
    toMat W i (x * y) = toMat W i x * toMat W i y := by
  simp only [toMat_apply, map_mul, Pi.mul_apply]

theorem fromMat_mul (i : Fin n) (x y : Mat (d i)) :
    fromMat W i (x * y) = fromMat W i x * fromMat W i y := by
  apply W.injective
  rw [map_mul W, fromMat_apply, fromMat_apply, fromMat_apply, Pi.single_mul]

theorem fromMat_toMat (i : Fin n) (x : A) :
    fromMat W i (toMat W i x) = block W i * x := by
  apply W.injective
  unfold block
  rw [map_mul, fromMat_apply, fromMat_apply, ← Pi.single_mul_left, one_mul, toMat_apply]

theorem block_central (i : Fin n) (x : A) : block W i * x = x * block W i := by
  apply W.injective
  unfold block
  rw [map_mul, map_mul, fromMat_apply, ← Pi.single_mul_left, ← Pi.single_mul_right,
    one_mul, mul_one]

theorem block_mul_fromMat (i : Fin n) (x : Mat (d i)) :
    block W i * fromMat W i x = fromMat W i x := by
  rw [← fromMat_toMat, toMat_fromMat]

theorem block_mul_self (i : Fin n) : block W i * block W i = block W i :=
  block_mul_fromMat W i 1

theorem block_mul_other {i j : Fin n} (h : i ≠ j) : block W i * block W j = 0 := by
  rw [← fromMat_toMat, toMat_apply, block, fromMat_apply, Pi.single_eq_of_ne h, map_zero]

theorem block_ne_zero (hd : ∀ i, NeZero (d i)) (i : Fin n) : block W i ≠ 0 := by
  have := hd i
  intro h
  have hh := congrArg (toMat W i) h
  rw [block, toMat_fromMat, map_zero] at hh
  exact one_ne_zero hh

theorem block_inj (hd : ∀ i, NeZero (d i)) : Function.Injective (block W) := by
  intro i j hij
  by_contra hn
  have h := block_mul_other W hn
  rw [hij, block_mul_self] at h
  exact block_ne_zero W hd j h

theorem sum_blocks : ∑ i, block W i = 1 := by
  apply W.injective
  simp only [map_sum, block, fromMat_apply, map_one]
  exact Finset.univ_sum_single (1 : (i : Fin n) → Mat (d i))

theorem sum_blocks_idem (s : Finset (Fin n)) :
    (∑ i ∈ s, block W i) * (∑ i ∈ s, block W i) = ∑ i ∈ s, block W i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, block_mul_self]
  exact fun j _ h ↦ block_mul_other W h.symm

theorem block_minimal (hd : ∀ i, NeZero (d i)) (i : Fin n) {c : A}
    (hc : ∀ x, c * x = x * c) (he : c * c = c) :
    block W i * c = 0 ∨ block W i * c = block W i := by
  have := hd i
  have hcent : toMat W i c ∈ Subalgebra.center ℂ (Mat (d i)) := by
    apply Subalgebra.mem_center_iff.mpr
    intro b
    have h := congrArg (toMat W i) (hc (fromMat W i b))
    rw [toMat_mul, toMat_mul, toMat_fromMat] at h
    exact h.symm
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff ℂ).mp hcent
  have hid : IsIdempotentElem a := by
    change a * a = a
    apply (algebraMap ℂ (Mat (d i))).injective
    rw [map_mul, ← ha, ← toMat_mul, he]
  rw [← fromMat_toMat, ha]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hid with h|h
  · left; rw [h, map_zero, map_zero]
  · right; rw [h, map_one]; rfl

/-- An involutory algebra automorphism permutes the simple summands. -/
theorem perm_blocks (hd : ∀ i, NeZero (d i)) (S : End ℂ A) (hs : Function.Involutive S)
    (hm : ∀ x y, S (x * y) = S x * S y) :
    ∃ p : Fin n → Fin n, Function.Involutive p ∧ ∀ i, S (block W i) = block W (p i) := by
  have hmin (i j : Fin n) : block W i * S (block W j) = 0 ∨
      block W i * S (block W j) = block W i := by
    apply block_minimal W hd
    · intro x
      obtain ⟨y, rfl⟩ := hs.surjective x
      rw [← hm, ← hm, block_central]
    · rw [← hm, block_mul_self]
  have h (i : Fin n) : ∃ j, S (block W i) = block W j := by
    obtain ⟨j, hj⟩ : ∃ j, block W j * S (block W i) ≠ 0 := by
      by_contra! h
      have h0 := Finset.sum_eq_zero (s := Finset.univ) (fun j _ ↦ h j)
      rw [← Finset.sum_mul, sum_blocks, one_mul] at h0
      exact block_ne_zero W hd i (hs.injective (h0.trans (map_zero S).symm))
    have hji := (hmin j i).resolve_left hj
    have hij := congrArg S hji
    rw [hm, hs] at hij
    rw [← block_central W i] at hij
    refine ⟨j, hs.injective ?_⟩
    rw [hs]
    exact ((hmin i j).resolve_left fun h0 ↦
      block_ne_zero W hd j (hs.injective (hij.symm.trans (h0.trans (map_zero S).symm)))).symm.trans hij
  choose p hp using h
  refine ⟨p, fun i ↦ block_inj W hd ?_, hp⟩
  rw [← hp, ← hp, hs]

variable [FiniteDimensional ℂ A]

theorem wt_block (T : End ℂ A) (i : Fin n) :
    wt T (block W i) = trace ℂ _ (toMat W i ∘ₗ T ∘ₗ fromMat W i) := by
  have h : mulLeft ℂ (block W i) = fromMat W i ∘ₗ toMat W i := by
    ext x
    exact (fromMat_toMat W i x).symm
  rw [wt, h, comp_assoc, trace_comp_comm', comp_assoc]

theorem wt_block_id (i : Fin n) : wt LinearMap.id (block W i) = (d i : ℂ) ^ 2 := by
  have h : toMat W i ∘ₗ LinearMap.id ∘ₗ fromMat W i = LinearMap.id :=
    LinearMap.ext (toMat_fromMat W i)
  rw [wt_block, h, trace_id]
  simp [Mat, finrank_matrix, sq]

/-- Inversion gives zero trace on a summand exchanged with another one;
on a stable summand the flip identity applies. -/
theorem wt_block_sq (hd : ∀ i, NeZero (d i)) (T : End ℂ A) (ht : Function.Involutive T)
    (hm : ∀ x y, T (x * y) = T y * T x) (i : Fin n) (hne : wt T (block W i) ≠ 0) :
    wt T (block W i) ^ 2 = (d i : ℂ) ^ 2 := by
  have hcent (x : A) : T (block W i) * x = x * T (block W i) := by
    obtain ⟨y, rfl⟩ := ht.surjective x
    rw [← hm, ← hm, block_central]
  have he : T (block W i) * T (block W i) = T (block W i) := by
    rw [← hm, block_mul_self]
  let f := toMat W i ∘ₗ T ∘ₗ fromMat W i
  have hf (x : Mat (d i)) : fromMat W i (f x) =
      block W i * T (block W i) * T (fromMat W i x) := by
    simp only [f, comp_apply, fromMat_toMat]
    rw [mul_assoc, ← hm, ← block_central, block_mul_fromMat]
  rcases block_minimal W hd i hcent he with h0 | h1
  · have hz : f = 0 := by
      apply LinearMap.ext
      intro x
      have hx := hf x
      rw [h0, zero_mul] at hx
      rw [← toMat_fromMat W i (f x), hx, map_zero, LinearMap.zero_apply]
    exfalso
    apply hne
    rw [wt_block, show toMat W i ∘ₗ T ∘ₗ fromMat W i = 0 from hz, map_zero]
  · have hT := congrArg T h1
    rw [hm, ht, h1] at hT
    have hf' (x : Mat (d i)) : fromMat W i (f x) = T (fromMat W i x) := by
      rw [hf, h1, hT, ← hm, ← block_central, block_mul_fromMat]
    have hi : Function.Involutive f := by
      intro x
      rw [← toMat_fromMat W i (f (f x)), hf', hf', ht, toMat_fromMat]
    have ha (x y : Mat (d i)) : f (x * y) = f y * f x := by
      simp only [f, comp_apply, fromMat_mul, hm, toMat_mul]
    have := hd i
    have := IsAzumaya.matrix ℂ (Fin (d i))
    rw [wt_block, trace_anti_sq f hi ha]
    simp [Mat, finrank_matrix, sq]

end Kourovka1614
