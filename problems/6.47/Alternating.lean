module
public import Mathlib

@[expose] public section

namespace Kourovka647

noncomputable section

open scoped commutatorElement

abbrev Plane := Multiplicative (ℤ × ℤ)

def e₁ : Plane := Multiplicative.ofAdd (1, 0)
def e₂ : Plane := Multiplicative.ofAdd (0, 1)

def det (X Y : Plane) : ℤ :=
  X.toAdd.1 * Y.toAdd.2 - X.toAdd.2 * Y.toAdd.1

theorem det_basis : det e₁ e₂ = 1 := by decide

theorem det_mul_left (X Y Z : Plane) : det (X * Y) Z = det X Z + det Y Z := by
  simp [det]
  ring

theorem det_mul_right (X Y Z : Plane) : det X (Y * Z) = det X Y + det X Z := by
  simp [det]
  ring

theorem det_swap (X Y : Plane) : det X Y = -det Y X := by
  unfold det
  ring

@[simp] theorem det_self (X : Plane) : det X X = 0 := by
  simp [det, mul_comm]

@[simp] theorem det_one_left (X : Plane) : det 1 X = 0 := by simp [det]
@[simp] theorem det_one_right (X : Plane) : det X 1 = 0 := by simp [det]

@[simp] theorem det_inv_left (X Y : Plane) : det X⁻¹ Y = -det X Y := by
  simp [det]
  ring

@[simp] theorem det_inv_right (X Y : Plane) : det X Y⁻¹ = -det X Y := by
  simp [det]
  ring

@[simp] theorem det_pow_self (X : Plane) (n : ℕ) : det (X ^ n) X = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, det_mul_left, ih]

/- The extra coordinate collects the determinants contributed by multiplication.
   The commutator has twice the determinant in this coordinate. -/
structure Heis where
  base : Plane
  ht : ℤ

namespace Heis

theorem eq_of_coords {x y : Heis} (h : x.base = y.base) (k : x.ht = y.ht) : x = y := by
  cases x
  cases y
  congr

instance : Group Heis where
  one := ⟨1, 0⟩
  mul x y := ⟨x.base * y.base, x.ht + y.ht + det x.base y.base⟩
  inv x := ⟨x.base⁻¹, -x.ht⟩
  mul_assoc x y z := by
    apply eq_of_coords
    · exact mul_assoc x.base y.base z.base
    · change x.ht + y.ht + det x.base y.base + z.ht + det (x.base * y.base) z.base =
        x.ht + (y.ht + z.ht + det y.base z.base) + det x.base (y.base * z.base)
      rw [det_mul_left, det_mul_right]
      ring
  one_mul x := by
    apply eq_of_coords
    · exact one_mul x.base
    · change 0 + x.ht + det 1 x.base = x.ht
      simp
  mul_one x := by
    apply eq_of_coords
    · exact mul_one x.base
    · change x.ht + 0 + det x.base 1 = x.ht
      simp
  inv_mul_cancel x := by
    apply eq_of_coords
    · exact inv_mul_cancel x.base
    · change -x.ht + x.ht + det x.base⁻¹ x.base = 0
      simp

def proj : Heis →* Plane where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem base_one : (1 : Heis).base = 1 := rfl
@[simp] theorem ht_one : (1 : Heis).ht = 0 := rfl
@[simp] theorem base_mul (x y : Heis) : (x*y).base = x.base * y.base := rfl
@[simp] theorem ht_mul (x y : Heis) : (x*y).ht = x.ht + y.ht + det x.base y.base := rfl
@[simp] theorem base_inv (x : Heis) : x⁻¹.base = x.base⁻¹ := rfl
@[simp] theorem ht_inv (x : Heis) : x⁻¹.ht = -x.ht := rfl

theorem ht_comm (x y : Heis) : (⁅x, y⁆).ht = 2 * det x.base y.base := by
  rw [show ⁅x, y⁆ = x * y * (y * x)⁻¹ by simp [commutatorElement_def, mul_assoc]]
  rw [ht_mul, ht_inv, base_mul, base_inv, base_mul, mul_comm y.base, det_inv_right,
    det_self, ht_mul, ht_mul, det_swap y.base x.base]
  ring

theorem comm_of_base_one (x y : Heis) (hy : y.base = 1) : ⁅x, y⁆ = 1 := by
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply eq_of_coords <;> simp [hy, add_comm]

theorem ht_pow (x : Heis) (n : ℕ) : (x ^ n).ht = n * x.ht := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (x ^ n).base = x.base ^ n := map_pow proj x n
    rw [pow_succ, ht_mul, ih, h, det_pow_self, Nat.cast_succ]
    ring

end Heis

section Twist

variable {G : Type*} [Group G] (q : G →* Plane) (z : G)

def twistMul (x y : G) := x * y * z ^ (-det (q x) (q y))

theorem move_z (hz : z ∈ Subgroup.center G) (x y : G) (i : ℤ) :
    x * z ^ i * y = x * y * z ^ i := by
  have h := (Subgroup.center G).zpow_mem hz i
  rw [mul_assoc, ← Subgroup.mem_center_iff.mp h y, ← mul_assoc]

theorem twistMul_assoc (hz : z ∈ Subgroup.center G) (hq : q z = 1) (x y t : G) :
    twistMul q z (twistMul q z x y) t = twistMul q z x (twistMul q z y t) := by
  unfold twistMul
  simp only [map_mul, map_zpow, hq, one_zpow, mul_one, det_mul_left, det_mul_right]
  rw [move_z z hz, mul_assoc (x*y*t), ← zpow_add, mul_assoc x y t,
    ← mul_assoc x (y*t), mul_assoc (x*(y*t)), ← zpow_add]
  congr 2
  ring

abbrev twist (hz : z ∈ Subgroup.center G) (hq : q z = 1) : Group G where
  one := 1
  mul := twistMul q z
  div x y := twistMul q z x y⁻¹
  npow n x := x ^ n
  npow_zero x := pow_zero x
  npow_succ n x := by
    change x ^ (n + 1) = twistMul q z (x ^ n) x
    simp only [pow_succ, twistMul, map_pow, det_pow_self, neg_zero, zpow_zero, mul_one]
  inv x := x⁻¹
  mul_assoc := twistMul_assoc q z hz hq
  one_mul x := by change twistMul q z 1 x = x; simp [twistMul]
  mul_one x := by change twistMul q z x 1 = x; simp [twistMul]
  inv_mul_cancel x := by change twistMul q z x⁻¹ x = 1; simp [twistMul]
  zpow i x := x ^ i
  zpow_zero' x := zpow_zero x
  zpow_succ' n x := by
    change x ^ (↑n.succ : ℤ) = twistMul q z (x ^ (↑n : ℤ)) x
    simp only [zpow_natCast, pow_succ, twistMul, map_pow, det_pow_self, neg_zero, zpow_zero, mul_one]
  zpow_neg' n x := by
    change x ^ (Int.negSucc n) = (x ^ (↑n.succ : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast]

theorem twistMul_shift (hz : z ∈ Subgroup.center G) (hq : q z = 1)
    (x y : G) (i j : ℤ) :
    twistMul q z (x * z ^ (-i)) (y * z ^ (-j)) =
      x * y * z ^ (-(i + j + det (q x) (q y))) := by
  unfold twistMul
  simp only [map_mul, map_zpow, hq, one_zpow, mul_one]
  rw [← mul_assoc, move_z z hz x y, mul_assoc (x*y), ← zpow_add, mul_assoc (x*y), ← zpow_add]
  congr 2
  ring

end Twist

end

end Kourovka647
