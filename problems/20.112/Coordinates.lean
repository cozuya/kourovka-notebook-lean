module
public import Four

@[expose] public section
namespace Kourovka20112
universe u

abbrev K := ZMod 11
abbrev I := Fin 4
abbrev V := {v : I → K // ∑ i, v i = 0}

lemma cardV : Nat.card V = 11 ^ 3 := by
  let e : V ≃ K × K × K := {
    toFun x := (x.1 0, x.1 1, x.1 2)
    invFun y := ⟨![y.1,y.2.1,y.2.2,-(y.1+y.2.1+y.2.2)], by simp [Fin.sum_univ_four]⟩
    left_inv x := by
      have h := x.2
      rw [Fin.sum_univ_four] at h
      apply Subtype.ext
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact (eq_neg_of_add_eq_zero_right h).symm
    right_inv y := rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  rfl

def scale (a : ZMod 5) : K := 3 ^ a.val

@[simp] lemma scale_zero : scale 0 = 1 := by decide
@[simp] lemma scale_one : scale 1 = 3 := by decide
lemma scale_add (a b : ZMod 5) : scale (a+b) = scale a * scale b := by
  fin_cases a <;> fin_cases b <;>
    decide
lemma scale_eq_one (a : ZMod 5) : scale a = 1 → a = 0 := by revert a; decide

/-- The group is built directly on the five coordinates, with sum conditions on
the two vectors. The parameter allows the same construction in every universe. -/
structure Big : Type u where
  t : K
  v : I → K
  n : I → K
  a : ZMod 5
  s : S
  hv : ∑ i, v i = 0
  hn : ∑ i, n i = 0

namespace Big

def coords : Big.{u} ≃ ((K × V × V) × ZMod 5 × S) where
  toFun x := ((x.t, ⟨x.v,x.hv⟩, ⟨x.n,x.hn⟩),x.a,x.s)
  invFun x := ⟨x.1.1,x.1.2.1.1,x.1.2.2.1,x.2.1,x.2.2,x.1.2.1.2,x.1.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Big.{u} := Finite.of_injective coords coords.injective

lemma orderBig : Nat.card Big.{u} = 11 ^ 7 * 120 := by
  simp only [Nat.card_congr coords, Nat.card_prod, cardV, orderS, K, Nat.card_zmod]
  norm_num

lemma ext {x y : Big.{u}} (ht : x.t = y.t) (hv : ∀ i, x.v i = y.v i)
    (hn : ∀ i, x.n i = y.n i) (ha : x.a = y.a) (hs : x.s = y.s) : x = y := by
  cases x; cases y; rw [mk.injEq]; exact ⟨ht, funext hv, funext hn, ha, hs⟩

instance : One Big.{u} where
  one := ⟨0, 0, 0, 0, 1, by simp, by simp⟩

instance : Mul Big.{u} where
  mul x y := ⟨x.t + scale x.a * y.t,
    fun i => x.v i + y.v (x.s⁻¹ i),
    fun i => x.n i + scale x.a * y.n (x.s⁻¹ i) + x.t * y.v (x.s⁻¹ i),
    x.a + y.a, x.s * y.s,
    by rw [Finset.sum_add_distrib, Equiv.sum_comp (x.s⁻¹), x.hv, y.hv, add_zero],
    by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp (x.s⁻¹), x.hn, y.hn,
      y.hv, mul_zero, add_zero]⟩

instance : Inv Big.{u} where
  inv x := ⟨-(scale (-x.a) * x.t),
    fun i => -x.v (x.s i),
    fun i => scale (-x.a) * (x.t * x.v (x.s i) - x.n (x.s i)),
    -x.a, x.s⁻¹,
    by rw [Finset.sum_neg_distrib, Equiv.sum_comp x.s, x.hv, neg_zero],
    by simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Equiv.sum_comp x.s, x.hv, x.hn,
      mul_zero, sub_zero]⟩

@[simp] lemma one_t : (1 : Big.{u}).t = 0 := rfl
@[simp] lemma one_v (i : I) : (1 : Big.{u}).v i = 0 := rfl
@[simp] lemma one_n (i : I) : (1 : Big.{u}).n i = 0 := rfl
@[simp] lemma one_a : (1 : Big.{u}).a = 0 := rfl
@[simp] lemma one_s : (1 : Big.{u}).s = 1 := rfl

variable (x y : Big.{u})
@[simp] lemma mul_t : (x * y).t = x.t + scale x.a * y.t := rfl
@[simp] lemma mul_v (i : I) : (x * y).v i = x.v i + y.v (x.s⁻¹ i) := rfl
@[simp] lemma mul_n (i : I) : (x * y).n i = x.n i + scale x.a * y.n (x.s⁻¹ i) +
    x.t * y.v (x.s⁻¹ i) := rfl
@[simp] lemma mul_a : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_s : (x * y).s = x.s * y.s := rfl
@[simp] lemma inv_t : (x⁻¹).t = -(scale (-x.a) * x.t) := rfl
@[simp] lemma inv_v (i : I) : (x⁻¹).v i = -x.v (x.s i) := rfl
@[simp] lemma inv_n (i : I) : (x⁻¹).n i = scale (-x.a) * (x.t * x.v (x.s i) - x.n (x.s i)) := rfl
@[simp] lemma inv_a : (x⁻¹).a = -x.a := rfl
@[simp] lemma inv_s : (x⁻¹).s = x.s⁻¹ := rfl

instance : Group Big.{u} := Group.ofLeftAxioms
  (by intro x y z; apply ext <;> intros <;> simp [scale_add, mul_assoc, add_assoc] <;> ring)
  (by intro x; apply ext <;> simp)
  (by intro x; apply ext <;> intros <;> simp; ring)

end Big
end Kourovka20112
