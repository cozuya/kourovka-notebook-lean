module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Kourovka Notebook 12.92

The statement is at the end of this file. The basis variables are algebraically
independent. A single coefficient at index four detects multiplication up to
reversal for odd orders at least five. The pair of groups of order 1093² at
the end shows why even all three preceding coefficients do not suffice.

The proof works in characteristic two. To recover the coefficient identities
we use a root algebra of the generic minimal polynomial. This works without
a choice of a splitting field or a representation-theoretic decomposition.
-/

@[expose] public section

namespace Kourovka1292

universe u v w

abbrev RatVars (K : Type u) [Field K] (I : Type v) :=
  FractionRing (MvPolynomial I K)

-- The basis element b i has indeterminate X_i as its coefficient.
noncomputable def phi (K : Type u) [Field K] {I : Type v} [Fintype I] {G : Type w} [Group G]
    (b : I ≃ G) : Polynomial (RatVars K I) :=
  minpoly (RatVars K I)
    (∑ i : I, algebraMap (MvPolynomial I K) (RatVars K I) (MvPolynomial.X i) •
      MonoidAlgebra.of (RatVars K I) G (b i))

noncomputable def m (K : Type u) [Field K] {I : Type v} [Fintype I] {G : Type w} [Group G]
    (b : I ≃ G) : ℕ :=
  (phi K b).natDegree

noncomputable def s (K : Type u) [Field K] {I : Type v} [Fintype I] {G : Type w} [Group G]
    (b : I ≃ G) (i : ℕ) : RatVars K I :=
  if i ≤ m K b then (-1) ^ i * (phi K b).coeff (m K b - i) else 0


-- Use the variables indexed by G on both sides. Thus X_g multiplies g on
-- the left and f(g) on the right, with each side using its own degree.
def Agrees (K : Type u) [Field K] {G : Type v} [Fintype G] [Group G]
    {H : Type w} [Group H] (f : G ≃ H) (i : ℕ) : Prop :=
  s K (Equiv.refl G) i = s K f i

def PreservesMul {G : Type v} {H : Type w} [Group G] [Group H] (f : G ≃ H) : Prop :=
  ∀ a b : G, f (a * b) = f a * f b

def ReversesMul {G : Type v} {H : Type w} [Group G] [Group H] (f : G ≃ H) : Prop :=
  ∀ a b : G, f (a * b) = f b * f a

-- Compare all common strictly earlier positive indices up to d.
def DeterminesUpTo (K : Type u) [Field K] (d : ℕ) : Prop :=
  ∀ (G : Type v) [Fintype G] [Group G] (H : Type w) [Group H] (f : G ≃ H),
    Odd (Fintype.card G) →
    (∀ i : ℕ, 0 < i → i ≤ d → i < m K (Equiv.refl G) → i < m K f → Agrees K f i) →
    Nonempty (G ≃* H)

abbrev Elementary := Multiplicative (ZMod 1093 × ZMod 1093)
abbrev CyclicSquare := Multiplicative (ZMod (1093 ^ 2))

end Kourovka1292

/-! ## Group identities in odd order and the three coefficient arrays -/

section

open Classical
noncomputable section

namespace Quartic

variable {G H : Type*} [Group G] [Group H]

theorem halfPower (o : Odd (Nat.card G)) (a : G) :
    (a * a) ^ ((Nat.card G + 1) / 2) = a := by
  have he : 2 * ((Nat.card G + 1) / 2) = Nat.card G + 1 := by
    obtain ⟨j, hj⟩ := o
    omega
  rw [← sq, ← pow_mul, he, pow_succ, pow_card_eq_one', one_mul]

theorem square_inj (o : Odd (Nat.card G)) {a b : G} (h : a * a = b * b) : a = b := by
  simpa only [halfPower o] using congrArg (fun x => x ^ ((Nat.card G + 1) / 2)) h

theorem square_ne_one (o : Odd (Nat.card G)) {a : G} (h : a ≠ 1) : a * a ≠ 1 := by
  exact fun he => h (square_inj o (he.trans (one_mul 1).symm))

theorem commuteSquare (o : Odd (Nat.card G)) {a b : G} :
    Commute (a*a) b ↔ Commute a b := by
  constructor
  · intro h
    simpa only [halfPower o] using h.pow_left ((Nat.card G + 1)/2)
  · exact fun h => h.mul_left h

theorem commuteSquareRight (o : Odd (Nat.card G)) {a b : G} :
    Commute a (b*b) ↔ Commute a b :=
  ⟨fun h => ((commuteSquare o).mp h.symm).symm, fun h => h.mul_right h⟩

theorem sqrt_exists (o : Odd (Nat.card G)) (a : G) :
    ∃ x : G, x * x = a := by
  refine ⟨a ^ ((Nat.card G + 1)/2), ?_⟩
  rw [← (Commute.refl a).mul_pow, halfPower o]

theorem exists_outside [Finite G] (hn : 5 ≤ Nat.card G) (a b : G) :
    ∃ h : G, h ≠ 1 ∧ h ≠ a ∧ h ≠ b := by
  let := Fintype.ofFinite G
  have hc : ({1,a,b} : Finset G).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    have h := Finset.card_insert_le (1 : G) ({a,b} : Finset G)
    have h' := Finset.card_insert_le a ({b} : Finset G)
    rw [Finset.card_singleton] at h'
    omega
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨g, by simpa [not_or] using hg⟩

variable (K : Type*) [Field K]

def bit (p : Prop) : K := if p then 1 else 0

@[simp] theorem bit_true {p : Prop} (hp : p) : bit K p = 1 := ite_eq_left hp
@[simp] theorem bit_false {p : Prop} (hp : ¬ p) : bit K p = 0 := ite_eq_right hp

theorem bit_equiv {p q : Prop} (h : bit K p = bit K q) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [bit]

/-- The part of the mixed second derivative coming from the cube. -/
def cube (a b k : G) : K :=
  bit K (a*a*b*k = 1) + bit K (a*b*a*k = 1) + bit K (b*a*a*k = 1)

/-- Mixed coefficient D_b D_k s₄ evaluated at a, when all three labels differ from 1. -/
def cross (S : G → K) (a b k : G) : K :=
  bit K (a*b = 1) * bit K (a*k = 1) + S a * bit K (b*k = 1) + cube K a b k

variable [CharP K 2]

theorem cube_monic (o : Odd (Nat.card G)) (a b k : G) (h : a*a*b*k = 1) :
    cube K a b k = 1 := by
  have h₂ : a*b*a*k = 1 ↔ Commute a b := by
    rw [← h, mul_left_inj, mul_assoc a b a, mul_assoc a a b, mul_right_inj]
    exact ⟨fun e => e.symm, fun c => c.eq.symm⟩
  have h₃ : b*a*a*k = 1 ↔ Commute a b := by
    rw [← h, mul_left_inj, mul_assoc b a a, ← commuteSquare o]
    exact ⟨fun e => e.symm, fun c => c.eq.symm⟩
  rw [cube, bit_true K h, h₂, h₃, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Each nonidentity basis direction has a witness, including when b = a. -/
theorem cross_witness [Finite G] (o : Odd (Nat.card G)) (hn : 5 ≤ Nat.card G)
    (S : G → K) {k : G} :
    ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ cross K S a b k = 1 := by
  obtain ⟨r,hr⟩ := sqrt_exists o k⁻¹
  obtain ⟨a,ha,hak,har⟩ := exists_outside hn k⁻¹ r
  let b := (a*a)⁻¹ * k⁻¹
  have hb : b*k = (a*a)⁻¹ := by simp [b, mul_assoc]
  have h : a*a*b*k = 1 := by rw [mul_assoc, hb, mul_inv_cancel]
  have hb1 : b ≠ 1 := by
    intro eq
    rw [eq, mul_one] at h
    exact har (square_inj o ((eq_inv_of_mul_eq_one_left h).trans hr.symm))
  refine ⟨a,b,ha,hb1,?_⟩
  have hbk : b*k ≠ 1 := by rw [hb, inv_ne_one]; exact square_ne_one o ha
  have hak' : a*k ≠ 1 := fun e => hak (eq_inv_of_mul_eq_one_left e)
  rw [cross, bit_false K hbk, bit_false K hak', mul_zero, mul_zero, add_zero, zero_add,
      cube_monic K o a b k h]

end Quartic

end

end

/-! ## Recognizing the identity, inversion and powers -/

section

open Classical
noncomputable section

namespace Quartic

variable {G H : Type*} [Group G] [Group H]

def Exceptional (a k : G) : Prop := k = a⁻¹ ∨ k = (a*a)⁻¹

theorem exceptional_inv (o : Odd (Nat.card G)) {a k : G} (ha : a ≠ 1) :
    k = a⁻¹ ↔ Exceptional a k ∧ Exceptional k a ∧ k ≠ a := by
  constructor
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl (inv_inv a).symm, fun h =>
      square_ne_one o ha (mul_eq_one_iff_eq_inv.mpr h.symm)⟩
  · rintro ⟨_,hka,hne⟩
    rcases hka with e | e
    · rw [e, inv_inv]
    · rename_i hak
      rcases hak with e' | e'
      · exact e'
      have h : a*k*k = 1 := by rw [mul_assoc, e, inv_mul_cancel]
      have hk : a*k = a⁻¹ := by rw [e', mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hk, inv_mul_eq_one] at h
      exact (hne h.symm).elim

theorem outside_self_of_five (o : Odd (Nat.card G)) (hn : Nat.card G = 5)
    {a : G} (ha : a ≠ 1) : ¬Exceptional a a := by
  rintro (h|h)
  · exact square_ne_one o ha (mul_eq_one_iff_eq_inv.mpr h)
  · have e : a * (a*a) = 1 := mul_eq_one_iff_eq_inv.mpr h
    have h₃ : a ^ 3 = 1 := by rw [pow_succ, sq, mul_assoc, e]
    have h₅ : a ^ 5 = 1 := hn ▸ pow_card_eq_one'
    rw [show 5 = 3 + 2 from rfl, pow_add, h₃, one_mul, sq] at h₅
    exact square_ne_one o ha h₅

theorem outside_both [Finite G] {f : G ≃ H} (hf : f 1 = 1) (hn : 5 ≤ Nat.card G)
    (o : Odd (Nat.card G)) {a : G} (ha : a ≠ 1) :
    ∃ k : G, k ≠ 1 ∧ ¬Exceptional a k ∧ ¬Exceptional (f a) (f k) := by
  have hc := Nat.card_congr f
  rcases hn.eq_or_lt with hn|hn
  · have hfa : f a ≠ 1 := by rw [← hf]; exact f.injective.ne ha
    exact ⟨a, ha, outside_self_of_five o hn.symm ha,
      outside_self_of_five (hc ▸ o) (hc.symm.trans hn.symm) hfa⟩
  let := Fintype.ofFinite G
  let x := a⁻¹
  let y := (a*a)⁻¹
  let z := f.symm (f a)⁻¹
  let w := f.symm (f a * f a)⁻¹
  have small : ({1,x,y,z,w} : Finset G).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    have h₁ := Finset.card_insert_le (1:G) ({x,y,z,w} : Finset G)
    have h₂ := Finset.card_insert_le x ({y,z,w} : Finset G)
    have h₃ := Finset.card_insert_le y ({z,w} : Finset G)
    have h₄ := Finset.card_insert_le z ({w} : Finset G)
    rw [Finset.card_singleton] at h₄
    omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  refine ⟨k, hk.1, ?_, ?_⟩
  · exact not_or.mpr ⟨hk.2.1, hk.2.2.1⟩
  · exact not_or.mpr ⟨fun h => hk.2.2.2.1 (f.eq_symm_apply.mpr h),
                    fun h => hk.2.2.2.2 (f.eq_symm_apply.mpr h)⟩

variable (K : Type*) [Field K]

def row (S : G → K) (a k : G) : K :=
  1 + S a + (bit K (a*k = 1) + bit K (a*a*k = 1))

theorem row_eq (S : G → K) {a : G} (ha : a ≠ 1) (k : G) :
    row K S a k = 1 + S a + bit K (Exceptional a k) := by
  unfold row Exceptional
  rw [mul_eq_one_iff_eq_inv', mul_eq_one_iff_eq_inv']
  by_cases h : k = a⁻¹
  · subst k
    simp [bit, ha]
  · simp [bit, h]

variable {K} {S : G → K} {T : H → K} {f : G ≃ H}

theorem basic_labels [Finite G] (o : Odd (Nat.card G)) (hn : 5 ≤ Nat.card G)
    (hf : f 1 = 1)
    (he : ∀ a k : G, a ≠ 1 → k ≠ 1 → row K S a k = row K T (f a) (f k)) :
    (∀ a : G, a ≠ 1 → S a = T (f a)) ∧
    (∀ a : G, f a⁻¹ = (f a)⁻¹) ∧ (∀ a : G, f (a*a) = f a * f a) := by
  have hne : ∀ {a : G}, a ≠ 1 → f a ≠ 1 := by
    intro a ha
    rw [← hf]
    exact f.injective.ne ha
  have s : ∀ a : G, a ≠ 1 → S a = T (f a) := by
    intro a ha
    obtain ⟨k,hk,h₁,h₂⟩ := outside_both hf hn o ha
    have h := he a k ha hk
    rw [row_eq K S ha, row_eq K T (hne ha), bit_false K h₁, bit_false K h₂] at h
    exact add_left_cancel (add_right_cancel h)
  have ex : ∀ {a k : G}, a ≠ 1 → k ≠ 1 → (Exceptional a k ↔ Exceptional (f a) (f k)) := by
    intro a k ha hk
    have h := he a k ha hk
    rw [row_eq K S ha, row_eq K T (hne ha), s a ha] at h
    exact bit_equiv K (add_left_cancel h)
  have iv : ∀ a : G, f a⁻¹ = (f a)⁻¹ := by
    intro a
    by_cases ha : a = 1
    · simp [ha, hf]
    have h' := (exceptional_inv o ha).mp (rfl : a⁻¹ = a⁻¹)
    apply (exceptional_inv ((Nat.card_congr f) ▸ o) (hne ha)).mpr
    exact ⟨(ex ha (inv_ne_one.mpr ha)).mp h'.1, (ex (inv_ne_one.mpr ha) ha).mp h'.2.1,
      f.injective.ne h'.2.2⟩
  refine ⟨s, iv, ?_⟩
  intro a
  by_cases ha : a = 1
  · simp [ha,hf]
  have h := (ex ha (inv_ne_one.mpr (square_ne_one o ha))).mp (Or.inr rfl)
  rcases h with h | h
  · rw [← iv, f.injective.eq_iff, inv_inj] at h
    exact (ha (mul_right_cancel (h.trans (one_mul a).symm))).elim
  · rw [iv, inv_inj] at h
    exact h

end Quartic

end

end

/-! ## Recovering products up to reversal -/

section

open Classical
noncomputable section

namespace Quartic

variable {G H : Type*} [Group G] [Group H]
variable (K : Type*) [Field K]

def polarized (a b k : G) : K :=
  bit K (a*b*k = 1) + bit K (b*a*k = 1)

def triple (a b k : G) : K :=
  polarized K a b k + (bit K (a*k = 1) + bit K (b*k = 1) + bit K (a*b = 1))

theorem one_prod {f : G ≃ H} (hi : ∀ a, f a⁻¹ = (f a)⁻¹) (a b : G) :
    bit K (a*b = 1) = bit K (f a * f b = 1) := by
  rw [mul_eq_one_iff_eq_inv, mul_eq_one_iff_eq_inv, ← hi, f.injective.eq_iff]

theorem pol_hit {a b : G} (h : ¬Commute a b) : polarized K a b (a*b)⁻¹ = 1 := by
  have h' : b*a ≠ a*b := fun e => h e.symm
  rw [polarized, mul_inv_cancel, mul_inv_eq_one, bit_false K h', add_zero, bit_true K rfl]

theorem ncomm_ne {a b : G} (h : ¬Commute a b) : a*b ≠ 1 := by
  intro e
  rw [mul_eq_one_iff_eq_inv.mp e] at h
  exact h (Commute.refl b).inv_left

variable [CharP K 2]

theorem pol_comm {a b : G} (h : Commute a b) (k : G) :
    polarized K a b k = 0 := by
  rw [polarized, h.eq, CharTwo.add_self_eq_zero]

theorem cube_comm {a b : G} (h : Commute a b) (k : G) :
    cube K a b k = bit K (a*a*b*k = 1) := by
  have h₁ : a*b*a = a*a*b := by rw [mul_assoc, ← h.eq, ← mul_assoc]
  have h₂ : b*a*a = a*a*b := by rw [← h.eq, h₁]
  rw [cube, h₁, h₂, CharTwo.add_self_eq_zero, zero_add]

variable {K} {S : G → K} {T : H → K} {f : G ≃ H}

omit [CharP K 2] in
theorem match_cube
    (hs : ∀ a : G, a ≠ 1 → S a = T (f a))
    (hi : ∀ a : G, f a⁻¹ = (f a)⁻¹)
    (hc : ∀ a b k : G, a ≠ 1 → b ≠ 1 → k ≠ 1 →
      cross K S a b k = cross K T (f a) (f b) (f k))
    {a b k : G} (ha : a ≠ 1) (hb : b ≠ 1) (hk : k ≠ 1) :
    cube K a b k = cube K (f a) (f b) (f k) := by
  have h := hc a b k ha hb hk
  rw [cross, cross, hs a ha, one_prod K hi a b, one_prod K hi a k, one_prod K hi b k] at h
  exact add_left_cancel h

omit [CharP K 2] in
theorem match_pol
    (hi : ∀ a : G, f a⁻¹ = (f a)⁻¹)
    (ht : ∀ a b k : G, a ≠ 1 → b ≠ 1 → k ≠ 1 →
      triple K a b k = triple K (f a) (f b) (f k))
    {a b k : G} (ha : a ≠ 1) (hb : b ≠ 1) (hk : k ≠ 1) :
    polarized K a b k = polarized K (f a) (f b) (f k) := by
  have h := ht a b k ha hb hk
  rw [triple, triple, one_prod K hi a b, one_prod K hi a k, one_prod K hi b k] at h
  exact add_right_cancel h

theorem map_commuting (hf : f 1 = 1)
    (hp : ∀ {a b k : G}, a ≠ 1 → b ≠ 1 → k ≠ 1 →
      polarized K a b k = polarized K (f a) (f b) (f k))
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (h : Commute a b) : Commute (f a) (f b) := by
  by_contra hc
  let k := (f a * f b)⁻¹
  have hk : k ≠ 1 := inv_ne_one.mpr (ncomm_ne hc)
  have hs : f.symm k ≠ 1 := fun e => hk ((f.symm_apply_eq.mp e).trans hf)
  have e := hp ha hb hs
  rw [f.apply_symm_apply, pol_comm K h, pol_hit K hc] at e
  exact zero_ne_one e

def Half (f : G ≃ H) : Prop :=
  ∀ a b, (f (a*b) = f a * f b ∧ f (b*a) = f b * f a) ∨
    (f (a*b) = f b * f a ∧ f (b*a) = f a * f b)

omit [CharP K 2] in
theorem noncomm_choice
    (hi : ∀ a : G, f a⁻¹ = (f a)⁻¹)
    (hp : ∀ {a b k : G}, a ≠ 1 → b ≠ 1 → k ≠ 1 →
      polarized K a b k = polarized K (f a) (f b) (f k))
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hn : ¬ Commute a b) :
    f (a*b) = f a * f b ∨ f (a*b) = f b * f a := by
  have h := hp ha hb (inv_ne_one.mpr (ncomm_ne hn))
  rw [pol_hit K hn, hi, polarized, mul_inv_eq_one, mul_inv_eq_one] at h
  by_cases hx : f (a*b) = f a * f b
  · exact Or.inl hx
  by_cases hy : f (a*b) = f b * f a
  · exact Or.inr hy
  rw [bit_false K (Ne.symm hx), bit_false K (Ne.symm hy), add_zero] at h
  exact (one_ne_zero h).elim

theorem pairwise
    (o : Odd (Nat.card G)) (hf : f 1 = 1)
    (hi : ∀ a, f a⁻¹ = (f a)⁻¹)
    (hsq : ∀ a, f (a*a) = f a * f a)
    (hp : ∀ {a b k : G}, a ≠ 1 → b ≠ 1 → k ≠ 1 →
      polarized K a b k = polarized K (f a) (f b) (f k))
    (hc : ∀ {a b k : G}, a ≠ 1 → b ≠ 1 → k ≠ 1 →
      cube K a b k = cube K (f a) (f b) (f k)) : Half f := by
  intro a b
  by_cases ha : a = 1
  · simp [ha, hf]
  by_cases hb : b = 1
  · simp [hb, hf]
  by_cases h : Commute a b
  · have hc' := map_commuting hf hp ha hb h
    left
    rw [← h.eq, ← hc'.eq, and_self]
    by_cases e : a*b = 1
    · rw [e, hf, mul_eq_one_iff_eq_inv'.mp e, hi, mul_inv_cancel]
    obtain ⟨u,hu⟩ := sqrt_exists o a
    have hu' : u ≠ 1 := by intro he; rw [he, one_mul] at hu; exact ha hu.symm
    have hub : Commute u b := (commuteSquare o).mp (hu.symm ▸ h)
    have hfub := map_commuting hf hp hu' hb hub
    have t := hc hu' hb (inv_ne_one.mpr e)
    rw [cube_comm K hub, cube_comm K hfub, hu, ← hsq, hu, hi, mul_inv_cancel,
        mul_inv_eq_one] at t
    exact ((bit_equiv K t).mp rfl).symm
  · have t := noncomm_choice hi hp ha hb h
    have r := noncomm_choice hi hp hb ha (fun c => h c.symm)
    have ne : f (a*b) ≠ f (b*a) := f.injective.ne h
    rcases t with t|t <;> rcases r with r|r
    · exact Or.inl ⟨t,r⟩
    · exact (ne (t.trans r.symm)).elim
    · exact (ne (t.trans r.symm)).elim
    · exact Or.inr ⟨t,r⟩

end Quartic

end

end

/-! ## Consistency of the order of multiplication -/

section

namespace Quartic

variable {G H : Type*} [Group G] [Group H] {f : G ≃ H}

theorem Half.choice (h : Half f) (x y : G) :
    f (x*y) = f x * f y ∨ f (x*y) = f y * f x :=
  (h x y).imp And.left And.left

theorem Half.advance (h : Half f) {x b : G}
    (hx : f (x*b) = f x * f b) (hne : ¬ Commute (f x) (f b)) :
    f (x*b*b) = f (x*b) * f b ∧ ¬ Commute (f (x*b)) (f b) := by
  constructor
  · rcases h.choice (x*b) b with e|e
    · exact e
    have hbb : f (b*b) = f b * f b := (or_self_iff.mp (h.choice b b))
    have p := h.choice x (b*b)
    rw [← mul_assoc, e, hx, hbb] at p
    rcases p with p|p
    · rw [e, hx, p, mul_assoc]
    · rw [mul_assoc (f b) (f b)] at p
      exact (hne (mul_left_cancel p)).elim
  · intro c
    have p := c.eq
    rw [hx, ← mul_assoc] at p
    exact hne (mul_right_cancel p)

def P (b c x : H) : Prop := x*b*c = c*b*x

theorem Half.eitherCase (h : Half f) {x b c : G}
    (hx : f (x*b) = f x * f b) (hnx : ¬ Commute (f x) (f b))
    (hc : f (b*c) = f c * f b) (hnc : ¬ Commute (f b) (f c)) :
    P (f b) (f c) (f x) ∨ Commute (f c) (f x) := by
  have l := h.choice (x*b) c
  have r := h.choice x (b*c)
  rw [hx] at l
  rw [← mul_assoc, hc] at r
  rcases l with l|l <;> rcases r with r|r
  · have eq := l.symm.trans r
    rw [mul_assoc] at eq
    exact (hnc (mul_left_cancel eq)).elim
  · exact Or.inl (l.symm.trans r)
  · have eq := l.symm.trans r
    rw [← mul_assoc, ← mul_assoc] at eq
    exact Or.inr (mul_right_cancel eq)
  · have eq := l.symm.trans r
    rw [mul_assoc] at eq
    exact (hnx (mul_left_cancel eq)).elim

theorem flipCase {b c x t : H} (htb : Commute t b) (htc : ¬Commute t c)
    (h1 : P b c x ∨ Commute c x)
    (h2 : P b c (x*t) ∨ Commute c (x*t)) :
    P b c (x*t) ↔ ¬ P b c x := by
  constructor
  · intro h h'
    have eq : x*t*b*c = c*b*(x*t) := h
    have eq' : x*b*c = c*b*x := h'
    rw [mul_assoc x t, htb.eq, ← mul_assoc x, ← mul_assoc (c*b), ← eq',
        mul_assoc (x*b), mul_assoc (x*b)] at eq
    exact htc (mul_left_cancel eq)
  · intro h
    rcases h2 with p|p
    · exact p
    have e := p.eq
    rw [← mul_assoc, (h1.resolve_left h).eq, mul_assoc, mul_assoc] at e
    exact (htc (mul_left_cancel e).symm).elim

theorem Half.noMix (h : Half f) (o : Odd (Nat.card H)) {x b c : G}
    (hx : f (x*b) = f x * f b) (hnx : ¬ Commute (f x) (f b))
    (hc : f (b*c) = f c * f b) (hnc : ¬ Commute (f b) (f c)) : False := by
  obtain ⟨hx',hnx'⟩ := h.advance hx hnx
  obtain ⟨hx'',hnx''⟩ := h.advance hx' hnx'
  have u := h.eitherCase hx hnx hc hnc
  have v := h.eitherCase hx' hnx' hc hnc
  have w := h.eitherCase hx'' hnx'' hc hnc
  rw [hx] at v
  rw [hx', hx] at w
  have uv := flipCase (.refl _) hnc u v
  have vw := flipCase (.refl _) hnc v w
  rw [mul_assoc (f x)] at w vw
  have hsq := (Commute.refl (f b)).mul_left (Commute.refl (f b))
  have uw := flipCase hsq (fun e => hnc ((commuteSquare o).mp e)) u w
  tauto

def Keep (f : G ≃ H) (b : G) : Prop := ∀ a, f (a*b) = f a * f b
def Swap (f : G ≃ H) (b : G) : Prop := ∀ a, f (a*b) = f b * f a

theorem Half.local_sign (h : Half f) (o : Odd (Nat.card H)) (b : G) :
    Keep f b ∨ Swap f b := by
  by_cases hp : Keep f b
  · exact Or.inl hp
  by_cases hn : Swap f b
  · exact Or.inr hn
  obtain ⟨x,hx⟩ := not_forall.mp hn
  obtain ⟨c,hc⟩ := not_forall.mp hp
  have ex := (h.choice x b).resolve_right hx
  have ec := (h c b).resolve_left (fun p => hc p.1)
  exact (h.noMix o ex (fun e => hx (ex.trans e.eq)) ec.2
    (fun e => hc (ec.1.trans e.eq))).elim

theorem Half.sign (h : Half f) (o : Odd (Nat.card H))
    (hi : ∀ a, f a⁻¹ = (f a)⁻¹) :
    (∀ a b, f (a*b) = f a * f b) ∨ (∀ a b, f (a*b) = f b * f a) := by
  by_cases hp : ∀ b, Keep f b
  · exact Or.inl fun a b => hp b a
  obtain ⟨x,hx⟩ := not_forall.mp hp
  have ex := (h.local_sign o x).resolve_left hx
  right
  intro a b
  rcases h.local_sign o b with eb|eb
  · rcases h.local_sign o (x*b) with hm|hm
    · exact (hx (fun z => mul_right_cancel (b := f b) (by
        rw [← eb, mul_assoc, hm, eb, mul_assoc]))).elim
    · have eq := hm (a*x⁻¹)
      have fa := ex (a*x⁻¹)
      rw [inv_mul_cancel_right] at fa
      rw [mul_assoc, inv_mul_cancel_left] at eq
      have fa' : f (a*x⁻¹) = (f x)⁻¹ * f a := by rw [fa, inv_mul_cancel_left]
      have e₀ := hm x⁻¹
      rw [inv_mul_cancel_left, hi] at e₀
      rw [eq, fa', ← mul_assoc, ← e₀]
  · exact eb a

end Quartic

end

/-! ## The reconstruction theorem from the three arrays -/

section

namespace Quartic

variable {G H K : Type*} [Group G] [Group H] [Field K] [CharP K 2]

/-- Three scalar arrays together with the identities to prove about them.
C is the second derivative at a, R its row sum, M the mixed row term. -/
structure Data (K G : Type*) [Field K] [Group G] where
  S : G → K
  C : G → G → G → K
  R : G → G → K
  M : G → G → G → K
  at_one : ∀ a b, C a b 1 = 0
  mixed : ∀ a b k, a ≠ 1 → b ≠ 1 → k ≠ 1 → C a b k = cross K S a b k
  summed : ∀ a k, a ≠ 1 → k ≠ 1 → R a k = row K S a k
  polarized : ∀ a b k, a ≠ 1 → b ≠ 1 → k ≠ 1 → M a b k = triple K a b k

theorem reconstruction [Finite G] (o : Odd (Nat.card G)) (hn : 5 ≤ Nat.card G)
    (f : G ≃ H) (D : Data K G) (E : Data K H)
    (c : ∀ a b k, D.C a b k = E.C (f a) (f b) (f k))
    (r : ∀ a k, D.R a k = E.R (f a) (f k))
    (t : ∀ a b k, D.M a b k = E.M (f a) (f b) (f k)) :
    (∀ a b, f (a*b) = f a * f b) ∨ (∀ a b, f (a*b) = f b * f a) := by
  have hf : f 1 = 1 := by
    by_contra h
    have hk : f.symm 1 ≠ 1 := fun e => h (f.symm_apply_eq.mp e).symm
    obtain ⟨a,b,ha,hb,he⟩ := cross_witness K o hn D.S (k := f.symm 1)
    rw [← D.mixed a b _ ha hb hk, c, f.apply_symm_apply, E.at_one] at he
    exact zero_ne_one he
  have ne : ∀ {a : G}, a ≠ 1 → f a ≠ 1 := by
    intro a ha
    rw [← hf]
    exact f.injective.ne ha
  obtain ⟨hs,hi,hsq⟩ := basic_labels (K := K) (S := D.S) (T := E.S) o hn hf (by
    intro a k ha hk
    rw [← D.summed a k ha hk, r, E.summed _ _ (ne ha) (ne hk)])
  have pairs : Half f := by
    apply pairwise (K := K) o hf hi hsq
    · apply match_pol hi
      intro a b k ha hb hk
      rw [← D.polarized a b k ha hb hk, t, E.polarized _ _ _ (ne ha) (ne hb) (ne hk)]
    · apply match_cube hs hi
      intro a b k ha hb hk
      rw [← D.mixed a b k ha hb hk, c, E.mixed _ _ _ (ne ha) (ne hb) (ne hk)]
  exact pairs.sign ((Nat.card_congr f) ▸ o) hi

end Quartic

end

/-! ## The coefficient of the group identity and formal partial derivatives -/

section

noncomputable section
open Classical MonoidAlgebra
namespace Quartic

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G]

def tr : MonoidAlgebra R G →ₗ[R] R where
  toFun x := x.coeff 1
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem tr_apply (x : MonoidAlgebra R G) : tr x = x.coeff 1 := rfl

@[simp] theorem tr_single (a : G) (r : R) : tr (single a r) = if a = 1 then r else 0 := by
  simp [tr_apply, Finsupp.single_apply]

@[simp] theorem tr_one : tr (1 : MonoidAlgebra R G) = 1 := by
  rw [MonoidAlgebra.one_def, tr_single, ite_eq_left rfl]

@[simp] theorem tr_scalar (r : R) : tr (algebraMap R (MonoidAlgebra R G) r) = r := by
  simp [coe_algebraMap]

theorem tr_cyclic (x y : MonoidAlgebra R G) : tr (x*y) = tr (y*x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' h h' => rw [add_mul, mul_add, map_add, map_add, h, h']
  | single g r =>
    rw [tr_apply, tr_apply, coeff_single_mul_apply, coeff_mul_single_apply,
        one_mul, mul_one, mul_comm]

theorem tr_sq [CharP R 2] (o : Odd (Nat.card G)) (x : MonoidAlgebra R G) :
    tr (x*x) = tr x * tr x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y h k =>
    rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, h, k, tr_cyclic x y,
      map_add, add_mul, mul_add, mul_add, mul_comm (tr x) (tr y)]
    simp only [add_assoc, ← add_assoc (tr (y*x)) (tr (y*x)), CharTwo.add_self_eq_zero,
      zero_add, ← add_assoc (tr y * tr x) (tr y * tr x)]
  | single g r =>
    by_cases e : g = 1
    · simp [e]
    · simp [e, square_ne_one o e]

theorem tr_base (f : R →+* S) (x : MonoidAlgebra R G) :
    tr (mapRingHom G f x) = f (tr x) := by
  rw [tr_apply, coeff_mapRingHom]; rfl

theorem tr_right_of (x : MonoidAlgebra R G) (g : G) :
    tr (x * of R G g) = x.coeff g⁻¹ := by
  simp [tr_apply, of_apply]

theorem base_smul (f : R →+* S) (r : R) (x : MonoidAlgebra R G) :
    mapRingHom G f (r • x) = f r • mapRingHom G f x := by
  ext m; simp

theorem base_scalar (f : R →+* S) (r : R) :
    mapRingHom G f (algebraMap R (MonoidAlgebra R G) r) =
        algebraMap S (MonoidAlgebra S G) (f r) := by
  simp [coe_algebraMap]

@[simp] theorem base_of (f : R →+* S) (g : G) :
    mapRingHom G f (of R G g) = of S G g := by simp [of_apply]

theorem base_inj {f : R →+* S} (hi : Function.Injective f) :
    Function.Injective (mapRingHom G f) := by
  intro x y eq
  ext g
  apply hi
  simpa using congrArg (fun z : MonoidAlgebra S G => z.coeff g) eq

theorem tr_rep [Fintype G] (l : MonoidAlgebra R G →ₗ[R] R) :
    ∃ z : MonoidAlgebra R G, ∀ x, tr (x*z) = l x := by
  refine ⟨∑ g : G, single g (l (of R G g⁻¹)), ?_⟩
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [of_apply, tr_apply, coeff_single_mul_apply]
    simp [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, of_apply]
  | add x y h k => rw [add_mul, map_add, map_add, h, k]
  | smul r x h => rw [smul_mul_assoc, map_smul, map_smul, h]

variable {K : Type*} [Field K] {I : Type*}
abbrev Pol (K I : Type*) [Field K] := MvPolynomial I K

def pd (i : I) (x : MonoidAlgebra (Pol K I) G) : MonoidAlgebra (Pol K I) G :=
  MonoidAlgebra.map (MvPolynomial.pderiv i).toLinearMap.toAddMonoidHom x

omit [Group G] in
@[simp] theorem pd_coeff (i : I) (x : MonoidAlgebra (Pol K I) G) (g : G) :
    (pd i x).coeff g = MvPolynomial.pderiv i (x.coeff g) := by simp [pd, MonoidAlgebra.coeff_map]

@[simp] theorem pd_add (i : I) (x y : MonoidAlgebra (Pol K I) G) :
    pd i (x+y) = pd i x + pd i y := by ext; simp

@[simp] theorem pd_zero (i : I) : pd i (0 : MonoidAlgebra (Pol K I) G) = 0 := by ext; simp

omit [Group G] in
@[simp] theorem pd_single (i : I) (g : G) (r : Pol K I) :
    pd i (single g r) = single g (MvPolynomial.pderiv i r) := by
  ext g; simp [Finsupp.single_apply, apply_ite]

@[simp] theorem pd_one (i : I) : pd i (1 : MonoidAlgebra (Pol K I) G) = 0 := by
  simp [MonoidAlgebra.one_def]

@[simp] theorem pd_of (i : I) (g : G) : pd i (of (Pol K I) G g) = 0 := by simp [of_apply]

@[simp] theorem pd_scalar (i : I) (r : Pol K I) :
    pd i (algebraMap _ (MonoidAlgebra (Pol K I) G) r) =
      algebraMap _ (MonoidAlgebra (Pol K I) G) (MvPolynomial.pderiv i r) := by
  simp [coe_algebraMap]

theorem pd_mul (i : I) (x y : MonoidAlgebra (Pol K I) G) :
    pd i (x*y) = pd i x * y + x * pd i y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y e h => rw [add_mul, pd_add, e, h, pd_add, add_mul, add_mul]; abel
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y e h => rw [mul_add, pd_add, e, h, pd_add, mul_add, mul_add]; abel
    | single h s =>
      simp [add_comm, mul_comm, MonoidAlgebra.single_add]

theorem pderiv_tr (i : I) (x : MonoidAlgebra (Pol K I) G) :
    MvPolynomial.pderiv i (tr x) = tr (pd i x) := by rw [tr_apply, tr_apply, pd_coeff]

end Quartic

end

end

/-! ## Descent to the polynomial ring and Horner prefixes -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {A F G : Type*} [CommRing A] [Field F] [Group G]

theorem integral [Finite G] (x : MonoidAlgebra A G) : IsIntegral A x := by
  let := Module.Finite.of_basis (MonoidAlgebra.basis G A)
  exact IsIntegral.of_finite A x

theorem aeval_base (x : MonoidAlgebra A G) (p : A[X]) {B : Type*} [CommRing B] (f : A →+* B) :
    aeval (mapRingHom G f x) (p.map f) = mapRingHom G f (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q h e => simp only [Polynomial.map_add, map_add, h, e]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial,
        map_mul, base_scalar, map_pow]

theorem polynomial_lift [IsDomain A] [IsIntegrallyClosed A] [Algebra A F] [IsFractionRing A F]
    [Finite G] (x : MonoidAlgebra A G) :
    ∃ p : A[X], p.Monic ∧ aeval x p = 0 ∧ p.map (algebraMap A F) =
      minpoly F (mapRingHom G (algebraMap A F) x) := by
  let f := algebraMap A F
  let q := minpoly F (mapRingHom G f x)
  have hq : q.Monic := minpoly.monic (integral _)
  have hd : q ∣ (minpoly A x).map f :=
    minpoly.dvd F _ (by rw [aeval_base, minpoly.aeval, map_zero])
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F (minpoly.monic (integral x)) hd
  change p.map f * _ = q at hp
  rw [hq.leadingCoeff, map_one, mul_one] at hp
  have hi : Function.Injective f := IsFractionRing.injective A F
  refine ⟨p, ?_, ?_, hp⟩
  · unfold Polynomial.Monic; apply hi; rw [← leadingCoeff_map_of_injective hi, map_one]
    rw [hp]
    exact hq
  · apply base_inj hi
    rw [← aeval_base, hp, map_zero]
    exact minpoly.aeval _ _

/-- Leading coefficients, extended by zero beyond the degree. -/
def cf (p : A[X]) (i : ℕ) : A :=
  if i ≤ p.natDegree then p.coeff (p.natDegree - i) else 0

theorem cf_zero {p : A[X]} (hp : p.Monic) : cf p 0 = 1 := by
  simp [cf, hp.coeff_natDegree]

theorem cf_map {B : Type*} [CommRing B] {f : A →+* B} (hi : Function.Injective f)
    (p : A[X]) (n : ℕ) : cf (p.map f) n = f (cf p n) := by
  by_cases h : n ≤ p.natDegree <;> simp [cf, natDegree_map_eq_of_injective hi, h]

def pre {B : Type*} [Ring B] [Algebra A B] (p : A[X]) (x : B) : ℕ → B
  | 0 => 1
  | n+1 => pre p x n * x + algebraMap A B (cf p (n+1))

theorem pre_sum {B : Type*} [Ring B] [Algebra A B] {p : A[X]} (hp : p.Monic)
    (x : B) (n : ℕ) :
    pre p x n = ∑ i ∈ Finset.range (n+1), cf p i • x^(n-i) := by
  induction n with
  | zero => simp [pre, cf_zero hp]
  | succ n h =>
    rw [pre, h, Finset.sum_mul, Finset.sum_range_succ _ (n+1)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [smul_mul_assoc, ← pow_succ, show n+1-i = n-i+1 by omega]
    · rw [Nat.sub_self, pow_zero, Algebra.smul_def, mul_one]

theorem pre_at_degree {B : Type*} [Ring B] [Algebra A B] {p : A[X]} (hp : p.Monic)
    (x : B) : pre p x p.natDegree = aeval x p := by
  rw [pre_sum hp, aeval_eq_sum_range, ← Finset.sum_range_reflect
    (fun i => p.coeff i • x^i) (p.natDegree+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ p.natDegree := by simpa using Finset.mem_range.mp hi
  simp [cf, le]

theorem pre_ge {B : Type*} [Ring B] [Algebra A B] {p : A[X]} (hp : p.Monic)
    {x : B} (hx : aeval x p = 0) {n : ℕ} (hn : p.natDegree ≤ n) :
    pre p x n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => rw [pre_at_degree hp, hx]
  | succ n h ih => rw [pre, ih]; simp [cf, show ¬ n+1 ≤ p.natDegree by omega]

theorem pre_map {B : Type*} [CommRing B] {f : A →+* B} (hi : Function.Injective f)
    (p : A[X]) (x : MonoidAlgebra A G) (n : ℕ) :
    mapRingHom G f (pre p x n) = pre (p.map f) (mapRingHom G f x) n := by
  induction n with
  | zero => simp [pre]
  | succ n h => rw [pre, map_add, map_mul, h, pre, base_scalar, cf_map hi]

theorem pre_comm {B : Type*} [Ring B] [Algebra A B] (p : A[X]) (x : B) (n : ℕ) :
    Commute x (pre p x n) := by
  induction n with
  | zero => simp [pre]
  | succ n h =>
    rw [pre]
    exact (h.mul_right (Commute.refl x)).add_right (Algebra.commutes _ x).symm

end Quartic

end

end

/-! ## Reversed sums over a root algebra -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {F B V G : Type*} [Field F] [CommRing B] [AddCommGroup V] [Module B V] [Group G]

def sweep (t : B) (v : ℕ → V) (n : ℕ) :=
  ∑ j ∈ Finset.range n, t^(n-1-j) • v j

@[simp] theorem sweep_zero (t : B) (v : ℕ → V) : sweep t v 0 = 0 := by simp [sweep]

theorem sweep_succ (t : B) (v : ℕ → V) (n : ℕ) :
    sweep t v (n+1) = t • sweep t v n + v n := by
  rw [sweep, sweep, Finset.sum_range_succ, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [smul_smul, ← pow_succ', show n+1-1-j = n-1-j+1 by omega]
  · simp

theorem sweep_shift (t : B) (v : ℕ → V) (n : ℕ) :
    sweep t (fun i => v (i+1)) n + t^n • v 0 = t • sweep t v n + v n := by
  rw [← sweep_succ, sweep, sweep, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show n-1-j = n-(j+1) by omega]

theorem sweep_add (t : B) (u v : ℕ → V) (n : ℕ) :
    sweep t (fun i => u i + v i) n = sweep t u n + sweep t v n := by
  simp [sweep, smul_add, Finset.sum_add_distrib]

theorem sweep_tr (t : B) (v : ℕ → MonoidAlgebra B G) (n : ℕ) :
    tr (sweep t v n) = sweep t (fun i => tr (v i)) n := by
  simp [sweep]

theorem sweep_mul (t : B) (v : ℕ → MonoidAlgebra B G) (x : MonoidAlgebra B G) (n : ℕ) :
    sweep t v n * x = sweep t (fun i => v i * x) n := by
  simp [sweep, Finset.sum_mul]

theorem mul_sweep (t : B) (v : ℕ → MonoidAlgebra B G) (x : MonoidAlgebra B G) (n : ℕ) :
    x * sweep t v n = sweep t (fun i => x * v i) n := by
  simp [sweep, Finset.mul_sum]

theorem sweep_scalar (t : B) (v : ℕ → B) (n : ℕ) :
    sweep t (fun i => algebraMap B (MonoidAlgebra B G) (v i)) n =
      algebraMap B (MonoidAlgebra B G) (sweep t v n) := by
  simp [sweep, Algebra.smul_def]

variable [Algebra F B]

theorem sweep_cf (p : F[X]) (t : B) (n : ℕ) :
    sweep t (fun i => algebraMap F B (cf p (i+1))) n + t^n = pre p t n := by
  induction n with
  | zero => simp [pre]
  | succ n h =>
    rw [sweep_succ, pre, ← h, smul_eq_mul, pow_succ, add_mul, add_right_comm,
      mul_comm t]

theorem sweep_inj (t : B) (n : ℕ)
    (hli : LinearIndependent F (fun i : Fin n => t^i.val))
    (u v : ℕ → F)
    (h : sweep t (fun i => algebraMap F B (u i)) n =
      sweep t (fun i => algebraMap F B (v i)) n) :
    ∀ i, i < n → u i = v i := by
  have hs (f : ℕ → F) : sweep t (fun i => algebraMap F B (f i)) n =
      ∑ i : Fin n, f (n-1-i.val) • t^i.val := by
    rw [sweep, Fin.sum_univ_eq_sum_range (fun j => f (n-1-j) • t^j) n,
        ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [smul_eq_mul, mul_comm, Algebra.smul_def, show n-1-(n-1-j) = j by omega]
  rw [hs, hs] at h
  have hz : ∑ i : Fin n, (u (n-1-i.val) - v (n-1-i.val)) • t^i.val = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  intro i hi
  have e := Fintype.linearIndependent_iff.mp hli (fun i => u (n-1-i.val) - v (n-1-i.val))
    hz ⟨n-1-i, by omega⟩
  change u (n-1-(n-1-i)) - v (n-1-(n-1-i)) = 0 at e
  rw [show n-1-(n-1-i) = i by omega] at e
  exact sub_eq_zero.mp e

theorem coordinate [Fintype G] (x : MonoidAlgebra F G) (m : ℕ)
    (hm : m = (minpoly F x).natDegree) (h : 0 < m) :
    ∃ z : MonoidAlgebra F G, ∀ i, i < m →
      tr (pre (minpoly F x) x i * z) = if i = m-1 then 1 else 0 := by
  let v := fun i : Fin m => x^i.val
  have hi : LinearIndependent F v := by
    unfold v
    subst m
    exact linearIndependent_pow x
  let j : Fin m := ⟨m-1, by omega⟩
  let r := (Finsupp.lapply j : (Fin m →₀ F) →ₗ[F] F).comp hi.repr
  obtain ⟨l,hl⟩ := r.exists_extend
  obtain ⟨z,hz⟩ := tr_rep l
  have he (k : ℕ) (hk : k < m) : l (x^k) = if k = m-1 then 1 else 0 := by
    let b : Fin m := ⟨k,hk⟩
    let p : Submodule.span F (Set.range v) := ⟨v b, Submodule.subset_span (Set.mem_range_self b)⟩
    have hb : l (x^k) = r p := LinearMap.congr_fun hl p
    rw [hb]
    change hi.repr p j = _
    rw [hi.repr_eq_single b p rfl, Finsupp.single_apply]
    simp [b, j, Fin.ext_iff]
  refine ⟨z, fun i hi' => ?_⟩
  have mon := minpoly.monic (integral x)
  rw [hz, pre_sum mon, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [map_smul, cf_zero mon, one_smul, Nat.sub_zero, he i hi']
  · intro b hb hne
    have := Finset.mem_range.mp hb
    rw [map_smul, he (i-b) (by omega), ite_eq_right (by omega), smul_zero]

end Quartic

end

end

/-! ## The resolvent identity, its differential and trace normalization -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {F B G : Type*} [Field F] [CommRing B] [Group G]

theorem eigen {m : ℕ} (t : B) (x : MonoidAlgebra B G) (v : ℕ → MonoidAlgebra B G)
    (s : ℕ → B) (h₀ : v 0 = 1) (hm : v m = 0)
    (hstep : ∀ i, v (i+1) = x * v i + algebraMap B (MonoidAlgebra B G) (s i))
    (hroot : sweep t s m + t^m = 0) :
    x * sweep t v m = t • sweep t v m := by
  have h := sweep_shift t v m
  simp_rw [hstep, sweep_add, ← mul_sweep, sweep_scalar, h₀, hm, add_zero] at h
  rw [add_assoc, Algebra.smul_def (t^m), mul_one, ← map_add, hroot, map_zero, add_zero] at h
  exact h

theorem eigen_diff [CharP B 2] {m : ℕ} (t : B) (x y : MonoidAlgebra B G)
    (v d : ℕ → MonoidAlgebra B G) (a : ℕ → B)
    (h₀ : d 0 = 0) (hm : d m = 0)
    (hstep : ∀ i, d (i+1) = d i * x + v i * y + algebraMap B (MonoidAlgebra B G) (a i))
    (he : x * sweep t v m = t • sweep t v m) :
    sweep t v m * y * sweep t v m = sweep t a m • sweep t v m := by
  have h := sweep_shift t d m
  simp_rw [hstep, sweep_add, ← sweep_mul, sweep_scalar, h₀, hm, smul_zero, add_zero] at h
  have j := congrArg (fun b => b * sweep t v m) h
  rw [add_mul, add_mul, mul_assoc (sweep t d m), he, mul_smul_comm, smul_mul_assoc,
      ← Algebra.smul_def, add_assoc] at j
  have hz := add_left_cancel (j.trans (add_zero _).symm)
  refine (eq_neg_of_add_eq_zero_left hz).trans ?_
  ext g; simp [CharTwo.neg_eq]

theorem recover_trace [CharP B 2] (o : Odd (Nat.card G)) (u : MonoidAlgebra B G)
    (q : G → B) (e : ∀ g, u * of B G g * u = q g • u)
    (z : MonoidAlgebra B G) (hz : tr (u*z) = 1) (g : G) :
    q g = tr (u * of B G g) := by
  have all (y : MonoidAlgebra B G) : ∃ r : B, u * y * u = r • u := by
    induction y using MonoidAlgebra.induction_on with
    | of a => exact ⟨q a, e a⟩
    | add a b h j =>
      obtain ⟨r,hr⟩ := h
      obtain ⟨s,hs⟩ := j
      exact ⟨r+s, by rw [mul_add, add_mul, hr, hs, add_smul]⟩
    | smul c a h =>
      obtain ⟨r,hr⟩ := h
      exact ⟨c*r, by rw [mul_smul_comm, smul_mul_assoc, hr, smul_smul]⟩
  obtain ⟨r,hr⟩ := all z
  have h := tr_sq o (u*z)
  rw [← mul_assoc, hr, smul_mul_assoc, map_smul, hz, one_mul, smul_eq_mul, mul_one] at h
  rw [h, one_smul] at hr
  have hcyc := tr_cyclic (u * of B G g) (u*z)
  rw [← mul_assoc, e, smul_mul_assoc, map_smul, hz, smul_eq_mul, mul_one,
      ← mul_assoc, hr] at hcyc
  exact hcyc

theorem normalize [Algebra F B] [Fintype G] (t : B) (x : MonoidAlgebra F G) (m : ℕ)
    (hm : m = (minpoly F x).natDegree) (h : 0 < m) :
    ∃ z : MonoidAlgebra B G,
      tr (sweep t (fun i => mapRingHom G (algebraMap F B) (pre (minpoly F x) x i)) m * z) = 1 := by
  obtain ⟨y,hy⟩ := coordinate x m hm h
  refine ⟨mapRingHom G (algebraMap F B) y, ?_⟩
  rw [sweep_mul, sweep_tr, sweep, Finset.sum_eq_single_of_mem (m-1) (Finset.mem_range.mpr (by omega))]
  · rw [← map_mul, tr_base, hy _ (by omega), ite_eq_left rfl,
        Nat.sub_self, pow_zero, one_smul, map_one]
  · intro b hb he
    rw [← map_mul, tr_base, hy _ (Finset.mem_range.mp hb), ite_eq_right he, map_zero, smul_zero]

end Quartic

end

end

/-! ## Recovering every coefficient derivative from the generic element -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {K F B I G : Type*} [Field K] [Field F] [Group G] [Fintype G]

theorem eigen_data [CommRing B] [Algebra F B] [CharP B 2]
    (b : I ≃ G)
    (x : MonoidAlgebra (Pol K I) G) (p : (Pol K I)[X])
    (hp : p.Monic) (hp0 : aeval x p = 0)
    (hx : ∀ i : I, pd i x = of (Pol K I) G (b i))
    (f : Pol K I →+* F) (hf : Function.Injective f)
    (hmin : p.map f = minpoly F (mapRingHom G f x))
    (t : B) (ht : aeval t (p.map f) = 0) (hpos : 0 < p.natDegree) :
    let v : ℕ → MonoidAlgebra B G := fun k =>
      mapRingHom G (algebraMap F B) (pre (p.map f) (mapRingHom G f x) k)
    let u := sweep t v p.natDegree
    let q : G → B := fun g => sweep t (fun k => algebraMap F B
      (f (MvPolynomial.pderiv (b.symm g) (cf p (k+1))))) p.natDegree
    (∀ g, u * of B G g * u = q g • u) ∧ (∃ z, tr (u*z) = 1) := by
  let m := p.natDegree
  let j := algebraMap F B
  let a := j.comp f
  let X' := mapRingHom G a x
  let v : ℕ → MonoidAlgebra B G := fun k => mapRingHom G a (pre p x k)
  let u := sweep t v m
  have hm : p.natDegree = (minpoly F (mapRingHom G f x)).natDegree := by
    rw [← hmin, natDegree_map_eq_of_injective hf]
  have hm0 : pre p x m = 0 := (pre_at_degree hp x).trans hp0
  have hv : v m = 0 := by simp [v, hm0]
  have ev : X' * u = t • u := by
    apply eigen t X' v (fun k => a (cf p (k+1))) (by simp [v,pre]) hv
    · intro k
      dsimp only [v,X']
      rw [pre, ← (pre_comm p x k).eq, map_add, map_mul, base_scalar]
    · have e := sweep_cf (p.map f) t m
      simp_rw [cf_map hf] at e
      change sweep t (fun k => algebraMap F B (f (cf p (k+1)))) m + t^m = 0
      rw [e, show m = (p.map f).natDegree from (natDegree_map_eq_of_injective hf p).symm,
          pre_at_degree (hp.map _), ht]
  let q : G → B := fun g => sweep t (fun k => a (MvPolynomial.pderiv (b.symm g) (cf p (k+1)))) m
  have eq (g : G) : u * of B G g * u = q g • u := by
    let d := fun k => mapRingHom G a (pd (b.symm g) (pre p x k))
    apply eigen_diff t X' (of B G g) v d (fun k => a (MvPolynomial.pderiv (b.symm g) (cf p (k+1))))
      (by simp [d,pre]) (by simp [d,hm0]) _ ev
    intro k
    dsimp only [d,v,X']
    rw [pre, pd_add, pd_mul, hx, b.apply_symm_apply, pd_scalar, map_add, map_add, map_mul,
        map_mul, base_of, base_scalar]
  obtain ⟨z,hz⟩ := normalize t (mapRingHom G f x) m hm (by omega)
  have hv' (k : ℕ) :
      mapRingHom G j (pre (minpoly F (mapRingHom G f x)) (mapRingHom G f x) k) = v k := by
    rw [← hmin, ← pre_map hf]
    ext l
    simp [v,a, j]
  change tr (sweep t (fun k => mapRingHom G j
    (pre (minpoly F (mapRingHom G f x)) (mapRingHom G f x) k)) m * z) = 1 at hz
  simp_rw [hv'] at hz
  dsimp only
  simp_rw [← pre_map hf]
  have hn (k : ℕ) : mapRingHom G j (mapRingHom G f (pre p x k)) = v k := by
    ext l
    simp [v,a,j]
  change (∀ g, sweep t (fun k => mapRingHom G j (mapRingHom G f (pre p x k))) m *
      of B G g * sweep t (fun k => mapRingHom G j (mapRingHom G f (pre p x k))) m =
      q g • sweep t (fun k => mapRingHom G j (mapRingHom G f (pre p x k))) m) ∧
    ∃ z, tr (sweep t (fun k => mapRingHom G j (mapRingHom G f (pre p x k))) m * z) = 1
  simp_rw [hn]
  exact ⟨eq, z, hz⟩

theorem coefficient_diff_aux [CommRing B] [Algebra F B] [CharP B 2]
    (o : Odd (Nat.card G)) (b : I ≃ G)
    (x : MonoidAlgebra (Pol K I) G) (p : (Pol K I)[X])
    (hp : p.Monic) (hp0 : aeval x p = 0)
    (hx : ∀ i : I, pd i x = of (Pol K I) G (b i))
    (f : Pol K I →+* F) (hf : Function.Injective f)
    (hmin : p.map f = minpoly F (mapRingHom G f x))
    (t : B) (ht : aeval t (p.map f) = 0)
    (hli : LinearIndependent F (fun i : Fin p.natDegree => t^i.val)) (i : I)
    (n : ℕ) (hn : n < p.natDegree) :
    MvPolynomial.pderiv i (cf p (n+1)) = tr (pre p x n * of (Pol K I) G (b i)) := by
  let m := p.natDegree
  let j := algebraMap F B
  let a := j.comp f
  let v : ℕ → MonoidAlgebra B G := fun k =>
    mapRingHom G j (pre (p.map f) (mapRingHom G f x) k)
  let u := sweep t v m
  let q : G → B := fun g => sweep t (fun k => a (MvPolynomial.pderiv (b.symm g) (cf p (k+1)))) m
  obtain ⟨eq, z, hz⟩ := eigen_data b x p hp hp0 hx f hf hmin t ht (by omega)
  have he := recover_trace o u q eq z hz (b i)
  dsimp only [q,u] at he
  rw [b.symm_apply_apply, sweep_mul, sweep_tr] at he
  have hv'' (k : ℕ) :
      tr (v k * of B G (b i)) = a (tr (pre p x k * of (Pol K I) G (b i))) := by
    dsimp only [v]
    rw [← pre_map hf, ← tr_base a, map_mul (mapRingHom G a), base_of]
    congr 2
    ext l
    simp [a]
  simp_rw [hv''] at he
  exact hf (sweep_inj t m hli (fun k => f (MvPolynomial.pderiv i (cf p (k+1))))
    (fun k => f (tr (pre p x k * of (Pol K I) G (b i)))) he n hn)

theorem coefficient_diff [CharP F 2] (o : Odd (Nat.card G)) (b : I ≃ G)
    (x : MonoidAlgebra (Pol K I) G) (p : (Pol K I)[X])
    (hp : p.Monic) (hp0 : aeval x p = 0)
    (hx : ∀ i : I, pd i x = of (Pol K I) G (b i))
    (f : Pol K I →+* F) (hf : Function.Injective f)
    (hmin : p.map f = minpoly F (mapRingHom G f x))
    (i : I) (n : ℕ) :
    MvPolynomial.pderiv i (cf p (n+1)) = tr (pre p x n * of (Pol K I) G (b i)) := by
  by_cases hn : n < p.natDegree
  · let B := AdjoinRoot (p.map f)
    have deg : 0 < (p.map f).degree := by
      rw [hmin]
      exact minpoly.degree_pos (integral _)
    have ji : Function.Injective (algebraMap F B) :=
      AdjoinRoot.of.injective_of_monic_of_degree_pos (hp.map f) deg
    let : CharP B 2 := charP_of_injective_algebraMap ji 2
    apply coefficient_diff_aux o b x p hp hp0 hx f hf hmin (AdjoinRoot.root (p.map f)) _ _ i n hn
    · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    · rw [← natDegree_map_eq_of_injective hf (p := p)]
      have h := linearIndependent_pow (K := F) (AdjoinRoot.root (p.map f))
      rw [AdjoinRoot.minpoly_root (hp.map f).ne_zero, (hp.map f).leadingCoeff, inv_one, map_one, mul_one] at h
      exact h
  · rw [pre_ge hp hp0 (le_of_not_gt hn), zero_mul, map_zero, cf, ite_eq_right (by omega),
        map_zero]

end Quartic

end

end

/-! ## Translation in the identity direction -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {K F I G : Type*} [Field K] [Field F] [Group G]

/-- The effect of differentiating along the identity coordinate. -/
theorem e_direction (x : MonoidAlgebra (Pol K I) G) (p : (Pol K I)[X])
    (hp : p.Monic) (hp0 : aeval x p = 0) (e : I) (he : pd e x = 1)
    (f : Pol K I →+* F) (hf : Function.Injective f)
    (hmin : p.map f = minpoly F (mapRingHom G f x))
    (j : ℕ) (hj : j < p.natDegree) :
    MvPolynomial.pderiv e (cf p (j+1)) + (p.natDegree - j) • cf p j = 0 := by
  let m := p.natDegree
  let a (i : ℕ) := MvPolynomial.pderiv e (cf p (i+1)) + (m-i) • cf p i
  let w : ℕ → MonoidAlgebra (Pol K I) G := fun i =>
    pd e (pre p x i) + (m-i) • (if i = 0 then 0 else pre p x (i-1))
  have step (i : ℕ) (hi : i < m) :
      w (i+1) = w i * x + algebraMap _ (MonoidAlgebra (Pol K I) G) (a i) := by
    have z : (if i = 0 then 0 else pre p x (i-1)) * x +
        algebraMap _ (MonoidAlgebra (Pol K I) G) (cf p i) = pre p x i := by
      cases i with
      | zero => simp [pre, cf_zero hp, MonoidAlgebra.one_def]
      | succ i => simp [pre]
    have k : (m-i) • pre p x i = pre p x i + (m-(i+1)) • pre p x i := by
      conv => lhs; rw [show m-i = 1+(m-(i+1)) by omega, add_smul, one_smul]
    dsimp only [w, a]
    rw [pre, pd_add, pd_mul, he, mul_one, pd_scalar, ite_eq_right (Nat.succ_ne_zero i),
        Nat.add_sub_cancel, add_mul, smul_mul_assoc, map_add, map_nsmul]
    have t := congrArg (fun u => (m-i) • u) z
    rw [smul_add, k] at t
    calc
      _ = pd e (pre p x i) * x +
          (pre p x i + (m-(i+1)) • pre p x i) +
          algebraMap _ _ (MvPolynomial.pderiv e (cf p (i+1))) := by abel
      _ = _ := by rw [← t]; abel
  have sum (n : ℕ) (hn : n ≤ m) :
      w n = ∑ k ∈ Finset.range n, a k • x^(n-1-k) := by
    induction n with
    | zero => simp [w,pre]
    | succ n ih =>
      rw [step n hn, ih (by omega), Finset.sum_mul, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        have := Finset.mem_range.mp hk
        rw [smul_mul_assoc, ← pow_succ, show n+1-1-k = n-1-k+1 by omega]
      · rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Algebra.smul_def, mul_one]
  have z : w m = 0 := by
    have hm : pre p x m = 0 := (pre_at_degree hp _).trans hp0
    simp [w,hm]
  rw [sum m le_rfl, ← Finset.sum_range_reflect] at z
  have zs := congrArg (mapRingHom G f) z
  rw [map_sum, map_zero] at zs
  let y := mapRingHom G f x
  have li : LinearIndependent F (fun i : Fin m => y^i.val) := by
    have hm : m = (minpoly F y).natDegree := by
      dsimp only [y,m]
      rw [← hmin, natDegree_map_eq_of_injective hf]
    rw [hm]
    exact linearIndependent_pow y
  have za : ∑ i : Fin m, f (a (m-1-i.val)) • y^i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f (a (m-1-i)) • y^i) m, ← zs]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [base_smul, map_pow, show m-1-(m-1-i) = i by omega]
  have zj := Fintype.linearIndependent_iff.mp li (fun i => f (a (m-1-i.val))) za
    ⟨m-1-j, by dsimp only [m]; omega⟩
  change f (a (m-1-(m-1-j))) = 0 at zj
  rw [show m-1-(m-1-j) = j by dsimp only [m]; omega] at zj
  exact hf (zj.trans (map_zero f).symm)

end Quartic

end

end

/-! ## The generic polynomial and the parity of its degree -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {K I G : Type*} [Field K] [Group G] [Fintype I]

abbrev Fr (K I : Type*) [Field K] := FractionRing (Pol K I)
abbrev emb (K I : Type*) [Field K] : Pol K I →+* Fr K I := algebraMap _ _

theorem emb_inj (K I : Type*) [Field K] : Function.Injective (emb K I) :=
  IsFractionRing.injective (Pol K I) _

instance charPol (K I : Type*) [Field K] [CharP K 2] : CharP (Pol K I) 2 :=
  charP_of_injective_ringHom (MvPolynomial.C_injective (σ := I) (R := K)) 2

instance charFr (K I : Type*) [Field K] [CharP K 2] : CharP (Fr K I) 2 :=
  charP_of_injective_ringHom (emb_inj K I) 2

def gen (K : Type*) [Field K] (b : I ≃ G) : MonoidAlgebra (Pol K I) G :=
  ∑ i : I, single (b i) (MvPolynomial.X i)

def point (K : Type*) [Field K] (i : I) : Pol K I →+* K :=
  MvPolynomial.eval (Pi.single i 1)

omit [Group G] in
theorem gen_coeff (K : Type*) [Field K] (b : I ≃ G) (g : G) :
    (gen K b).coeff g = MvPolynomial.X (b.symm g) := by
  simp [gen, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
    ← b.eq_symm_apply]

theorem gen_pd (K : Type*) [Field K] (b : I ≃ G) (i : I) :
    pd i (gen K b) = of (Pol K I) G (b i) := by
  apply MonoidAlgebra.coeff_injective
  ext1 g
  rw [pd_coeff, gen_coeff, MvPolynomial.pderiv_X, Pi.single_apply, of_apply]
  simp [Finsupp.single_apply, b.eq_symm_apply, eq_comm]

theorem gen_point (K : Type*) [Field K] (b : I ≃ G) (i : I) :
    mapRingHom G (point K i) (gen K b) = of K G (b i) := by
  apply MonoidAlgebra.coeff_injective
  ext1 g
  rw [coeff_mapRingHom, gen_coeff, point, MvPolynomial.eval_X, Pi.single_apply, of_apply]
  simp [Finsupp.single_apply, b.eq_symm_apply, eq_comm]

def rationalGen (K : Type*) [Field K] (b : I ≃ G) :=
  mapRingHom G (emb K I) (gen K b)

def mini (K : Type*) [Field K] (b : I ≃ G) : (Fr K I)[X] :=
  minpoly (Fr K I) (rationalGen K b)

theorem mini_lift (K : Type*) [Field K] (b : I ≃ G) :
    ∃ p : (Pol K I)[X], p.Monic ∧ aeval (gen K b) p = 0 ∧ p.map (emb K I) = mini K b := by
  let := Fintype.ofEquiv I b
  exact polynomial_lift _

structure Form (K : Type*) [Field K] (b : I ≃ G) where
  p : (Pol K I)[X]
  mon : p.Monic
  ann : aeval (gen K b) p = 0
  image : p.map (emb K I) = mini K b

def form (K : Type*) [Field K] (b : I ≃ G) : Form K b :=
  ⟨(mini_lift K b).choose, (mini_lift K b).choose_spec.1,
    (mini_lift K b).choose_spec.2.1, (mini_lift K b).choose_spec.2.2⟩

namespace Form
variable {b : I ≃ G} (d : Form K b)

theorem deg : d.p.natDegree = (mini K b).natDegree := by
  rw [← d.image, d.mon.natDegree_map]

theorem deg_bound : 0 < d.p.natDegree ∧ d.p.natDegree ≤ Fintype.card I := by
  let := Fintype.ofEquiv I b
  let := Module.Finite.of_basis (MonoidAlgebra.basis G (Fr K I))
  let := Module.Free.of_basis (MonoidAlgebra.basis G (Fr K I))
  rw [d.deg, mini, Fintype.card_congr b, ← Module.finrank_eq_card_basis
    (MonoidAlgebra.basis G (Fr K I))]
  exact ⟨minpoly.natDegree_pos (integral _), minpoly.natDegree_le _⟩

theorem embedded (n : ℕ) : emb K I (cf d.p n) = cf (mini K b) n := by
  rw [← d.image, cf_map (emb_inj K I)]

variable [CharP K 2]

theorem diff (o : Odd (Nat.card G)) (i : I) (n : ℕ) :
    MvPolynomial.pderiv i (cf d.p (n+1)) =
      tr (pre d.p (gen K b) n * of (Pol K I) G (b i)) := by
  let := Fintype.ofEquiv I b
  exact coefficient_diff o b _ _ d.mon d.ann (gen_pd K b) _ (emb_inj K I) d.image i n

omit [CharP K 2] in
theorem identity_diff {i : I} (hi : b i = 1) (j : ℕ) (hj : j < d.p.natDegree) :
    MvPolynomial.pderiv i (cf d.p (j+1)) + (d.p.natDegree - j) • cf d.p j = 0 :=
  e_direction _ _ d.mon d.ann i (by rw [gen_pd, hi, map_one]) _ (emb_inj K I) d.image j hj

theorem odd (o : Odd (Nat.card G)) : Odd d.p.natDegree := by
  have h := d.identity_diff (b.apply_symm_apply 1) 0 d.deg_bound.1
  rw [d.diff o, pre, one_mul, b.apply_symm_apply, map_one, tr_one, cf_zero d.mon,
      Nat.sub_zero, nsmul_one] at h
  apply Nat.not_even_iff_odd.mp
  intro e
  rw [(CharP.cast_eq_zero_iff _ 2 _).mpr (even_iff_two_dvd.mp e), add_zero] at h
  exact one_ne_zero h

theorem even_derivative (o : Odd (Nat.card G)) {i : I} (hi : b i = 1)
    (j : ℕ) (hj : Odd j) : MvPolynomial.pderiv i (cf d.p (j+1)) = 0 := by
  by_cases h : j < d.p.natDegree
  · have eq := d.identity_diff hi j h
    have he : 2 ∣ d.p.natDegree - j := by
      have := Nat.odd_iff.mp (d.odd o)
      have := Nat.odd_iff.mp hj
      omega
    rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff _ 2 _).mpr he, zero_mul, add_zero] at eq
    exact eq
  · rw [cf, ite_eq_right (by omega), map_zero]

theorem first (o : Odd (Nat.card G)) : cf d.p 1 = tr (gen K b) := by
  have h := d.even_derivative o (b.apply_symm_apply 1) 1 (by decide)
  rw [d.diff o, b.apply_symm_apply, map_one, mul_one, pre, pre, one_mul, map_add, tr_scalar] at h
  exact (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)

end Form
end Quartic

end

end

/-! ## Computing the three arrays from the fourth coefficient -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {K I G : Type*} [Field K] [Group G] [Fintype I]

def total (K : Type*) [Field K] (I : Type*) [Fintype I] : Pol K I := ∑ i, MvPolynomial.X i

def sumD (q : Pol K I) := ∑ i : I, MvPolynomial.pderiv i q

def Cobs (q : Pol K I) (a b k : I) :=
  point K a (MvPolynomial.pderiv b (MvPolynomial.pderiv k q))

def Robs (q : Pol K I) (a k : I) :=
  point K a (MvPolynomial.pderiv k (sumD q))

def Mobs (q : Pol K I) (a b k : I) :=
  point K a (MvPolynomial.pderiv b (MvPolynomial.pderiv k (sumD q)))

theorem total_pd (j : I) : MvPolynomial.pderiv j (total K I) = 1 := by
  simp [total, MvPolynomial.pderiv_X, Pi.single_apply]

theorem total_point (j : I) : point K j (total K I) = 1 := by
  simp [point,total,Pi.single_apply]

theorem total_mul (b : I ≃ G) :
    gen K b * (∑ i : I, of (Pol K I) G (b i)) =
      total K I • (∑ i : I, of (Pol K I) G (b i)) := by
  let w := ∑ i : I, of (Pol K I) G (b i)
  have right (g : G) : of (Pol K I) G g * w = w := by
    unfold w
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (b.trans ((Equiv.mulLeft g).trans b.symm))
    intro i
    simp
  change gen K b * w = total K I • w
  rw [gen, total, Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  have h : single (b i) (MvPolynomial.X i) =
      (MvPolynomial.X i : Pol K I) • of (Pol K I) G (b i) := by simp [of_apply]
  rw [h, smul_mul_assoc, right]

theorem tr_of_bit (K : Type*) [Field K] (g : G) : tr (of K G g) = bit K (g = 1) := by
  simp [bit,of_apply]

theorem tr_of_zero {R : Type*} [CommRing R] {g : G} (h : g ≠ 1) :
    tr (of R G g) = 0 := by
  simp [of_apply,h]

omit [Fintype I] in
theorem tr_eval (j : I) (x : MonoidAlgebra (Pol K I) G) :
    point K j (tr x) = tr (mapRingHom G (point K j) x) := (tr_base _ _).symm

theorem tr_scalar_mul {R : Type*} [CommRing R] (r : R) (x : MonoidAlgebra R G) :
    tr (algebraMap R (MonoidAlgebra R G) r * x) = r * tr x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem tr_W (b : I ≃ G) :
    tr (∑ i, of (Pol K I) G (b i)) = 1 := by
  simp [map_sum, of_apply, tr_single, ← b.eq_symm_apply]

namespace Form

variable {b : I ≃ G} (d : Form K b) [CharP K 2]

theorem d2 (o : Odd (Nat.card G)) {k : I} (hk : b k ≠ 1) :
    MvPolynomial.pderiv k (cf d.p 2) = tr ((gen K b) * (of (Pol K I) G) (b k)) := by
  rw [d.diff o _ 1, pre, pre, one_mul, add_mul, map_add, tr_scalar_mul,
    tr_of_zero hk, mul_zero, add_zero]

theorem d3 (o : Odd (Nat.card G)) {k : I} (hk : b k ≠ 1) :
    MvPolynomial.pderiv k (cf d.p 3) =
      tr ((gen K b)*(gen K b)*(of (Pol K I) G) (b k)) + cf d.p 1 * tr ((gen K b)*(of (Pol K I) G) (b k)) := by
  rw [d.diff o _ 2, pre, pre, pre, one_mul, add_mul, add_mul, add_mul,
      map_add, map_add, tr_scalar_mul, tr_of_zero hk, mul_zero, add_zero, mul_assoc
        (algebraMap _ _ _), tr_scalar_mul]

theorem d4 (o : Odd (Nat.card G)) {k : I} (hk : b k ≠ 1) :
    MvPolynomial.pderiv k (cf d.p 4) =
      tr ((gen K b)*(gen K b)*(gen K b)*(of (Pol K I) G) (b k)) + cf d.p 1 * tr ((gen K b)*(gen K b)*(of (Pol K I) G) (b k)) +
        cf d.p 2 * tr ((gen K b)*(of (Pol K I) G) (b k)) := by
  rw [d.diff o _ 3, pre, pre, pre, pre, one_mul, add_mul, add_mul, add_mul, add_mul,
      add_mul, add_mul, map_add, map_add, map_add,
      tr_scalar_mul, tr_of_zero hk, mul_zero, add_zero]
  simp only [mul_assoc, tr_scalar_mul]

theorem sum_d4 (o : Odd (Nat.card G)) :
    sumD (cf d.p 4) = (total K I)*(total K I)*(total K I) + cf d.p 1 * ((total K I)*(total K I)) + cf d.p 2 * (total K I) + cf d.p 3 := by
  unfold sumD
  simp_rw [d.diff o _ 3]
  rw [← map_sum, ← Finset.mul_sum]
  let w := ∑ i, (of (Pol K I) G) (b i)
  have step (n : ℕ) : tr (pre d.p (gen K b) (n+1) * w) =
      (total K I) * tr (pre d.p (gen K b) n * w) + cf d.p (n+1) := by
    rw [pre, add_mul, map_add, tr_scalar_mul, show tr w = 1 from tr_W b, mul_one, mul_assoc,
      show (gen K b) * w = (total K I) • w from total_mul b, mul_smul_comm, map_smul, smul_eq_mul]
  change tr (pre d.p (gen K b) (2+1) * w) = _
  rw [step, step, step, pre, one_mul, show tr w = 1 from tr_W b, mul_one]
  simp only [Nat.reduceAdd, mul_add, mul_comm, mul_left_comm]

theorem d1 (o : Odd (Nat.card G)) {k : I} (hk : b k ≠ 1) :
    MvPolynomial.pderiv k (cf d.p 1) = 0 := by
  rw [d.diff o _ 0, pre, one_mul, tr_of_zero hk]

theorem row_poly (o : Odd (Nat.card G)) {k : I} (hk : b k ≠ 1) :
    MvPolynomial.pderiv k (sumD (cf d.p 4)) =
    (total K I)*(total K I) + tr ((gen K b)*(of (Pol K I) G) (b k))*(total K I) + cf d.p 2 +
      (tr ((gen K b)*(gen K b)*(of (Pol K I) G) (b k)) + cf d.p 1 * tr ((gen K b)*(of (Pol K I) G) (b k))) := by
  rw [d.sum_d4 o]
  simp only [map_add, MvPolynomial.pderiv_mul, total_pd, d.d1 o hk, d.d2 o hk, d.d3 o hk,
    one_mul, mul_one, CharTwo.add_self_eq_zero, zero_mul, mul_zero, zero_add,
    add_assoc]

theorem cf1_zero (o : Odd (Nat.card G)) {a : I} (ha : b a ≠ 1) :
    point K a (cf d.p 1) = 0 := by
  rw [d.first o, tr_eval, gen_point, tr_of_zero ha]

theorem row_formula (o : Odd (Nat.card G)) {a k : I} (ha : b a ≠ 1) (hk : b k ≠ 1) :
    Robs (cf d.p 4) a k =
      row K (fun g => point K (b.symm g) (cf d.p 2)) (b a) (b k) := by
  rw [Robs, d.row_poly o hk, row]
  simp only [map_add, map_mul (point K a), map_mul (mapRingHom G (point K a)), tr_eval, gen_point, total_point, base_of,
    d.cf1_zero o ha, zero_mul, add_zero, mul_one, b.symm_apply_apply, ← map_mul (of K G),
    tr_of_bit]
  abel

theorem triple_formula (o : Odd (Nat.card G)) {a j k : I}
    (ha : b a ≠ 1) (hj : b j ≠ 1) (hk : b k ≠ 1) :
    Mobs (cf d.p 4) a j k = triple K (b a) (b j) (b k) := by
  rw [Mobs, d.row_poly o hk, triple, polarized]
  simp only [map_add, MvPolynomial.pderiv_mul, total_pd, d.d1 o hj, d.d2 o hj,
    pderiv_tr, pd_mul, pd_of, gen_pd, one_mul, mul_one, CharTwo.add_self_eq_zero,
    zero_mul, mul_zero, zero_add, add_zero, add_mul]
  simp only [map_mul (point K a), map_mul (mapRingHom G (point K a)), tr_eval, gen_point, total_point, base_of,
    d.cf1_zero o ha, zero_mul, add_zero, mul_one, ← map_mul (of K G), tr_of_bit]
  abel

theorem cross_formula (o : Odd (Nat.card G)) {a j k : I}
    (ha : b a ≠ 1) (hj : b j ≠ 1) (hk : b k ≠ 1) :
    Cobs (cf d.p 4) a j k =
      cross K (fun g => point K (b.symm g) (cf d.p 2)) (b a) (b j) (b k) := by
  rw [Cobs, d.d4 o hk, cross, cube]
  simp only [map_add, MvPolynomial.pderiv_mul, d.d1 o hj, d.d2 o hj,
    pderiv_tr, pd_mul, pd_of, gen_pd, zero_mul, mul_zero, zero_add, add_zero, add_mul]
  simp only [map_add, map_mul (point K a), map_mul (mapRingHom G (point K a)), tr_eval, gen_point, base_of, d.cf1_zero o ha, zero_mul,
    add_zero, b.symm_apply_apply, ← map_mul (of K G), tr_of_bit]
  abel

def data (o : Odd (Nat.card G)) : Data K G where
  S := fun g => point K (b.symm g) (cf d.p 2)
  C := fun a j k => Cobs (cf d.p 4) (b.symm a) (b.symm j) (b.symm k)
  R := fun a k => Robs (cf d.p 4) (b.symm a) (b.symm k)
  M := fun a j k => Mobs (cf d.p 4) (b.symm a) (b.symm j) (b.symm k)
  at_one := by
    intro a j
    rw [Cobs, d.even_derivative o (b.apply_symm_apply 1) 3 (by decide), map_zero, map_zero]
  mixed := by
    intro a j k ha hj hk
    rw [d.cross_formula o (by simpa) (by simpa) (by simpa)]
    simp only [b.apply_symm_apply]
  summed := by
    intro a k ha hk
    rw [d.row_formula o (by simpa) (by simpa)]
    simp only [b.apply_symm_apply]
  polarized := by
    intro a j k ha hj hk
    rw [d.triple_formula o (by simpa) (by simpa) (by simpa)]
    simp only [b.apply_symm_apply]

theorem proper (o : Odd (Nat.card G)) (hn : 5 ≤ Nat.card G) : 4 < d.p.natDegree := by
  let := Fintype.ofEquiv I b
  obtain ⟨k,hk,_,_⟩ := exists_outside hn (1:G) (1:G)
  let D := d.data o
  obtain ⟨a,j,ha,hj,w⟩ := cross_witness K o hn D.S (k:=k)
  rw [← D.mixed a j k ha hj hk] at w
  have pos : 4 ≤ d.p.natDegree := by
    by_contra e
    have z : cf d.p 4 = 0 := ite_eq_right e
    change Cobs (cf d.p 4) (b.symm a) (b.symm j) (b.symm k) = 1 at w
    rw [z, Cobs, map_zero, map_zero, map_zero] at w
    exact zero_ne_one w
  have := Nat.odd_iff.mp (d.odd o)
  omega

theorem smaller {H : Type*} [Group H] {f : I ≃ H} (o : Odd (Nat.card G))
    (hn : 5 ≤ Nat.card G) (d' : Form K f)
    (h : cf d.p 4 = cf d'.p 4) :
    let u := b.symm.trans f
    (∀ a j, u (a*j) = u a * u j) ∨ (∀ a j, u (a*j) = u j * u a) := by
  let := Fintype.ofEquiv I b
  let u := b.symm.trans f
  have oh : Odd (Nat.card H) := (Nat.card_congr u) ▸ o
  apply reconstruction o hn u (d.data o) (d'.data oh)
  · intro a j k
    simp only [data, u, Equiv.trans_apply, f.symm_apply_apply, h]
  · intro a k
    simp only [data, u, Equiv.trans_apply, f.symm_apply_apply, h]
  · intro a j k
    simp only [data, u, Equiv.trans_apply, f.symm_apply_apply, h]

end Form
end Quartic

end

end

/-! ## Consequences for the fourth coefficient and for the degree -/

section

namespace Kourovka1292

universe u v w

open Quartic

theorem phi_eq (K : Type u) [Field K] {I : Type v} [Fintype I] {G : Type w} [Group G] (b : I ≃ G) :
    phi K b = mini K b := by
  simp only [phi, mini, rationalGen, gen, map_sum, MonoidAlgebra.mapRingHom_single,
    MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one, emb, Fr, Pol, RatVars]

theorem m_eq (K : Type u) [Field K] {I : Type v} [Fintype I] {G : Type w} [Group G] (b : I ≃ G) :
    m K b = (form K b).p.natDegree := by
  rw [m, phi_eq, (form K b).deg]

theorem s_eq (K : Type u) [Field K] [CharP K 2] {I : Type v} [Fintype I]
    {G : Type w} [Group G] (b : I ≃ G) (n : ℕ) :
    s K b n = emb K I (cf (form K b).p n) := by
  rw [(form K b).embedded, s, m, phi_eq, cf, CharTwo.neg_eq, one_pow, one_mul]

theorem poly_coeff (K : Type u) [Field K] [CharP K 2] {I : Type v} [Fintype I]
    {G : Type w} [Group G] (b : I ≃ G) (i : ℕ) :
    ∃ p : MvPolynomial I K, algebraMap (MvPolynomial I K) (RatVars K I) p = s K b i :=
  ⟨_,(s_eq K b i).symm⟩

theorem earlier (K : Type u) [Field K] [CharP K 2] {I : Type v} [Fintype I]
    {G : Type w} [Group G] (b : I ≃ G)
    (o : Odd (Fintype.card I)) (hn : 5 ≤ Fintype.card I) : 4 < m K b := by
  rw [m_eq]
  exact (form K b).proper (by rw [← Nat.card_congr b, Nat.card_eq_fintype_card]; exact o)
    (by rw [← Nat.card_congr b, Nat.card_eq_fintype_card]; exact hn)

theorem iso_of_sign {G : Type v} [Group G] {H : Type w} [Group H] (f : G ≃ H)
    (h : PreservesMul f ∨ ReversesMul f) : Nonempty (G ≃* H) := by
  rcases h with h|h
  · exact ⟨{ f with map_mul' := h }⟩
  · refine ⟨{ f.trans (Equiv.inv H) with map_mul' := ?_ }⟩
    intro a b
    change (f (a*b))⁻¹ = (f a)⁻¹ * (f b)⁻¹
    rw [h, mul_inv_rev]

theorem quartic_main (K : Type u) [Field K] [CharP K 2] {G : Type v} [Fintype G] [Group G]
    {H : Type w} [Group H] (f : G ≃ H) (o : Odd (Fintype.card G)) (hn : 5 ≤ Fintype.card G)
    (h : Agrees K f 4) :
    4 < m K (Equiv.refl G) ∧ 4 < m K f ∧
      (PreservesMul f ∨ ReversesMul f) ∧ Nonempty (G ≃* H) := by
  rw [Agrees, s_eq, s_eq] at h
  have sign : PreservesMul f ∨ ReversesMul f :=
    (form K (Equiv.refl G)).smaller (by rw [Nat.card_eq_fintype_card]; exact o)
      (by rw [Nat.card_eq_fintype_card]; exact hn) (form K f) (emb_inj K G h)
  exact ⟨earlier K _ o hn, earlier K _ o hn, sign, iso_of_sign f sign⟩

end Kourovka1292

end

/-! ## Isomorphism invariance and orders one and three -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
open Quartic
namespace Kourovka1292

variable {K I G H : Type*} [Field K] [Group G] [Group H]

theorem same_phi [Fintype G] (K : Type*) [Field K] (f : G ≃ H) (h : PreservesMul f) :
    phi K (Equiv.refl G) = phi K f := by
  let e : G ≃* H := { f with map_mul' := h }
  let F := RatVars K G
  let w := MonoidAlgebra.domCongr F F e
  unfold phi
  rw [← minpoly.algEquiv_eq w]
  simp only [map_sum, map_smul, MonoidAlgebra.of_apply, Equiv.refl_apply]
  simp only [w, MonoidAlgebra.domCongr_single]
  rfl

theorem card3_options [Fintype G] (n : Fintype.card G = 3) {a : G} (ha : a ≠ 1)
    (x : G) : x = 1 ∨ x = a ∨ x = a⁻¹ := by
  have o : Odd (Nat.card G) := by rw [Nat.card_eq_fintype_card, n]; decide
  have ne : a ≠ a⁻¹ := fun h => square_ne_one o ha (mul_eq_one_iff_eq_inv.mpr h)
  have h : ({1,a,a⁻¹} : Finset G) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [ha,Ne.symm ha,ne,n])
  simpa using (show x ∈ ({1,a,a⁻¹} : Finset G) by rw [h]; exact Finset.mem_univ _)

theorem card3_sq [Fintype G] (n : Fintype.card G = 3) (a : G) : a*a = a⁻¹ := by
  have h := pow_card_eq_one (x := a)
  rw [n, pow_succ, sq] at h
  exact eq_inv_of_mul_eq_one_left h

theorem card3_mult [Fintype G] (n : Fintype.card G = 3) (f : G ≃ H) (h : f 1 = 1) :
    PreservesMul f := by
  let := Fintype.ofEquiv G f
  have nh := (Fintype.card_congr f).symm.trans n
  intro a x
  by_cases ha : a = 1
  · simp [ha,h]
  have ne : a ≠ a⁻¹ := by
    intro e
    have eq := mul_eq_one_iff_eq_inv.mpr e
    rw [card3_sq n] at eq
    exact ha (inv_eq_one.mp eq)
  have fa : f a ≠ 1 := by rw [← h]; exact f.injective.ne ha
  have iv : f a⁻¹ = (f a)⁻¹ := by
    rcases card3_options nh fa (f a⁻¹) with e|e|e
    · exact (ha (inv_eq_one.mp (f.injective (e.trans h.symm)))).elim
    · exact (ne (f.injective e.symm)).elim
    · exact e
  rcases card3_options n ha x with e|e|e
  · simp [e,h]
  · rw [e, card3_sq n, card3_sq nh, iv]
  · rw [e, mul_inv_cancel, h, iv, mul_inv_cancel]

theorem small_iso [Fintype G] (f : G ≃ H) (o : Odd (Fintype.card G))
    (n : Fintype.card G ≤ 3) : Nonempty (G ≃* H) := by
  have ho := Nat.odd_iff.mp o
  by_cases he : Fintype.card G = 3
  · let b := f.trans (Equiv.swap (f 1) 1)
    exact iso_of_sign b (.inl (card3_mult he b (by simp [b])))
  let := Fintype.ofEquiv G f
  have hh : Fintype.card H ≤ 1 := by rw [← Fintype.card_congr f]; omega
  exact iso_of_sign f (.inl (fun _ _ => Fintype.card_le_one_iff.mp hh _ _))

variable [CharP K 2]

theorem first_mult [Fintype G] (K : Type*) [Field K] [CharP K 2]
    (f : G ≃ H) (n : Fintype.card G = 3) (h : Agrees K f 1) : PreservesMul f := by
  apply card3_mult n
  have o : Odd (Nat.card G) := by rw [Nat.card_eq_fintype_card, n]; decide
  rw [Agrees, s_eq, s_eq] at h
  have e := emb_inj K G h
  rw [(form K _).first o, (form K _).first ((Nat.card_congr f) ▸ o), tr_apply, tr_apply,
      gen_coeff, gen_coeff] at e
  exact (f.eq_symm_apply.mp (MvPolynomial.X_injective e))

theorem deg_three [Fintype I] (K : Type*) [Field K] [CharP K 2]
    (b : I ≃ G) (n : Fintype.card I = 3) : m K b = 3 := by
  let := Fintype.ofEquiv I b
  let d := form K b
  have o : Odd (Nat.card G) := by rw [← Nat.card_congr b, Nat.card_eq_fintype_card, n]; decide
  have hn := d.deg_bound
  have ho := Nat.odd_iff.mp (d.odd o)
  rw [m_eq]
  change d.p.natDegree = 3
  by_contra e
  have h : d.p.natDegree ≤ 1 := by omega
  have hh : 1 < Fintype.card G := by rw [← Fintype.card_congr b,n]; decide
  let := Fintype.one_lt_card_iff_nontrivial.mp hh
  obtain ⟨g,hg⟩ := exists_ne (1:G)
  have hv := pre_ge d.mon d.ann h
  rw [pre, pre, one_mul] at hv
  have he := congrArg (fun t : MonoidAlgebra (Pol K I) G => t.coeff g) hv
  simp [gen_coeff, coe_algebraMap, Ne.symm hg, MvPolynomial.X_ne_zero] at he

end Kourovka1292

end

end

/-! ## In an abelian group the generic degree is the group order -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {F B G : Type*} [Field F] [CommRing B] [CommGroup G]

theorem rank_one [CharP B 2] (o : Odd (Nat.card G)) (u : MonoidAlgebra B G)
    (q : G → B) (eq : ∀ g, u * of B G g * u = q g • u)
    (z : MonoidAlgebra B G) (hz : tr (u * z) = 1) (y : MonoidAlgebra B G)
    (h : tr (u * y) = 0) : u * y = 0 := by
  have all (a : MonoidAlgebra B G) : u * a * u = tr (u*a) • u := by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [eq, recover_trace o u q eq z hz]
    | add a b ha hb => rw [mul_add, add_mul, ha, hb, map_add, add_smul]
    | smul c a ha => rw [mul_smul_comm, smul_mul_assoc, ha, map_smul, smul_assoc]
  have he := all y
  rw [h, zero_smul] at he
  calc
    u*y = (u*z*u)*y := by rw [all, hz, one_smul]
    _ = (u*y*u)*z := by ac_rfl
    _ = 0 := by rw [he, zero_mul]

theorem faithful_sweep [Algebra F B] (t : B) (n : ℕ) (hn : 0 < n)
    (hli : LinearIndependent F (fun i : Fin n => t^i.val))
    (v : ℕ → MonoidAlgebra F G) (hv : v 0 = 1)
    (y : MonoidAlgebra F G)
    (h : sweep t (fun k => mapRingHom G (algebraMap F B) (v k)) n *
       mapRingHom G (algebraMap F B) y = 0) : y = 0 := by
  apply MonoidAlgebra.coeff_injective
  ext1 g
  have he := congrArg (fun w => tr (w * of B G g⁻¹)) h
  rw [zero_mul, map_zero, sweep_mul, sweep_mul, sweep_tr] at he
  have he' (k : ℕ) :
      tr (mapRingHom G (algebraMap F B) (v k) * mapRingHom G (algebraMap F B) y * of B G g⁻¹) =
      algebraMap F B (tr (v k * y * of F G g⁻¹)) := by
    rw [← tr_base, map_mul (mapRingHom G _), map_mul (mapRingHom G _), base_of]
  simp_rw [he'] at he
  have e := sweep_inj t n hli (fun k => tr (v k * y * of F G g⁻¹))
    (fun _ => 0) (by simpa [sweep] using he) 0 hn
  rw [hv, one_mul, tr_right_of, inv_inv] at e
  exact e

theorem card_le_rank [Fintype G] [Algebra F B] [FiniteDimensional F B] [CharP B 2]
    (o : Odd (Nat.card G)) (t : B) (n : ℕ) (hn : 0 < n)
    (hli : LinearIndependent F (fun i : Fin n => t^i.val))
    (v : ℕ → MonoidAlgebra F G) (hv : v 0 = 1)
    (q : G → B) (eq : let u := sweep t (fun k => mapRingHom G (algebraMap F B) (v k)) n
                      ∀ g, u * of B G g * u = q g • u)
    (z : MonoidAlgebra B G) (hz :
      tr (sweep t (fun k => mapRingHom G (algebraMap F B) (v k)) n * z) = 1) :
    Fintype.card G ≤ Module.finrank F B := by
  let u := sweep t (fun k => mapRingHom G (algebraMap F B) (v k)) n
  let L : MonoidAlgebra F G →ₗ[F] B :=
    { toFun y := tr (u * mapRingHom G (algebraMap F B) y)
      map_add' := by intros; rw [map_add, mul_add, map_add]
      map_smul' := by
        intro r y
        rw [base_smul, mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply, Algebra.smul_def] }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro y h
    exact faithful_sweep t n hn hli v hv y (rank_one o u q eq z hz _ h)
  rw [← Module.finrank_eq_card_basis (MonoidAlgebra.basis G F)]
  exact LinearMap.finrank_le_finrank_of_injective inj

theorem Form.comm_degree {K I : Type*} [Field K] [CharP K 2] [Fintype I]
    {b : I ≃ G} (d : Form K b) (o : Odd (Nat.card G)) :
    d.p.natDegree = Fintype.card I := by
  let := Fintype.ofEquiv I b
  let f := emb K I
  let B := AdjoinRoot (d.p.map f)
  have mon := d.mon.map f
  have deg : 0 < (d.p.map f).degree := by
    rw [degree_eq_natDegree mon.ne_zero, d.mon.natDegree_map]
    exact WithBot.coe_pos.mpr d.deg_bound.1
  have ji : Function.Injective (algebraMap (Fr K I) B) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos mon deg
  let : CharP B 2 := charP_of_injective_algebraMap ji 2
  let := Module.Finite.of_basis (AdjoinRoot.powerBasis' mon).basis
  let t := AdjoinRoot.root (d.p.map f)
  have ht : aeval t (d.p.map f) = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have hli : LinearIndependent (Fr K I) (fun i : Fin d.p.natDegree => t^i.val) := by
    rw [← d.mon.natDegree_map f]
    have h := linearIndependent_pow (K := Fr K I) (AdjoinRoot.root (d.p.map f))
    rw [AdjoinRoot.minpoly_root mon.ne_zero, mon.leadingCoeff, inv_one, map_one, mul_one] at h
    exact h
  have hfin : Module.finrank (Fr K I) B = d.p.natDegree := by
    rw [(AdjoinRoot.powerBasis' mon).finrank]
    exact d.mon.natDegree_map f
  obtain ⟨eq,z,hz⟩ := eigen_data b _ _ d.mon d.ann (gen_pd K b) f
    (emb_inj K I) d.image t ht d.deg_bound.1
  refine le_antisymm d.deg_bound.2 ?_
  rw [Fintype.card_congr b, ← hfin]
  exact card_le_rank o t _ d.deg_bound.1 hli
    (pre (d.p.map f) (mapRingHom G f (gen K b))) rfl _ eq z hz

end Quartic

end

end

/-! ## The regular matrix and a projection onto mixed terms -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {K I G : Type*} [Field K] [Fintype I] [CommGroup G]

def genericMatrix (K : Type*) [Field K] (b : I ≃ G) : Matrix G G (Pol K I) :=
  Matrix.of fun i j => MvPolynomial.X (b.symm (i*j⁻¹))

theorem regular_rep [Fintype G] (K : Type*) [Field K] (b : I ≃ G) :
    (genericMatrix K b).map (emb K I) =
      (LinearMap.toMatrixAlgEquiv (MonoidAlgebra.basis G (Fr K I)))
        ((Algebra.lmul (Fr K I) (MonoidAlgebra (Fr K I) G)) (rationalGen K b)) := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply, MonoidAlgebra.basis_apply]
  change emb K I (MvPolynomial.X (b.symm (i*j⁻¹))) =
    (rationalGen K b * single j 1).coeff i
  rw [coeff_mul_single_apply, mul_one, rationalGen, coeff_mapRingHom, gen_coeff]

theorem regular_dvd {F A J : Type*} [Field F] [Ring A] [Algebra F A] [Fintype J]
    [DecidableEq J] (b : Module.Basis J F A) (x : A) :
    minpoly F x ∣ ((LinearMap.toMatrixAlgEquiv b) (Algebra.lmul F A x)).charpoly := by
  let e := LinearMap.toMatrixAlgEquiv b
  let f := Algebra.lmul F A
  have he : minpoly F (e (f x)) = minpoly F x :=
    (minpoly.algEquiv_eq e (f x)).trans (minpoly.algHom_eq f Algebra.lmul_injective x)
  exact he ▸ Matrix.minpoly_dvd_charpoly (e (f x))

theorem Form.charpoly [Fintype G] [CharP K 2] {b : I ≃ G} (d : Form K b)
    (o : Odd (Nat.card G)) :
    (genericMatrix K b).charpoly = d.p := by
  apply Polynomial.map_injective _ (emb_inj K I)
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (d.mon.map _) (Matrix.charpoly_monic _ |>.map _)
  · rw [← Matrix.charpoly_map, d.image, regular_rep]
    exact regular_dvd (MonoidAlgebra.basis G (Fr K I)) (rationalGen K b)
  · rw [d.mon.natDegree_map, (Matrix.charpoly_monic _).natDegree_map,
        Matrix.charpoly_natDegree_eq_dim, d.comm_degree o, Fintype.card_congr b]

variable [LinearOrder I]

def below (K : Type*) [Field K] (i : I) : Pol K I →ₐ[K] Pol K I :=
  MvPolynomial.aeval fun j => if j < i then MvPolynomial.X j else 0

def mixed : Pol K I →+ Pol K I where
  toFun p := ∑ i : I, MvPolynomial.X i * below K i (MvPolynomial.pderiv i p)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]

theorem mixed_pair (K : Type*) [Field K] (a b : I) :
    mixed (MvPolynomial.X a * MvPolynomial.X b : Pol K I) =
      MvPolynomial.X a * (if b < a then MvPolynomial.X b else 0) +
      MvPolynomial.X b * (if a < b then MvPolynomial.X a else 0) := by
  change (∑ i : I, MvPolynomial.X i * below K i
    (MvPolynomial.pderiv i (MvPolynomial.X a * MvPolynomial.X b))) = _
  simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add,
    apply_ite (below K _), map_zero, mul_ite, mul_one, mul_zero, mul_add, Finset.sum_add_distrib]
  simp [below, add_comm]

theorem mixed_sq (K : Type*) [Field K] (a : I) :
    mixed (MvPolynomial.X a ^ 2 : Pol K I) = 0 := by
  rw [sq, mixed_pair]
  simp

theorem mixed_distinct (K : Type*) [Field K] {a b : I} (h : a ≠ b) :
    mixed (MvPolynomial.X a * MvPolynomial.X b : Pol K I) = MvPolynomial.X a * MvPolynomial.X b := by
  rw [mixed_pair]
  rcases lt_or_gt_of_ne h with h|h
  · simp [h,not_lt.mpr h.le,mul_comm]
  · simp [h,not_lt.mpr h.le]

end Quartic

end

end

/-! ## The quadratic coefficient depends only on identity and inversion -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

variable {K I G : Type*} [Field K] [CharP K 2] [Fintype I] [CommGroup G]

theorem pair_minor [LinearOrder I] (K : Type*) [Field K] [CharP K 2] (b : I ≃ G)
    (o : Odd (Nat.card G)) (s : Finset G) (h : s.card = 2) :
    let M := (genericMatrix K b).submatrix (Subtype.val : s → G) (Subtype.val : s → G)
    M.det = mixed M.det + MvPolynomial.X (b.symm 1)^2 := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = 2 by simpa using h)).symm
  let a := (e 0).val
  let c := (e 1).val
  have hne : a ≠ c :=
    fun ha => absurd (e.injective (Subtype.ext ha)) (by decide)
  have hg : a*c⁻¹ ≠ 1 := fun he => hne (mul_inv_eq_one.mp he)
  have hdiff : b.symm (a*c⁻¹) ≠ b.symm (c*a⁻¹) := by
    intro hs
    apply square_ne_one o hg
    have he := b.symm.injective hs
    rw [mul_eq_one_iff_eq_inv, mul_inv_rev, inv_inv]
    exact he
  let M := (genericMatrix K b).submatrix (Subtype.val : s → G) (Subtype.val : s → G)
  change M.det = mixed M.det + _
  have he : M.det = (MvPolynomial.X (b.symm 1) : Pol K I) ^ 2 +
      MvPolynomial.X (b.symm (a*c⁻¹)) * MvPolynomial.X (b.symm (c*a⁻¹)) := by
    rw [← Matrix.det_submatrix_equiv_self e M, Matrix.det_fin_two]
    simp [M, genericMatrix, a, c, sq, sub_eq_add_neg, CharTwo.neg_eq]
  rw [he, map_add, mixed_sq, zero_add, mixed_distinct K hdiff, add_comm]

theorem Form.second [LinearOrder I] {b : I ≃ G} (d : Form K b)
    (o : Odd (Nat.card G)) (hn : 2 ≤ Fintype.card I) :
    cf d.p 2 = mixed (cf d.p 2) + (Fintype.card I).choose 2 • MvPolynomial.X (b.symm 1)^2 := by
  let := Fintype.ofEquiv I b
  rw [Fintype.card_congr b] at hn
  rw [Fintype.card_congr b, cf, ← d.charpoly o, Matrix.charpoly_natDegree_eq_dim,
      ite_eq_left hn, Matrix.charpoly_coeff_eq_sum_minors _ _ hn, CharTwo.neg_eq, one_pow, one_mul,
      map_sum]
  let S := (Finset.univ : Finset G).powersetCard 2
  have hc : (Fintype.card G).choose 2 = S.card := by simp [S,Finset.card_powersetCard]
  rw [hc, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  exact pair_minor K b o s (Finset.mem_powersetCard.mp hs).2

theorem Form.same_second {H : Type*} [CommGroup H] {b : I ≃ G} {c : I ≃ H}
    (d : Form K b) (e : Form K c) (o : Odd (Nat.card G)) (oh : Odd (Nat.card H))
    (hn : 2 ≤ Fintype.card I) (he : b.symm 1 = c.symm 1)
    (hi : ∀ i, b.symm (b i)⁻¹ = c.symm (c i)⁻¹) : cf d.p 2 = cf e.p 2 := by
  let := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have hd (i : I) : MvPolynomial.pderiv i (cf d.p 2) = MvPolynomial.pderiv i (cf e.p 2) := by
    have eq : b i = 1 ↔ c i = 1 := by rw [← b.eq_symm_apply, ← c.eq_symm_apply, he]
    by_cases hb : b i = 1
    · rw [d.even_derivative o hb 1 (by decide), e.even_derivative oh (eq.mp hb) 1 (by decide)]
    · rw [d.d2 o hb, e.d2 oh (mt eq.mpr hb), tr_right_of, tr_right_of, gen_coeff,
          gen_coeff, hi]
  have hmix : mixed (cf d.p 2) = mixed (cf e.p 2) := by
    change (∑ i : I, MvPolynomial.X i * below K i (MvPolynomial.pderiv i (cf d.p 2))) =
      ∑ i : I, MvPolynomial.X i * below K i (MvPolynomial.pderiv i (cf e.p 2))
    simp_rw [hd]
  exact (d.second o hn).trans (by rw [hmix, he]; exact (e.second oh hn).symm)

end Quartic

end

end

/-! ## The cubic coefficient also uses squaring -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic


variable {K I G : Type*} [Field K] [CharP K 2] [CommGroup G] [Fintype I]

theorem cubic_trace (K : Type*) [Field K] [CharP K 2] (b : I ≃ G) :
    tr (gen K b * gen K b * gen K b) =
      ∑ i : I, (MvPolynomial.X i : Pol K I)^2 *
        MvPolynomial.X (b.symm (b i * b i)⁻¹) := by
  have ha : Function.Injective (algebraMap (Pol K I) (MonoidAlgebra (Pol K I) G)) := by
    intro x y h
    simpa only [tr_scalar] using congrArg tr h
  let : CharP (MonoidAlgebra (Pol K I) G) 2 := charP_of_injective_algebraMap ha 2
  have hsq : gen K b * gen K b =
      ∑ i : I, single (b i * b i) ((MvPolynomial.X i : Pol K I)^2) := by
    rw [← sq, gen, sum_pow_char]
    simp only [sq, single_mul_single]
  rw [hsq, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tr_apply, coeff_single_mul_apply, mul_one, gen_coeff]

theorem Form.third {b : I ≃ G} (d : Form K b) (o : Odd (Nat.card G)) :
    cf d.p 3 = tr (gen K b * gen K b * gen K b) +
      cf d.p 1 * (tr (gen K b) * tr (gen K b)) + cf d.p 2 * tr (gen K b) := by
  have h := d.even_derivative o (b.apply_symm_apply 1) 3 (by decide)
  rw [d.diff o, b.apply_symm_apply, map_one, mul_one, pre, pre, pre, pre, one_mul,
      add_mul, add_mul, add_mul, map_add, map_add, map_add, tr_scalar, tr_scalar_mul,
      mul_assoc (algebraMap _ _ _), tr_scalar_mul, tr_sq o] at h
  exact (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)

theorem first_three {H : Type*} [CommGroup H] [Fintype G] (K : Type*) [Field K] [CharP K 2]
    (f : G ≃ H) (o : Odd (Fintype.card G)) (hn : 2 ≤ Fintype.card G)
    (he : f 1 = 1) (hi : ∀ x, f x⁻¹ = (f x)⁻¹) (hs : ∀ x, f (x*x) = f x * f x) :
    Kourovka1292.Agrees K f 1 ∧ Kourovka1292.Agrees K f 2 ∧ Kourovka1292.Agrees K f 3 := by
  let b := Equiv.refl G
  let d := form K b
  let e := form K f
  have og : Odd (Nat.card G) := by rw [Nat.card_eq_fintype_card]; exact o
  have oh : Odd (Nat.card H) := by rw [← Nat.card_congr f]; exact og
  have hf : b.symm 1 = f.symm 1 := f.eq_symm_apply.mpr he
  have htr : tr (gen K b) = tr (gen K f) := by rw [tr_apply,tr_apply,gen_coeff,gen_coeff,hf]
  have h1 : cf d.p 1 = cf e.p 1 := by rw [d.first og, e.first oh, htr]
  have h2 : cf d.p 2 = cf e.p 2 := d.same_second e og oh hn hf
    (fun i => f.eq_symm_apply.mpr (hi i))
  have hon : tr (gen K b * gen K b * gen K b) = tr (gen K f * gen K f * gen K f) := by
    rw [cubic_trace, cubic_trace]
    apply Finset.sum_congr rfl
    intro i _
    have h : b.symm (b i * b i)⁻¹ = f.symm (f i * f i)⁻¹ :=
      f.eq_symm_apply.mpr (by simp [b, hi, hs])
    rw [h]
  have h3 : cf d.p 3 = cf e.p 3 := by rw [d.third og,e.third oh,hon,htr,h1,h2]
  simp only [Kourovka1292.Agrees, Kourovka1292.s_eq]
  exact ⟨congrArg (emb K G) h1,congrArg (emb K G) h2,congrArg (emb K G) h3⟩

end Quartic

end

end

/-! ## A simultaneous lift modulo a prime square -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
namespace Quartic

namespace Lift
variable {p : ℕ} [Fact p.Prime]

def reduce (p : ℕ) : ZMod (p^2) →+* ZMod p := ZMod.castHom (by rw [sq]; exact dvd_mul_right _ _) _

def rep (x : ZMod p) : ZMod (p^2) := x.val

theorem reduce_rep (x : ZMod p) : reduce p (rep x) = x := by
  rw [rep, map_natCast, ZMod.natCast_zmod_val]

theorem kernel {x : ZMod (p^2)} (h : reduce p x = 0) : (p : ZMod (p^2)) ∣ x := by
  have hx : reduce p (x.val : ZMod (p^2)) = 0 := by rwa [ZMod.natCast_zmod_val]
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  exact ZMod.natCast_zmod_val x ▸ (Nat.cast_dvd_cast (α := ZMod (p^2)) hx)

theorem shares {x y : ZMod (p^2)} (h : reduce p x = reduce p y) :
    x ^ p = y ^ p ∧ (p : ZMod (p^2)) * x = p * y := by
  have hp : (p : ZMod (p^2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have e := kernel (x := x-y) (by rw [map_sub, h, sub_self])
  constructor
  · have hv := dvd_sub_pow_of_dvd_sub e 1
    rw [show 1+1=2 by rfl, hp, pow_one, zero_dvd_iff, sub_eq_zero] at hv
    exact hv
  · rw [← sub_eq_zero, ← mul_sub]
    obtain ⟨u,hu⟩ := e
    rw [hu, ← mul_assoc, ← sq, hp, zero_mul]

def combine (x : ZMod p × ZMod p) : ZMod (p^2) := rep x.1 ^ p + p * rep x.2

theorem residue (x : ZMod p × ZMod p) : reduce p (combine x) = x.1 := by
  rw [combine, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, map_pow,
    reduce_rep, ZMod.pow_card]

theorem digits {x y : ZMod p} (h : (p : ZMod (p^2)) * rep x = p * rep y) : x = y := by
  rw [rep, rep, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, sq,
    Nat.ModEq.mul_left_cancel_iff' (Fact.out : p.Prime).ne_zero] at h
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he

theorem injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (combine (p := p)) := by
  intro x y h
  have he := congrArg (reduce p) h
  rw [residue, residue] at he
  rw [combine, combine, he] at h
  exact Prod.ext he (digits (add_left_cancel h))

def bij (p : ℕ) [Fact p.Prime] : (ZMod p × ZMod p) ≃ ZMod (p^2) :=
  Equiv.ofBijective combine ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective p, by rw [Fintype.card_prod, ZMod.card, ZMod.card, sq]⟩)

theorem zero (p : ℕ) [Fact p.Prime] : bij p 0 = 0 := by
  change combine (p := p) 0 = 0
  simp [combine, rep, zero_pow (Fact.out : p.Prime).ne_zero]

theorem neg (ho : Odd p) (x : ZMod p × ZMod p) : bij p (-x) = -bij p x := by
  have a := shares (x := rep (-x.1)) (y := -rep x.1) (by rw [reduce_rep, map_neg, reduce_rep])
  have b := shares (x := rep (-x.2)) (y := -rep x.2) (by rw [reduce_rep, map_neg, reduce_rep])
  change combine (-x) = -combine x
  simp only [combine, Prod.fst_neg, Prod.snd_neg, a.1, b.2, ho.neg_pow, mul_neg, neg_add]

theorem twice (ht : (2 : ZMod (p^2)) ^ p = 2) (x : ZMod p × ZMod p) :
    bij p (x+x) = bij p x + bij p x := by
  have a := shares (x := rep (x.1+x.1)) (y := 2*rep x.1)
    (by rw [reduce_rep, two_mul, map_add, reduce_rep])
  have b := shares (x := rep (x.2+x.2)) (y := rep x.2+rep x.2)
    (by rw [reduce_rep, map_add, reduce_rep])
  change combine (x+x) = combine x + combine x
  simp only [combine, Prod.fst_add, Prod.snd_add, a.1, b.2, mul_pow, ht]
  rw [two_mul, mul_add]
  ac_rfl

theorem isPrime : Nat.Prime 1093 := by norm_num

theorem wieferich : (2 : ZMod (1093 ^ 2)) ^ 1093 = 2 := by
  have h : 2^1093 ≡ 2 [MOD 1093 ^ 2] := by decide +kernel
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_pow, Nat.cast_ofNat] at he
  exact he

end Lift
end Quartic

end

end

/-! ## Two nonisomorphic groups agreeing through index three -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
open Quartic Multiplicative
namespace Kourovka1292


theorem card_elem : Fintype.card Elementary = 1093 ^ 2 := by
  rw [Fintype.card_congr (toAdd : Elementary ≃ ZMod 1093 × ZMod 1093), Fintype.card_prod,
    ZMod.card, sq]

theorem card_cyc : Fintype.card CyclicSquare = 1093 ^ 2 := by
  exact (Fintype.card_congr (toAdd : CyclicSquare ≃ ZMod (1093^2))).trans (ZMod.card _)

theorem different : ¬Nonempty (Elementary ≃* CyclicSquare) := by
  rintro ⟨e⟩
  have he (x : Elementary) : x ^ 1093 = 1 := by
    apply toAdd.injective
    rw [toAdd_pow]
    change 1093 • (x.toAdd : ZMod 1093 × ZMod 1093) = 0
    have hp (a : ZMod 1093) : (1093 : ℕ) • a = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact Prod.ext (hp x.toAdd.1) (hp x.toAdd.2)
  let y : CyclicSquare := ofAdd 1
  have h := congrArg e (he (e.symm y))
  rw [map_pow, e.apply_symm_apply, map_one] at h
  have k := congrArg toAdd h
  rw [toAdd_pow] at k
  change (1093 : ℕ) • (1 : ZMod (1093^2)) = 0 at k
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at k
  exact (by decide : ¬ 1093^2 ∣ (1093 : ℕ)) k

def matchDigits : Elementary ≃ CyclicSquare :=
  let _ : Fact (Nat.Prime 1093) := ⟨Lift.isPrime⟩
  toAdd.trans ((Lift.bij 1093).trans ofAdd)

theorem match_one : matchDigits 1 = 1 := by
  let _ : Fact (Nat.Prime 1093) := ⟨Lift.isPrime⟩
  exact Lift.zero 1093

theorem match_inv (g : Elementary) : matchDigits g⁻¹ = (matchDigits g)⁻¹ := by
  let _ : Fact (Nat.Prime 1093) := ⟨Lift.isPrime⟩
  exact Lift.neg (by decide : Odd 1093) g.toAdd

theorem match_mul (g : Elementary) : matchDigits (g*g) = matchDigits g * matchDigits g := by
  let _ : Fact (Nat.Prime 1093) := ⟨Lift.isPrime⟩
  exact Lift.twice (p := 1093) Lift.wieferich g.toAdd

theorem full_degree (K : Type*) [Field K] [CharP K 2] {I : Type*} [Fintype I] {G : Type*}
    [CommGroup G] (b : I ≃ G) (o : Odd (Fintype.card I)) : m K b = Fintype.card I := by
  rw [m_eq]
  exact (form K b).comm_degree (by rw [← Nat.card_congr b, Nat.card_eq_fintype_card]; exact o)

theorem example_all (K : Type*) [Field K] [CharP K 2] :
    m K (Equiv.refl Elementary) = 1093 ^ 2 ∧
    m K (Equiv.refl CyclicSquare) = 1093 ^ 2 ∧
    m K matchDigits = 1093 ^ 2 ∧
    Agrees K matchDigits 1 ∧ Agrees K matchDigits 2 ∧ Agrees K matchDigits 3 := by
  have o : Odd (Fintype.card Elementary) := by rw [card_elem]; decide
  have h : 2 ≤ Fintype.card Elementary := by rw [card_elem]; decide
  have oc : Odd (Fintype.card CyclicSquare) := by rw [card_cyc]; decide
  exact ⟨(full_degree K _ o).trans card_elem, (full_degree K _ oc).trans card_cyc,
    (full_degree K _ o).trans card_elem, first_three K matchDigits o h match_one match_inv match_mul⟩

end Kourovka1292

end

end

/-! ## Sharpness in arbitrary universes and the full theorem -/

section

noncomputable section
open Classical MonoidAlgebra Polynomial
open Quartic
namespace Kourovka1292

universe u v w

theorem determines_four (K : Type u) [Field K] [CharP K 2] :
    DeterminesUpTo.{u,v,w} K 4 := by
  intro G _ _ H _ f o h
  by_cases n : Fintype.card G ≤ 3
  · exact small_iso f o n
  have ho := Nat.odd_iff.mp o
  have hn : 5 ≤ Fintype.card G := by omega
  exact (quartic_main K f o hn (h 4 (by decide) le_rfl
    (earlier K _ o hn) (earlier K _ o hn))).2.2.2

theorem four_le (K : Type u) [Field K] [CharP K 2] {d : ℕ}
    (hd : DeterminesUpTo.{u,v,w} K d) : 4 ≤ d := by
  by_contra! hn
  let G := ULift.{v} Elementary
  let H := ULift.{w} CyclicSquare
  let a : G ≃* Elementary := MulEquiv.ulift
  let b : H ≃* CyclicSquare := MulEquiv.ulift
  let f := a.toEquiv.trans (matchDigits.trans b.symm.toEquiv)
  have ef (x : G) : f x = b.symm (matchDigits (a x)) := rfl
  have e1 : f 1 = 1 := by rw [ef, map_one, match_one, map_one]
  have ei (x : G) : f x⁻¹ = (f x)⁻¹ := by rw [ef, map_inv, match_inv, map_inv, ef]
  have es (x : G) : f (x*x) = f x * f x := by rw [ef, map_mul, match_mul, map_mul, ef]
  have hc : Fintype.card G = 1093 ^ 2 := (Fintype.card_congr a.toEquiv).trans card_elem
  have o : Odd (Fintype.card G) := by rw [hc]; decide
  have n : 2 ≤ Fintype.card G := by rw [hc]; decide
  obtain ⟨h1,h2,h3⟩ := first_three K f o n e1 ei es
  have he : Nonempty (G ≃* H) := by
    apply hd G H f o
    intro i hi hil _ _
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨e⟩ := he
  exact different ⟨a.symm.trans (e.trans b)⟩

theorem deg_one (K : Type u) [Field K] {I : Type v} [Fintype I] {G : Type w} [Group G]
    (b : I ≃ G) (h : Fintype.card I = 1) : m K b = 1 := by
  rw [m_eq]
  have h' := (form K b).deg_bound
  omega

theorem fourth_coefficient :
    (∀ (K : Type u) [Field K] [CharP K 2],
      (∀ (I : Type v) [Fintype I] (G : Type w) [Group G] (b : I ≃ G),
        Odd (Fintype.card I) →
        (∀ i : ℕ, ∃ p : MvPolynomial I K,
          algebraMap (MvPolynomial I K) (RatVars K I) p = s K b i) ∧
        (Fintype.card I = 1 → m K b = 1) ∧
        (Fintype.card I = 3 → m K b = 3) ∧
        (5 ≤ Fintype.card I → 4 < m K b)) ∧
      (∀ (G : Type v) [Fintype G] [Group G] (H : Type w) [Group H] (f : G ≃ H),
        Odd (Fintype.card G) →
        (PreservesMul f → phi K (Equiv.refl G) = phi K f) ∧
        (Fintype.card G ≤ 3 → Nonempty (G ≃* H)) ∧
        (Fintype.card G = 3 → Agrees K f 1 → PreservesMul f) ∧
        (5 ≤ Fintype.card G → Agrees K f 4 →
          (PreservesMul f ∨ ReversesMul f) ∧ Nonempty (G ≃* H))) ∧
      IsLeast {d : ℕ | DeterminesUpTo.{u, v, w} K d} 4) ∧
    (Fintype.card Elementary = 1093 ^ 2 ∧
     Fintype.card CyclicSquare = 1093 ^ 2 ∧
     (¬ Nonempty (Elementary ≃* CyclicSquare)) ∧
     ∃ f : Elementary ≃ CyclicSquare, ∀ (K : Type u) [Field K] [CharP K 2],
       m K (Equiv.refl Elementary) = 1093 ^ 2 ∧
       m K (Equiv.refl CyclicSquare) = 1093 ^ 2 ∧
       m K f = 1093 ^ 2 ∧
       Agrees K f 1 ∧ Agrees K f 2 ∧ Agrees K f 3) := by
  constructor
  · intro K _ _
    refine ⟨?_, ?_, determines_four K, fun _ h => four_le K h⟩
    · intro I _ G _ b o
      exact ⟨poly_coeff K b, deg_one K b, deg_three K b, earlier K b o⟩
    · intro G _ _ H _ f o
      exact ⟨same_phi K f, small_iso f o, first_mult K f, fun n h =>
        (quartic_main K f o n h).2.2⟩
  · exact ⟨card_elem, card_cyc, different, matchDigits, example_all⟩

end Kourovka1292

end

end
