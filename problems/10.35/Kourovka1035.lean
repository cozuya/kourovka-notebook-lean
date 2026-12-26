module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.Fin.VecNotation

/-!
# Kourovka Notebook 10.35

A counterexample to Noskov's question. The theorem at the end uses only
Mathlib notions. Matrix indices in Fin 8 start at zero, so entry (0,7)
is the upper right entry. The argument works for every target dimension.

Orbit proves that commuting translates of an algebraic matrix satisfy an
integer polynomial relation. It replaces triangularization and logarithms
by a filtration of a finite-dimensional commutative algebra. Binary proves
the contrasting norm assertions before and after imposing a relation.
Block gives the source group and Action its faithful representation.
Image shows that a torsion-free algebraic matrix image must be cyclic.

AI-assisted mathematical proof for ColdHarvest CH-55329.
-/

@[expose] public section
noncomputable section
namespace Kourovka1035

open scoped commutatorElement
open Polynomial

abbrev R := LaurentPolynomial ℤ
abbrev F := ZMod 2
abbrev Qbar := AlgebraicClosure ℚ
abbrev Lin (n : ℕ) (K : Type) [Field K] := Matrix.GeneralLinearGroup (Fin n) K

def t : R := LaurentPolynomial.T 1

theorem unit_t : IsUnit t := LaurentPolynomial.isUnit_T _

end Kourovka1035
end
end

/-!
# A polynomial relation for an orbit of commuting matrices

In a finite-dimensional commutative rational algebra, work first modulo
the nilradical and then lift the relation through its successive powers.
-/

@[expose] public section
noncomputable section
namespace Kourovka1035.Orbit

open Polynomial

/-- No additive map from the integer polynomials into a finite-dimensional
rational vector space is injective. -/
theorem dependence {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : ℤ[X] →+ V) : ∃ p, p ≠ 0 ∧ f p = 0 := by
  by_contra! h
  have inj : f.toIntLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot'.mpr (fun p he => by_contra fun hp => h p hp he)
  have li := (basisMonomials ℤ).linearIndependent.map' f.toIntLinearMap inj
  have := ((LinearIndependent.iff_fractionRing ℤ ℚ).mp li).finite
  exact _root_.not_finite ℕ

variable {A : Type} [CommRing A] [Algebra ℚ A]

structure Sequence (x : ℤ[X] → A) (s : A →ₐ[ℚ] A) : Prop where
  zero : x 0 = 1
  add : ∀ a b, x (a+b) = x a * x b
  shift : ∀ a, x (X*a) = s (x a)

variable {x : ℤ[X] → A} {s : A →ₐ[ℚ] A}

theorem preserve {a : A} {n : ℕ} (s : A →ₐ[ℚ] A)
    (h : a ∈ nilradical A ^ n) : s a ∈ nilradical A ^ n := by
  have h' : Ideal.map s (nilradical A) ≤ nilradical A := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    exact mem_nilradical.mpr ((mem_nilradical.mp hb).map s)
  have h'' := Ideal.mem_map_of_mem s h
  rw [Ideal.map_pow] at h''
  exact Ideal.pow_right_mono h' n h''

theorem stable (h : Sequence x s) {a : ℤ[X]} {n : ℕ}
    (ha : x a - 1 ∈ nilradical A ^ n) (b : ℤ[X]) :
    x (a*b) - 1 ∈ nilradical A ^ n := by
  let J := nilradical A ^ n
  let q := Ideal.Quotient.mk J
  have one : ∀ c, x c - 1 ∈ J ↔ q (x c) = 1 := by
    intro c
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,sub_eq_zero]
  have plus (u v : ℤ[X]) (hu : x (a*u) - 1 ∈ J) (hv : x (a*v) - 1 ∈ J) :
      x (a*(u+v)) - 1 ∈ J := by
    rw [one,mul_add,h.add,map_mul,(one _).mp hu,(one _).mp hv,one_mul]
  have c1 : x (a*1) - 1 ∈ J := by rwa [mul_one]
  induction b using Polynomial.induction_on with
  | C d =>
    induction d using Int.induction_on with
    | zero => simp [h.zero]
    | succ k ih =>
      rw [map_add,map_one]
      exact plus _ _ ih c1
    | pred k ih =>
      rw [map_sub,map_one]
      apply (one _).mpr
      have he : q (x (a * (C (-(k:ℤ)) - 1))) * q (x a) = q (x (a * C (-(k:ℤ)))) := by
        rw [← map_mul,← h.add,mul_sub,mul_one,sub_add_cancel]
      rw [(one _).mp ha,mul_one,(one _).mp ih] at he
      exact he
  | add u v hu hv => exact plus _ _ hu hv
  | monomial m d ih =>
    rw [pow_succ,show a*(C d*(X^m*X)) = X*(a*(C d*X^m)) by ring,h.shift]
    simpa only [map_sub,map_one] using preserve s ih

variable [FiniteDimensional ℚ A]

/-- In the finitely many residue fields, the entire orbit consists of
roots of one fixed nonzero polynomial. -/
theorem first (h : Sequence x s) :
    ∃ a, a ≠ 0 ∧ x a - 1 ∈ nilradical A := by
  have art : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  obtain ⟨p,hp,hz⟩ := (IsIntegral.of_finite ℚ (x 1)).isAlgebraic
  have he (n : ℕ) : aeval (x (X ^ n)) p = 0 := by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [pow_succ',h.shift,aeval_algHom_apply,ih,map_zero]
  let r (m : MaximalSpectrum A) := Ideal.Quotient.mkₐ ℚ m.asIdeal
  have hr (n : ℕ) (m : MaximalSpectrum A) :
      r m (x (X^n)) ∈ p.rootSet (A ⧸ m.asIdeal) := by
    apply mem_rootSet.mpr
    exact ⟨hp,by rw [aeval_algHom_apply, he n, map_zero]⟩
  have fin (m : MaximalSpectrum A) : Finite (p.rootSet (A ⧸ m.asIdeal)) :=
    p.rootSet_finite _
  let v (n : ℕ) (m : MaximalSpectrum A) : p.rootSet (A ⧸ m.asIdeal) :=
    ⟨_,hr n m⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite v
  refine ⟨X^i-X^j,sub_ne_zero.mpr (fun e => ne ?_),?_⟩
  · simpa using congrArg natDegree e
  rw [IsArtinianRing.nilradical_eq_iInf, Ideal.mem_iInf]
  intro m
  have e : r m (x (X^i)) = r m (x (X^j)) := congrArg Subtype.val (congrFun eq m)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change r m _ = 0
  rw [map_sub,map_one,sub_eq_zero,sub_eq_add_neg,h.add,map_mul,e,← map_mul,← h.add,
    add_neg_cancel,h.zero,map_one]

/-- Multiplication in one layer of the radical filtration is addition. -/
theorem deeper (h : Sequence x s) (n : ℕ) (hn : 1 ≤ n) {a : ℤ[X]}
    (ha : x a - 1 ∈ nilradical A ^ n) (na : a ≠ 0) :
    ∃ b, b ≠ 0 ∧ x b - 1 ∈ nilradical A ^ (n+1) := by
  let J := nilradical A ^ (n+1)
  let q := Ideal.Quotient.mk J
  let f : ℤ[X] →+ A ⧸ J := {
    toFun := fun u => q (x (a*u) - 1)
    map_zero' := by rw [mul_zero,h.zero,sub_self,map_zero]
    map_add' := by
      intro u v
      have hv : x (a*v) - 1 ∈ nilradical A :=
        (pow_one (nilradical A)) ▸ (show x (a*v) - 1 ∈ nilradical A ^ 1 from
          Ideal.pow_le_pow_right hn (stable h ha v))
      have hu : (x (a*u) - 1) * (x (a*v) - 1) ∈ J := by
        unfold J
        rw [pow_succ]
        exact Ideal.mul_mem_mul (stable h ha u) hv
      rw [mul_add,h.add,← map_add,Ideal.Quotient.eq]
      convert hu using 1
      ring }
  obtain ⟨p,np,hp⟩ := dependence f
  exact ⟨a*p,mul_ne_zero na np,Ideal.Quotient.eq_zero_iff_mem.mp hp⟩

theorem relation (h : Sequence x s) : ∃ p, p ≠ 0 ∧ x p = 1 := by
  have art : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  have all (n : ℕ) : ∃ a, a ≠ 0 ∧ x a - 1 ∈ nilradical A ^ (n+1) := by
    induction n with
    | zero => simpa using first h
    | succ n ih =>
      obtain ⟨a,na,ha⟩ := ih
      exact deeper h (n+1) (by omega) ha na
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  obtain ⟨a,na,ha⟩ := all n
  rw [pow_succ,hn,zero_mul] at ha
  exact ⟨a,na,sub_eq_zero.mp ha⟩

end Kourovka1035.Orbit
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035.Orbit

open Polynomial

variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) Qbar

/-- The entries of a finite list of algebraic matrices belong to one
finite-dimensional rational algebra. -/
theorem bounded {S : Set (Mat d)} (hS : S.Finite) :
    ∃ A : Subalgebra ℚ (Mat d), FiniteDimensional ℚ A ∧ S ⊆ A := by
  let _ : Finite S := hS
  let entries : S × Fin d × Fin d → Qbar := fun z => z.1.val z.2.1 z.2.2
  let K := Algebra.adjoin ℚ (Set.range entries)
  have : Module.Finite ℚ K :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range entries)
      (fun a _ => Algebra.IsIntegral.isIntegral a)
  let f := K.val.mapMatrix (m := Fin d)
  have dim : FiniteDimensional ℚ f.range :=
    Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  refine ⟨f.range,dim,?_⟩
  intro M hM
  have e (i j : Fin d) : M i j ∈ K :=
    Algebra.subset_adjoin (show M i j ∈ Set.range entries from ⟨(⟨M,hM⟩,i,j),rfl⟩)
  exact ⟨Matrix.of fun i j => (⟨M i j,e i j⟩ : K),rfl⟩

def conj (u : Lin d Qbar) : Mat d →ₐ[ℚ] Mat d where
  toFun a := u.val * a * (u⁻¹).val
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by rw [mul_add,add_mul]
  map_mul' a b := by simp only [mul_assoc,Units.inv_mul_cancel_left]
  commutes' r := by rw [← Algebra.commutes,mul_assoc]; simp

theorem finiteOrbit (x : ℤ[X] → Mat d) (u : Lin d Qbar)
    (z : x 0 = 1) (a : ∀ p q, x (p+q) = x p * x q)
    (b : ∀ p, x (X*p) = conj u (x p)) :
    FiniteDimensional ℚ (Algebra.adjoin ℚ (Set.range x)) := by
  obtain ⟨D,dim,hD⟩ := bounded (d := d) (S := {x 1, x (-1), u.val, (u⁻¹).val}) (by simp)
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff] at hD
  have inc : Algebra.adjoin ℚ (Set.range x) ≤ D := by
    apply Algebra.adjoin_le
    rintro _ ⟨p,rfl⟩
    change x p ∈ D
    induction p using Polynomial.induction_on with
    | C r =>
      induction r using Int.induction_on with
      | zero => rw [map_zero,z]; exact D.one_mem
      | succ n ih => rw [map_add,map_one,a]; exact D.mul_mem ih hD.1
      | pred n ih =>
        rw [sub_eq_add_neg,map_add,map_neg C (1:ℤ),map_one,a]; exact D.mul_mem ih hD.2.1
    | add p q hp hq => rw [a]; exact D.mul_mem hp hq
    | monomial n r ih =>
      rw [pow_succ,show C r*(X^n*X) = X*(C r*X^n) by ring,b]
      exact D.mul_mem (D.mul_mem hD.2.2.1 ih) hD.2.2.2
  exact Module.Finite.of_injective (Subalgebra.inclusion inc).toLinearMap
    (Subalgebra.inclusion_injective inc)

theorem matrixRelation (x : ℤ[X] → Lin d Qbar) (u : Lin d Qbar)
    (z : x 0 = 1) (a : ∀ p q, x (p+q) = x p * x q)
    (b : ∀ p, x (X*p) = u * x p * u⁻¹) :
    ∃ p, p ≠ 0 ∧ x p = 1 := by
  let y : ℤ[X] → Mat d := fun p => (x p).val
  have hy0 : y 0 = 1 := by simp [y,z]
  have hy (p q : ℤ[X]) : y (p+q) = y p * y q := by simp [y,a]
  have hs (p : ℤ[X]) : y (X*p) = conj u (y p) := by unfold y; rw [b]; rfl
  let D := Algebra.adjoin ℚ (Set.range y)
  have com : (Set.range y).Pairwise Commute := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ _
    exact show y p * y q = y q * y p by rw [← hy,add_comm,hy]
  have cm : IsMulCommutative D := Algebra.isMulCommutative_adjoin ℚ com
  let _ : CommRing D := { (inferInstance : Ring D) with
    mul_comm := isMulCommutative_iff.mp cm }
  have dim : FiniteDimensional ℚ D := finiteOrbit y u hy0 hy hs
  have e (p : ℤ[X]) : y p ∈ D := Algebra.subset_adjoin (Set.mem_range_self p)
  let w (p : ℤ[X]) : D := ⟨y p,e p⟩
  have inc : D ≤ D.comap (conj u) := by
    apply Algebra.adjoin_le
    rintro _ ⟨p,rfl⟩
    change conj u (y p) ∈ D
    rw [← hs]
    exact e _
  let s := ((conj u).comp D.val).codRestrict D (fun M => inc M.property)
  have hw : Sequence w s := ⟨Subtype.ext hy0,fun p q => Subtype.ext (hy p q),
    fun p => Subtype.ext (hs p)⟩
  obtain ⟨p,np,ep⟩ := relation hw
  exact ⟨p,np,Units.ext (congrArg Subtype.val ep)⟩

end Kourovka1035.Orbit
end
end

/-!
# Reduction modulo two and the finite-order norm calculation
-/

@[expose] public section
noncomputable section
namespace Kourovka1035.Binary

open Polynomial

abbrev red : ℤ →+* F := Int.castRingHom F

theorem evenPoly (p : ℤ[X]) (h : p.map red = 0) : ∃ a, p = a + a := by
  have h2 : C (2:ℤ) ∣ p := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have e := congrArg (fun q : F[X] => q.coeff i) h
    simp only [coeff_map,coeff_zero] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff i) 2).mp e
  obtain ⟨a,ha⟩ := h2
  exact ⟨a,by rw [ha,show C (2:ℤ) = (2:ℤ[X]) by norm_num,two_mul]⟩

theorem primitive {G : Type} [Group G] [IsMulTorsionFree G]
    (x : ℤ[X] → G) (a : ∀ u v, x (u+v) = x u * x v)
    {p : ℤ[X]} (np : p ≠ 0) (hp : x p = 1) :
    ∃ q : ℤ[X], q.map red ≠ 0 ∧ x q = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, p.coeff i ≠ 0 := by
    by_contra! h
    exact np (Polynomial.ext (fun j => by rw [h,coeff_zero]))
  clear np
  induction p using WellFounded.induction (measure (fun f : ℤ[X] => (f.coeff i).natAbs)).wf with
  | h p ih =>
    by_cases e : p.map red = 0
    · obtain ⟨q,hq⟩ := evenPoly p e
      rw [hq,a,← sq] at hp
      rw [hq,coeff_add] at hi
      apply ih q _ (sq_eq_one.mp hp) (by omega)
      change (q.coeff i).natAbs < (p.coeff i).natAbs
      rw [hq,coeff_add]
      omega
    · exact ⟨p,e,hp⟩

/-- A unit algebraic over a finite field has finite multiplicative order,
also in a ring with nilpotents. -/
theorem periodic {A : Type} [CommRing A] [Algebra F A]
    (w : A) (hw : IsUnit w) (alg : IsAlgebraic F w) :
    ∃ n : ℕ, 0 < n ∧ w^n = 1 := by
  let U := Algebra.adjoin F ({w} : Set A)
  have fd : Module.Finite F U :=
    Algebra.finite_adjoin_simple_of_isIntegral alg.isIntegral
  have fin : Finite U := Module.finite_of_finite F
  let a : U := ⟨w,Algebra.subset_adjoin (Set.mem_singleton w)⟩
  obtain ⟨i,j,ne,hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a^n)
  have e : w^i = w^j := congrArg Subtype.val hij
  have use (m n : ℕ) (hm : m < n) (he : w^m = w^n) :
      ∃ l : ℕ, 0 < l ∧ w^l = 1 := by
    refine ⟨n-m,by omega,(hw.pow m).mul_left_cancel ?_⟩
    rw [← pow_add,Nat.add_sub_of_le hm.le,mul_one,he]
  rcases lt_or_gt_of_ne ne with h|h
  · exact use i j h e
  · exact use j i h e.symm

variable {A : Type} [CommRing A]

def norm (u v : A) := u^2 + u*v + v^2

theorem improve (two : (2:A) = 0) (w u : A) (hu : IsUnit u)
    (k : ℕ) (v : A) (he : (w - norm u v)^(2^k) = 0) : ∃ a, norm u a = w := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero,pow_one,sub_eq_zero] at he
    exact ⟨v,he.symm⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := hu.exists_right_inv
    let e := w - norm u v
    have h : w - norm u (v+b*e) = (b*e)^2 := by
      have e1 : u*(b*e) = e := by rw [← mul_assoc,hb,one_mul]
      have e2 : 2*v*(b*e) = 0 := by rw [two,zero_mul,zero_mul]
      have e3 : 2*(b*e)^2 = 0 := by rw [two,zero_mul]
      have e0 : e = w - (u^2 + u*v + v^2) := rfl
      unfold norm
      linear_combination -e1 - e2 - e3 - e0
    apply ih (v+b*e)
    rw [h,← pow_mul,← pow_succ',mul_pow,show e^(2^(k+1)) = 0 from he,mul_zero]

theorem solve (two : (2:A) = 0) (w : A) (hw : IsUnit w)
    (hn : ∃ n : ℕ, 0 < n ∧ w^n = 1) : ∃ u v, norm u v = w := by
  obtain ⟨n,hn,he⟩ := hn
  obtain ⟨k,m,⟨l,hl⟩,hm⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have h (x : A) : (1-x)^(2^k) = 1-x^(2^k) := by
    clear hm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_mul,ih,pow_mul]
      linear_combination ((x^(2^k))^2-x^(2^k)) * two
  refine ⟨w^(l+1),improve two w _ (hw.pow _) k 0 ?_⟩
  have h0 : w - norm (w^(l+1)) 0 = w*(1-w^m) := by
    simp only [norm,mul_zero,zero_pow (show 2 ≠ 0 by decide),add_zero,← pow_mul,mul_sub,
      mul_one,← pow_succ']
    rw [show (l+1)*2 = m+1 by omega]
  rw [h0,mul_pow,h,← pow_mul,mul_comm m,← hm,he,sub_self,mul_zero]

/-- The same norm which cannot be t in the Laurent ring represents t
modulo every polynomial whose reduction modulo 2 is nonzero. -/
theorem localNorm (p : ℤ[X]) (hp : p.map red ≠ 0) :
    ∃ u v a b : R, t - norm u v = 2*a + p.toLaurent*b := by
  let I : Ideal R := Ideal.span {2,p.toLaurent}
  let q := Ideal.Quotient.mk I
  have hn : ∃ u v : R ⧸ I, norm u v = q t := by
    rcases subsingleton_or_nontrivial (R ⧸ I) with h|h
    · exact ⟨0,0,Subsingleton.elim _ _⟩
    have two : (2 : R ⧸ I) = 0 := by
      have e : q 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (by simp))
      rwa [map_ofNat] at e
    have ch : CharP (R ⧸ I) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
      (by simpa using two)
    let _ : Algebra F (R ⧸ I) := ZMod.algebra (R ⧸ I) 2
    have hq (f : ℤ[X]) : aeval (q t) f = q f.toLaurent := by
      induction f using Polynomial.induction_on with
      | C n =>
        rw [aeval_C,toLaurent_C]
        simp
      | add a b ha hb => rw [map_add,ha,hb,map_add,map_add]
      | monomial n r _ =>
        rw [map_mul,map_pow,aeval_X,map_mul,map_pow,toLaurent_X,map_mul,map_pow,
          aeval_C,toLaurent_C]
        simp [t]
    have alg : IsAlgebraic F (q t) := by
      refine ⟨p.map red,hp,?_⟩
      rw [← aeval_eq_aeval_map (Subsingleton.elim _ _ :
        (algebraMap F (R ⧸ I)).comp red = algebraMap ℤ (R ⧸ I)),hq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    exact solve two _ (unit_t.map q) (periodic _ (unit_t.map q) alg)
  obtain ⟨u,v,h⟩ := hn
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
  have hm : t - norm a b ∈ I := by
    apply Ideal.Quotient.eq.mp
    simpa only [norm,map_add,map_mul,map_pow,q] using h.symm
  obtain ⟨x,y,he⟩ := Ideal.mem_span_pair.mp hm
  exact ⟨a,b,x,y,by rw [← he,mul_comm x,mul_comm y]⟩

end Kourovka1035.Binary
end
end

/-!
# The obstruction over the Laurent polynomial ring
-/

@[expose] public section
noncomputable section
namespace Kourovka1035.Binary

open Polynomial

abbrev L := LaurentPolynomial F
def w : L := LaurentPolynomial.T 1

def modTwo : R →+* L := LaurentPolynomial.eval₂ (Int.castRingHom L)
  (LaurentPolynomial.isUnit_T (R := F) 1).unit

theorem reduceT : modTwo t = w := by
  unfold modTwo t w
  simp

theorem reduceTwo : modTwo 2 = 0 := by
  rw [map_ofNat]
  have h : (2:F) = 0 := by decide
  have e := congrArg (LaurentPolynomial.C : F →+* L) h
  rwa [map_ofNat,map_zero] at e

theorem anisotropic (a b : F) : norm a b = 0 → a = 0 ∧ b = 0 := by
  revert a b
  decide

theorem oddPower (n : ℕ) (p q : F[X]) : norm p q ≠ X^(2*n+1) := by
  induction n generalizing p q with
  | _ =>
    intro h
    have he := congrArg (evalRingHom (0:F)) h
    simp only [norm,map_add,map_mul,map_pow,coe_evalRingHom,eval_X,
      pow_succ, mul_zero] at he
    obtain ⟨hp,hq⟩ := anisotropic (p.eval 0) (q.eval 0) (by simpa [norm,pow_succ] using he)
    obtain ⟨u,rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans hp)
    obtain ⟨v,rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero q).trans hq)
    rw [show norm (X*u) (X*v) = X^2 * norm u v by unfold norm; ring] at h
    first
    | (rename_i n ih
       rw [show 2*(n+1)+1 = 2+(2*n+1) by omega, pow_add] at h
       exact ih u v (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h))
    | (rw [Nat.mul_zero,zero_add,pow_one,sq,mul_assoc] at h
       have f := mul_left_cancel₀ X_ne_zero (h.trans (mul_one X).symm)
       have g := congrArg (evalRingHom (0:F)) f
       simp at g)

theorem impossible (a b : L) : norm a b ≠ w := by
  intro he
  obtain ⟨m,p,hp⟩ := LaurentPolynomial.exists_T_pow a
  obtain ⟨n,q,hq⟩ := LaurentPolynomial.exists_T_pow b
  have power (k : ℕ) : (LaurentPolynomial.T (k : ℤ) : L) = w ^ k := by
    rw [w,LaurentPolynomial.T_pow,mul_one]
  rw [power] at hp hq
  have xp : (p * X^n).toLaurent = a * w^(m+n) := by
    rw [map_mul,hp,map_pow,toLaurent_X,pow_add,mul_assoc]; rfl
  have xq : (q * X^m).toLaurent = b * w^(m+n) := by
    rw [map_mul,hq,map_pow,toLaurent_X,add_comm m n,pow_add,mul_assoc]; rfl
  apply oddPower (m+n) (p*X^n) (q*X^m)
  apply toLaurent_injective
  rw [norm,map_add,map_add,map_pow,map_pow,map_mul _ (p*X^n) (q*X^m),xp,xq,map_pow,toLaurent_X]
  change (a * w^(m+n))^2 + a*w^(m+n)*(b*w^(m+n)) + (b*w^(m+n))^2 =
    w^(2*(m+n)+1)
  rw [pow_succ' w (2*(m+n)), pow_mul' w 2 (m+n)]
  unfold norm at he
  linear_combination (w^(m+n))^2 * he

end Kourovka1035.Binary
end
end

/-!
# The bilinear form on the two three-dimensional blocks

Doubling the central coordinates lets us keep all entries in the Laurent ring.
-/

@[expose] public section
noncomputable section
namespace Kourovka1035

open scoped commutatorElement

abbrev V (A : Type) := A × A × A
abbrev W (A : Type) := A × A × A × A

variable {A : Type} [CommRing A]

def B (x y : V A) : W A :=
  (x.1*y.1, x.2.1*y.1-x.1*y.2.1, x.2.2*y.1-x.1*y.2.2,
   x.2.1*y.2.1+x.2.1*y.2.2+x.2.2*y.2.2)

def e₀ (a : A) : V A := (a,0,0)
def e₁ (a : A) : V A := (0,a,0)
def e₂ (a : A) : V A := (0,0,a)
def last (a : A) : W A := (0,0,0,a)
def c : W R := (1,0,0,t)

@[simp] theorem b0 (x : V A) : B 0 x = 0 := by simp [B,Prod.mk_zero_zero]
@[simp] theorem b1 (x : V A) : B x 0 = 0 := by simp [B,Prod.mk_zero_zero]

theorem bLeft (x y z : V A) : B (x+y) z = B x z + B y z := by
  ext <;> simp [B] <;> ring

theorem bRight (x y z : V A) : B x (y+z) = B x y + B x z := by
  ext <;> simp [B] <;> ring

theorem bScale (a : A) (x y : V A) : B (a • x) y = a • B x y := by
  ext <;> simp [B] <;> ring

theorem bScale' (a : A) (x y : V A) : B x (a • y) = a • B x y := by
  ext <;> simp [B] <;> ring

@[simp] theorem bNeg (x y : V A) : B x (-y) = - B x y := by
  simpa only [neg_one_smul] using bScale' (-1:A) x y

@[simp] theorem bLast (a b : A) : B (e₁ a) (e₁ b) = last (a*b) := by
  simp [B,e₁,last]

theorem bNorm (u v : A) : B (1,u,v) (1,u,v) = (1,0,0,Binary.norm u v) := by
  simp [B,Binary.norm,sq]

theorem bImpossible (x y : V R) (z : W R) : B x y ≠ c + (z+z) := by
  obtain ⟨a,b,d⟩ := x
  obtain ⟨e,f,g⟩ := y
  obtain ⟨l,m,n,p⟩ := z
  intro h
  simp only [B,c,Prod.fst_add,Prod.snd_add,Prod.ext_iff,zero_add] at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  have twice (r : R) : Binary.modTwo (r+r) = 0 := by
    rw [← two_mul,map_mul,Binary.reduceTwo,zero_mul]
  apply Binary.impossible (Binary.modTwo (b*e)) (Binary.modTwo (d*e))
  have he0 := congrArg Binary.modTwo h0
  have he1 := congrArg Binary.modTwo h1
  have he2 := congrArg Binary.modTwo h2
  have he3 := congrArg Binary.modTwo h3
  rw [map_add,twice,map_one,add_zero,map_mul] at he0
  rw [twice,map_sub,map_mul,map_mul,sub_eq_zero] at he1 he2
  rw [map_add _ t,twice,Binary.reduceT,add_zero,map_add,map_add,map_mul,map_mul,map_mul] at he3
  have hf : Binary.modTwo (b*e) * Binary.modTwo e = Binary.modTwo f := by
    rw [map_mul,he1,mul_right_comm,he0,one_mul]
  have hg : Binary.modTwo (d*e) * Binary.modTwo e = Binary.modTwo g := by
    rw [map_mul,he2,mul_right_comm,he0,one_mul]
  rw [← he3,← hf,← hg,Binary.norm,map_mul,map_mul]
  ring

end Kourovka1035
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035

open scoped commutatorElement

/-- Matrices with diagonal blocks 1, a, 1 and upper blocks 2B(x,-), y, z. -/
structure Block where
  a : Rˣ
  x : V R
  y : V R
  z : W R

namespace Block

/-- Equality of the diagonal entry and the three upper blocks determines the matrix. -/
theorem ext {g h : Block} (ha : g.a = h.a) (hx : g.x = h.x)
    (hy : g.y = h.y) (hz : g.z = h.z) : g = h := by
  cases g
  cases h
  cases ha
  cases hx
  cases hy
  cases hz
  rfl

instance : One Block := ⟨⟨1,0,0,0⟩⟩

instance : Mul Block := ⟨fun g h =>
  ⟨g.a*h.a, h.a.val • g.x + h.x, g.y + g.a.val • h.y, g.z + h.z + (B g.x h.y + B g.x h.y)⟩⟩

instance : Inv Block := ⟨fun g =>
  ⟨g.a⁻¹,-((g.a⁻¹).val • g.x),-((g.a⁻¹).val • g.y),
    -g.z + (g.a⁻¹).val • (B g.x g.y + B g.x g.y)⟩⟩

@[simp] theorem one_a : (1 : Block).a = 1 := rfl
@[simp] theorem one_x : (1 : Block).x = 0 := rfl
@[simp] theorem one_y : (1 : Block).y = 0 := rfl
@[simp] theorem one_z : (1 : Block).z = 0 := rfl
@[simp] theorem mul_a (g h : Block) : (g*h).a = g.a * h.a := rfl
@[simp] theorem mul_x (g h : Block) : (g*h).x = h.a.val • g.x + h.x := rfl
@[simp] theorem mul_y (g h : Block) : (g*h).y = g.y + g.a.val • h.y := rfl
@[simp] theorem mul_z (g h : Block) :
    (g*h).z = g.z + h.z + (B g.x h.y + B g.x h.y) := rfl
@[simp] theorem inv_a (g : Block) : (g⁻¹).a = g.a⁻¹ := rfl
@[simp] theorem inv_x (g : Block) : (g⁻¹).x = -((g.a⁻¹).val • g.x) := rfl
@[simp] theorem inv_y (g : Block) : (g⁻¹).y = -((g.a⁻¹).val • g.y) := rfl
@[simp] theorem inv_z (g : Block) :
    (g⁻¹).z = -g.z + (g.a⁻¹).val • (B g.x g.y + B g.x g.y) := rfl

instance : Group Block where
  mul_assoc g h k := by
    apply Block.ext
    · simp [mul_assoc]
    · simp [smul_add,smul_smul,mul_comm,add_assoc]
    · simp [smul_add,smul_smul,add_assoc]
    · simp [bLeft,bRight,bScale,bScale']
      abel
  one_mul g := by apply Block.ext <;> simp
  mul_one g := by apply Block.ext <;> simp
  inv_mul_cancel g := by
    apply Block.ext
    · simp
    · simp [smul_smul]
    · simp
    · rw [mul_z,inv_z,inv_x,one_z,← neg_one_smul R ((g.a⁻¹).val • g.x),
        bScale,bScale,neg_one_smul,smul_add]
      abel

def X (v : V R) : Block := ⟨1,v,0,0⟩
def Y (v : V R) : Block := ⟨1,0,v,0⟩
def Z (v : W R) : Block := ⟨1,0,0,v+v⟩
def S : Block := ⟨-1,0,0,c⟩
def D : Block := ⟨unit_t.unit⁻¹,0,0,0⟩

@[simp] theorem X_zero : X 0 = 1 := rfl
@[simp] theorem Y_zero : Y 0 = 1 := rfl
@[simp] theorem Z_zero : Z 0 = 1 := by rw [Z,zero_add]; rfl
theorem X_add (v w : V R) : X (v+w) = X v * X w := by
  apply Block.ext <;> simp [X]
theorem Y_add (v w : V R) : Y (v+w) = Y v * Y w := by
  apply Block.ext <;> simp [Y]
theorem Z_add (v w : W R) : Z (v+w) = Z v * Z w := by
  apply Block.ext <;> simp [Z]
  abel
theorem Z_comm (v : W R) (g : Block) : Commute (Z v) g := by
  change _ * _ = _ * _
  apply Block.ext <;> simp [Z,add_comm]

theorem cross (x y : V R) : ⁅X x, Y y⁆ = Z (B x y) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Block.ext <;> simp [X,Y,Z]

theorem shift_X (v : V R) : X (t • v) = D * X v * D⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Block.ext <;> simp [X,D,smul_smul]

end Block

end Kourovka1035
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035.Block

open scoped commutatorElement

def seeds : Set Block :=
  {D, S, X (e₀ 1), X (e₁ 1), X (e₂ 1), Y (e₀ 1), Y (e₁ 1), Y (e₂ 1)}

def Γ : Subgroup Block := Subgroup.closure seeds

theorem fg : Group.FG Γ := by
  apply (Group.fg_iff_subgroup_fg Γ).mpr
  exact (Subgroup.fg_iff Γ).mpr ⟨seeds,rfl,by simp [seeds]⟩

theorem dMem : D ∈ Γ := Subgroup.subset_closure (by simp [seeds])
theorem sMem : S ∈ Γ := Subgroup.subset_closure (by simp [seeds])

theorem shift_Y (v : V R) : Y (t • v) = D⁻¹ * Y v * (D⁻¹)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Block.ext <;> simp [Y,D]

theorem span (f : V R → Block) (d : Block) (hd : d ∈ Γ)
    (z : f 0 = 1) (a : ∀ x y, f (x+y) = f x * f y)
    (shift : ∀ x, f (t • x) = d * f x * d⁻¹)
    {x : V R} (hx : f x ∈ Γ) (u : R) : f (u • x) ∈ Γ := by
  have left (y : V R) (hy : f y ∈ Γ) : f (t • y) ∈ Γ := by
    rw [shift]
    exact Γ.mul_mem (Γ.mul_mem hd hy) (Γ.inv_mem hd)
  have right (y : V R) (hy : f (t • y) ∈ Γ) : f y ∈ Γ := by
    rw [shift] at hy
    exact (Γ.mul_mem_cancel_left hd).mp ((Γ.mul_mem_cancel_right (Γ.inv_mem hd)).mp hy)
  have neg : f (-x) = (f x)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,← a,neg_add_cancel,z]
  induction u using LaurentPolynomial.induction_on with
  | h_C n =>
    induction n using Int.induction_on with
    | zero => rw [map_zero,zero_smul,z]; exact Γ.one_mem
    | succ n ih =>
      rw [map_add,map_one,add_smul,one_smul,a]
      exact Γ.mul_mem ih hx
    | pred n ih =>
      rw [map_sub,map_one,sub_smul,one_smul,sub_eq_add_neg,a,neg]
      exact Γ.mul_mem ih (Γ.inv_mem hx)
  | h_add h₁ h₂ => rw [add_smul,a]; exact Γ.mul_mem h₁ h₂
  | h_C_mul_T n k ih =>
    rw [LaurentPolynomial.T_add,← mul_assoc,mul_comm _ (LaurentPolynomial.T 1),mul_smul]
    exact left _ ih
  | h_C_mul_T_Z n k ih =>
    apply right
    rw [smul_smul,mul_comm t, mul_assoc, t,← LaurentPolynomial.T_add,sub_add_cancel]
    exact ih

theorem coordinates (f : V R → Block) (d : Block) (hd : d ∈ Γ)
    (z : f 0 = 1) (a : ∀ x y, f (x+y) = f x * f y)
    (shift : ∀ x, f (t • x) = d * f x * d⁻¹)
    (h0 : f (e₀ 1) ∈ Γ) (h1 : f (e₁ 1) ∈ Γ) (h2 : f (e₂ 1) ∈ Γ)
    (x : V R) : f x ∈ Γ := by
  obtain ⟨p,q,r⟩ := x
  have e : (p,q,r) = p • e₀ (1:R) + q • e₁ (1:R) + r • e₂ (1:R) := by
    ext <;> simp [e₀,e₁,e₂]
  rw [e,a,a]
  exact Γ.mul_mem (Γ.mul_mem (span f d hd z a shift h0 p) (span f d hd z a shift h1 q))
    (span f d hd z a shift h2 r)

theorem xMem : ∀ v, X v ∈ Γ := by
  apply coordinates X D dMem X_zero X_add shift_X <;>
    apply Subgroup.subset_closure <;> simp [seeds]
theorem yMem : ∀ v, Y v ∈ Γ := by
  apply coordinates Y D⁻¹ (Γ.inv_mem dMem) Y_zero Y_add shift_Y <;>
    apply Subgroup.subset_closure <;> simp [seeds]

theorem zMemB (a b : V R) : Z (B a b) ∈ Γ := by
  rw [← cross,commutatorElement_def]
  exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem (xMem a) (yMem b)) (Γ.inv_mem (xMem a)))
    (Γ.inv_mem (yMem b))

theorem lastMem (a : R) : Z (last a) ∈ Γ := by
  have h := zMemB (e₁ a) (e₁ 1)
  rwa [bLast,mul_one] at h

end Kourovka1035.Block
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035.Block

open scoped commutatorElement

open LaurentPolynomial

def shape (g : Block) : Prop :=
  ∃ (j : ℤ) (v : W R), (g.a.val = T j ∧ g.z = v+v) ∨
    (g.a.val = -T j ∧ g.z = c + (v+v))

theorem t_inv : (unit_t.unit⁻¹).val = T (-1) := by
  apply unit_t.mul_left_cancel
  change unit_t.unit.val * _ = _
  rw [Units.mul_inv,t,← T_add,add_neg_cancel,T_zero]

theorem seedShape {g : Block} (hg : g ∈ seeds) : shape g := by
  simp only [seeds,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨-1,0,Or.inl ⟨t_inv,(zero_add _).symm⟩⟩
  · exact ⟨0,0,Or.inr ⟨rfl,by simp [S]⟩⟩
  all_goals exact ⟨0,0,Or.inl ⟨rfl,(zero_add _).symm⟩⟩

theorem shapeMul {g h : Block} (hg : shape g) (hh : shape h) : shape (g*h) := by
  obtain ⟨i,u,hg⟩ := hg
  obtain ⟨j,v,hh⟩ := hh
  let r := u+v+B g.x h.y
  rcases hg with ⟨ha,hz⟩|⟨ha,hz⟩ <;> rcases hh with ⟨hb,hw⟩|⟨hb,hw⟩
  · refine ⟨i+j,r,Or.inl ⟨?_,?_⟩⟩
    · rw [mul_a,Units.val_mul,ha,hb,T_add]
    · rw [mul_z,hz,hw]; unfold r; abel
  · refine ⟨i+j,r,Or.inr ⟨?_,?_⟩⟩
    · rw [mul_a,Units.val_mul,ha,hb,T_add,mul_neg]
    · rw [mul_z,hz,hw]; unfold r; abel
  · refine ⟨i+j,r,Or.inr ⟨?_,?_⟩⟩
    · rw [mul_a,Units.val_mul,ha,hb,T_add,neg_mul]
    · rw [mul_z,hz,hw]; unfold r; abel
  · refine ⟨i+j,c+r,Or.inl ⟨?_,?_⟩⟩
    · rw [mul_a,Units.val_mul,ha,hb,T_add,neg_mul_neg]
    · rw [mul_z,hz,hw]; unfold r; abel

theorem shapeInv {g : Block} (hg : shape g) : shape g⁻¹ := by
  obtain ⟨i,u,hg⟩ := hg
  let r := -u + (g.a⁻¹).val • B g.x g.y
  rcases hg with ⟨ha,hz⟩|⟨ha,hz⟩
  · refine ⟨-i,r,Or.inl ⟨?_,?_⟩⟩
    · apply g.a.isUnit.mul_left_cancel
      rw [inv_a,Units.mul_inv,ha,← T_add,add_neg_cancel,T_zero]
    · rw [inv_z,hz,smul_add]; unfold r; abel
  · refine ⟨-i,-c+r,Or.inr ⟨?_,?_⟩⟩
    · apply g.a.isUnit.mul_left_cancel
      rw [inv_a,Units.mul_inv,ha,neg_mul_neg,← T_add,add_neg_cancel,T_zero]
    · rw [inv_z,hz,smul_add]; unfold r; abel

theorem shape_all {g : Block} (hg : g ∈ Γ) : shape g :=
  Subgroup.closure_induction (p := fun x _ => shape x)
    (fun _ h => seedShape h) ⟨0,0,Or.inl ⟨rfl,(zero_add _).symm⟩⟩
    (fun _ _ _ _ hx hy => shapeMul hx hy) (fun _ _ hx => shapeInv hx) hg

end Kourovka1035.Block
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035.Block

open scoped commutatorElement

open LaurentPolynomial

theorem addTF : IsAddTorsionFree R := by
  rw [isAddTorsionFree_iff]
  intro n hn a b _ e
  apply LaurentPolynomial.ext
  intro i
  have he := congrArg (fun p : R => p.coeff i) e
  simp only [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply] at he
  exact nsmul_right_injective hn he

def diagonal : Block →* R where
  toFun g := g.a.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diagFinite {g : Block} (hf : IsOfFinOrder g) {j : ℤ}
    (h : g.a.val = T j ∨ g.a.val = -T j) : j = 0 := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have ha : g.a.val^(n*2) = 1 := by
    rw [pow_mul]
    change (diagonal g ^ n)^2 = 1
    rw [← map_pow,he,map_one,one_pow]
  have ht : (T j : R)^(n*2) = 1 := by
    rcases h with h|h
    · rwa [h] at ha
    · rwa [h,mul_comm n,pow_mul,neg_sq,← pow_mul,mul_comm 2] at ha
  rw [T_pow,← T_zero] at ht
  have eq := congrArg (fun p : R => p.coeff 0) ht
  rw [T_apply,T_apply,ite_eq_left rfl] at eq
  split at eq
  · rename_i h0
    exact (mul_eq_zero.mp h0).resolve_left (Int.ofNat_ne_zero.mpr (by omega))
  · exact absurd eq zero_ne_one

theorem unipotent {g : Block} (ha : g.a.val = 1) (hf : IsOfFinOrder g) : g = 1 := by
  have := addTF
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have ex (m : ℕ) : (g^m).x = m • g.x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,mul_x,ha,one_smul,ih,succ_nsmul]
  have ey (m : ℕ) : (g^m).y = m • g.y := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_y,ha,one_smul,ih,succ_nsmul,add_comm]
  have hx : g.x = 0 := (nsmul_eq_zero_iff_right hn.ne').mp (by rw [← ex,he,one_x])
  have hy : g.y = 0 := (nsmul_eq_zero_iff_right hn.ne').mp (by rw [← ey,he,one_y])
  have ez (m : ℕ) : (g^m).z = m • g.z := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,mul_z,hy,b1,ih,succ_nsmul,add_zero,add_zero]
  exact Block.ext (Units.ext ha) hx hy
    ((nsmul_eq_zero_iff_right hn.ne').mp (by rw [← ez,he,one_z]))

theorem torsionFree : IsMulTorsionFree Γ := by
  have := addTF
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro g ne hf
  have f : IsOfFinOrder g.val := by
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← Γ.coe_pow,he,Γ.coe_one]⟩
  obtain ⟨i,w,h⟩ := shape_all g.property
  rcases h with ⟨a,_⟩|⟨a,z⟩
  · rw [diagFinite f (Or.inl a),T_zero] at a
    exact ne (Subtype.ext (unipotent a f))
  · rw [diagFinite f (Or.inr a),T_zero] at a
    have h2 : (g.val^2).a.val = 1 := by rw [sq,mul_a,Units.val_mul,a,neg_mul_neg,one_mul]
    have id := unipotent h2 f.pow
    have hz := congrArg Block.z id
    rw [sq,mul_z,one_z] at hz
    have hz' : 2 • (g.val.z + B g.val.x g.val.y) = 0 := by
      rw [two_nsmul,add_add_add_comm,hz]
    have h' := two_nsmul_eq_zero.mp hz'
    apply bImpossible g.val.x (-g.val.y) w
    rw [bNeg,← z]
    exact (eq_neg_of_add_eq_zero_left h').symm

end Kourovka1035.Block
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035.Action

open scoped commutatorElement

theorem embedding : ∃ f : R →+* ℂ, Function.Injective f := by
  have ne : {x : ℂ | IsAlgebraic ℤ x} ≠ Set.univ := by
    intro h
    exact not_countable_complex (h ▸ Algebraic.countable ℤ ℂ)
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp ne
  have ht : Transcendental ℤ x := hx
  let u := Units.mk0 x ht.ne_zero
  let f := LaurentPolynomial.eval₂ (algebraMap ℤ ℂ) u
  refine ⟨f,(injective_iff_map_eq_zero f).mpr ?_⟩
  intro a ha
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow a
  have e : f (Polynomial.toLaurent p) = 0 := by rw [hp,map_mul,ha,zero_mul]
  have h : Polynomial.aeval x p = 0 := by
    unfold f at e
    rw [LaurentPolynomial.eval₂_toLaurent] at e
    exact e
  have ep : p = 0 := by_contra (fun hne => ht ⟨p,hne,h⟩)
  apply (LaurentPolynomial.isUnit_T n).mul_right_cancel
  rw [← hp,ep,map_zero,zero_mul]

abbrev Space := W ℂ × V ℂ × ℂ
variable (f : R →+* ℂ)

def vec (x : V R) : V ℂ := (f x.1,f x.2.1,f x.2.2)
def cen (z : W R) : W ℂ := (f z.1,f z.2.1,f z.2.2.1,f z.2.2.2)

@[simp] theorem vec0 : vec f 0 = 0 := by ext <;> simp [vec]
@[simp] theorem cen0 : cen f 0 = 0 := by ext <;> simp [cen]
@[simp] theorem vecAdd (x y : V R) : vec f (x+y) = vec f x + vec f y := by
  ext <;> simp [vec]
@[simp] theorem cenAdd (x y : W R) : cen f (x+y) = cen f x + cen f y := by
  ext <;> simp [cen]
@[simp] theorem vecSmul (a : R) (x : V R) : vec f (a • x) = f a • vec f x := by
  ext <;> simp [vec]
@[simp] theorem cenB (x y : V R) : cen f (B x y) = B (vec f x) (vec f y) := by
  simp [cen,vec,B]

/-- Action of the three-by-three block matrix on a column of sizes 4,3,1. -/
def rep (g : Block) : Module.End ℂ Space where
  toFun p := (p.1 + (B (vec f g.x) p.2.1 + B (vec f g.x) p.2.1) + p.2.2 • cen f g.z,
    f g.a.val • p.2.1 + p.2.2 • vec f g.y, p.2.2)
  map_add' p q := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      simp only [Prod.fst_add,Prod.snd_add,bRight,smul_add,add_smul] <;> ac_rfl
  map_smul' a p := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      simp only [Prod.smul_fst,Prod.smul_snd,bScale',smul_add,smul_eq_mul,smul_smul,
        RingHom.id_apply]
    rw [mul_comm _ a]

theorem rep_one : rep f 1 = 1 := by
  apply LinearMap.ext
  intro p
  simp [rep]

theorem rep_mul (g h : Block) : rep f (g*h) = rep f g * rep f h := by
  apply LinearMap.ext
  rintro ⟨u,v,r⟩
  rw [Module.End.mul_apply]
  simp only [rep,LinearMap.coe_mk,AddHom.coe_mk,Block.mul_x,Block.mul_y,Block.mul_z,
    Block.mul_a,Units.val_mul,map_mul,vecAdd,vecSmul,cenAdd,cenB,bLeft,bRight,
    bScale,bScale',smul_add,smul_smul]
  rw [mul_comm r (f _)]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> abel

def act : Block →* Module.End ℂ Space := ⟨⟨rep f,rep_one f⟩,rep_mul f⟩

theorem faithful (hf : Function.Injective f) : Function.Injective (rep f) := by
  intro g h e
  have h1 := DFunLike.congr_fun e ((0,0,1) : Space)
  have h2 := DFunLike.congr_fun e ((0,e₀ 1,0) : Space)
  simp [rep,vec,cen,Prod.ext_iff,hf.eq_iff] at h1
  simp [rep,vec,cen,e₀,B,Prod.ext_iff] at h2
  have double (a b : R) (eq : f a+f a = f b+f b) : a = b := by
    apply hf
    exact mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num) (by rw [two_mul,two_mul,eq])
  apply Block.ext
  · exact Units.ext (hf h2.2)
  · exact Prod.ext (double _ _ h2.1.1) (Prod.ext (double _ _ h2.1.2.1) (double _ _ h2.1.2.2))
  · simp only [Prod.ext_iff]; exact h1.2
  · simp only [Prod.ext_iff]; exact h1.1

end Kourovka1035.Action
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035.Image

open scoped commutatorElement
open Block hiding x y z

def x (v : V R) : Γ := ⟨X v,xMem v⟩
def y (v : V R) : Γ := ⟨Y v,yMem v⟩
def d : Γ := ⟨D,dMem⟩
def s : Γ := ⟨S,sMem⟩
def central (a b : V R) : Γ := ⟨Z (B a b),zMemB a b⟩
def z (a : R) : Γ := ⟨Z (last a),lastMem a⟩

theorem central_eq (a b : V R) : ⁅x a,y b⁆ = central a b := Subtype.ext (cross a b)

theorem central_comm (a b : V R) (g : Γ) : Commute (central a b) g :=
  show central a b * g = g * central a b from Subtype.ext (Z_comm (B a b) g.val).eq

theorem x_add (a b : V R) : x (a+b) = x a * x b := Subtype.ext (X_add a b)
theorem y_add (a b : V R) : y (a+b) = y a * y b := Subtype.ext (Y_add a b)
theorem x_zero : x 0 = 1 := rfl
theorem y_zero : y 0 = 1 := rfl
theorem x_shift (a : V R) : x (t • a) = d * x a * d⁻¹ := Subtype.ext (shift_X a)

theorem last_eq (a b : R) : ⁅x (e₁ a),y (e₁ b)⁆ = z (a*b) := by
  rw [central_eq]
  exact Subtype.ext (congrArg Z (bLast a b))

/-- The element in the negative coset corresponding to u,v and a central correction. -/
def twist (u v a : R) : Γ := y (-(1,u,v)) * s * x (1,u,v) * z (-a)

theorem twist_diag (u v a : R) : (twist u v a).val.a.val = -1 := by
  simp [twist,x,y,z,s,X,Y,Z,S]

theorem twist_square {u v a b : R} (h : t - Binary.norm u v = 2*a + b) :
    (twist u v a)^2 = z b := by
  have hz : c + (last (-a)+last (-a)) - B (1,u,v) (1,u,v) = last b := by
    rw [bNorm]
    simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,c,last]
    simp
    linear_combination h
  apply Subtype.ext
  rw [sq,Subgroup.coe_mul]
  apply Block.ext
  · simp [twist,x,y,z,s,X,Y,Z,S]
  · simp [twist,x,y,z,s,X,Y,Z,S]
  · simp [twist,x,y,z,s,X,Y,Z,S]
  · simp only [mul_z,twist,Subgroup.coe_mul,x,y,z,s,X,Y,Z,S,mul_x,mul_y,mul_a,
      b1,Units.val_one,Units.val_neg,one_mul,mul_one,
      smul_zero,one_smul,zero_add,add_zero,bNeg]
    rw [← hz]
    abel

variable {H : Type} [Group H] [IsMulTorsionFree H] (ρ : Γ →* H)

theorem getTwist {n : ℕ} (ι : H →* Lin n Qbar) (inj : Function.Injective ι) :
    ∃ u v a, ρ (twist u v a) = 1 := by
  let f (p : Polynomial ℤ) := ρ (x (e₁ p.toLaurent))
  have hf (p q : Polynomial ℤ) : f (p+q) = f p * f q := by
    unfold f
    rw [map_add,show e₁ (p.toLaurent+q.toLaurent) =
      e₁ p.toLaurent + e₁ q.toLaurent by ext <;> simp [e₁],x_add,map_mul]
  have h0 : f 0 = 1 := by
    unfold f
    rw [map_zero,show e₁ (0:R) = 0 by rfl,x_zero,map_one]
  have hs (p : Polynomial ℤ) : f (Polynomial.X*p) = ρ d * f p * (ρ d)⁻¹ := by
    unfold f
    rw [map_mul,Polynomial.toLaurent_X,show e₁ (LaurentPolynomial.T 1*p.toLaurent) =
      t • e₁ p.toLaurent by ext <;> simp [e₁,t],x_shift,map_mul,map_mul,map_inv]
  obtain ⟨p,np,ep⟩ := Orbit.matrixRelation (fun p => ι (f p)) (ι (ρ d))
    (by rw [h0,map_one]) (fun p q => by simp only [hf,map_mul])
    (fun p => by simp only [hs,map_mul,map_inv])
  obtain ⟨q,hq,eq⟩ := Binary.primitive f hf np (inj (ep.trans (map_one ι).symm))
  obtain ⟨u,v,a,b,he⟩ := Binary.localNorm q hq
  refine ⟨u,v,a,sq_eq_one.mp ?_⟩
  rw [← map_pow,twist_square he,← last_eq,map_commutatorElement]
  change ⁅f q,_⁆ = 1
  rw [eq]
  simp

end Kourovka1035.Image
end
end

/-!
# Only the diagonal shift can survive
-/

@[expose] public section
noncomputable section
namespace Kourovka1035.Image

open scoped commutatorElement
open Block hiding x y z

theorem xx (g : Γ) (hg : g.val.a.val = -1) (a : V R) :
    x a * g * x a = central a g.val.y * g := by
  apply Subtype.ext
  apply Block.ext <;> simp [x,central,X,Z,hg,add_comm]

theorem yy (g : Γ) (hg : g.val.a.val = -1) (a : V R) :
    y a * g * y a = central g.val.x a * g := by
  apply Subtype.ext
  apply Block.ext <;> simp [y,central,Y,Z,hg,add_comm,add_assoc]

variable {H : Type} [Group H] [IsMulTorsionFree H] (ρ : Γ →* H)

theorem killXY (g : Γ) (hg : g.val.a.val = -1) (h : ρ g = 1) :
    (∀ a, ρ (x a) = 1) ∧ (∀ b, ρ (y b) = 1) := by
  have ex (a : V R) : ρ (x a)^2 = ρ (central a g.val.y) := by
    simpa only [map_mul,h,mul_one,sq] using congrArg ρ (xx g hg a)
  have ey (a : V R) : ρ (y a)^2 = ρ (central g.val.x a) := by
    simpa only [map_mul,h,mul_one,sq] using congrArg ρ (yy g hg a)
  have ec (a b : V R) : ρ (central a b) = 1 := by
    apply sq_eq_one.mp
    have comm : Commute (ρ (x a)) ⁅ρ (x a),ρ (y b)⁆ := by
      rw [← map_commutatorElement,central_eq]
      exact ((central_comm a b (x a)).map ρ).symm
    rw [← central_eq,map_commutatorElement,comm.commutatorElement_pow_left,ex]
    exact ((central_comm a g.val.y (y b)).map ρ).commutator_eq
  exact ⟨fun a => sq_eq_one.mp ((ex a).trans (ec _ _)),
    fun a => sq_eq_one.mp ((ey a).trans (ec _ _))⟩

theorem trivialSeeds {n : ℕ} (ι : H →* Lin n Qbar) (inj : Function.Injective ι) :
    (∀ a, ρ (x a) = 1) ∧ (∀ b, ρ (y b) = 1) ∧ ρ s = 1 := by
  obtain ⟨u,v,a,h⟩ := getTwist ρ ι inj
  obtain ⟨hx,hy⟩ := killXY ρ _ (twist_diag u v a) h
  have hz : ρ (z (-a)) = 1 := by
    have e := last_eq (-a) 1
    rw [mul_one] at e
    rw [← e,map_commutatorElement,hx]
    simp
  refine ⟨hx,hy,?_⟩
  simpa only [twist,map_mul,hy,hx,hz,one_mul,mul_one] using h

theorem powers {n : ℕ} (ι : H →* Lin n Qbar) (inj : Function.Injective ι) :
    ∀ g : Γ, ρ g ∈ Subgroup.zpowers (ρ d) := by
  obtain ⟨hx,hy,hs⟩ := trivialSeeds ρ ι inj
  let L := Subgroup.zpowers (ρ d)
  rintro ⟨g,hg⟩
  change g ∈ Subgroup.closure seeds at hg
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    simp only [seeds,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Subgroup.mem_zpowers _
    · change ρ s ∈ L
      rw [hs]; exact L.one_mem
    · change ρ (x (e₀ 1)) ∈ L
      rw [hx]; exact L.one_mem
    · change ρ (x (e₁ 1)) ∈ L
      rw [hx]; exact L.one_mem
    · change ρ (x (e₂ 1)) ∈ L
      rw [hx]; exact L.one_mem
    · change ρ (y (e₀ 1)) ∈ L
      rw [hy]; exact L.one_mem
    · change ρ (y (e₁ 1)) ∈ L
      rw [hy]; exact L.one_mem
    · change ρ (y (e₂ 1)) ∈ L
      rw [hy]; exact L.one_mem
  | one =>
    change ρ 1 ∈ L
    rw [map_one]; exact L.one_mem
  | mul a b ha hb ia ib =>
    change ρ (⟨a,ha⟩ * ⟨b,hb⟩) ∈ L
    rw [map_mul]; exact L.mul_mem ia ib
  | inv a ha ia =>
    change ρ ((⟨a,ha⟩ : Γ)⁻¹) ∈ L
    rw [map_inv]; exact L.inv_mem ia

/-- Every element of the range is a power of the diagonal shift. -/
theorem inRange {n : ℕ} (φ : Γ →* Lin n Qbar)
    (ht : IsMulTorsionFree φ.range) :
    φ (central (e₀ 1) (e₀ 1)) = 1 ∧ ∀ g, ∃ k : ℤ, φ d ^ k = φ g := by
  have := ht
  obtain ⟨hx,_,_⟩ := trivialSeeds φ.rangeRestrict φ.range.subtype φ.range.subtype_injective
  constructor
  · have h : φ (x (e₀ 1)) = 1 := congrArg Subtype.val (hx (e₀ 1))
    rw [← central_eq,map_commutatorElement,h]
    simp
  · intro g
    have h := powers φ.rangeRestrict φ.range.subtype φ.range.subtype_injective g
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨k,congrArg Subtype.val hk⟩

end Kourovka1035.Image
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035.Action

open scoped commutatorElement

/-- Restore the original units in the first four coordinates. -/
def pack : (Fin 8 → ℂ) ≃ₗ[ℂ] Space where
  toFun v := ((2*v 0,2*v 1,2*v 2,2*v 3),(v 4,v 5,v 6),v 7)
  invFun p := ![p.1.1/2,p.1.2.1/2,p.1.2.2.1/2,p.1.2.2.2/2,p.2.1.1,
    p.2.1.2.1,p.2.1.2.2,p.2.2]
  left_inv v := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨⟨a,b,c,d⟩,⟨e,f,g⟩,h⟩
    simp
    exact ⟨by ring,by ring,by ring,by ring⟩
  map_add' v w := by simp [mul_add]
  map_smul' a v := by simp [mul_left_comm]

def changeBasis : LinearMap.GeneralLinearGroup ℂ Space ≃* Lin 8 ℂ :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv pack.symm).trans
    Matrix.GeneralLinearGroup.toLin.symm

def matrix (f : R →+* ℂ) : Block →* Lin 8 ℂ :=
  changeBasis.toMonoidHom.comp (act f).toHomUnits

theorem injective {f : R →+* ℂ} (hf : Function.Injective f) :
    Function.Injective (matrix f) := by
  intro g h e
  have he := changeBasis.injective e
  exact faithful f hf (congrArg Units.val he)

def fixed : Block.Γ := Image.central (e₀ 1) (e₀ 1)

theorem coeff (f : R →+* ℂ) :
    (matrix f fixed.val).val = 1 + Matrix.single 0 7 1 := by
  apply Matrix.mulVec_injective
  funext v
  have e : (matrix f fixed.val).val.mulVec v = pack.symm (rep f fixed.val (pack v)) := by
    change (Matrix.GeneralLinearGroup.toLin (matrix f fixed.val)).val v = _
    unfold matrix changeBasis
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.trans_apply,
      MulEquiv.apply_symm_apply]
    rfl
  rw [e,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec]
  apply pack.injective
  rw [LinearEquiv.apply_symm_apply]
  simp [rep,fixed,Image.central,Block.Z,e₀,pack,vec,cen,B,Prod.ext_iff]
  ring

end Kourovka1035.Action
end
end

@[expose] public section
noncomputable section
namespace Kourovka1035.Action

open scoped commutatorElement

/-- Transfer the abstract image statement along the faithful matrix action. -/
theorem transport
    (h : ∀ {n : ℕ} (φ : Block.Γ →* Lin n Qbar),
      IsMulTorsionFree φ.range → φ fixed = 1 ∧ ∀ a, ∃ k : ℤ, φ Image.d ^ k = φ a) :
    ∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 8) ℂ)) (g : G),
      Group.FG G ∧ IsMulTorsionFree G ∧ g ≠ 1 ∧ g ∈ Subgroup.center G ∧
      g.val.val = 1 + Matrix.single 0 7 1 ∧
      ∀ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) (AlgebraicClosure ℚ)),
        IsMulTorsionFree ρ.range → ρ g = 1 ∧ IsCyclic ρ.range := by
  obtain ⟨f,hf⟩ := embedding
  let G := Block.Γ.map (matrix f)
  let e : Block.Γ ≃* G := Block.Γ.equivMapOfInjective (matrix f) (injective hf)
  have fg := Block.fg
  have tf := Block.torsionFree
  have ec : (e fixed).val.val = 1 + Matrix.single 0 7 1 := coeff f
  refine ⟨G,e fixed,Group.fg_of_surjective (f := e.toMonoidHom) e.surjective,
    Function.Injective.isMulTorsionFree e.symm.toMonoidHom e.symm.injective,?_,?_,ec,?_⟩
  · intro he
    rw [he,G.coe_one,Units.val_one] at ec
    have ht := congrArg (fun m : Matrix (Fin 8) (Fin 8) ℂ => m 0 7) ec
    simp [Matrix.single_apply_same] at ht
  · apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨a,rfl⟩ := e.surjective g
    exact ((Image.central_comm (e₀ 1) (e₀ 1) a).map e).symm.eq
  · intro n ρ hρ
    let φ := ρ.comp e.toMonoidHom
    have eq : φ.range = ρ.range := by
      apply Subgroup.ext
      intro b
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨e a,rfl⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨z,rfl⟩ := e.surjective a
        exact ⟨z,rfl⟩
    have ht : IsMulTorsionFree φ.range := by rwa [eq]
    obtain ⟨he,hp⟩ := h φ ht
    refine ⟨he,⟨⟨ρ.rangeRestrict (e Image.d),?_⟩⟩⟩
    rintro ⟨b,a,rfl⟩
    obtain ⟨z,rfl⟩ := e.surjective a
    obtain ⟨k,hk⟩ := hp z
    exact ⟨k,Subtype.ext hk⟩

end Kourovka1035.Action
end
end

@[expose] public section
namespace Kourovka1035

/-- A finitely generated torsion-free complex linear group in dimension
eight with a fixed nontrivial central element killed by every homomorphism
to an algebraic matrix group with torsion-free image. -/
theorem answer :
    ∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 8) ℂ)) (g : G),
      Group.FG G ∧ IsMulTorsionFree G ∧ g ≠ 1 ∧ g ∈ Subgroup.center G ∧
      g.val.val = 1 + Matrix.single 0 7 1 ∧
      ∀ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) (AlgebraicClosure ℚ)),
        IsMulTorsionFree ρ.range → ρ g = 1 ∧ IsCyclic ρ.range :=
  Action.transport (fun φ h => Image.inRange φ h)

end Kourovka1035
end
