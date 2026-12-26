module

public import Kourovka1292

/-!
# Restatement of Kourovka Notebook 12.92

All the expressions in the type below are built from Lean and Mathlib.
The local functions expand the generic polynomial and its signed coefficients.
The main theorem is a conjunction without any leading hypotheses.
-/

@[expose] public section

universe u v w

theorem kourovka_12_92_restatement :
    (∀ (K : Type u) [Field K] [CharP K 2],
      let F (I : Type v) := FractionRing (MvPolynomial I K)
      let right {I : Type v} [Fintype I] {G : Type w} [Group G] (b : I ≃ G) :=
        minpoly (F I)
          (∑ i : I, algebraMap (MvPolynomial I K) (F I) (MvPolynomial.X i) •
            MonoidAlgebra.of (F I) G (b i))
      let left (G : Type v) [Fintype G] [Group G] :=
        minpoly (F G)
          (∑ g : G, algebraMap (MvPolynomial G K) (F G) (MvPolynomial.X g) •
            MonoidAlgebra.of (F G) G g)
      let coeff {I : Type v} (p : Polynomial (F I)) (i : ℕ) :=
        if i ≤ p.natDegree then (-1) ^ i * p.coeff (p.natDegree - i) else 0
      let agrees {G : Type v} [Fintype G] [Group G] {H : Type w} [Group H]
          (f : G ≃ H) (i : ℕ) := coeff (left G) i = coeff (right f) i
      let preserves {G : Type v} [Group G] {H : Type w} [Group H] (f : G ≃ H) :=
        ∀ a b : G, f (a * b) = f a * f b
      (∀ (I : Type v) [Fintype I] (G : Type w) [Group G] (b : I ≃ G),
        Odd (Fintype.card I) →
        (∀ i : ℕ, ∃ p : MvPolynomial I K,
          algebraMap (MvPolynomial I K) (F I) p = coeff (right b) i) ∧
        (Fintype.card I = 1 → (right b).natDegree = 1) ∧
        (Fintype.card I = 3 → (right b).natDegree = 3) ∧
        (5 ≤ Fintype.card I → 4 < (right b).natDegree)) ∧
      (∀ (G : Type v) [Fintype G] [Group G] (H : Type w) [Group H] (f : G ≃ H),
        Odd (Fintype.card G) →
        (preserves f → left G = right f) ∧
        (Fintype.card G ≤ 3 → Nonempty (G ≃* H)) ∧
        (Fintype.card G = 3 → agrees f 1 → preserves f) ∧
        (5 ≤ Fintype.card G → agrees f 4 →
          (preserves f ∨ (∀ a b : G, f (a * b) = f b * f a)) ∧ Nonempty (G ≃* H))) ∧
      IsLeast {d : ℕ |
        ∀ (G : Type v) [Fintype G] [Group G] (H : Type w) [Group H] (f : G ≃ H),
          Odd (Fintype.card G) →
          (∀ i : ℕ, 0 < i → i ≤ d → i < (left G).natDegree →
            i < (right f).natDegree → agrees f i) → Nonempty (G ≃* H)} 4) ∧
    (let A := Multiplicative (ZMod 1093 × ZMod 1093)
     let B := Multiplicative (ZMod (1093 ^ 2))
     Fintype.card A = 1093 ^ 2 ∧
     Fintype.card B = 1093 ^ 2 ∧
     (¬ Nonempty (A ≃* B)) ∧
     ∃ f : A ≃ B, ∀ (K : Type u) [Field K] [CharP K 2],
       let F (I : Type) := FractionRing (MvPolynomial I K)
       let poly {I : Type} [Fintype I] {G : Type} [Group G] (b : I ≃ G) :=
         minpoly (F I)
           (∑ i : I, algebraMap (MvPolynomial I K) (F I) (MvPolynomial.X i) •
             MonoidAlgebra.of (F I) G (b i))
       let coeff (p : Polynomial (F A)) (i : ℕ) :=
         if i ≤ p.natDegree then (-1) ^ i * p.coeff (p.natDegree - i) else 0
       let agrees (i : ℕ) := coeff (poly (Equiv.refl A)) i = coeff (poly f) i
       (poly (Equiv.refl A)).natDegree = 1093 ^ 2 ∧
       (poly (Equiv.refl B)).natDegree = 1093 ^ 2 ∧
       (poly f).natDegree = 1093 ^ 2 ∧ agrees 1 ∧ agrees 2 ∧ agrees 3) :=
  Kourovka1292.fourth_coefficient.{u,v,w}
