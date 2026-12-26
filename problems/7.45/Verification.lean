module
public import Roots
public import Pivot
public import Field
public import Blocks
public import Rigid
public import Elementary
public import Scalars
public import Baum
public import Tri
public import Mixed
public import Fp
public import Diag
public import Local
public import Action
public import Frame
public import Presented
public import Reduction
public import RF
public import Large
public import Embedding
public import Kourovka.Problem745

@[expose] public section

universe u

theorem verification :
    let A := Polynomial (ZMod 3)
    let R := Localization.Away ((Polynomial.X : A) * (1 + Polynomial.X))
    let t : R := algebraMap A R Polynomial.X
    let P := Fin 4 → Multiplicative ℤ
    ∃ (V : Type) (_ : Group V) (c : V ≃ R × R × R) (a b : Rˣ)
      (τ : P →* MulAut V) (ρ : P →* MulAut (Fin 5 → V)),
    let D := SemidirectProduct (Fin 5 → V) P ρ
    let E := ↥(Subgroup.closure {g : (Matrix (Fin 5) (Fin 5) (MonoidAlgebra (GaloisField 2 2) V))ˣ |
      ∃ i j : Fin 5, i ≠ j ∧ ∃ x : MonoidAlgebra (GaloisField 2 2) V,
        g.val = 1 + Matrix.single i j x})
    ∃ σ : D →* MulAut E,
      (∀ x y : V, c (x * y) = ((c x).1 + (c y).1, (c x).2.1 + (c y).2.1,
        (c x).2.2 + (c y).2.2 + (c x).1 * (c y).2.1)) ∧
      (a : R) = t ∧ (b : R) = 1 + t ∧
      (∀ (p : P) (v : V),
        let l : Rˣ := a ^ (p 0).toAdd * b ^ (p 1).toAdd
        let r : Rˣ := a ^ (p 2).toAdd * b ^ (p 3).toAdd
        c (τ p v) = ((l : R) * (c v).1, (r : R) * (c v).2.1, (l : R) * (r : R) * (c v).2.2)) ∧
      (∀ (p : P) (z : Fin 5 → V) (i : Fin 5), ρ p z i = τ p (z i)) ∧
      (∀ (d : D) (g : E) (i j : Fin 5) (v : V),
        ((σ d g).val.val i j).coeff (d.left i * τ d.right v * (d.left j)⁻¹) =
          (g.val.val i j).coeff v) ∧
      (let G := SemidirectProduct E D σ
       (∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))),
          rels.Finite ∧ Nonempty (PresentedGroup rels ≃* G)) ∧
       (∀ g : G, g ≠ 1 → ∃ (F : Type) (_ : Group F) (q : G →* F),
          Finite F ∧ Function.Surjective q ∧ q g ≠ 1) ∧
       (∀ m : ℕ, 1 ≤ m → ∃ f : Equiv.Perm (Fin (5 * 3 ^ m)) →* G, Function.Injective f) ∧
       (∀ (H : Type u) [Group H], Finite H → ∃ f : H →* G, Function.Injective f) ∧
       (∀ (n r : ℕ) (ws : Fin r → FreeGroup (Fin n)) (w : FreeGroup (Fin n)),
          (∀ f : FreeGroup (Fin n) →* G, (∀ i, f (ws i) = 1) → f w = 1) ↔
          ∀ (H : Type u) [Group H], Finite H →
            ∀ f : FreeGroup (Fin n) →* H, (∀ i, f (ws i) = 1) → f w = 1)) :=
  Kourovka745.kourovka_7_45.{u}
