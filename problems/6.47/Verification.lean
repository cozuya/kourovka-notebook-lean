module
public import Alternating
public import Kourovka647

public section

namespace Verification

universe u

theorem restatement
    (hStorozhev :
      ∃ (d n k : ℕ) (invFirst : Bool),
        let X := FreeGroup.of true
        let Y := FreeGroup.of false
        let bracket (s t : FreeGroup Bool) :=
          if invFirst then s⁻¹ * t⁻¹ * s * t else s * t * s⁻¹ * t⁻¹
        let c := bracket X Y
        let v₀ := (X ^ d * Y ^ d) ^ d * X ^ d
        let v₁ := bracket (v₀ ^ d) (X ^ d)
        let v₂ := bracket (v₁ ^ d) (X ^ d)
        let v₃ := bracket (v₂ ^ d) (X ^ d)
        let block (t : FreeGroup Bool) (m : ℕ) :=
          (c * t ^ (m + 1)) * (c * t ^ (m + 2)) * (c * t ^ (m + 3)) *
          (c⁻¹ * t ^ (m + 4)) * (c * t ^ (m + 5)) * (c * t ^ (m + 6)) *
          (c⁻¹ * t ^ (m + 7)) * (c⁻¹ * t ^ (m + 8)) * (c⁻¹ * t ^ (m + 9)) *
          (c⁻¹ * t ^ (m + 10))
        let word (t : FreeGroup Bool) :=
          (c * t ^ n) * ((List.range k).map (fun j => block t (n + 10 * j))).prod
        let U (t : FreeGroup Bool) :=
          Subgroup.closure {z : FreeGroup ℕ | ∃ x y : FreeGroup ℕ,
            FreeGroup.lift (fun i : Bool => if i then x else y) (word t) = z}
        U v₂ ⊓ U v₃ ≤ ⁅(⊤ : Subgroup (FreeGroup ℕ)), U v₂ ⊔ U v₃⁆) :
    let a := FreeGroup.of true
    let b := FreeGroup.of false
    let c := a * b * a⁻¹ * b⁻¹
    let C := ⁅(⊤ : Subgroup (FreeGroup Bool)), commutator (FreeGroup Bool)⁆
    let W (w : FreeGroup Bool) :=
      Subgroup.closure {z : FreeGroup Bool | ∃ x y : FreeGroup Bool,
        FreeGroup.lift (fun i : Bool => if i then x else y) w = z}
    let pair (s t : FreeGroup Bool) :=
      c⁻¹ * s ∈ C ∧ c⁻¹ * t ∈ C ∧ W s ⊓ W t ≤ C
    (∃ w₁ w₂ : FreeGroup Bool, pair w₁ w₂) ∧
    ∀ w₁ w₂ : FreeGroup Bool, pair w₁ w₂ →
      ∃ (G : Type u) (original changed : Group G),
        letI : Group G := original
        let v := a * b * w₁⁻¹
        let oldEval (w : FreeGroup Bool) (x y : G) :=
          @FreeGroup.lift Bool G original (fun i => if i then x else y) w
        let newEval (w : FreeGroup Bool) (x y : G) :=
          @FreeGroup.lift Bool G changed (fun i => if i then x else y) w
        ∃ p : FreeGroup Bool →* G,
          let A := p a
          let B := p b
          let z := oldEval w₁ A B
          Function.Surjective p ∧
          p.ker = W w₂ ⊔ (W w₁ ⊓ C) ∧
          Subgroup.closure ({A, B} : Set G) = ⊤ ∧
          z ∈ Subgroup.center G ∧ orderOf z = 0 ∧
          changed.one = (1 : G) ∧
          (∀ x : G, changed.inv x = x⁻¹) ∧
          (∀ (x : G) (m : ℤ), changed.zpow m x = x ^ m) ∧
          (∀ x y : G, changed.mul x y = oldEval v x y) ∧
          (∀ x y : G, newEval v x y = x * y) ∧
          (∀ x y : G, oldEval w₂ x y = 1) ∧
          newEval w₂ A B = z ^ (-2 : ℤ) ∧
          newEval w₂ A B ≠ changed.one ∧
          ∃ q : G →* Multiplicative (ℤ × ℤ),
            Multiplicative.toAdd (q A) = (1, 0) ∧
            Multiplicative.toAdd (q B) = (0, 1) ∧
            ∀ x y : G,
              let X := Multiplicative.toAdd (q x)
              let Y := Multiplicative.toAdd (q y)
              let D := X.1 * Y.2 - X.2 * Y.1
              oldEval w₁ x y = z ^ D ∧
              newEval w₁ x y = z ^ (-D) ∧
              newEval w₂ x y = z ^ (-2 * D) := by
  exact Kourovka647.counterexample.{u} hStorozhev

/- There is just one leading binder and it is exactly the citation premise. -/
theorem jointWitness :
    (∃ _h : (
      ∃ (d n k : ℕ) (invFirst : Bool),
        let X := FreeGroup.of true
        let Y := FreeGroup.of false
        let bracket (s t : FreeGroup Bool) :=
          if invFirst then s⁻¹ * t⁻¹ * s * t else s * t * s⁻¹ * t⁻¹
        let c := bracket X Y
        let v₀ := (X ^ d * Y ^ d) ^ d * X ^ d
        let v₁ := bracket (v₀ ^ d) (X ^ d)
        let v₂ := bracket (v₁ ^ d) (X ^ d)
        let v₃ := bracket (v₂ ^ d) (X ^ d)
        let block (t : FreeGroup Bool) (m : ℕ) :=
          (c * t ^ (m + 1)) * (c * t ^ (m + 2)) * (c * t ^ (m + 3)) *
          (c⁻¹ * t ^ (m + 4)) * (c * t ^ (m + 5)) * (c * t ^ (m + 6)) *
          (c⁻¹ * t ^ (m + 7)) * (c⁻¹ * t ^ (m + 8)) * (c⁻¹ * t ^ (m + 9)) *
          (c⁻¹ * t ^ (m + 10))
        let word (t : FreeGroup Bool) :=
          (c * t ^ n) * ((List.range k).map (fun j => block t (n + 10 * j))).prod
        let U (t : FreeGroup Bool) :=
          Subgroup.closure {z : FreeGroup ℕ | ∃ x y : FreeGroup ℕ,
            FreeGroup.lift (fun i : Bool => if i then x else y) (word t) = z}
        U v₂ ⊓ U v₃ ≤ ⁅(⊤ : Subgroup (FreeGroup ℕ)), U v₂ ⊔ U v₃⁆), True) →
    ∃ _h : (
      ∃ (d n k : ℕ) (invFirst : Bool),
        let X := FreeGroup.of true
        let Y := FreeGroup.of false
        let bracket (s t : FreeGroup Bool) :=
          if invFirst then s⁻¹ * t⁻¹ * s * t else s * t * s⁻¹ * t⁻¹
        let c := bracket X Y
        let v₀ := (X ^ d * Y ^ d) ^ d * X ^ d
        let v₁ := bracket (v₀ ^ d) (X ^ d)
        let v₂ := bracket (v₁ ^ d) (X ^ d)
        let v₃ := bracket (v₂ ^ d) (X ^ d)
        let block (t : FreeGroup Bool) (m : ℕ) :=
          (c * t ^ (m + 1)) * (c * t ^ (m + 2)) * (c * t ^ (m + 3)) *
          (c⁻¹ * t ^ (m + 4)) * (c * t ^ (m + 5)) * (c * t ^ (m + 6)) *
          (c⁻¹ * t ^ (m + 7)) * (c⁻¹ * t ^ (m + 8)) * (c⁻¹ * t ^ (m + 9)) *
          (c⁻¹ * t ^ (m + 10))
        let word (t : FreeGroup Bool) :=
          (c * t ^ n) * ((List.range k).map (fun j => block t (n + 10 * j))).prod
        let U (t : FreeGroup Bool) :=
          Subgroup.closure {z : FreeGroup ℕ | ∃ x y : FreeGroup ℕ,
            FreeGroup.lift (fun i : Bool => if i then x else y) (word t) = z}
        U v₂ ⊓ U v₃ ≤ ⁅(⊤ : Subgroup (FreeGroup ℕ)), U v₂ ⊔ U v₃⁆), True := by
  exact fun h => h

end Verification
