module

public import Kourovka2028

/-!
# Restatement of Kourovka Notebook 20.28

The statement uses only Lean and Mathlib types, with explicit quantifiers
for all central extensions and for all possible direct factors.
-/

@[expose] public section

open scoped MatrixGroups

universe u v

theorem kourovka_20_28_restatement :
    let L := ↥(alternatingGroup (Fin 5))
    let H := SL(2, ZMod 5)
    let X := Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)
    let ι : H →* X := Matrix.SpecialLinearGroup.toGL
    let sizes (P : Type) [Group P] := Set.range (fun a : P => Nat.card {b // IsConj a b})
    (Finite L ∧ Nat.card L = 60 ∧ IsSimpleGroup L ∧ (∃ a b : L, a * b ≠ b * a) ∧
    Finite H ∧ Nat.card H = 120 ∧ commutator H = ⊤ ∧
     ∃ π : H →* L, Function.Surjective π ∧ π.ker = Subgroup.center H ∧
      Nat.card π.ker = 2 ∧
      ∀ (E : Type u) [Group E] (p : E →* L), Function.Surjective p → p.ker ≤ Subgroup.center E →
        ∃! g : H →* E, p.comp g = π) ∧
    ∃ t : X, t.val = Matrix.scalar (Fin 2) (2 : ZMod 5) ∧ t.val.det = -1 ∧
      let G := ι.range ⊔ Subgroup.zpowers t
      Finite G ∧ Nat.card G = 240 ∧
      sizes H = ({1,12,20,30} : Set ℕ) ∧ sizes G = sizes H ∧
      ∀ (A : Type v) [CommGroup A], ¬ Nonempty (G ≃* H × A) :=
  Kourovka2028.counterexample.{u,v}

end
