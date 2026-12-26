module
public import Mathlib
public import Alternation
public import CarpetBlocks
public import Kourovka1546

@[expose] public section

/-- The coefficient carpet in the rational function field passes every
opposite-pair test, but its full group enlarges the first root parameter set. -/
theorem kourovka1546_restatement :
    let F := RatFunc (ZMod 3)
    let inc := algebraMap (Polynomial (ZMod 3)) F
    let z := inc Polynomial.X
    let B : Fin 3 → Fin 3 → AddSubgroup F := fun i j =>
      (Polynomial.lcoeff (ZMod 3) (if i = 0 ∧ j = 1 then 1 else 0)).toAddMonoidHom.ker.map
        inc.toAddMonoidHom
    let S : F → Matrix.SpecialLinearGroup (Fin 3) F :=
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 3) ≠ 1)
    let U : F → Matrix.SpecialLinearGroup (Fin 2) F :=
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
    let L : F → Matrix.SpecialLinearGroup (Fin 2) F :=
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0)
    let π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
    let D : Subgroup (Matrix.SpecialLinearGroup (Fin 3) F) :=
      Subgroup.closure {g | ∃ (i j : Fin 3) (h : i ≠ j) (t : F),
        t ∈ B i j ∧ g = Matrix.SpecialLinearGroup.transvection h t}
    (Subfield.closure ({z} : Set F) : Set F).Infinite ∧
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F) = ⊥ ∧
    (∀ i j : Fin 3, i ≠ j → B i j ≠ ⊥) ∧
    (∀ i k j : Fin 3, i ≠ k → k ≠ j → i ≠ j →
      ∀ u ∈ B i k, ∀ v ∈ B k j, u * v ∈ B i j) ∧
    (∀ (i j : Fin 3) (h : i ≠ j),
      let u : F → Matrix.SpecialLinearGroup (Fin 3) F := Matrix.SpecialLinearGroup.transvection h
      let l : F → Matrix.SpecialLinearGroup (Fin 3) F := Matrix.SpecialLinearGroup.transvection h.symm
      let P := Subgroup.closure (u '' (B i j : Set F) ∪ l '' (B j i : Set F))
      let Q := Subgroup.closure (U '' (B i j : Set F) ∪ L '' (B j i : Set F))
      let W := Subgroup.closure ((π ∘ U) '' (B i j : Set F) ∪ (π ∘ L) '' (B j i : Set F))
      (∀ t : F, (u t ∈ P ↔ t ∈ B i j) ∧ (l t ∈ P ↔ t ∈ B j i)) ∧
      (∀ t : F, (U t ∈ Q ↔ t ∈ B i j) ∧ (L t ∈ Q ↔ t ∈ B j i)) ∧
      (∀ t : F, (π (U t) ∈ W ↔ t ∈ B i j) ∧ (π (L t) ∈ W ↔ t ∈ B j i))) ∧
    (∀ t : F, S t ∈ D ↔ t ∈ Set.range inc) ∧
    S (2 * z) ∈ D ∧
    S (2 * z) ∉ S '' (B 0 1 : Set F) :=
  Kourovka1546.counterexample
