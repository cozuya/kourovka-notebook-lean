module
public import Mathlib
public import Kourovka1118

@[expose] public section

/-!
Kourovka Notebook 11.18. The first component of a word and its history takes
one commutator at each step. The history makes the recursion on a variable
index unfold exactly as in the approved presentation.
-/

namespace Kourovka1118.Verification

/-- Express the two relators using only Lean and Mathlib definitions. -/
theorem restatement : ∀ (a b : ℕ) (_ha : 0 < a) (_hb : 0 < b),
    let +zeta x := FreeGroup.of (0 : Fin 2)
    let +zeta y := FreeGroup.of (1 : Fin 2)
    let +zeta history := Nat.rec (motive := fun _ => Type) PUnit
      (fun _ T => FreeGroup (Fin 2) ×' T)
    let +zeta words := fun i => FreeGroup (Fin 2) ×' history i
    let +zeta u := (Nat.rec (motive := words) ⟨x, PUnit.unit⟩
      (fun _ p => ⟨p.1⁻¹ * y⁻¹ * p.1 * y, p⟩) a).1
    let +zeta v := (Nat.rec (motive := words) ⟨y, PUnit.unit⟩
      (fun _ p => ⟨p.1⁻¹ * x⁻¹ * p.1 * x, p⟩) b).1
    let +zeta R : Set (FreeGroup (Fin 2)) := {x⁻¹ * u, y⁻¹ * v}
    (Finite (PresentedGroup R) ↔ (min a b = 1 ∨ (a = 2 ∧ b = 2))) ∧
      ((min a b = 1 ∨ (a = 2 ∧ b = 2)) → Subsingleton (PresentedGroup R)) :=
  let +zeta h := Kourovka1118.finite_iff_and_trivial
  by
    delta Kourovka1118.rels Kourovka1118.genX Kourovka1118.genY
      Kourovka1118.engel Kourovka1118.kcomm at h
    exact h

/-- Joint witness: the hypotheses of the main theorem are satisfiable. -/
theorem witness : ∃ a : ℕ, ∃ b : ℕ, ∃ _ha : 0 < a, ∃ _hb : 0 < b, True :=
  ⟨1, 1, Nat.one_pos, Nat.one_pos, trivial⟩

end Kourovka1118.Verification
