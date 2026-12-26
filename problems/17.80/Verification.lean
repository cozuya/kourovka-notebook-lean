module
public import Mathlib
public import Contours
public import Diagrams
public import Curvature
public import Criterion
public import LinkCheck
public import Wheel
public import Kourovka1780

@[expose] public section

/- Each recursion returns a word and the history of preceding words.
Starting at a, the first component takes n commutators with b; starting
at b, it takes m with a. Keeping the history makes Nat.rec here
definitionally the structural recursion in the presentation.

Inlining the lets exposes the conjunction and the two relators in the
type. Explicit expansion in the proof works even at variable n and m;
the resulting proof term is the main theorem itself. -/
theorem restatement : ∀ (n m : ℕ) (_hn : 3 ≤ n) (_hm : 3 ≤ m),
    let +zeta a := FreeGroup.of false
    let +zeta b := FreeGroup.of true
    let +zeta history := Nat.rec (motive := fun _ => Type) PUnit (fun _ T => FreeGroup Bool ×' T)
    let +zeta words := fun i => FreeGroup Bool ×' history i
    let +zeta u := (Nat.rec (motive := words) ⟨a, PUnit.unit⟩
      (fun _ p => ⟨p.1⁻¹ * b⁻¹ * p.1 * b, p⟩) n).1
    let +zeta v := (Nat.rec (motive := words) ⟨b, PUnit.unit⟩
      (fun _ p => ⟨p.1⁻¹ * a⁻¹ * p.1 * a, p⟩) m).1
    let +zeta R : Set (FreeGroup Bool) := {u * a⁻¹, v * b⁻¹}
    let +zeta x : PresentedGroup R := PresentedGroup.of false
    let +zeta y : PresentedGroup R := PresentedGroup.of true
    (¬ IsOfFinOrder (x⁻¹ * y⁻¹ * x * y)) ∧ Infinite (PresentedGroup R) :=
  let +zeta h := Kourovka1780.commutator_infinite_order_and_group_infinite
  by
    delta Kourovka1780.commWord Kourovka1780.x Kourovka1780.y Kourovka1780.M
      Kourovka1780.relators Kourovka1780.engel at h
    exact h

theorem joint_witness : ∃ n : ℕ, ∃ m : ℕ, ∃ _hn : 3 ≤ n, ∃ _hm : 3 ≤ m, True :=
  ⟨3, 3, Nat.le_refl 3, Nat.le_refl 3, trivial⟩
