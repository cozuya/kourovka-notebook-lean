module
public import Mathlib
public import Kourovka1787

public section

open Filter
open scoped Pointwise Topology

noncomputable section

namespace Verification

-- List.brecOn spells out the recursion on the word: at a false bit use low,
-- at a true bit recurse on the tail with the next state in Fin 3.
theorem restatement :
    let flip : List Bool → List Bool := fun w =>
      List.casesOn (motive := fun _ => List Bool) w [] (fun x v => (!x) :: v)
    let flipInv : Function.Involutive flip := fun w =>
      List.casesOn (motive := fun u => flip (flip u) = u) w rfl fun x v =>
        Bool.casesOn (motive := fun b => flip (flip (b :: v)) = b :: v) x rfl rfl
    let low := fun (t : Fin 3) (v : List Bool) => if t = 2 then v else flip v
    let lowInv : ∀ t, Function.Involutive (low t) := fun t v =>
      Decidable.byCases (p := t = 2)
        (fun h => (show low t (low t v) = low t v from ite_eq_left h).trans (ite_eq_left h))
        (fun h => (show low t (low t v) = flip (low t v) from ite_eq_right h).trans
          ((congrArg flip (show low t v = flip v from ite_eq_right h)).trans (flipInv v)))
    let act : Fin 3 → List Bool → List Bool := fun k w =>
      List.brecOn (motive := fun _ => Fin 3 → List Bool) w
        (fun v prev t =>
          (List.casesOn (motive := fun u =>
              List.below (motive := fun _ => Fin 3 → List Bool) u → List Bool) v
            (fun _ => [])
            (fun x xs => Bool.casesOn (motive := fun bit =>
                List.below (motive := fun _ => Fin 3 → List Bool) (bit :: xs) → List Bool) x
              (fun _ => false :: low t xs)
              (fun recs => true :: recs.1 (t + 1)))) prev) k
    let actInv : ∀ k, Function.Involutive (act k) := fun k w =>
      List.rec (motive := fun u => ∀ t, act t (act t u) = u) (fun _ => rfl)
        (fun x v ih t => Bool.casesOn (motive := fun b => act t (act t (b :: v)) = b :: v) x
          (congrArg (List.cons false) (lowInv t v))
          (congrArg (List.cons true) (ih (t + 1)))) w k
    let flipPerm : Equiv.Perm (List Bool) := ⟨flip, flip, flipInv, flipInv⟩
    let actPerm : Fin 3 → Equiv.Perm (List Bool) := fun k =>
      ⟨act k, act k, actInv k, actInv k⟩
    let treeLetters : Set (Equiv.Perm (List Bool)) := {flipPerm, actPerm 0, actPerm 1, actPerm 2}
    let permute : ↥(alternatingGroup (Fin 5)) →*
        MulAut (Fin 5 → Equiv.Perm (List Bool)) := {
      toFun := fun σ => {
        toFun := fun f i => f (σ.val.symm i)
        invFun := fun f i => f (σ.val i)
        left_inv := fun f => funext fun i => congrArg f (σ.val.symm_apply_apply i)
        right_inv := fun f => funext fun i => congrArg f (σ.val.apply_symm_apply i)
        map_mul' := fun _ _ => rfl }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    let ambient := SemidirectProduct (Fin 5 → Equiv.Perm (List Bool))
      ↥(alternatingGroup (Fin 5)) permute
    let generators : Set ambient := {w |
      (∃ σ : ↥(alternatingGroup (Fin 5)), σ ≠ 1 ∧ w = ⟨1, σ⟩) ∨
      (∃ i j : Fin 5, i ≠ j ∧ ∃ s ∈ treeLetters,
        w = ⟨fun k => if k = i then s else if k = j then s⁻¹ else 1, 1⟩)}
    let evaluate : FreeGroup ↥generators →* ambient := FreeGroup.lift Subtype.val
    let quotient := FreeGroup ↥generators ⧸
      ⁅(⊤ : Subgroup (FreeGroup ↥generators)), evaluate.ker⁆
    let H := ↥(commutator quotient)
    Group.FG H ∧ commutator H = ⊤ ∧
    (∃ L : Set H, (L.Finite ∧ (∀ x ∈ L, x⁻¹ ∈ L) ∧ Subgroup.closure L = ⊤) ∧
      (∀ d : ℕ, Tendsto (fun n : ℕ =>
        (((insert (1 : H) L) ^ n).ncard : ℝ) / (n : ℝ) ^ d) atTop atTop) ∧
      Tendsto (fun n : ℕ => Real.log (((insert (1 : H) L) ^ n).ncard : ℝ) / (n : ℝ))
        atTop (𝓝 0)) ∧
    Subsingleton (groupHomology (Rep.trivial ℤ H ℤ) 2) := by
  refine Eq.mp ?_ Kourovka1787.solution
  rfl'

end Verification
