module
public import FreeStage
public import Power

/-!
At a stage with n+1 ordinary labels and a finite set A of special labels,
the special letter y maps to the idempotent part of its basis element c.
A spare ordinary letter at slot(y) maps to the missing factor in c.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace Kourovka1559
universe u

structure Index (Y : Type u) where
  n : ℕ
  A : Finset Y

namespace Index
variable {Y : Type u} (i : Index Y)

abbrev Label := Fin (i.n + 1) ⊕ ↥i.A

def rank := Fintype.card i.Label

theorem rank_eq : i.rank = (i.n + 1) + i.A.card := by
  simp [rank, Label]

theorem rank_pos : 0 < i.rank := by rw [i.rank_eq]; omega

def stage : Stage i.Label := Stage.make _

abbrev D := i.stage.D

def c (y : i.A) : i.D := i.stage.b (.inr y)

def slot (y : i.A) : ℕ := i.n + 1 + (Fintype.equivFin i.A y).val

theorem slot_inj : Function.Injective i.slot := by
  intro y z h
  exact (Fintype.equivFin i.A).injective (Fin.ext (Nat.add_left_cancel h))

theorem slot_low (y : i.A) : i.n + 1 ≤ i.slot y := Nat.le_add_right _ _

theorem slot_high (y : i.A) : i.slot y < i.rank := by
  rw [i.rank_eq, ← Fintype.card_coe i.A]
  exact Nat.add_lt_add_left (Fintype.equivFin i.A y).isLt _

def pay (y : i.A) : i.D := (part (i.c y))⁻¹ * i.c y

def ordinary (k : ℕ) : i.D :=
  if h : k < i.n + 1 then i.stage.b (.inl ⟨k, h⟩)
  else Function.extend i.slot i.pay (fun _ => 1) k

def special (y : Y) : i.D := by
  classical
  exact if h : y ∈ i.A then part (i.c ⟨y,h⟩) else 1

theorem ordinary_base (k : Fin (i.n+1)) :
    i.ordinary k.val = i.stage.b (.inl k) := dite_eq_left k.isLt

theorem ordinary_slot (y : i.A) : i.ordinary (i.slot y) = i.pay y := by
  unfold ordinary
  rw [dite_eq_right (not_lt_of_ge (i.slot_low y)), i.slot_inj.extend_apply]

theorem ordinary_high {k : ℕ} (hk : i.rank ≤ k) : i.ordinary k = 1 := by
  have h : i.n + 1 ≤ k := le_trans (by rw [i.rank_eq]; exact Nat.le_add_right _ _) hk
  unfold ordinary
  rw [dite_eq_right (not_lt_of_ge h)]
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact (i.slot_high y).not_ge hk

theorem special_mem (y : i.A) : i.special y.val = part (i.c y) := dite_eq_left y.property

theorem special_out {y : Y} (hy : y ∉ i.A) : i.special y = 1 := dite_eq_right hy

theorem special_fixed (y : Y) : part (i.special y) = i.special y := by
  by_cases h : y ∈ i.A
  · rw [i.special_mem ⟨y, h⟩, part_idem]
  · rw [i.special_out h, part_one]

theorem recovered (y : i.A) : i.special y.val * i.ordinary (i.slot y) = i.c y := by
  rw [i.special_mem, i.ordinary_slot, pay, mul_inv_cancel_left]

/-- The larger stage uses an initial segment containing even the spare
letters of the smaller stage. -/
def Covers (j : Index Y) : Prop := j.rank ≤ i.n + 1 ∧ j.A ⊆ i.A

theorem refineTwo (j : Index Y) : ∃ k : Index Y, k.Covers i ∧ k.Covers j := by
  classical
  refine ⟨⟨max i.rank j.rank, i.A ∪ j.A⟩, ⟨?_, Finset.subset_union_left⟩,
    ⟨?_, Finset.subset_union_right⟩⟩
  · exact (le_max_left _ _).trans (Nat.le_succ _)
  · exact (le_max_right _ _).trans (Nat.le_succ _)

theorem factor {j : Index Y} (h : i.Covers j) :
    ∃ e : i.D →ₜ* j.D, (∀ k, e (i.ordinary k) = j.ordinary k) ∧
      ∀ y, e (i.special y) = j.special y := by
  let a : i.Label → j.D := Sum.elim (fun k => j.ordinary k.val) (fun y => j.special y.val)
  obtain ⟨e, he⟩ := i.stage.extend j.D a
  have ec (y : i.A) : e (i.c y) = j.special y.val := he (.inr y)
  have ed (y : i.A) : e (part (i.c y)) = j.special y.val := by
    rw [map_part, ec, j.special_fixed]
  refine ⟨e, ?_, ?_⟩
  · intro k
    by_cases hk : k < i.n + 1
    · rw [i.ordinary_base ⟨k,hk⟩]
      exact he (.inl ⟨k,hk⟩)
    rw [j.ordinary_high (h.1.trans (le_of_not_gt hk))]
    by_cases hw : ∃ y, i.slot y = k
    · obtain ⟨y, rfl⟩ := hw
      rw [i.ordinary_slot, pay, map_mul, map_inv, ed, ec, inv_mul_cancel]
    · rw [ordinary, dite_eq_right hk, Function.extend_apply' _ _ _ hw, map_one]
  · intro y
    by_cases hy : y ∈ i.A
    · rw [i.special_mem ⟨y,hy⟩]
      exact ed ⟨y,hy⟩
    · rw [i.special_out hy, map_one, j.special_out (fun hj => hy (h.2 hj))]

end Index
end Kourovka1559
