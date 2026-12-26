module
public import Pivot
public import Dilation
public import Hyper
public import Count
public import Levels
public import Avoid
public import Match
public import Split
public import Regular
public import Select
public import Words
public import Join
public import Align
public import Lift
public import Orbit
public import Reduce
public import Quad
public import Frames
public import Twos
public import Boxes
public import Keys
public import Four2
public import Four3
public import Transport
public import Normal
public import Small
public import Answer
public import Kourovka1621

@[expose] public section

open scoped Pointwise

universe u

theorem kourovka_16_21_restatement {F : Type u} [Field F] {n : ℕ} (hn : 2 < n)
    (α β : Matrix.SpecialLinearGroup (Fin n) F)
    (hα : α ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F))
    (hβ : β ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) :
    β.val ∈ {A : Matrix (Fin n) (Fin n) F | IsConj α.val A} ^ n := by
  exact kourovka_16_21 hn α β hα hβ

theorem kourovka_16_21_joint_witness :
    ∃ F : Type u, ∃ _inst : Field F, ∃ n : ℕ, ∃ _hn : 2 < n,
    ∃ α : Matrix.SpecialLinearGroup (Fin n) F, ∃ β : Matrix.SpecialLinearGroup (Fin n) F,
    ∃ _hα : α ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F),
    ∃ _hβ : β ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F), True := by
  have hij : (0 : Fin 3) ≠ 1 := by decide
  let A := Matrix.SpecialLinearGroup.transvection hij (1 : ULift.{u} ℚ)
  have h : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) (ULift.{u} ℚ)) :=
    fun he => one_ne_zero ((Matrix.SpecialLinearGroup.transvection_mem_center_iff hij _).mp he)
  exact ⟨ULift.{u} ℚ, inferInstance, 3, by decide, A, A, h, h, trivial⟩
