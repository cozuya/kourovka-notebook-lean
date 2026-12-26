module
public import Ranks

/-! The equality examples, including the empty product. -/
public section
namespace Kourovka1614
open QuaternionGroup

abbrev QPower (n : ℕ) := Fin n → QuaternionGroup 2

theorem quaternion_two (x : QuaternionGroup 2) :
    x ^ 2 = 1 ↔ x = a 0 ∨ x = a 2 := by
  cases x with
  | a i =>
    simp only [sq, a_mul_a, one_def, a.injEq]
    exact (show ∀ j : ZMod (2 * 2), j + j = 0 ↔ j = 0 ∨ j = 2 by decide) i
  | xa i =>
    simp only [xa_sq, one_def, a.injEq, reduceCtorEq]
    decide

theorem quaternion_center (x : QuaternionGroup 2) :
    x ∈ Subgroup.center (QuaternionGroup 2) ↔ x ^ 2 = 1 := by
  rw [Subgroup.mem_center_iff, quaternion_two]
  constructor
  · intro h
    cases x with
    | a i =>
      have e := h (xa 0)
      rw [xa_mul_a, a_mul_xa, xa.injEq] at e
      simp only [a.injEq]
      exact (show ∀ j : ZMod (2 * 2), 0 + j = 0 - j → j = 0 ∨ j = 2 by decide) i e
    | xa i =>
      have e := h (a 1)
      rw [a_mul_xa, xa_mul_a, xa.injEq] at e
      exact False.elim ((show ∀ j : ZMod (2 * 2), j - 1 ≠ j + 1 by decide) i e)
  · rintro (rfl|rfl) y
    · rw [a_zero, mul_one, one_mul]
    · cases y with
      | a j => rw [a_mul_a, a_mul_a, add_comm]
      | xa j => rw [xa_mul_a, a_mul_xa, sub_eq_add_neg, show -(2 : ZMod (2 * 2)) = 2 by decide]

theorem quaternion_is_square {x : QuaternionGroup 2} (hx : x ^ 2 = 1) :
    ∃ y, y ^ 2 = x := by
  rcases (quaternion_two x).mp hx with rfl|rfl
  · exact ⟨1, by simp⟩
  · exact ⟨xa 0, by rw [xa_sq]; norm_num⟩

theorem quaternion_four (x : QuaternionGroup 2) : (x ^ 2) ^ 2 = 1 := by
  rw [← pow_mul, show 2 * 2 = Monoid.exponent (QuaternionGroup 2) by rw [exponent]; decide]
  exact Monoid.pow_exponent_eq_one x

theorem quaternion_center_card : Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 := by
  have h : (Subgroup.center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {a 0, a 2} := by
    ext x
    exact (quaternion_center x).trans (quaternion_two x)
  change Nat.card ↥(Subgroup.center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = 2
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair]
  intro he
  exact (show (0 : ZMod (2 * 2)) ≠ 2 by decide) (a.inj he)

theorem qpower_center {n : ℕ} (x : QPower n) :
    x ∈ Subgroup.center (QPower n) ↔ ∀ i, x i ∈ Subgroup.center (QuaternionGroup 2) := by
  simp only [QPower, Subgroup.center_pi, Subgroup.mem_pi, Set.mem_univ, forall_const]

theorem qpower_center_card (n : ℕ) : Nat.card (Subgroup.center (QPower n)) = 2 ^ n := by
  let e : Subgroup.center (QPower n) ≃ (Fin n → Subgroup.center (QuaternionGroup 2)) :=
    { toFun := fun x i ↦ ⟨x.val i, (qpower_center _).mp x.property i⟩
      invFun := fun f ↦ ⟨fun i ↦ f i, (qpower_center _).mpr fun i ↦ (f i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fun, quaternion_center_card, Nat.card_fin]

theorem qpower_center_two {n : ℕ} (x : QPower n) : x ∈ Subgroup.center (QPower n) ↔ x ^ 2 = 1 := by
  simp only [qpower_center, quaternion_center, funext_iff, Pi.pow_apply, Pi.one_apply]

theorem qpower_center_rank (n : ℕ) : Group.rank (Subgroup.center (QPower n)) = n := by
  apply Nat.pow_right_injective (show 2 ≤ 2 from le_rfl)
  dsimp only
  rw [← qpower_center_card n]
  exact (card_two fun x : Subgroup.center (QPower n) ↦
    Subtype.ext ((qpower_center_two x.val).mp x.property)).symm

theorem qpower_card (n : ℕ) : Nat.card (QPower n) = 2 ^ (3 * n) := by
  unfold QPower
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, QuaternionGroup.card, pow_mul]
  rfl

theorem qpower_squares (n : ℕ) :
    Subgroup.normalClosure (Set.range fun g : QPower n ↦ g ^ 2) = Subgroup.center (QPower n) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    exact (qpower_center _).mpr fun i ↦ (quaternion_center _).mpr (quaternion_four (x i))
  · intro x hx
    have h (i : Fin n) := quaternion_is_square ((quaternion_center _).mp ((qpower_center x).mp hx i))
    choose y hy using h
    apply Subgroup.subset_normalClosure
    exact ⟨y, funext hy⟩

theorem qpower_index (n : ℕ) : (Subgroup.center (QPower n)).index = 2 ^ (2 * n) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (Subgroup.center (QPower n)) from Nat.card_pos)
  rw [Subgroup.index_mul_card, qpower_center_card, qpower_card, ← pow_add]
  congr 1
  omega

end Kourovka1614
