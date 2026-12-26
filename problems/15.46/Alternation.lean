module
public import Mathlib

@[expose] public section

/-! Opposite transvections with polynomial parameters. We allow an arbitrary
central kernel, so that the same argument also handles the projective test. -/

namespace CarpetPair

open Polynomial Matrix.SpecialLinearGroup

variable {k F : Type} [Field k] [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {i j : ι}

/-- A reduced word, indexed by its leading direction (either for the empty word). -/
inductive Alt (h : i ≠ j) (U L : AddSubgroup F) : Bool → Matrix.SpecialLinearGroup ι F → Prop
  | nil (b : Bool) : Alt h U L b 1
  | up {a : F} {g} : a ∈ U → a ≠ 0 → Alt h U L false g →
      Alt h U L true (transvection h a * g)
  | down {a : F} {g} : a ∈ L → a ≠ 0 → Alt h U L true g →
      Alt h U L false (transvection h.symm a * g)

variable {h : i ≠ j} {U L : AddSubgroup F} {g : Matrix.SpecialLinearGroup ι F} {b : Bool}

lemma prepend_up {a : F} (ha : a ∈ U) (hw : Alt h U L false g) :
    ∃ c, Alt h U L c (transvection h a * g) := by
  by_cases hz : a = 0
  · rw [hz, transvection_coeff_zero, one_mul]
    exact ⟨false, hw⟩
  · exact ⟨true, .up ha hz hw⟩

lemma prepend_down {a : F} (ha : a ∈ L) (hw : Alt h U L true g) :
    ∃ c, Alt h U L c (transvection h.symm a * g) := by
  by_cases hz : a = 0
  · rw [hz, transvection_coeff_zero, one_mul]
    exact ⟨true, hw⟩
  · exact ⟨false, .down ha hz hw⟩

lemma Alt.left_up (hw : Alt h U L b g) {a : F} (ha : a ∈ U) :
    ∃ c, Alt h U L c (transvection h a * g) := by
  cases hw with
  | nil => exact prepend_up ha (.nil false)
  | up hd _ hv =>
    rw [← mul_assoc, ← transvection_add]
    exact prepend_up (U.add_mem ha hd) hv
  | down hd hn hv => exact prepend_up ha (.down hd hn hv)

lemma Alt.left_down (hw : Alt h U L b g) {a : F} (ha : a ∈ L) :
    ∃ c, Alt h U L c (transvection h.symm a * g) := by
  cases hw with
  | nil => exact prepend_down ha (.nil true)
  | down hd _ hv =>
    rw [← mul_assoc, ← transvection_add]
    exact prepend_down (L.add_mem ha hd) hv
  | up hd hn hv => exact prepend_down ha (.up hd hn hv)

lemma reduce_word (hg : g ∈ Subgroup.closure
    (transvection h '' (U : Set F) ∪ transvection h.symm '' (L : Set F))) :
    ∃ b, Alt h U L b g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨true, .nil true⟩
  | mul_left _ hx _ _ ih =>
    obtain ⟨_, hw⟩ := ih
    rcases hx with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact hw.left_up ha
    · exact hw.left_down ha
  | inv_mul_cancel _ hx _ _ ih =>
    obtain ⟨_, hw⟩ := ih
    rcases hx with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> rw [transvection_inv]
    · exact hw.left_up (U.neg_mem ha)
    · exact hw.left_down (L.neg_mem ha)

variable (φ : k[X] →+* F)

/-- The two degree regions for a column. Degree of zero is minus infinity. -/
def High (u v : F) : Prop :=
  ∃ p q : k[X], φ p = u ∧ φ q = v ∧ p ≠ 0 ∧ q.degree ≤ p.degree

def Low (u v : F) : Prop :=
  ∃ p q : k[X], φ p = u ∧ φ q = v ∧ q ≠ 0 ∧ p.degree < q.degree

lemma high_start : High φ 1 0 :=
  ⟨1, 0, map_one φ, map_zero φ, one_ne_zero, by simp⟩

lemma low_start : Low φ 0 1 :=
  ⟨0, 1, map_zero φ, map_one φ, one_ne_zero, by simp⟩

lemma up_step {u v : F} {a : k[X]} (ha : a ≠ 0) (hw : Low φ u v) :
    High φ (u + φ a * v) v := by
  obtain ⟨p, q, rfl, rfl, hq, hpq⟩ := hw
  have hdeg : q.degree ≤ (a * q).degree := by
    rw [degree_mul]
    exact le_add_of_nonneg_left (zero_le_degree_iff.mpr ha)
  have he := degree_add_eq_right_of_degree_lt (hpq.trans_le hdeg)
  refine ⟨p + a * q, q, by simp, rfl, ?_, he.symm ▸ hdeg⟩
  exact zero_le_degree_iff.mp (he.symm ▸ (zero_le_degree_iff.mpr hq).trans hdeg)

lemma down_step {u v : F} {a : k[X]} (ha : a ≠ 0) (hc : a.coeff 0 = 0)
    (hw : High φ u v) : Low φ u (v + φ a * u) := by
  obtain ⟨p, q, rfl, rfl, hp, hqp⟩ := hw
  have hpos : 0 < a.degree := degree_pos_of_root (a := 0) ha (by
    simpa [IsRoot, coeff_zero_eq_eval_zero] using hc)
  have hdeg : p.degree < (a * p).degree := by
    rw [degree_mul]
    simpa only [zero_add] using WithBot.add_lt_add_right (degree_ne_bot.mpr hp) hpos
  have he := degree_add_eq_right_of_degree_lt (hqp.trans_lt hdeg)
  refine ⟨p, q + a * p, rfl, by simp, ?_, he.symm ▸ hdeg⟩
  exact zero_le_degree_iff.mp (he.symm ▸ (zero_le_degree_iff.mpr hp).trans hdeg.le)

lemma up_entries (h : i ≠ j) (t : F) (g : Matrix.SpecialLinearGroup ι F) (r : ι) :
    (transvection h t * g) i r = g i r + t * g j r ∧
    (transvection h t * g) j r = g j r :=
  ⟨Matrix.transvection_mul_apply_same i j r t _,
    Matrix.transvection_mul_apply_of_ne i j j r h.symm t _⟩

lemma one_entries (h : i ≠ j) :
    (1 : Matrix.SpecialLinearGroup ι F) i i = 1 ∧ (1 : Matrix.SpecialLinearGroup ι F) i j = 0 :=
  ⟨Matrix.one_apply_eq i, Matrix.one_apply_ne h⟩

variable (hu : ∀ u ∈ U, ∃ p, φ p = u)
  (hl : ∀ v ∈ L, ∃ q, q.coeff 0 = 0 ∧ φ q = v)

include hu hl in
lemma Alt.columns (hw : Alt h U L b g) : g = 1 ∨
    ∀ r, r = i ∨ r = j → (if b then High φ else Low φ) (g i r) (g j r) := by
  induction hw with
  | nil => exact Or.inl rfl
  | @up a m ha hn _ ih =>
    obtain ⟨p, rfl⟩ := hu a ha
    have hp : p ≠ 0 := fun e => hn (by rw [e, map_zero])
    right
    intro r hr
    rw [(up_entries h _ m r).1, (up_entries h _ m r).2]
    change High φ _ _
    rcases ih with rfl | ih
    · rcases hr with rfl | rfl
      · rw [(one_entries h).1, (one_entries h.symm).2, mul_zero, add_zero]
        exact high_start φ
      · rw [(one_entries h).2, (one_entries h.symm).1]
        exact up_step φ hp (low_start φ)
    · exact up_step φ hp (ih r hr)
  | @down a m ha hn _ ih =>
    obtain ⟨p, hc, rfl⟩ := hl a ha
    have hp : p ≠ 0 := fun e => hn (by rw [e, map_zero])
    right
    intro r hr
    rw [(up_entries h.symm _ m r).2, (up_entries h.symm _ m r).1]
    change Low φ _ _
    rcases ih with rfl | ih
    · rcases hr with rfl | rfl
      · rw [(one_entries h).1, (one_entries h.symm).2]
        exact down_step φ hp hc (high_start φ)
      · rw [(one_entries h).2, (one_entries h.symm).1, mul_zero, add_zero]
        exact low_start φ
    · exact down_step φ hp hc (ih r hr)

variable (hinj : Function.Injective φ)

include hu hl hinj in
lemma Alt.down_zero (hw : Alt h U L false g) (hz : g j i = 0) : g = 1 := by
  rcases hw.columns φ hu hl with e | hc
  · exact e
  · obtain ⟨_, q, _, hq, hn, _⟩ : Low φ (g i i) (g j i) := hc i (Or.inl rfl)
    exact (hn (hinj (hq.trans (hz.trans (map_zero φ).symm)))).elim

include hu hl hinj in
lemma Alt.up_zero (hw : Alt h U L true g) (hz : g i j = 0) : g = 1 := by
  rcases hw.columns φ hu hl with e | hc
  · exact e
  · obtain ⟨p, _, hp, _, hn, _⟩ : High φ (g i j) (g j j) := hc j (Or.inr rfl)
    exact (hn (hinj (hp.trans (hz.trans (map_zero φ).symm)))).elim

include hu hl hinj in
theorem rigidity (hg : g ∈ Subgroup.closure
    (transvection h '' (U : Set F) ∪ transvection h.symm '' (L : Set F))) :
    (g j i = 0 → ∃ a ∈ U, transvection h a = g) ∧
    (g i j = 0 → ∃ a ∈ L, transvection h.symm a = g) := by
  obtain ⟨b, hw⟩ := reduce_word hg
  constructor
  · intro hz
    cases b with
    | false =>
      rw [hw.down_zero φ hu hl hinj hz]
      exact ⟨0, U.zero_mem, transvection_coeff_zero h⟩
    | true =>
      cases hw with
      | nil => exact ⟨0, U.zero_mem, transvection_coeff_zero h⟩
      | @up a m ha _ hv =>
        rw [(up_entries h a m i).2] at hz
        rw [hv.down_zero φ hu hl hinj hz, mul_one]
        exact ⟨a, ha, rfl⟩
  · intro hz
    cases b with
    | true =>
      rw [hw.up_zero φ hu hl hinj hz]
      exact ⟨0, L.zero_mem, transvection_coeff_zero h.symm⟩
    | false =>
      cases hw with
      | nil => exact ⟨0, L.zero_mem, transvection_coeff_zero h.symm⟩
      | @down a m ha _ hv =>
        rw [(up_entries h.symm a m j).2] at hz
        rw [hv.up_zero φ hu hl hinj hz, mul_one]
        exact ⟨a, ha, rfl⟩

variable {H : Type} [Group H] (π : Matrix.SpecialLinearGroup ι F →* H)
    (hπ : π.ker ≤ Subgroup.center _)

/- Central ambiguity cannot affect this test: the opposite entry must
vanish in a lift, and distinct parameters cannot become identified. -/
include hπ in
lemma lift_parameter {t : F} (he : π g = π (transvection h t))
    (hr : g j i = 0 → ∃ a ∈ U, transvection h a = g) : t ∈ U := by
  have hz : (transvection h t)⁻¹ * g ∈ Subgroup.center _ := by
    apply hπ
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [transvection_inv] at hz
  have hv : g j i = 0 := by
    obtain ⟨c, _, hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
    rw [← (up_entries h (-t) g i).2]
    rw [← hc]
    simp [Matrix.scalar_apply, h.symm]
  obtain ⟨a, ha, rfl⟩ := hr hv
  rw [← transvection_add, transvection_mem_center_iff, neg_add_eq_zero] at hz
  exact hz.symm ▸ ha

include hu hl hinj hπ in
theorem test (h : i ≠ j) :
    let P := Subgroup.closure
      ((π ∘ transvection h) '' (U : Set F) ∪ (π ∘ transvection h.symm) '' (L : Set F))
    ∀ t : F, (π (transvection h t) ∈ P ↔ t ∈ U) ∧
      (π (transvection h.symm t) ∈ P ↔ t ∈ L) := by
  intro P t
  have lift {z : H} (hz : z ∈ P) : ∃ g ∈ Subgroup.closure
      (transvection h '' (U : Set F) ∪ transvection h.symm '' (L : Set F)), π g = z := by
    rw [← Subgroup.mem_map, MonoidHom.map_closure, Set.image_union, ← Set.image_comp,
      ← Set.image_comp]
    exact hz
  constructor <;> constructor
  · intro ht
    obtain ⟨g, hg, he⟩ := lift ht
    exact lift_parameter π hπ he (rigidity φ hu hl hinj hg).1
  · intro ht
    exact Subgroup.subset_closure (Or.inl ⟨t, ht, rfl⟩)
  · intro ht
    obtain ⟨g, hg, he⟩ := lift ht
    exact lift_parameter π hπ he (rigidity φ hu hl hinj hg).2
  · intro ht
    exact Subgroup.subset_closure (Or.inr ⟨t, ht, rfl⟩)

end CarpetPair
