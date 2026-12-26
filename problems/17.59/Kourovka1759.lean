module
public import Mathlib
public import Splitting

@[expose] public section

namespace Kourovka1759

/-- For 0 ≤ r < m, this parametrizes the class of r modulo m by its integer coordinate k. -/
def kappa (r m k : ℤ) : ℤ := r + m * k

/-- A class transposition in Kourovka 17.57 exchanges equal coordinates in two
disjoint classes with normalized representatives and fixes every other integer. -/
def IsClassTransposition (τ : Equiv.Perm ℤ) : Prop :=
  ∃ r m s n : ℤ, 0 ≤ r ∧ r < m ∧ 0 ≤ s ∧ s < n ∧
    Disjoint (Set.range (kappa r m)) (Set.range (kappa s n)) ∧
    (∀ k : ℤ, τ (kappa r m k) = kappa s n k) ∧
    (∀ k : ℤ, τ (kappa s n k) = kappa r m k) ∧
    ∀ z : ℤ, z ∉ Set.range (kappa r m) → z ∉ Set.range (kappa s n) → τ z = z

def CT : Subgroup (Equiv.Perm ℤ) :=
  Subgroup.closure {τ : Equiv.Perm ℤ | IsClassTransposition τ}

/-- The affine formula on each class is written with its nonzero denominator cleared. -/
def IsRcwa (g : Equiv.Perm ℤ) : Prop :=
  ∃ m : ℤ, 0 < m ∧
    ∀ r : ℤ, 0 ≤ r → r < m →
      ∃ a b c : ℤ, c ≠ 0 ∧
        ∀ k : ℤ, c * g (kappa r m k) = a * kappa r m k + b

theorem CT_eq_T : CT = T := by
  unfold CT T
  apply congrArg Subgroup.closure
  ext t
  change IsClassTransposition t ↔ ∃ A B, Switch t A B
  constructor
  · rintro ⟨r, m, s, n, hr, hr', hs, hs', hd, hf, hb, hz⟩
    exact ⟨⟨r, m, hr, hr'⟩, ⟨s, n, hs, hs'⟩, hd, hf, hb, hz⟩
  · rintro ⟨A, B, h⟩
    exact ⟨A.r, A.m, B.r, B.m, A.lo, A.hi, B.lo, B.hi, h.sep, h.fwd, h.rev, h.fixed⟩

theorem stabilizes_iff (g : Equiv.Perm ℤ) :
    g '' Set.Ici (0 : ℤ) = Set.Ici 0 ↔ ∀ z, 0 ≤ g z ↔ 0 ≤ z := by
  constructor
  · intro he z
    constructor
    · intro hz
      have h : g z ∈ g '' Set.Ici (0 : ℤ) := by rw [he]; exact hz
      obtain ⟨x, hx, heq⟩ := h
      exact g.injective heq ▸ hx
    · intro hz
      have h : g z ∈ g '' Set.Ici (0 : ℤ) := ⟨z, hz, rfl⟩
      rw [he] at h
      exact h
  · intro h
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).mpr hx
    · intro hz
      obtain ⟨x, rfl⟩ := g.surjective z
      exact ⟨x, (h x).mp hz, rfl⟩

theorem Regular.rcwa_stabilizer {g : Equiv.Perm ℤ} (hg : Regular g) :
    IsRcwa g ∧ g '' Set.Ici (0 : ℤ) = Set.Ici 0 := by
  obtain ⟨d, hd, h⟩ := hg
  constructor
  · refine ⟨d, hd, fun r hr hr' => ?_⟩
    let i : Digit d := ⟨r, hr, hr'⟩
    obtain ⟨Y, hy⟩ := h i
    refine ⟨Y.m, d * Y.r - Y.m * r, d, hd.ne', fun k => ?_⟩
    change d * g ((Cell.col d i).run k) = Y.m * (r + d * k) + _
    rw [hy k, Cell.run]
    ring
  · apply (stabilizes_iff g).mpr
    intro z
    obtain ⟨i, k, rfl⟩ := Cell.col_cover hd z
    obtain ⟨Y, hy⟩ := h i
    rw [hy k, Cell.nonneg_iff, Cell.nonneg_iff]

/-- In an affine row, the outputs at coordinates 0 and -1 determine the
    integer step. The signs at these two points give the normalized bounds. -/
theorem regular_of_rcwa {g : Equiv.Perm ℤ} (hg : IsRcwa g)
    (hs : g '' Set.Ici (0 : ℤ) = Set.Ici 0) : Regular g := by
  obtain ⟨d, hd, h⟩ := hg
  refine ⟨d, hd, fun i => ?_⟩
  let A := Cell.col d i
  obtain ⟨a, b, c, hc, he⟩ := h A.r A.lo A.hi
  have hform (k : ℤ) : c * g (A.run k) = a * (A.r + A.m * k) + b := he k
  have hn (k : ℤ) : 0 ≤ g (A.run k) ↔ 0 ≤ k :=
    ((stabilizes_iff g).mp hs _).trans (A.nonneg_iff k)
  have h0 := (hn 0).mpr le_rfl
  have hm : g (A.run (-1)) < 0 := lt_of_not_ge (fun h' => (by decide : ¬ (0 : ℤ) ≤ -1) ((hn _).mp h'))
  refine ⟨⟨g (A.run 0), g (A.run 0) - g (A.run (-1)), h0, by omega⟩, fun k => ?_⟩
  change g (A.run k) = g (A.run 0) + (g (A.run 0) - g (A.run (-1))) * k
  apply mul_left_cancel₀ hc
  linear_combination hform k - (1 + k) * hform 0 + k * hform (-1)

/-- Kourovka 17.59: CT consists exactly of the residue-class-wise affine permutations
that preserve the set of nonnegative integers setwise. -/
theorem ct_eq_rcwa_stabilizer :
    (CT : Set (Equiv.Perm ℤ)) =
      {g : Equiv.Perm ℤ | IsRcwa g ∧ g '' Set.Ici (0 : ℤ) = Set.Ici 0} := by
  rw [CT_eq_T]
  ext g
  change g ∈ T ↔ IsRcwa g ∧ g '' Set.Ici (0 : ℤ) = Set.Ici 0
  exact ⟨fun hg => (regular_of_mem hg).rcwa_stabilizer,
    fun h => (regular_of_rcwa h.1 h.2).mem⟩

end Kourovka1759
