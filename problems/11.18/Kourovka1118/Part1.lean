module
public import Mathlib

@[expose] public section

-- Kourovka1118Finite.lean
section

/-!
Auxiliary results for Kourovka Notebook, Problem 11.18: the finite (trivial) cases.

Everything here is stated with local copies of the definitions of the main file, so that the
module does not depend on the main file.
-/

namespace Kourovka1118Finite

/-- The commutator `[u, v] = u⁻¹ v⁻¹ u v`. -/
def kcomm {G : Type*} [Group G] (u v : G) : G :=
  u⁻¹ * v⁻¹ * u * v

/-- The iterated commutator `[u, ₖ v]`. -/
def engel {G : Type*} [Group G] (u v : G) : ℕ → G
  | 0 => u
  | k + 1 => kcomm (engel u v k) v

section General

variable {G : Type*} [Group G]

theorem engel_zero (u v : G) : engel u v 0 = u := rfl

theorem engel_succ (u v : G) (k : ℕ) :
    engel u v (k + 1) = (engel u v k)⁻¹ * v⁻¹ * engel u v k * v := rfl

theorem engel_one_left (v : G) (k : ℕ) : engel 1 v k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [engel_succ, ih]; group

theorem engel_add (u v : G) (k m : ℕ) : engel u v (k + m) = engel (engel u v m) v k := by
  induction k with
  | zero => simp [engel_zero]
  | succ k ih =>
    have h : k + 1 + m = (k + m) + 1 := by omega
    rw [h, engel_succ, engel_succ, ih]

theorem map_engel {H : Type*} [Group H] (f : G →* H) (u v : G) (k : ℕ) :
    f (engel u v k) = engel (f u) (f v) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [engel_succ, engel_succ, map_mul, map_mul, map_mul, map_inv, map_inv, ih]

/-- If `x = [x, y]` and `y = [y, _b x]` with `b ≥ 1`, then `x = y = 1`. -/
theorem eq_one_of_left_one (x y : G) (b : ℕ) (hb : 0 < b) (h1 : x = engel x y 1)
    (h2 : y = engel y x b) : x = 1 ∧ y = 1 := by
  have h1' : x = x⁻¹ * y⁻¹ * x * y := h1
  have hconj : y⁻¹ * x * y = x * x := by
    calc y⁻¹ * x * y = x * (x⁻¹ * y⁻¹ * x * y) := by group
      _ = x * x := congrArg (fun t => x * t) h1'.symm
  have e1 : engel y x 1 = x⁻¹ := by
    calc engel y x 1 = y⁻¹ * x⁻¹ * y * x := rfl
      _ = (y⁻¹ * x * y)⁻¹ * x := by group
      _ = (x * x)⁻¹ * x := by rw [hconj]
      _ = x⁻¹ := by group
  have e2 : engel y x 2 = 1 := by
    calc engel y x 2 = (engel y x 1)⁻¹ * x⁻¹ * engel y x 1 * x := rfl
      _ = (x⁻¹)⁻¹ * x⁻¹ * x⁻¹ * x := by rw [e1]
      _ = 1 := by group
  have hy : y = x⁻¹ ∨ y = 1 := by
    rcases Nat.lt_or_ge b 2 with hlt | hge
    · have hb1 : b = 1 := by omega
      left
      rw [hb1, e1] at h2
      exact h2
    · right
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
      rw [engel_add, e2, engel_one_left] at h2
      exact h2
  rcases hy with hy | hy
  · have hx : x = 1 := by
      calc x = x⁻¹ * y⁻¹ * x * y := h1'
        _ = x⁻¹ * (x⁻¹)⁻¹ * x * x⁻¹ := by rw [hy]
        _ = 1 := by group
    refine ⟨hx, ?_⟩
    rw [hy, hx, inv_one]
  · have hx : x = 1 := by
      calc x = x⁻¹ * y⁻¹ * x * y := h1'
        _ = x⁻¹ * (1 : G)⁻¹ * x * 1 := by rw [hy]
        _ = 1 := by group
    exact ⟨hx, hy⟩

/-- If `x = [x, _2 y]` and `y = [y, _2 x]`, then `x = y = 1`. -/
theorem eq_one_of_two_two (x y : G) (h1 : x = engel x y 2) (h2 : y = engel y x 2) :
    x = 1 ∧ y = 1 := by
  obtain ⟨c, hc⟩ : ∃ c : G, c = x⁻¹ * y⁻¹ * x * y := ⟨_, rfl⟩
  have hd : y⁻¹ * x⁻¹ * y * x = c⁻¹ := by rw [hc]; group
  have h1' : x = c⁻¹ * y⁻¹ * c * y := by
    calc x = engel x y 2 := h1
      _ = (x⁻¹ * y⁻¹ * x * y)⁻¹ * y⁻¹ * (x⁻¹ * y⁻¹ * x * y) * y := rfl
      _ = c⁻¹ * y⁻¹ * c * y := by rw [← hc]
  have h2' : y = c * x⁻¹ * c⁻¹ * x := by
    calc y = engel y x 2 := h2
      _ = (y⁻¹ * x⁻¹ * y * x)⁻¹ * x⁻¹ * (y⁻¹ * x⁻¹ * y * x) * x := rfl
      _ = (c⁻¹)⁻¹ * x⁻¹ * c⁻¹ * x := by rw [hd]
      _ = c * x⁻¹ * c⁻¹ * x := by rw [inv_inv]
  -- conjugation by `c` on `x` and `y`
  have S1 : c * x * c⁻¹ = x * y⁻¹ := by
    calc c * x * c⁻¹ = x * (c * x⁻¹ * c⁻¹ * x)⁻¹ := by group
      _ = x * y⁻¹ := congrArg (fun t => x * t⁻¹) h2'.symm
  have S2 : c * y * c⁻¹ = y * x * y⁻¹ := by
    calc c * y * c⁻¹ = y * (c * (c⁻¹ * y⁻¹ * c * y) * c⁻¹) := by group
      _ = y * (c * x * c⁻¹) := congrArg (fun t => y * (c * t * c⁻¹)) h1'.symm
      _ = y * (x * y⁻¹) := by rw [S1]
      _ = y * x * y⁻¹ := by group
  -- `c` is fixed by conjugation by `c`, which yields that `c` commutes with `y⁻¹ x y⁻¹`
  have e1 : c = (c * x * c⁻¹)⁻¹ * (c * y * c⁻¹)⁻¹ * (c * x * c⁻¹) * (c * y * c⁻¹) := by
    rw [hc]; group
  rw [S1, S2] at e1
  have e2 : c = (y⁻¹ * x * y⁻¹)⁻¹ * c * (y⁻¹ * x * y⁻¹) := by
    calc c = (x * y⁻¹)⁻¹ * (y * x * y⁻¹)⁻¹ * (x * y⁻¹) * (y * x * y⁻¹) := e1
      _ = (y⁻¹ * x * y⁻¹)⁻¹ * (x⁻¹ * y⁻¹ * x * y) * (y⁻¹ * x * y⁻¹) := by group
      _ = (y⁻¹ * x * y⁻¹)⁻¹ * c * (y⁻¹ * x * y⁻¹) :=
        congrArg (fun t => (y⁻¹ * x * y⁻¹)⁻¹ * t * (y⁻¹ * x * y⁻¹)) hc.symm
  have e3 : c * (y⁻¹ * x * y⁻¹) * c⁻¹ = y⁻¹ * x * y⁻¹ := by
    calc c * (y⁻¹ * x * y⁻¹) * c⁻¹
        = (y⁻¹ * x * y⁻¹) * ((y⁻¹ * x * y⁻¹)⁻¹ * c * (y⁻¹ * x * y⁻¹)) * c⁻¹ := by group
      _ = (y⁻¹ * x * y⁻¹) * c * c⁻¹ :=
        congrArg (fun t => (y⁻¹ * x * y⁻¹) * t * c⁻¹) e2.symm
      _ = y⁻¹ * x * y⁻¹ := by group
  have e4 : c * (y⁻¹ * x * y⁻¹) * c⁻¹ = y * x⁻¹ * y⁻¹ * y⁻¹ := by
    calc c * (y⁻¹ * x * y⁻¹) * c⁻¹
        = (c * y * c⁻¹)⁻¹ * (c * x * c⁻¹) * (c * y * c⁻¹)⁻¹ := by group
      _ = (y * x * y⁻¹)⁻¹ * (x * y⁻¹) * (y * x * y⁻¹)⁻¹ := by rw [S1, S2]
      _ = y * x⁻¹ * y⁻¹ * y⁻¹ := by group
  have e5 : y⁻¹ * x * y⁻¹ = y * x⁻¹ * y⁻¹ * y⁻¹ := e3.symm.trans e4
  -- the relation `y² = x y x`
  have T1 : y * y = x * y * x := by
    calc y * y = y * (y * x⁻¹ * y⁻¹ * y⁻¹) * y * y * x := by group
      _ = y * (y⁻¹ * x * y⁻¹) * y * y * x := congrArg (fun t => y * t * y * y * x) e5.symm
      _ = x * y * x := by group
  have hc' : c = x⁻¹ * y * x⁻¹ := by
    calc c = x⁻¹ * y⁻¹ * x * y := hc
      _ = x⁻¹ * y⁻¹ * (x * y * x) * x⁻¹ := by group
      _ = x⁻¹ * y⁻¹ * (y * y) * x⁻¹ := congrArg (fun t => x⁻¹ * y⁻¹ * t * x⁻¹) T1.symm
      _ = x⁻¹ * y * x⁻¹ := by group
  have h1'' : x = (x⁻¹ * y * x⁻¹)⁻¹ * y⁻¹ * (x⁻¹ * y * x⁻¹) * y := by
    rw [hc'] at h1'; exact h1'
  have hxinv : x⁻¹ = 1 := by
    calc x⁻¹ = y * x⁻¹ * y * x⁻¹ * ((x⁻¹ * y * x⁻¹)⁻¹ * y⁻¹ * (x⁻¹ * y * x⁻¹) * y) * y⁻¹ * x
          * y⁻¹ := by group
      _ = y * x⁻¹ * y * x⁻¹ * x * y⁻¹ * x * y⁻¹ :=
        congrArg (fun t => y * x⁻¹ * y * x⁻¹ * t * y⁻¹ * x * y⁻¹) h1''.symm
      _ = 1 := by group
  have hx : x = 1 := inv_eq_one.mp hxinv
  refine ⟨hx, ?_⟩
  calc y = c * x⁻¹ * c⁻¹ * x := h2'
    _ = c * (1 : G)⁻¹ * c⁻¹ * 1 := by rw [hx]
    _ = 1 := by group

end General

section Presented

/-- The free generator `x`. -/
def genX : FreeGroup (Fin 2) :=
  FreeGroup.of 0

/-- The free generator `y`. -/
def genY : FreeGroup (Fin 2) :=
  FreeGroup.of 1

/-- The two relators `x⁻¹ [x, ₐ y]` and `y⁻¹ [y, _b x]`. -/
def rels (a b : ℕ) : Set (FreeGroup (Fin 2)) :=
  {genX⁻¹ * engel genX genY a, genY⁻¹ * engel genY genX b}

/-- The relation `x = [x, ₐ y]` in `G(a, b)`. -/
theorem rel_x (a b : ℕ) :
    (PresentedGroup.of 0 : PresentedGroup (rels a b)) =
      engel (PresentedGroup.of 0) (PresentedGroup.of 1) a := by
  have h : PresentedGroup.mk (rels a b) (genX⁻¹ * engel genX genY a) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert _ _)
  rw [map_mul, map_inv, map_engel] at h
  exact inv_mul_eq_one.mp h

/-- The relation `y = [y, _b x]` in `G(a, b)`. -/
theorem rel_y (a b : ℕ) :
    (PresentedGroup.of 1 : PresentedGroup (rels a b)) =
      engel (PresentedGroup.of 1) (PresentedGroup.of 0) b := by
  have h : PresentedGroup.mk (rels a b) (genY⁻¹ * engel genY genX b) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [map_mul, map_inv, map_engel] at h
  exact inv_mul_eq_one.mp h

/-- A two-generator presented group whose generators are trivial is trivial. -/
theorem subsingleton_of_generators {rs : Set (FreeGroup (Fin 2))}
    (hx : (PresentedGroup.of 0 : PresentedGroup rs) = 1)
    (hy : (PresentedGroup.of 1 : PresentedGroup rs) = 1) : Subsingleton (PresentedGroup rs) := by
  have hle : Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → PresentedGroup rs)) ≤ ⊥ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Subgroup.mem_bot.mpr hx
    · exact Subgroup.mem_bot.mpr hy
  have key : ∀ g : PresentedGroup rs, g = 1 := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → PresentedGroup rs)) := by
      rw [PresentedGroup.closure_range_of]
      exact Subgroup.mem_top g
    exact Subgroup.mem_bot.mp (hle hg)
  exact ⟨fun g h => (key g).trans (key h).symm⟩

/-- `G(a, b)` is trivial when `min a b = 1` or `(a, b) = (2, 2)`. -/
theorem subsingleton_of_cases (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : min a b = 1 ∨ (a = 2 ∧ b = 2)) : Subsingleton (PresentedGroup (rels a b)) := by
  have hx := rel_x a b
  have hy := rel_y a b
  rcases h with h | ⟨rfl, rfl⟩
  · have h' : a = 1 ∨ b = 1 := by
      rcases Nat.le_total a b with hab | hab
      · left; rwa [min_eq_left hab] at h
      · right; rwa [min_eq_right hab] at h
    rcases h' with rfl | rfl
    · obtain ⟨h1, h2⟩ := eq_one_of_left_one _ _ b hb hx hy
      exact subsingleton_of_generators h1 h2
    · obtain ⟨h1, h2⟩ := eq_one_of_left_one _ _ a ha hy hx
      exact subsingleton_of_generators h2 h1
  · obtain ⟨h1, h2⟩ := eq_one_of_two_two _ _ hx hy
    exact subsingleton_of_generators h1 h2

/-- The images of the generators under the homomorphism exchanging `x` and `y`. -/
def swapGen (a b : ℕ) : Fin 2 → PresentedGroup (rels b a) :=
  ![PresentedGroup.of 1, PresentedGroup.of 0]

theorem swapGen_rel (a b : ℕ) :
    ∀ r ∈ rels a b, FreeGroup.lift (swapGen a b) r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · rw [map_mul, map_inv, map_engel]
    simp only [genX, genY, FreeGroup.lift_apply_of, swapGen, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact inv_mul_eq_one.mpr (rel_y b a)
  · rw [map_mul, map_inv, map_engel]
    simp only [genX, genY, FreeGroup.lift_apply_of, swapGen, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact inv_mul_eq_one.mpr (rel_x b a)

/-- The homomorphism `G(a, b) → G(b, a)` exchanging the two generators. -/
def swapHom (a b : ℕ) : PresentedGroup (rels a b) →* PresentedGroup (rels b a) :=
  PresentedGroup.toGroup (swapGen_rel a b)

theorem swapHom_surjective (a b : ℕ) : Function.Surjective (swapHom a b) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨PresentedGroup.of 1, by simp [swapHom, PresentedGroup.toGroup.of, swapGen]⟩
  · exact ⟨PresentedGroup.of 0, by simp [swapHom, PresentedGroup.toGroup.of, swapGen]⟩

/-- Infiniteness of `G(b, a)` implies infiniteness of `G(a, b)`. -/
theorem infinite_swap (a b : ℕ) [Infinite (PresentedGroup (rels b a))] :
    Infinite (PresentedGroup (rels a b)) :=
  Infinite.of_surjective _ (swapHom_surjective a b)

/-- If `u = [u, ₐ v]`, then `[u, ₖₐ v] = u` for every `k`. -/
theorem engel_mul_eq {G : Type*} [Group G] (u v : G) (a : ℕ) (h : u = engel u v a) (k : ℕ) :
    engel u v (k * a) = u := by
  induction k with
  | zero => simp [engel_zero]
  | succ k ih =>
    have e : (k + 1) * a = a + k * a := by ring
    rw [e, engel_add, ih]
    exact h.symm

theorem mulGen_rel (a b k l : ℕ) :
    ∀ r ∈ rels (k * a) (l * b),
      FreeGroup.lift (PresentedGroup.of : Fin 2 → PresentedGroup (rels a b)) r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · rw [map_mul, map_inv, map_engel]
    simp only [genX, genY, FreeGroup.lift_apply_of]
    exact inv_mul_eq_one.mpr (engel_mul_eq _ _ a (rel_x a b) k).symm
  · rw [map_mul, map_inv, map_engel]
    simp only [genX, genY, FreeGroup.lift_apply_of]
    exact inv_mul_eq_one.mpr (engel_mul_eq _ _ b (rel_y a b) l).symm

/-- The homomorphism `G(k a, l b) → G(a, b)` which is the identity on the generators. -/
def mulHom (a b k l : ℕ) :
    PresentedGroup (rels (k * a) (l * b)) →* PresentedGroup (rels a b) :=
  PresentedGroup.toGroup (mulGen_rel a b k l)

theorem mulHom_surjective (a b k l : ℕ) : Function.Surjective (mulHom a b k l) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨PresentedGroup.of i, by simp [mulHom, PresentedGroup.toGroup.of]⟩

/-- Infiniteness of `G(a, b)` implies infiniteness of `G(k a, l b)`: the infinite cases reduce to
the pairs which are minimal for divisibility. -/
theorem infinite_mul (a b k l : ℕ) [Infinite (PresentedGroup (rels a b))] :
    Infinite (PresentedGroup (rels (k * a) (l * b))) :=
  Infinite.of_surjective _ (mulHom_surjective a b k l)

/-- The classification of Kourovka 11.18 follows from the infiniteness of `G(a, b)` for
`2 ≤ a ≤ b`, `(a, b) ≠ (2, 2)`.  This isolates the part of the problem which is not proved in
this file. -/
theorem classification_of_infinite
    (H : ∀ a b : ℕ, 2 ≤ a → a ≤ b → ¬(a = 2 ∧ b = 2) → Infinite (PresentedGroup (rels a b)))
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (Finite (PresentedGroup (rels a b)) ↔ (min a b = 1 ∨ (a = 2 ∧ b = 2))) ∧
      ((min a b = 1 ∨ (a = 2 ∧ b = 2)) → Subsingleton (PresentedGroup (rels a b))) := by
  refine ⟨⟨fun hfin => ?_, fun h => ?_⟩, fun h => subsingleton_of_cases a b ha hb h⟩
  · by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hmin, h22⟩ := hcon
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      exact hmin (by rw [ha1]; exact min_eq_left hb)
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb1 : b = 1 := by omega
      exact hmin (by rw [hb1]; exact min_eq_right ha)
    have hinf : Infinite (PresentedGroup (rels a b)) := by
      rcases Nat.le_total a b with hab | hab
      · exact H a b ha2 hab h22
      · have : Infinite (PresentedGroup (rels b a)) :=
          H b a hb2 hab (fun h => h22 ⟨h.2, h.1⟩)
        exact infinite_swap a b
    exact not_finite (PresentedGroup (rels a b))
  · have := subsingleton_of_cases a b ha hb h
    exact Finite.of_subsingleton

/-- Infiniteness transfers along divisibility of both parameters. -/
theorem infinite_of_dvd {a b a' b' : ℕ} (h1 : a ∣ a') (h2 : b ∣ b')
    (h : Infinite (PresentedGroup (rels a b))) : Infinite (PresentedGroup (rels a' b')) := by
  obtain ⟨k, rfl⟩ := h1
  obtain ⟨l, rfl⟩ := h2
  rw [mul_comm a k, mul_comm b l]
  exact infinite_mul a b k l

/-- A natural number `a ≥ 2` is `2`, or a multiple of `4`, or has an odd prime factor. -/
theorem two_or_four_dvd_or_odd_prime (a : ℕ) (ha : 2 ≤ a) :
    a = 2 ∨ 4 ∣ a ∨ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ a := by
  rcases Nat.even_or_odd a with he | ho
  · obtain ⟨m, hm⟩ := he
    rcases Nat.even_or_odd m with hme | hmo
    · right; left
      obtain ⟨n, hn⟩ := hme
      exact ⟨n, by omega⟩
    · by_cases h1 : m = 1
      · left; omega
      · right; right
        refine ⟨m.minFac, Nat.minFac_prime h1, ?_, ?_⟩
        · intro h2
          have hdvd : 2 ∣ m := h2 ▸ Nat.minFac_dvd m
          exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr hdvd)
        · exact (Nat.minFac_dvd m).trans ⟨2, by omega⟩
  · right; right
    have h1 : a ≠ 1 := by omega
    refine ⟨a.minFac, Nat.minFac_prime h1, ?_, Nat.minFac_dvd a⟩
    intro h2
    have hdvd : 2 ∣ a := h2 ▸ Nat.minFac_dvd a
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdvd)

/-- The infinite cases follow from the pairs which are minimal for divisibility: `(2, 4)` and
the pairs of primes `p ≤ q` with `q` odd. -/
theorem infinite_of_minimal
    (H : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q ≠ 2 → Infinite (PresentedGroup (rels p q)))
    (H24 : Infinite (PresentedGroup (rels 2 4)))
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hne : ¬(a = 2 ∧ b = 2)) :
    Infinite (PresentedGroup (rels a b)) := by
  have Hpq : ∀ p q : ℕ, p.Prime → q.Prime → ¬(p = 2 ∧ q = 2) →
      Infinite (PresentedGroup (rels p q)) := by
    intro p q hp hq hpq
    rcases Nat.le_total p q with hle | hle
    · refine H p q hp hq hle ?_
      rintro rfl
      exact hpq ⟨le_antisymm hle hp.two_le, rfl⟩
    · have hinf : Infinite (PresentedGroup (rels q p)) := by
        refine H q p hq hp hle ?_
        rintro rfl
        exact hpq ⟨rfl, le_antisymm hle hq.two_le⟩
      exact infinite_swap p q
  have H42 : Infinite (PresentedGroup (rels 4 2)) := infinite_swap 4 2
  have h24 : (2 : ℕ) ∣ 4 := ⟨2, rfl⟩
  rcases two_or_four_dvd_or_odd_prime a ha with rfl | h4a | ⟨p, hp, hp2, hpa⟩
  · rcases two_or_four_dvd_or_odd_prime b hb with rfl | h4b | ⟨q, hq, hq2, hqb⟩
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact infinite_of_dvd (dvd_refl 2) h4b H24
    · exact infinite_of_dvd (dvd_refl 2) hqb (Hpq 2 q Nat.prime_two hq (fun h => hq2 h.2))
  · rcases two_or_four_dvd_or_odd_prime b hb with rfl | h4b | ⟨q, hq, hq2, hqb⟩
    · exact infinite_of_dvd h4a (dvd_refl 2) H42
    · exact infinite_of_dvd (h24.trans h4a) h4b H24
    · exact infinite_of_dvd (h24.trans h4a) hqb
        (Hpq 2 q Nat.prime_two hq (fun h => hq2 h.2))
  · rcases two_or_four_dvd_or_odd_prime b hb with rfl | h4b | ⟨q, hq, hq2, hqb⟩
    · exact infinite_of_dvd hpa (dvd_refl 2) (Hpq p 2 hp Nat.prime_two (fun h => hp2 h.1))
    · exact infinite_of_dvd hpa (h24.trans h4b)
        (Hpq p 2 hp Nat.prime_two (fun h => hp2 h.1))
    · exact infinite_of_dvd hpa hqb (Hpq p q hp hq (fun h => hp2 h.1))

/-- The classification of Kourovka 11.18 follows from the infiniteness of `G(2, 4)` and of
`G(p, q)` for primes `p ≤ q` with `q` odd. -/
theorem classification_of_infinite_minimal
    (H : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q ≠ 2 → Infinite (PresentedGroup (rels p q)))
    (H24 : Infinite (PresentedGroup (rels 2 4)))
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (Finite (PresentedGroup (rels a b)) ↔ (min a b = 1 ∨ (a = 2 ∧ b = 2))) ∧
      ((min a b = 1 ∨ (a = 2 ∧ b = 2)) → Subsingleton (PresentedGroup (rels a b))) :=
  classification_of_infinite
    (fun a b h2 hab hne => infinite_of_minimal H H24 a b h2 (h2.trans hab) hne) a b ha hb

end Presented

end Kourovka1118Finite

end

-- Kourovka1118Pentagon.lean
section

/-!
The pentagon presentation of `G(a, b)` used by the informal proof of Kourovka 11.18.

For `a, b ≥ 2` put `u₀ = x`, `u₁ = c`, `u_a = x`, `v₀ = y`, `v₁ = c⁻¹`, `v_b = y`, with new
generators `u₂, …, u_{a-1}` and `v₂, …, v_{b-1}`.  The relators are the pentagons

  `u_i⁻¹ y⁻¹ u_i y u_{i+1}⁻¹` for `0 ≤ i < a`,   `v_j⁻¹ x⁻¹ v_j x v_{j+1}⁻¹` for `1 ≤ j < b`.

This file proves that the group presented in this way is isomorphic to `G(a, b)`, so that the
infiniteness of `G(a, b)` is equivalent to the infiniteness of the pentagon group.  The
diagrammatic part of the informal proof (which shows that the pentagon group is infinite) is not
formalized.
-/

namespace Kourovka1118Pentagon

open Kourovka1118Finite

/-- Generators of the pentagon presentation: `x`, `y`, `c`, then `u₂, …, u_{a-1}` and
`v₂, …, v_{b-1}`. -/
abbrev PGen (a b : ℕ) : Type :=
  Fin 3 ⊕ (Fin (a - 2) ⊕ Fin (b - 2))

/-- The generator `x`. -/
def pX (a b : ℕ) : FreeGroup (PGen a b) :=
  FreeGroup.of (Sum.inl 0)

/-- The generator `y`. -/
def pY (a b : ℕ) : FreeGroup (PGen a b) :=
  FreeGroup.of (Sum.inl 1)

/-- The generator `c`, which stands for `[x, y]`. -/
def pC (a b : ℕ) : FreeGroup (PGen a b) :=
  FreeGroup.of (Sum.inl 2)

/-- `u₀ = x`, `u₁ = c`, `u_i` is a free generator for `2 ≤ i < a`, and `u_i = x` for `i ≥ a`. -/
def pU (a b i : ℕ) : FreeGroup (PGen a b) :=
  if h : a ≤ i then pX a b
  else if h0 : i = 0 then pX a b
  else if h1 : i = 1 then pC a b
  else FreeGroup.of (Sum.inr (Sum.inl ⟨i - 2, by omega⟩))

/-- `v₀ = y`, `v₁ = c⁻¹`, `v_j` is a free generator for `2 ≤ j < b`, and `v_j = y` for `j ≥ b`. -/
def pV (a b j : ℕ) : FreeGroup (PGen a b) :=
  if h : b ≤ j then pY a b
  else if h0 : j = 0 then pY a b
  else if h1 : j = 1 then (pC a b)⁻¹
  else FreeGroup.of (Sum.inr (Sum.inr ⟨j - 2, by omega⟩))

/-- The pentagon relators. -/
def pentagonRels (a b : ℕ) : Set (FreeGroup (PGen a b)) :=
  {r | ∃ i, i < a ∧ r = (pU a b i)⁻¹ * (pY a b)⁻¹ * pU a b i * pY a b * (pU a b (i + 1))⁻¹} ∪
    {r | ∃ j, 1 ≤ j ∧ j < b ∧
      r = (pV a b j)⁻¹ * (pX a b)⁻¹ * pV a b j * pX a b * (pV a b (j + 1))⁻¹}

theorem pU_zero (a b : ℕ) : pU a b 0 = pX a b := by
  simp [pU]

theorem pU_self (a b : ℕ) : pU a b a = pX a b := by
  simp [pU]

theorem pU_one (a b : ℕ) (ha : 2 ≤ a) : pU a b 1 = pC a b := by
  simp [pU, show ¬ a ≤ 1 by omega]

theorem pV_zero (a b : ℕ) : pV a b 0 = pY a b := by
  simp [pV]

theorem pV_self (a b : ℕ) : pV a b b = pY a b := by
  simp [pV]

theorem pV_one (a b : ℕ) (hb : 2 ≤ b) : pV a b 1 = (pC a b)⁻¹ := by
  simp [pV, show ¬ b ≤ 1 by omega]

/-- In the pentagon group, `u_{i+1} = [u_i, y]` for `i < a`. -/
theorem mk_pU_succ (a b i : ℕ) (hi : i < a) :
    PresentedGroup.mk (pentagonRels a b) (pU a b (i + 1)) =
      kcomm (PresentedGroup.mk (pentagonRels a b) (pU a b i))
        (PresentedGroup.mk (pentagonRels a b) (pY a b)) := by
  have h : PresentedGroup.mk (pentagonRels a b)
      ((pU a b i)⁻¹ * (pY a b)⁻¹ * pU a b i * pY a b * (pU a b (i + 1))⁻¹) = 1 :=
    PresentedGroup.one_of_mem (Or.inl ⟨i, hi, rfl⟩)
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv] at h
  unfold kcomm
  exact (mul_inv_eq_one.mp h).symm

/-- In the pentagon group, `v_{j+1} = [v_j, x]` for `1 ≤ j < b`. -/
theorem mk_pV_succ (a b j : ℕ) (h1 : 1 ≤ j) (hj : j < b) :
    PresentedGroup.mk (pentagonRels a b) (pV a b (j + 1)) =
      kcomm (PresentedGroup.mk (pentagonRels a b) (pV a b j))
        (PresentedGroup.mk (pentagonRels a b) (pX a b)) := by
  have h : PresentedGroup.mk (pentagonRels a b)
      ((pV a b j)⁻¹ * (pX a b)⁻¹ * pV a b j * pX a b * (pV a b (j + 1))⁻¹) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨j, h1, hj, rfl⟩)
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv] at h
  unfold kcomm
  exact (mul_inv_eq_one.mp h).symm

/-- In the pentagon group, `u_i = [x, ᵢ y]` for `i ≤ a`. -/
theorem mk_pU_engel (a b : ℕ) (i : ℕ) (hi : i ≤ a) :
    PresentedGroup.mk (pentagonRels a b) (pU a b i) =
      engel (PresentedGroup.mk (pentagonRels a b) (pX a b))
        (PresentedGroup.mk (pentagonRels a b) (pY a b)) i := by
  induction i with
  | zero => rw [pU_zero]; rfl
  | succ i ih =>
    rw [mk_pU_succ a b i (by omega), ih (by omega)]
    rfl

/-- In the pentagon group, `v₁ = c⁻¹ = [y, x]`. -/
theorem mk_pV_one (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PresentedGroup.mk (pentagonRels a b) (pV a b 1) =
      kcomm (PresentedGroup.mk (pentagonRels a b) (pY a b))
        (PresentedGroup.mk (pentagonRels a b) (pX a b)) := by
  have h := mk_pU_engel a b 1 (by omega)
  rw [pU_one a b ha] at h
  have e : engel (PresentedGroup.mk (pentagonRels a b) (pX a b))
      (PresentedGroup.mk (pentagonRels a b) (pY a b)) 1 =
      (PresentedGroup.mk (pentagonRels a b) (pX a b))⁻¹ *
        (PresentedGroup.mk (pentagonRels a b) (pY a b))⁻¹ *
        PresentedGroup.mk (pentagonRels a b) (pX a b) *
        PresentedGroup.mk (pentagonRels a b) (pY a b) := rfl
  rw [pV_one a b hb, map_inv, h, e]
  unfold kcomm
  group

/-- In the pentagon group, `v_j = [y, ⱼ x]` for `j ≤ b`. -/
theorem mk_pV_engel (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (j : ℕ) (hj : j ≤ b) :
    PresentedGroup.mk (pentagonRels a b) (pV a b j) =
      engel (PresentedGroup.mk (pentagonRels a b) (pY a b))
        (PresentedGroup.mk (pentagonRels a b) (pX a b)) j := by
  induction j with
  | zero => rw [pV_zero]; rfl
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · show PresentedGroup.mk (pentagonRels a b) (pV a b 1) = _
      rw [mk_pV_one a b ha hb]
      rfl
    · rw [mk_pV_succ a b j hpos (by omega), ih (by omega)]
      rfl

/-- The relation `x = [x, ₐ y]` holds in the pentagon group. -/
theorem pentagon_rel_x (a b : ℕ) :
    PresentedGroup.mk (pentagonRels a b) (pX a b) =
      engel (PresentedGroup.mk (pentagonRels a b) (pX a b))
        (PresentedGroup.mk (pentagonRels a b) (pY a b)) a := by
  have h := mk_pU_engel a b a le_rfl
  rw [pU_self] at h
  exact h

/-- The relation `y = [y, _b x]` holds in the pentagon group. -/
theorem pentagon_rel_y (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PresentedGroup.mk (pentagonRels a b) (pY a b) =
      engel (PresentedGroup.mk (pentagonRels a b) (pY a b))
        (PresentedGroup.mk (pentagonRels a b) (pX a b)) b := by
  have h := mk_pV_engel a b ha hb b le_rfl
  rw [pV_self] at h
  exact h

/-- The images of `x` and `y` in the pentagon group. -/
def pentagonGen (a b : ℕ) : Fin 2 → PresentedGroup (pentagonRels a b) :=
  ![PresentedGroup.mk (pentagonRels a b) (pX a b), PresentedGroup.mk (pentagonRels a b) (pY a b)]

theorem pentagonGen_rel (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∀ r ∈ rels a b, FreeGroup.lift (pentagonGen a b) r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · rw [map_mul, map_inv, map_engel]
    simp only [genX, genY, FreeGroup.lift_apply_of, pentagonGen, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact inv_mul_eq_one.mpr (pentagon_rel_x a b)
  · rw [map_mul, map_inv, map_engel]
    simp only [genX, genY, FreeGroup.lift_apply_of, pentagonGen, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact inv_mul_eq_one.mpr (pentagon_rel_y a b ha hb)

/-- The homomorphism from `G(a, b)` to the pentagon group, for `a, b ≥ 2`. -/
def pentagonHom (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PresentedGroup (rels a b) →* PresentedGroup (pentagonRels a b) :=
  PresentedGroup.toGroup (pentagonGen_rel a b ha hb)

theorem pentagonHom_x (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    pentagonHom a b ha hb (PresentedGroup.of 0) =
      PresentedGroup.mk (pentagonRels a b) (pX a b) := by
  simp [pentagonHom, PresentedGroup.toGroup.of, pentagonGen]

theorem pentagonHom_y (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    pentagonHom a b ha hb (PresentedGroup.of 1) =
      PresentedGroup.mk (pentagonRels a b) (pY a b) := by
  simp [pentagonHom, PresentedGroup.toGroup.of, pentagonGen]

theorem pentagonHom_surjective (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Function.Surjective (pentagonHom a b ha hb) := by
  have hU : ∀ i, i ≤ a →
      PresentedGroup.mk (pentagonRels a b) (pU a b i) ∈ (pentagonHom a b ha hb).range := by
    intro i hi
    refine ⟨engel (PresentedGroup.of 0) (PresentedGroup.of 1) i, ?_⟩
    rw [map_engel, pentagonHom_x, pentagonHom_y, mk_pU_engel a b i hi]
  have hV : ∀ j, j ≤ b →
      PresentedGroup.mk (pentagonRels a b) (pV a b j) ∈ (pentagonHom a b ha hb).range := by
    intro j hj
    refine ⟨engel (PresentedGroup.of 1) (PresentedGroup.of 0) j, ?_⟩
    rw [map_engel, pentagonHom_x, pentagonHom_y, mk_pV_engel a b ha hb j hj]
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨g, rfl⟩
  rcases g with i | k | k
  · have h0 := hU 0 (by omega)
    have h1 := hU 1 (by omega)
    have h2 := hV 0 (by omega)
    rw [pU_zero] at h0
    rw [pU_one a b ha] at h1
    rw [pV_zero] at h2
    fin_cases i
    · exact h0
    · exact h2
    · exact h1
  · have hk := k.isLt
    have h := hU (k.val + 2) (by omega)
    have e : pU a b (k.val + 2) = FreeGroup.of (Sum.inr (Sum.inl k)) := by
      simp [pU, show ¬ a ≤ k.val + 2 by omega]
    rw [e] at h
    exact h
  · have hk := k.isLt
    have h := hV (k.val + 2) (by omega)
    have e : pV a b (k.val + 2) = FreeGroup.of (Sum.inr (Sum.inr k)) := by
      simp [pV, show ¬ b ≤ k.val + 2 by omega]
    rw [e] at h
    exact h

/-- If the pentagon group is infinite, then so is `G(a, b)`. -/
theorem infinite_of_pentagon (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    [Infinite (PresentedGroup (pentagonRels a b))] : Infinite (PresentedGroup (rels a b)) :=
  Infinite.of_surjective _ (pentagonHom_surjective a b ha hb)

/-- The images in `G(a, b)` of the generators of the pentagon presentation. -/
def pentagonInvGen (a b : ℕ) : PGen a b → PresentedGroup (rels a b)
  | Sum.inl i => ![PresentedGroup.of 0, PresentedGroup.of 1,
      kcomm (PresentedGroup.of 0) (PresentedGroup.of 1)] i
  | Sum.inr (Sum.inl k) => engel (PresentedGroup.of 0) (PresentedGroup.of 1) (k.val + 2)
  | Sum.inr (Sum.inr k) => engel (PresentedGroup.of 1) (PresentedGroup.of 0) (k.val + 2)

theorem lift_pX (a b : ℕ) :
    FreeGroup.lift (pentagonInvGen a b) (pX a b) = PresentedGroup.of 0 := by
  simp [pX, pentagonInvGen]

theorem lift_pY (a b : ℕ) :
    FreeGroup.lift (pentagonInvGen a b) (pY a b) = PresentedGroup.of 1 := by
  simp [pY, pentagonInvGen]

theorem lift_pC (a b : ℕ) :
    FreeGroup.lift (pentagonInvGen a b) (pC a b) =
      kcomm (PresentedGroup.of 0) (PresentedGroup.of 1) := by
  simp [pC, pentagonInvGen]

theorem lift_pU (a b : ℕ) (i : ℕ) (hi : i ≤ a) :
    FreeGroup.lift (pentagonInvGen a b) (pU a b i) =
      engel (PresentedGroup.of 0) (PresentedGroup.of 1) i := by
  by_cases h : a ≤ i
  · obtain rfl : i = a := le_antisymm hi h
    rw [pU_self, lift_pX]
    exact rel_x i b
  · by_cases h0 : i = 0
    · subst h0
      rw [pU_zero, lift_pX]
      rfl
    · by_cases h1 : i = 1
      · subst h1
        rw [pU_one a b (by omega), lift_pC]
        rfl
      · have e : pU a b i = FreeGroup.of (Sum.inr (Sum.inl ⟨i - 2, by omega⟩)) := by
          simp [pU, h, h0, h1]
        rw [e, FreeGroup.lift_apply_of]
        show engel _ _ (i - 2 + 2) = _
        rw [show i - 2 + 2 = i by omega]

theorem lift_pV (a b : ℕ) (j : ℕ) (hj : j ≤ b) :
    FreeGroup.lift (pentagonInvGen a b) (pV a b j) =
      engel (PresentedGroup.of 1) (PresentedGroup.of 0) j := by
  by_cases h : b ≤ j
  · obtain rfl : j = b := le_antisymm hj h
    rw [pV_self, lift_pY]
    exact rel_y a j
  · by_cases h0 : j = 0
    · subst h0
      rw [pV_zero, lift_pY]
      rfl
    · by_cases h1 : j = 1
      · subst h1
        rw [pV_one a b (by omega), map_inv, lift_pC]
        show (kcomm _ _)⁻¹ = kcomm (PresentedGroup.of 1) (PresentedGroup.of 0)
        unfold kcomm
        group
      · have e : pV a b j = FreeGroup.of (Sum.inr (Sum.inr ⟨j - 2, by omega⟩)) := by
          simp [pV, h, h0, h1]
        rw [e, FreeGroup.lift_apply_of]
        show engel _ _ (j - 2 + 2) = _
        rw [show j - 2 + 2 = j by omega]

theorem pentagonInvGen_rel (a b : ℕ) :
    ∀ r ∈ pentagonRels a b, FreeGroup.lift (pentagonInvGen a b) r = 1 := by
  rintro r (⟨i, hi, rfl⟩ | ⟨j, _, hj, rfl⟩)
  · rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv,
      lift_pU a b i (by omega), lift_pU a b (i + 1) (by omega), lift_pY]
    exact mul_inv_eq_one.mpr (engel_succ _ _ i).symm
  · rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv,
      lift_pV a b j (by omega), lift_pV a b (j + 1) (by omega), lift_pX]
    exact mul_inv_eq_one.mpr (engel_succ _ _ j).symm

/-- The homomorphism from the pentagon group to `G(a, b)`. -/
def pentagonInvHom (a b : ℕ) : PresentedGroup (pentagonRels a b) →* PresentedGroup (rels a b) :=
  PresentedGroup.toGroup (pentagonInvGen_rel a b)

theorem pentagonInvHom_pentagonHom (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (g : PresentedGroup (rels a b)) : pentagonInvHom a b (pentagonHom a b ha hb g) = g := by
  have hcomp : (pentagonInvHom a b).comp (pentagonHom a b ha hb) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    have hx : pentagonInvHom a b (PresentedGroup.mk (pentagonRels a b) (pX a b)) =
        PresentedGroup.of 0 := lift_pX a b
    have hy : pentagonInvHom a b (PresentedGroup.mk (pentagonRels a b) (pY a b)) =
        PresentedGroup.of 1 := lift_pY a b
    fin_cases i
    · show pentagonInvHom a b (pentagonHom a b ha hb (PresentedGroup.of 0)) = PresentedGroup.of 0
      rw [pentagonHom_x, hx]
    · show pentagonInvHom a b (pentagonHom a b ha hb (PresentedGroup.of 1)) = PresentedGroup.of 1
      rw [pentagonHom_y, hy]
  exact DFunLike.congr_fun hcomp g

theorem pentagonHom_bijective (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Function.Bijective (pentagonHom a b ha hb) := by
  refine ⟨fun g h hgh => ?_, pentagonHom_surjective a b ha hb⟩
  have key := congrArg (pentagonInvHom a b) hgh
  rwa [pentagonInvHom_pentagonHom, pentagonInvHom_pentagonHom] at key

/-- For `a, b ≥ 2` the pentagon presentation presents `G(a, b)`. -/
noncomputable def pentagonEquiv (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PresentedGroup (rels a b) ≃* PresentedGroup (pentagonRels a b) :=
  MulEquiv.ofBijective (pentagonHom a b ha hb) (pentagonHom_bijective a b ha hb)

/-- For `a, b ≥ 2`, `G(a, b)` is infinite if and only if the pentagon group is. -/
theorem infinite_iff_pentagon (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Infinite (PresentedGroup (rels a b)) ↔ Infinite (PresentedGroup (pentagonRels a b)) :=
  (pentagonEquiv a b ha hb).toEquiv.infinite_iff

/-- The classification of Kourovka 11.18 follows from the infiniteness of the pentagon groups
for `2 ≤ a ≤ b`, `(a, b) ≠ (2, 2)`.  That infiniteness is the content of the diagrammatic part of
the informal proof and is not proved here. -/
theorem classification_of_pentagon
    (H : ∀ a b : ℕ, 2 ≤ a → a ≤ b → ¬(a = 2 ∧ b = 2) →
      Infinite (PresentedGroup (pentagonRels a b)))
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (Finite (PresentedGroup (rels a b)) ↔ (min a b = 1 ∨ (a = 2 ∧ b = 2))) ∧
      ((min a b = 1 ∨ (a = 2 ∧ b = 2)) → Subsingleton (PresentedGroup (rels a b))) :=
  classification_of_infinite
    (fun a b h2 hab hne =>
      (infinite_iff_pentagon a b h2 (h2.trans hab)).mpr (H a b h2 hab hne)) a b ha hb

end Kourovka1118Pentagon

end

-- Kourovka1118Diagram.lean
section

/-!
Combinatorial van Kampen diagrams for the infinite cases of Kourovka 11.18.

This file sets up the data structure used for the diagrammatic part of the proof: a
spherical diagram with one distinguished *outer* face, given by a set of darts (sides of
faces) with a face successor, an edge involution and vertex names.

* `SideSys` is an abstract system of side labels of relator polygons.
* `Dgm` is a diagram: inner faces are relator polygons, the outer face is an arbitrary
  cyclic word, no two inner faces form a cancelling pair (the diagram is reduced), and
  `Dgm.chi` is a lower bound for twice the Euler characteristic.
-/

namespace Kourovka1118Diagram

/-- The inverse of a letter. -/
def invL {A : Type} (l : A × Bool) : A × Bool := (l.1, !l.2)

@[simp] theorem invL_invL {A : Type} (l : A × Bool) : invL (invL l) = l := by
  simp [invL]

/-- The inverse of a word. -/
def invW {A : Type} (w : List (A × Bool)) : List (A × Bool) := (w.map invL).reverse

@[simp] theorem invW_nil {A : Type} : invW ([] : List (A × Bool)) = [] := rfl

theorem invW_append {A : Type} (u w : List (A × Bool)) : invW (u ++ w) = invW w ++ invW u := by
  simp [invW]

@[simp] theorem invW_singleton {A : Type} (l : A × Bool) : invW [l] = [invL l] := rfl

@[simp] theorem invW_invW {A : Type} (w : List (A × Bool)) : invW (invW w) = w := by
  simp [invW, List.map_reverse, Function.comp_def]

/-- The consecutive pairs of the path `b, L, a`. -/
def path : ℕ → List ℕ → ℕ → List (ℕ × ℕ)
  | b, [], a => [(b, a)]
  | b, c :: L, a => (b, c) :: path c L a

/-- The cyclically consecutive pairs of a list. -/
def cyc : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: L => path a L a

theorem path_append (a : ℕ) (L₁ : List ℕ) (c : ℕ) (L₂ : List ℕ) (z : ℕ) :
    path a (L₁ ++ c :: L₂) z = path a L₁ c ++ path c L₂ z := by
  induction L₁ generalizing a with
  | nil => rfl
  | cons b L ih => simp [path, ih]

theorem path_end_change (y : ℕ) (L : List ℕ) (z z' : ℕ) (p : ℕ × ℕ) (hp : p ∈ path y L z) :
    p ∈ path y L z' ∨ (p.2 = z ∧ (p.1, z') ∈ path y L z') := by
  induction L generalizing y with
  | nil =>
    simp only [path, List.mem_singleton] at hp ⊢
    right
    subst hp
    exact ⟨rfl, rfl⟩
  | cons b L ih =>
    simp only [path, List.mem_cons] at hp ⊢
    rcases hp with hp | hp
    · left; left; exact hp
    · rcases ih b hp with h | ⟨h1, h2⟩
      · left; right; exact h
      · right; exact ⟨h1, Or.inr h2⟩

theorem path_fst_mem (y : ℕ) (L : List ℕ) (z : ℕ) (p : ℕ × ℕ) (hp : p ∈ path y L z) :
    p.1 = y ∨ p.1 ∈ L := by
  induction L generalizing y with
  | nil =>
    simp only [path, List.mem_singleton] at hp
    left; rw [hp]
  | cons b L ih =>
    simp only [path, List.mem_cons] at hp ⊢
    rcases hp with hp | hp
    · left; rw [hp]
    · rcases ih b hp with h | h
      · right; left; exact h
      · right; right; exact h

theorem path_snd_mem (y : ℕ) (L : List ℕ) (z : ℕ) (p : ℕ × ℕ) (hp : p ∈ path y L z) :
    p.2 = z ∨ p.2 ∈ L := by
  induction L generalizing y with
  | nil =>
    simp only [path, List.mem_singleton] at hp
    left; rw [hp]
  | cons b L ih =>
    simp only [path, List.mem_cons] at hp ⊢
    rcases hp with hp | hp
    · right; left; rw [hp]
    · rcases ih b hp with h | h
      · left; exact h
      · right; right; exact h

theorem cyc_fst_mem (l : List ℕ) (p : ℕ × ℕ) (hp : p ∈ cyc l) : p.1 ∈ l := by
  cases l with
  | nil => simp [cyc] at hp
  | cons a L =>
    rcases path_fst_mem a L a p hp with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h

theorem cyc_snd_mem (l : List ℕ) (p : ℕ × ℕ) (hp : p ∈ cyc l) : p.2 ∈ l := by
  cases l with
  | nil => simp [cyc] at hp
  | cons a L =>
    rcases path_snd_mem a L a p hp with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h

/-- The cyclically consecutive pairs do not depend on the rotation of the list. -/
theorem cyc_rotate (U V : List ℕ) (p : ℕ × ℕ) : p ∈ cyc (U ++ V) ↔ p ∈ cyc (V ++ U) := by
  cases U with
  | nil => simp
  | cons u U' =>
    cases V with
    | nil => simp
    | cons w V' =>
      have h1 : cyc ((u :: U') ++ (w :: V')) = path u U' w ++ path w V' u := by
        show path u (U' ++ w :: V') u = _
        exact path_append u U' w V' u
      have h2 : cyc ((w :: V') ++ (u :: U')) = path w V' u ++ path u U' w := by
        show path w (V' ++ u :: U') w = _
        exact path_append w V' u U' w
      rw [h1, h2, List.mem_append, List.mem_append]
      exact Or.comm

/-- The pairs of a path along an iterated function. -/
theorem path_iterate (f : ℕ → ℕ) (m : ℕ) (a z : ℕ) (p : ℕ × ℕ)
    (hp : p ∈ path a (List.iterate f (f a) m) z) :
    (∃ i, i < m ∧ p = (f^[i] a, f^[i + 1] a)) ∨ p = (f^[m] a, z) := by
  induction m generalizing a with
  | zero =>
    simp only [List.iterate, path, List.mem_singleton] at hp
    right; simpa using hp
  | succ m ih =>
    simp only [List.iterate, path, List.mem_cons] at hp
    rcases hp with hp | hp
    · left; exact ⟨0, Nat.succ_pos m, by simpa using hp⟩
    · rcases ih (f a) hp with ⟨i, hi, h⟩ | h
      · left
        refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        rw [h]
        rfl
      · right
        rw [h]
        rfl

/-- An abstract system of side labels of relator polygons: `nxt` is the next side of the same
polygon, `mir` is the same side of the mirror image of the polygon, `ltr` is the letter read
along the side and `per` is the number of sides of the polygon. -/
structure SideSys (A : Type) where
  /-- The type of side labels. -/
  S : Type
  /-- The next side on the same polygon. -/
  nxt : S → S
  /-- The same side on the mirror image of the polygon. -/
  mir : S → S
  /-- The letter read along the side. -/
  ltr : S → A × Bool
  /-- The number of sides of the polygon. -/
  per : S → ℕ
  two_le_per : ∀ s, 2 ≤ per s
  per_nxt : ∀ s, per (nxt s) = per s
  nxt_per : ∀ s, nxt^[per s] s = s
  nxt_inj : ∀ s i j, i < per s → j < per s → nxt^[i] s = nxt^[j] s → i = j
  mir_mir : ∀ s, mir (mir s) = s
  per_mir : ∀ s, per (mir s) = per s
  ltr_mir : ∀ s, ltr (mir s) = invL (ltr s)
  nxt_mir : ∀ s, nxt (mir (nxt s)) = mir s
  mir_ne : ∀ s j, nxt^[j] s ≠ mir s

/-- A reduced diagram on the sphere with one outer face.  Darts are natural numbers; a dart
is a side of a face.  `inner` is the set of sides of the inner faces, `outer` lists the sides
of the outer face in cyclic order, `phi` is the next side on an inner face, `alp` is the
other side of the same edge, `cl` is the side label of an inner dart, `lab` is the letter read
along a dart and `v` names the initial vertex of a dart. -/
structure Dgm {A : Type} (Sy : SideSys A) where
  /-- The sides of the inner faces. -/
  inner : Finset ℕ
  /-- The sides of the outer face in cyclic order. -/
  outer : List ℕ
  /-- The next side on an inner face. -/
  phi : ℕ → ℕ
  /-- The other side of the same edge. -/
  alp : ℕ → ℕ
  /-- The side label of an inner dart. -/
  cl : ℕ → Sy.S
  /-- The letter read along a dart. -/
  lab : ℕ → A × Bool
  /-- The name of the initial vertex of a dart. -/
  v : ℕ → ℕ
  outer_nodup : outer.Nodup
  outer_inner : ∀ d ∈ outer, d ∉ inner
  phi_mem : ∀ d ∈ inner, phi d ∈ inner
  phi_cl : ∀ d ∈ inner, cl (phi d) = Sy.nxt (cl d)
  phi_per : ∀ d ∈ inner, phi^[Sy.per (cl d)] d = d
  alp_mem : ∀ d, (d ∈ inner ∨ d ∈ outer) → (alp d ∈ inner ∨ alp d ∈ outer)
  alp_alp : ∀ d, (d ∈ inner ∨ d ∈ outer) → alp (alp d) = d
  alp_ne : ∀ d, (d ∈ inner ∨ d ∈ outer) → alp d ≠ d
  lab_inner : ∀ d ∈ inner, lab d = Sy.ltr (cl d)
  lab_alp : ∀ d, (d ∈ inner ∨ d ∈ outer) → lab (alp d) = invL (lab d)
  v_inner : ∀ d ∈ inner, v (phi d) = v (alp d)
  v_outer : ∀ p ∈ cyc outer, v p.2 = v (alp p.1)
  red : ∀ d ∈ inner, alp d ∈ inner → cl (alp d) ≠ Sy.mir (cl d)

namespace Dgm

variable {A : Type} {Sy : SideSys A}

/-- The set of all darts. -/
def darts (Δ : Dgm Sy) : Finset ℕ := Δ.inner ∪ Δ.outer.toFinset

theorem mem_darts (Δ : Dgm Sy) (d : ℕ) : d ∈ Δ.darts ↔ (d ∈ Δ.inner ∨ d ∈ Δ.outer) := by
  simp [darts]

/-- The set of vertex names in use. -/
def names (Δ : Dgm Sy) : Finset ℕ := Δ.darts.image Δ.v

/-- The number of inner faces: every inner face with `k` sides contributes `k` times `1 / k`. -/
def faceSum (Δ : Dgm Sy) : ℚ := ∑ d ∈ Δ.inner, (1 : ℚ) / (Sy.per (Δ.cl d))

/-- A lower bound for twice the Euler characteristic `2 (V - E + F)`: the number of vertices is
at least the number of names, the number of edges is half the number of darts, and the faces
are the inner faces and the outer face. -/
def chi (Δ : Dgm Sy) : ℚ :=
  2 * (Δ.names.card : ℚ) + 2 * Δ.faceSum + 2 - ((Δ.inner.card : ℚ) + (Δ.outer.length : ℚ))

/-- The word read along the outer face. -/
def word (Δ : Dgm Sy) : List (A × Bool) := Δ.outer.map Δ.lab

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118Fold.lean
section

/-!
Operations on diagrams which shorten the outer face: rotation, removal of a spur and folding
of two consecutive sides.
-/

namespace Kourovka1118Diagram

namespace Dgm

variable {A : Type} {Sy : SideSys A}

theorem phi_iter_mem (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (j : ℕ) : Δ.phi^[j] d ∈ Δ.inner := by
  induction j with
  | zero => exact hd
  | succ j ih => rw [Function.iterate_succ_apply']; exact Δ.phi_mem _ ih

theorem phi_iter_cl (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (j : ℕ) :
    Δ.cl (Δ.phi^[j] d) = Sy.nxt^[j] (Δ.cl d) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Δ.phi_cl _ (Δ.phi_iter_mem d hd j), ih]

theorem per_nxt_iter (Sy : SideSys A) (s : Sy.S) (j : ℕ) : Sy.per (Sy.nxt^[j] s) = Sy.per s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Sy.per_nxt, ih]

theorem phi_iter_per (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (j : ℕ) :
    Sy.per (Δ.cl (Δ.phi^[j] d)) = Sy.per (Δ.cl d) := by
  rw [Δ.phi_iter_cl d hd j, per_nxt_iter]

theorem phi_inj (Δ : Dgm Sy) (a b : ℕ) (ha : a ∈ Δ.inner) (hb : b ∈ Δ.inner)
    (h : Δ.phi a = Δ.phi b) : a = b := by
  have hper : Sy.per (Δ.cl a) = Sy.per (Δ.cl b) := by
    rw [← Sy.per_nxt (Δ.cl a), ← Sy.per_nxt (Δ.cl b), ← Δ.phi_cl a ha, ← Δ.phi_cl b hb, h]
  obtain ⟨k, hk⟩ : ∃ k, Sy.per (Δ.cl a) = k + 1 :=
    ⟨Sy.per (Δ.cl a) - 1, by have := Sy.two_le_per (Δ.cl a); omega⟩
  have h1 := Δ.phi_per a ha
  have h2 := Δ.phi_per b hb
  rw [← hper, hk, Function.iterate_succ_apply] at h2
  rw [hk, Function.iterate_succ_apply] at h1
  rw [← h1, ← h2, h]

theorem phi_iter_inj (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (i j : ℕ)
    (hi : i < Sy.per (Δ.cl d)) (hj : j < Sy.per (Δ.cl d)) (h : Δ.phi^[i] d = Δ.phi^[j] d) :
    i = j := by
  apply Sy.nxt_inj (Δ.cl d) i j hi hj
  rw [← Δ.phi_iter_cl d hd i, ← Δ.phi_iter_cl d hd j, h]

theorem card_image_collapse (N : Finset ℕ) (p p' : ℕ) :
    N.card ≤ (N.image (fun n => if n = p' then p else n)).card + 1 := by
  have h1 : N.card ≤ (N.erase p').card + 1 := by
    by_cases hp : p' ∈ N
    · rw [Finset.card_erase_of_mem hp]; omega
    · rw [Finset.erase_eq_of_notMem hp]; omega
  have h2 : ((N.erase p').image (fun n => if n = p' then p else n)).card = (N.erase p').card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' : a ≠ p' := (Finset.mem_erase.mp ha).1
    have hb' : b ≠ p' := (Finset.mem_erase.mp hb).1
    simp only [ha', hb', ↓reduceIte] at hab
    exact hab
  have h3 : ((N.erase p').image (fun n => if n = p' then p else n)).card ≤
      (N.image (fun n => if n = p' then p else n)).card :=
    Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
  omega

/-- Rotation of the outer face. -/
def rot (Δ : Dgm Sy) (U V : List ℕ) (h : Δ.outer = U ++ V) : Dgm Sy where
  inner := Δ.inner
  outer := V ++ U
  phi := Δ.phi
  alp := Δ.alp
  cl := Δ.cl
  lab := Δ.lab
  v := Δ.v
  outer_nodup := by
    have := Δ.outer_nodup
    rw [h] at this
    exact List.nodup_append_comm.mp this
  outer_inner := by
    intro d hd
    apply Δ.outer_inner
    rw [h]
    simp only [List.mem_append] at hd ⊢
    exact hd.symm
  phi_mem := Δ.phi_mem
  phi_cl := Δ.phi_cl
  phi_per := Δ.phi_per
  alp_mem := by
    intro d hd
    have hm : ∀ e, e ∈ V ++ U ↔ e ∈ Δ.outer := by
      intro e; rw [h]; simp only [List.mem_append]; exact Or.comm
    rw [hm] at hd ⊢
    exact Δ.alp_mem d hd
  alp_alp := by
    intro d hd
    have hm : ∀ e, e ∈ V ++ U ↔ e ∈ Δ.outer := by
      intro e; rw [h]; simp only [List.mem_append]; exact Or.comm
    rw [hm] at hd
    exact Δ.alp_alp d hd
  alp_ne := by
    intro d hd
    have hm : ∀ e, e ∈ V ++ U ↔ e ∈ Δ.outer := by
      intro e; rw [h]; simp only [List.mem_append]; exact Or.comm
    rw [hm] at hd
    exact Δ.alp_ne d hd
  lab_inner := Δ.lab_inner
  lab_alp := by
    intro d hd
    have hm : ∀ e, e ∈ V ++ U ↔ e ∈ Δ.outer := by
      intro e; rw [h]; simp only [List.mem_append]; exact Or.comm
    rw [hm] at hd
    exact Δ.lab_alp d hd
  v_inner := Δ.v_inner
  v_outer := by
    intro p hp
    rw [cyc_rotate, ← h] at hp
    exact Δ.v_outer p hp
  red := Δ.red

theorem rot_chi (Δ : Dgm Sy) (U V : List ℕ) (h : Δ.outer = U ++ V) :
    (Δ.rot U V h).chi = Δ.chi := by
  have hd : (Δ.rot U V h).darts = Δ.darts := by
    ext d
    rw [mem_darts, mem_darts, h]
    show (d ∈ Δ.inner ∨ d ∈ V ++ U) ↔ _
    simp only [List.mem_append]
    tauto
  have hl : (Δ.rot U V h).outer.length = Δ.outer.length := by
    show (V ++ U).length = _
    rw [h, List.length_append, List.length_append, Nat.add_comm]
  unfold chi names faceSum
  rw [hd, hl]
  rfl

/-- Removal of a spur of the outer face. -/
def spur (Δ : Dgm Sy) (d₁ d₂ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: d₂ :: y :: L)
    (hs : Δ.alp d₁ = d₂) : Dgm Sy where
  inner := Δ.inner
  outer := y :: L
  phi := Δ.phi
  alp := Δ.alp
  cl := Δ.cl
  lab := Δ.lab
  v := Δ.v
  outer_nodup := by
    have := Δ.outer_nodup
    rw [h] at this
    exact (List.nodup_cons.mp (List.nodup_cons.mp this).2).2
  outer_inner := by
    intro d hd
    apply Δ.outer_inner
    rw [h]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)
  phi_mem := Δ.phi_mem
  phi_cl := Δ.phi_cl
  phi_per := Δ.phi_per
  alp_mem := by
    intro d hd
    have hnd := Δ.outer_nodup
    rw [h] at hnd
    have hn1 : d₁ ∉ d₂ :: y :: L := (List.nodup_cons.mp hnd).1
    have hn2 : d₂ ∉ y :: L := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hd1 : d₁ ∈ Δ.outer := by rw [h]; exact List.mem_cons_self
    have hd2 : d₂ ∈ Δ.outer := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hd' : d ∈ Δ.inner ∨ d ∈ Δ.outer := by
      rcases hd with hd | hd
      · exact Or.inl hd
      · right; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)
    have hne1 : d ≠ d₁ := by
      rintro rfl
      rcases hd with hd | hd
      · exact Δ.outer_inner _ hd1 hd
      · exact hn1 (List.mem_cons_of_mem _ hd)
    have hne2 : d ≠ d₂ := by
      rintro rfl
      rcases hd with hd | hd
      · exact Δ.outer_inner _ hd2 hd
      · exact hn2 hd
    rcases Δ.alp_mem d hd' with hm | hm
    · exact Or.inl hm
    · right
      rw [h] at hm
      rcases List.mem_cons.mp hm with hm | hm
      · exfalso
        apply hne2
        rw [← Δ.alp_alp d hd', hm, hs]
      · rcases List.mem_cons.mp hm with hm | hm
        · exfalso
          apply hne1
          rw [← Δ.alp_alp d hd', hm, ← hs, Δ.alp_alp d₁ (Or.inr hd1)]
        · exact hm
  alp_alp := by
    intro d hd
    apply Δ.alp_alp
    rcases hd with hd | hd
    · exact Or.inl hd
    · right; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)
  alp_ne := by
    intro d hd
    apply Δ.alp_ne
    rcases hd with hd | hd
    · exact Or.inl hd
    · right; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)
  lab_inner := Δ.lab_inner
  lab_alp := by
    intro d hd
    apply Δ.lab_alp
    rcases hd with hd | hd
    · exact Or.inl hd
    · right; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)
  v_inner := Δ.v_inner
  v_outer := by
    intro p hp
    have hold : ∀ q ∈ (d₁, d₂) :: (d₂, y) :: path y L d₁, Δ.v q.2 = Δ.v (Δ.alp q.1) := by
      intro q hq
      apply Δ.v_outer
      rw [h]
      exact hq
    have hd1 : d₁ ∈ Δ.outer := by rw [h]; exact List.mem_cons_self
    rcases path_end_change y L y d₁ p hp with hp' | ⟨hp1, hp2⟩
    · exact hold p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp'))
    · have e1 := hold (p.1, d₁) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp2))
      have e2 := hold (d₂, y) (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only at e1 e2
      rw [hp1, e2, ← hs, Δ.alp_alp d₁ (Or.inr hd1), e1]
  red := Δ.red

theorem spur_chi (Δ : Dgm Sy) (d₁ d₂ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: d₂ :: y :: L)
    (hs : Δ.alp d₁ = d₂) : Δ.chi ≤ (Δ.spur d₁ d₂ y L h hs).chi := by
  have hd1 : d₁ ∈ Δ.outer := by rw [h]; exact List.mem_cons_self
  have e2 : Δ.v y = Δ.v d₁ := by
    have := Δ.v_outer (d₂, y) (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp only at this
    rw [this, ← hs, Δ.alp_alp d₁ (Or.inr hd1)]
  have hsub : Δ.names ⊆ insert (Δ.v d₂) (Δ.spur d₁ d₂ y L h hs).names := by
    intro n hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
    rw [mem_darts, h] at hd
    rw [Finset.mem_insert]
    rcases hd with hd | hd
    · right
      exact Finset.mem_image.mpr ⟨d, (mem_darts _ _).mpr (Or.inl hd), rfl⟩
    · rcases List.mem_cons.mp hd with hd | hd
      · right
        rw [hd, ← e2]
        exact Finset.mem_image.mpr ⟨y, (mem_darts _ _).mpr (Or.inr List.mem_cons_self), rfl⟩
      · rcases List.mem_cons.mp hd with hd | hd
        · left; rw [hd]
        · right
          exact Finset.mem_image.mpr ⟨d, (mem_darts _ _).mpr (Or.inr hd), rfl⟩
  have hc : Δ.names.card ≤ (Δ.spur d₁ d₂ y L h hs).names.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hc' : (Δ.names.card : ℚ) ≤ ((Δ.spur d₁ d₂ y L h hs).names.card : ℚ) + 1 := by
    exact_mod_cast hc
  have hl : (Δ.outer.length : ℚ) = ((y :: L).length : ℚ) + 2 := by
    rw [h]; simp only [List.length_cons]; push_cast; ring
  unfold chi
  show _ ≤ 2 * ((Δ.spur d₁ d₂ y L h hs).names.card : ℚ) + 2 * Δ.faceSum + 2 -
    ((Δ.inner.card : ℚ) + ((y :: L).length : ℚ))
  rw [hl]
  linarith

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118Glue.lean
section

/-!
Folding two consecutive sides of the outer face of a diagram which carry inverse letters.
-/

namespace Kourovka1118Diagram

namespace Dgm

variable {A : Type} {Sy : SideSys A}

theorem fold_facts (Δ : Dgm Sy) (d₁ d₂ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: d₂ :: y :: L)
    (hs : Δ.alp d₁ ≠ d₂) :
    Δ.alp d₁ ≠ Δ.alp d₂ ∧
    (Δ.alp d₁ ∈ Δ.inner ∨ Δ.alp d₁ ∈ y :: L) ∧ (Δ.alp d₂ ∈ Δ.inner ∨ Δ.alp d₂ ∈ y :: L) ∧
    Δ.alp (Δ.alp d₁) = d₁ ∧ Δ.alp (Δ.alp d₂) = d₂ ∧
    (∀ d, (d ∈ Δ.inner ∨ d ∈ y :: L) → (d ∈ Δ.inner ∨ d ∈ Δ.outer) ∧ d ≠ d₁ ∧ d ≠ d₂) ∧
    Δ.v d₂ = Δ.v (Δ.alp d₁) ∧ Δ.v y = Δ.v (Δ.alp d₂) ∧ d₁ ∈ Δ.outer ∧ d₂ ∈ Δ.outer := by
  have hd1 : d₁ ∈ Δ.outer := by rw [h]; exact List.mem_cons_self
  have hd2 : d₂ ∈ Δ.outer := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hnd := Δ.outer_nodup
  rw [h] at hnd
  have hn1 : d₁ ∉ d₂ :: y :: L := (List.nodup_cons.mp hnd).1
  have hn2 : d₂ ∉ y :: L := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have h12 : d₁ ≠ d₂ := fun e => hn1 (e ▸ List.mem_cons_self)
  have a1 := Δ.alp_alp d₁ (Or.inr hd1)
  have a2 := Δ.alp_alp d₂ (Or.inr hd2)
  have hs' : Δ.alp d₂ ≠ d₁ := by
    intro e
    apply hs
    rw [← e, a2]
  have hne : Δ.alp d₁ ≠ Δ.alp d₂ := by
    intro e
    apply h12
    rw [← a1, e, a2]
  have m1 : Δ.alp d₁ ∈ Δ.inner ∨ Δ.alp d₁ ∈ y :: L := by
    rcases Δ.alp_mem d₁ (Or.inr hd1) with hm | hm
    · exact Or.inl hm
    · right
      rw [h] at hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact absurd hm (Δ.alp_ne d₁ (Or.inr hd1))
      · rcases List.mem_cons.mp hm with hm | hm
        · exact absurd hm hs
        · exact hm
  have m2 : Δ.alp d₂ ∈ Δ.inner ∨ Δ.alp d₂ ∈ y :: L := by
    rcases Δ.alp_mem d₂ (Or.inr hd2) with hm | hm
    · exact Or.inl hm
    · right
      rw [h] at hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact absurd hm hs'
      · rcases List.mem_cons.mp hm with hm | hm
        · exact absurd hm (Δ.alp_ne d₂ (Or.inr hd2))
        · exact hm
  have hrem : ∀ d, (d ∈ Δ.inner ∨ d ∈ y :: L) → (d ∈ Δ.inner ∨ d ∈ Δ.outer) ∧ d ≠ d₁ ∧ d ≠ d₂ := by
    intro d hd
    rcases hd with hd | hd
    · refine ⟨Or.inl hd, ?_, ?_⟩
      · rintro rfl; exact Δ.outer_inner _ hd1 hd
      · rintro rfl; exact Δ.outer_inner _ hd2 hd
    · refine ⟨Or.inr ?_, ?_, ?_⟩
      · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)
      · rintro rfl; exact hn1 (List.mem_cons_of_mem _ hd)
      · rintro rfl; exact hn2 hd
  have hold : ∀ q ∈ (d₁, d₂) :: (d₂, y) :: path y L d₁, Δ.v q.2 = Δ.v (Δ.alp q.1) := by
    intro q hq
    apply Δ.v_outer
    rw [h]
    exact hq
  have v1 := hold (d₁, d₂) List.mem_cons_self
  have v2 := hold (d₂, y) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨hne, m1, m2, a1, a2, hrem, v1, v2, hd1, hd2⟩

/-- The edge involution after a fold. -/
def foldAlp (Δ : Dgm Sy) (d₁ d₂ : ℕ) : ℕ → ℕ :=
  fun d => if d = Δ.alp d₁ then Δ.alp d₂ else if d = Δ.alp d₂ then Δ.alp d₁ else Δ.alp d

theorem foldAlp_left (Δ : Dgm Sy) (d₁ d₂ : ℕ) : foldAlp Δ d₁ d₂ (Δ.alp d₁) = Δ.alp d₂ := by
  simp [foldAlp]

theorem foldAlp_right (Δ : Dgm Sy) (d₁ d₂ : ℕ) (hne : Δ.alp d₁ ≠ Δ.alp d₂) :
    foldAlp Δ d₁ d₂ (Δ.alp d₂) = Δ.alp d₁ := by
  simp [foldAlp, Ne.symm hne]

theorem foldAlp_other (Δ : Dgm Sy) (d₁ d₂ d : ℕ) (h1 : d ≠ Δ.alp d₁) (h2 : d ≠ Δ.alp d₂) :
    foldAlp Δ d₁ d₂ d = Δ.alp d := by
  simp [foldAlp, h1, h2]

theorem fold_key (Δ : Dgm Sy) (d₁ d₂ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: d₂ :: y :: L)
    (hs : Δ.alp d₁ ≠ d₂) (d : ℕ) :
    (if Δ.v (foldAlp Δ d₁ d₂ d) = Δ.v y then Δ.v d₁ else Δ.v (foldAlp Δ d₁ d₂ d)) =
      (if Δ.v (Δ.alp d) = Δ.v y then Δ.v d₁ else Δ.v (Δ.alp d)) := by
  obtain ⟨hne, -, -, a1, a2, -, v1, v2, -, -⟩ := fold_facts Δ d₁ d₂ y L h hs
  by_cases c1 : d = Δ.alp d₁
  · rw [c1, foldAlp_left, a1, ← v2]
    simp
  · by_cases c2 : d = Δ.alp d₂
    · rw [c2, foldAlp_right Δ d₁ d₂ hne, a2, v1]
    · rw [foldAlp_other Δ d₁ d₂ d c1 c2]

/-- Folding two consecutive sides of the outer face which carry inverse letters, when this
does not create a cancelling pair of inner faces. -/
def fold (Δ : Dgm Sy) (d₁ d₂ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: d₂ :: y :: L)
    (hs : Δ.alp d₁ ≠ d₂) (hl : Δ.lab d₂ = invL (Δ.lab d₁))
    (hB : ¬ (Δ.alp d₁ ∈ Δ.inner ∧ Δ.alp d₂ ∈ Δ.inner ∧
      Δ.cl (Δ.alp d₂) = Sy.mir (Δ.cl (Δ.alp d₁)))) : Dgm Sy where
  inner := Δ.inner
  outer := y :: L
  phi := Δ.phi
  alp := foldAlp Δ d₁ d₂
  cl := Δ.cl
  lab := Δ.lab
  v := fun d => if Δ.v d = Δ.v y then Δ.v d₁ else Δ.v d
  outer_nodup := by
    have := Δ.outer_nodup
    rw [h] at this
    exact (List.nodup_cons.mp (List.nodup_cons.mp this).2).2
  outer_inner := by
    intro d hd
    apply Δ.outer_inner
    rw [h]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)
  phi_mem := Δ.phi_mem
  phi_cl := Δ.phi_cl
  phi_per := Δ.phi_per
  alp_mem := by
    intro d hd
    obtain ⟨hne, m1, m2, a1, a2, hrem, v1, v2, hd1, hd2⟩ := fold_facts Δ d₁ d₂ y L h hs
    by_cases c1 : d = Δ.alp d₁
    · rw [c1, foldAlp_left]; exact m2
    · by_cases c2 : d = Δ.alp d₂
      · rw [c2, foldAlp_right Δ d₁ d₂ hne]; exact m1
      · rw [foldAlp_other Δ d₁ d₂ d c1 c2]
        obtain ⟨hd', -, -⟩ := hrem d hd
        rcases Δ.alp_mem d hd' with hm | hm
        · exact Or.inl hm
        · right
          rw [h] at hm
          rcases List.mem_cons.mp hm with hm | hm
          · exfalso; apply c1; rw [← hm, Δ.alp_alp d hd']
          · rcases List.mem_cons.mp hm with hm | hm
            · exfalso; apply c2; rw [← hm, Δ.alp_alp d hd']
            · exact hm
  alp_alp := by
    intro d hd
    obtain ⟨hne, m1, m2, a1, a2, hrem, v1, v2, hd1, hd2⟩ := fold_facts Δ d₁ d₂ y L h hs
    by_cases c1 : d = Δ.alp d₁
    · rw [c1, foldAlp_left, foldAlp_right Δ d₁ d₂ hne]
    · by_cases c2 : d = Δ.alp d₂
      · rw [c2, foldAlp_right Δ d₁ d₂ hne, foldAlp_left]
      · rw [foldAlp_other Δ d₁ d₂ d c1 c2]
        obtain ⟨hd', n1, n2⟩ := hrem d hd
        have e1 : Δ.alp d ≠ Δ.alp d₁ := by
          intro e; apply n1; rw [← Δ.alp_alp d hd', e, a1]
        have e2 : Δ.alp d ≠ Δ.alp d₂ := by
          intro e; apply n2; rw [← Δ.alp_alp d hd', e, a2]
        rw [foldAlp_other Δ d₁ d₂ _ e1 e2, Δ.alp_alp d hd']
  alp_ne := by
    intro d hd
    obtain ⟨hne, m1, m2, a1, a2, hrem, v1, v2, hd1, hd2⟩ := fold_facts Δ d₁ d₂ y L h hs
    by_cases c1 : d = Δ.alp d₁
    · rw [c1, foldAlp_left]; exact Ne.symm hne
    · by_cases c2 : d = Δ.alp d₂
      · rw [c2, foldAlp_right Δ d₁ d₂ hne]; exact hne
      · rw [foldAlp_other Δ d₁ d₂ d c1 c2]
        exact Δ.alp_ne d (hrem d hd).1
  lab_inner := Δ.lab_inner
  lab_alp := by
    intro d hd
    obtain ⟨hne, m1, m2, a1, a2, hrem, v1, v2, hd1, hd2⟩ := fold_facts Δ d₁ d₂ y L h hs
    by_cases c1 : d = Δ.alp d₁
    · rw [c1, foldAlp_left, Δ.lab_alp d₂ (Or.inr hd2), Δ.lab_alp d₁ (Or.inr hd1), hl]
    · by_cases c2 : d = Δ.alp d₂
      · rw [c2, foldAlp_right Δ d₁ d₂ hne, Δ.lab_alp d₂ (Or.inr hd2), Δ.lab_alp d₁ (Or.inr hd1),
          hl, invL_invL]
      · rw [foldAlp_other Δ d₁ d₂ d c1 c2]
        exact Δ.lab_alp d (hrem d hd).1
  v_inner := by
    intro d hd
    show (if Δ.v (Δ.phi d) = Δ.v y then Δ.v d₁ else Δ.v (Δ.phi d)) =
      (if Δ.v (foldAlp Δ d₁ d₂ d) = Δ.v y then Δ.v d₁ else Δ.v (foldAlp Δ d₁ d₂ d))
    rw [fold_key Δ d₁ d₂ y L h hs d, Δ.v_inner d hd]
  v_outer := by
    intro p hp
    obtain ⟨hne, m1, m2, a1, a2, hrem, v1, v2, hd1, hd2⟩ := fold_facts Δ d₁ d₂ y L h hs
    have hold : ∀ q ∈ path y L d₁, Δ.v q.2 = Δ.v (Δ.alp q.1) := by
      intro q hq
      apply Δ.v_outer
      rw [h]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)
    show (if Δ.v p.2 = Δ.v y then Δ.v d₁ else Δ.v p.2) =
      (if Δ.v (foldAlp Δ d₁ d₂ p.1) = Δ.v y then Δ.v d₁ else Δ.v (foldAlp Δ d₁ d₂ p.1))
    rw [fold_key Δ d₁ d₂ y L h hs p.1]
    rcases path_end_change y L y d₁ p hp with hp' | ⟨hp1, hp2⟩
    · rw [hold p hp']
    · have e := hold (p.1, d₁) hp2
      simp only at e
      rw [hp1, ← e]
      simp
  red := by
    intro d hd hd'
    obtain ⟨hne, m1, m2, a1, a2, hrem, v1, v2, hd1, hd2⟩ := fold_facts Δ d₁ d₂ y L h hs
    by_cases c1 : d = Δ.alp d₁
    · rw [c1, foldAlp_left] at hd' ⊢
      rw [c1] at hd
      intro e
      exact hB ⟨hd, hd', e⟩
    · by_cases c2 : d = Δ.alp d₂
      · rw [c2, foldAlp_right Δ d₁ d₂ hne] at hd' ⊢
        rw [c2] at hd
        intro e
        apply hB
        refine ⟨hd', hd, ?_⟩
        rw [e, Sy.mir_mir]
      · rw [foldAlp_other Δ d₁ d₂ d c1 c2] at hd' ⊢
        exact Δ.red d hd hd'

theorem fold_chi (Δ : Dgm Sy) (d₁ d₂ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: d₂ :: y :: L)
    (hs : Δ.alp d₁ ≠ d₂) (hl : Δ.lab d₂ = invL (Δ.lab d₁))
    (hB : ¬ (Δ.alp d₁ ∈ Δ.inner ∧ Δ.alp d₂ ∈ Δ.inner ∧
      Δ.cl (Δ.alp d₂) = Sy.mir (Δ.cl (Δ.alp d₁)))) :
    Δ.chi ≤ (Δ.fold d₁ d₂ y L h hs hl hB).chi := by
  obtain ⟨hne, m1, m2, a1, a2, hrem, v1, v2, hd1, hd2⟩ := fold_facts Δ d₁ d₂ y L h hs
  have hsub : Δ.names.image (fun n => if n = Δ.v y then Δ.v d₁ else n) ⊆
      (Δ.fold d₁ d₂ y L h hs hl hB).names := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
    rw [mem_darts, h] at hd
    have key : ∀ e, (e ∈ Δ.inner ∨ e ∈ y :: L) →
        (if Δ.v e = Δ.v y then Δ.v d₁ else Δ.v e) ∈ (Δ.fold d₁ d₂ y L h hs hl hB).names := by
      intro e he
      exact Finset.mem_image.mpr ⟨e, (mem_darts _ _).mpr he, rfl⟩
    rcases hd with hd | hd
    · exact key d (Or.inl hd)
    · rcases List.mem_cons.mp hd with hd | hd
      · have := key y (Or.inr List.mem_cons_self)
        rw [hd]
        simpa using this
      · rcases List.mem_cons.mp hd with hd | hd
        · have := key (Δ.alp d₁) m1
          rw [hd, v1]
          exact this
        · exact key d (Or.inr hd)
  have hc : Δ.names.card ≤ (Δ.fold d₁ d₂ y L h hs hl hB).names.card + 1 :=
    (card_image_collapse Δ.names (Δ.v d₁) (Δ.v y)).trans
      (Nat.add_le_add_right (Finset.card_le_card hsub) 1)
  have hc' : (Δ.names.card : ℚ) ≤ ((Δ.fold d₁ d₂ y L h hs hl hB).names.card : ℚ) + 1 := by
    exact_mod_cast hc
  have hlen : (Δ.outer.length : ℚ) = ((y :: L).length : ℚ) + 2 := by
    rw [h]; simp only [List.length_cons]; push_cast; ring
  unfold chi
  show _ ≤ 2 * ((Δ.fold d₁ d₂ y L h hs hl hB).names.card : ℚ) + 2 * Δ.faceSum + 2 -
    ((Δ.inner.card : ℚ) + ((y :: L).length : ℚ))
  rw [hlen]
  linarith

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118Delete.lean
section

/-!
Deleting an inner face of a diagram which is adjacent to the outer face: the other sides of the
face become sides of the outer face.
-/

namespace Kourovka1118Diagram

theorem iterate_eq_map (f : ℕ → ℕ) (a : ℕ) (m : ℕ) :
    List.iterate f a m = (List.range m).map (fun i => f^[i] a) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_iterate]

namespace SideSys

variable {A : Type} (Sy : SideSys A)

/-- The letters along the sides of a polygon after the side `s`. -/
def tailWord (s : Sy.S) : List (A × Bool) :=
  (List.range (Sy.per s - 1)).map (fun i => Sy.ltr (Sy.nxt^[i + 1] s))

theorem nxt_iter_mir (s : Sy.S) (j : ℕ) (hj : j ≤ Sy.per s) :
    Sy.nxt^[j] (Sy.mir s) = Sy.mir (Sy.nxt^[Sy.per s - j] s) := by
  induction j with
  | zero => simp [Sy.nxt_per]
  | succ j ih =>
    have h1 := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, Sy.per s - j = m + 1 := ⟨Sy.per s - j - 1, by omega⟩
    have hm' : Sy.per s - (j + 1) = m := by omega
    rw [Function.iterate_succ_apply', h1, hm, hm', Function.iterate_succ_apply', Sy.nxt_mir]

theorem tailWord_mir (s : Sy.S) : Sy.tailWord (Sy.mir s) = invW (Sy.tailWord s) := by
  unfold tailWord invW
  rw [Sy.per_mir]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
      List.length_range]
    rw [Sy.nxt_iter_mir s (i + 1) (by omega), Sy.ltr_mir]
    have e : Sy.per s - (i + 1) = Sy.per s - 1 - 1 - i + 1 := by omega
    rw [e]

end SideSys

namespace Dgm

variable {A : Type} {Sy : SideSys A}

/-- The sides of the inner face of `e` other than `e`, in order. -/
def faceTail (Δ : Dgm Sy) (e : ℕ) : List ℕ :=
  List.iterate Δ.phi (Δ.phi e) (Sy.per (Δ.cl e) - 1)

/-- The sides of the inner face of `e`. -/
def faceSet (Δ : Dgm Sy) (e : ℕ) : Finset ℕ :=
  (Finset.range (Sy.per (Δ.cl e))).image (fun j => Δ.phi^[j] e)

theorem mem_faceTail (Δ : Dgm Sy) (e d : ℕ) :
    d ∈ Δ.faceTail e ↔ ∃ i, i + 1 < Sy.per (Δ.cl e) ∧ d = Δ.phi^[i + 1] e := by
  unfold faceTail
  rw [List.mem_iterate]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩

theorem mem_faceSet (Δ : Dgm Sy) (e d : ℕ) :
    d ∈ Δ.faceSet e ↔ ∃ j, j < Sy.per (Δ.cl e) ∧ Δ.phi^[j] e = d := by
  simp [faceSet]

theorem faceSet_iff (Δ : Dgm Sy) (e d : ℕ) : d ∈ Δ.faceSet e ↔ d = e ∨ d ∈ Δ.faceTail e := by
  rw [mem_faceSet, mem_faceTail]
  constructor
  · rintro ⟨j, hj, rfl⟩
    cases j with
    | zero => left; rfl
    | succ i => right; exact ⟨i, hj, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, by have := Sy.two_le_per (Δ.cl d); omega, rfl⟩
    · exact ⟨i + 1, hi, rfl⟩

theorem faceTail_inner (Δ : Dgm Sy) (e : ℕ) (he : e ∈ Δ.inner) (d : ℕ) (hd : d ∈ Δ.faceTail e) :
    d ∈ Δ.inner := by
  obtain ⟨i, -, rfl⟩ := (Δ.mem_faceTail e d).mp hd
  exact Δ.phi_iter_mem e he _

theorem faceTail_ne (Δ : Dgm Sy) (e : ℕ) (he : e ∈ Δ.inner) (d : ℕ) (hd : d ∈ Δ.faceTail e) :
    d ≠ e := by
  obtain ⟨i, hi, rfl⟩ := (Δ.mem_faceTail e d).mp hd
  intro h
  have := Δ.phi_iter_inj e he (i + 1) 0 hi (by omega) h
  omega

theorem faceTail_nodup (Δ : Dgm Sy) (e : ℕ) (he : e ∈ Δ.inner) : (Δ.faceTail e).Nodup := by
  unfold faceTail
  rw [iterate_eq_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  have := Δ.phi_iter_inj e he (i + 1) (j + 1) (by omega) (by omega) hij
  omega

theorem faceTail_length (Δ : Dgm Sy) (e : ℕ) : (Δ.faceTail e).length = Sy.per (Δ.cl e) - 1 := by
  simp [faceTail]

theorem faceSet_subset (Δ : Dgm Sy) (e : ℕ) (he : e ∈ Δ.inner) : Δ.faceSet e ⊆ Δ.inner := by
  intro d hd
  obtain ⟨j, -, rfl⟩ := (Δ.mem_faceSet e d).mp hd
  exact Δ.phi_iter_mem e he j

theorem faceSet_card (Δ : Dgm Sy) (e : ℕ) (he : e ∈ Δ.inner) :
    (Δ.faceSet e).card = Sy.per (Δ.cl e) := by
  unfold faceSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact Δ.phi_iter_inj e he i j hi hj hij

theorem faceTail_word (Δ : Dgm Sy) (e : ℕ) (he : e ∈ Δ.inner) :
    (Δ.faceTail e).map Δ.lab = Sy.tailWord (Δ.cl e) := by
  unfold faceTail SideSys.tailWord
  rw [iterate_eq_map, List.map_map]
  apply List.map_congr_left
  intro i _
  show Δ.lab (Δ.phi^[i] (Δ.phi e)) = _
  have e1 : Δ.phi^[i] (Δ.phi e) = Δ.phi^[i + 1] e := rfl
  rw [e1, Δ.lab_inner _ (Δ.phi_iter_mem e he _), Δ.phi_iter_cl e he]

theorem del_facts (Δ : Dgm Sy) (d₁ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: y :: L)
    (hi : Δ.alp d₁ ∈ Δ.inner) :
    d₁ ∈ Δ.outer ∧ Δ.alp (Δ.alp d₁) = d₁ ∧ Δ.v y = Δ.v (Δ.alp d₁) ∧
      Δ.v (Δ.phi (Δ.alp d₁)) = Δ.v d₁ ∧
      (∀ d, (d ∈ Δ.inner \ Δ.faceSet (Δ.alp d₁) ∨ d ∈ Δ.faceTail (Δ.alp d₁) ++ y :: L) ↔
        ((d ∈ Δ.inner ∨ d ∈ Δ.outer) ∧ d ≠ d₁ ∧ d ≠ Δ.alp d₁)) := by
  have hd1 : d₁ ∈ Δ.outer := by rw [h]; exact List.mem_cons_self
  have a1 := Δ.alp_alp d₁ (Or.inr hd1)
  have hnd := Δ.outer_nodup
  rw [h] at hnd
  have hn1 : d₁ ∉ y :: L := (List.nodup_cons.mp hnd).1
  have v1 : Δ.v y = Δ.v (Δ.alp d₁) := by
    have := Δ.v_outer (d₁, y) (by rw [h]; exact List.mem_cons_self)
    exact this
  have v2 : Δ.v (Δ.phi (Δ.alp d₁)) = Δ.v d₁ := by
    rw [Δ.v_inner _ hi, a1]
  refine ⟨hd1, a1, v1, v2, ?_⟩
  intro d
  constructor
  · rintro (hd | hd)
    · rw [Finset.mem_sdiff] at hd
      refine ⟨Or.inl hd.1, ?_, ?_⟩
      · rintro rfl; exact Δ.outer_inner _ hd1 hd.1
      · rintro rfl; exact hd.2 ((Δ.faceSet_iff _ _).mpr (Or.inl rfl))
    · rcases List.mem_append.mp hd with hd2 | hd2
      · have hin := Δ.faceTail_inner _ hi d hd2
        refine ⟨Or.inl hin, ?_, Δ.faceTail_ne _ hi d hd2⟩
        intro e; exact Δ.outer_inner _ hd1 (e ▸ hin)
      · have hout : d ∈ Δ.outer := by rw [h]; exact List.mem_cons_of_mem _ hd2
        refine ⟨Or.inr hout, ?_, ?_⟩
        · intro e; exact hn1 (e ▸ hd2)
        · intro e; exact Δ.outer_inner _ hout (e ▸ hi)
  · rintro ⟨hd | hd, n1, n2⟩
    · by_cases hf : d ∈ Δ.faceSet (Δ.alp d₁)
      · rcases (Δ.faceSet_iff _ _).mp hf with hf | hf
        · exact absurd hf n2
        · right; exact List.mem_append_left _ hf
      · left; exact Finset.mem_sdiff.mpr ⟨hd, hf⟩
    · right
      rw [h] at hd
      rcases List.mem_cons.mp hd with hd | hd
      · exact absurd hd n1
      · exact List.mem_append_right _ hd

/-- Deleting an inner face adjacent to the first side of the outer face. -/
def delFace (Δ : Dgm Sy) (d₁ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: y :: L)
    (hi : Δ.alp d₁ ∈ Δ.inner) : Dgm Sy where
  inner := Δ.inner \ Δ.faceSet (Δ.alp d₁)
  outer := Δ.faceTail (Δ.alp d₁) ++ y :: L
  phi := Δ.phi
  alp := Δ.alp
  cl := Δ.cl
  lab := Δ.lab
  v := Δ.v
  outer_nodup := by
    have hnd := Δ.outer_nodup
    rw [h] at hnd
    rw [List.nodup_append]
    refine ⟨Δ.faceTail_nodup _ hi, (List.nodup_cons.mp hnd).2, ?_⟩
    intro a ha b hb
    rintro rfl
    refine Δ.outer_inner a ?_ (Δ.faceTail_inner _ hi a ha)
    rw [h]; exact List.mem_cons_of_mem _ hb
  outer_inner := by
    intro d hd hd'
    rw [Finset.mem_sdiff] at hd'
    rcases List.mem_append.mp hd with hd | hd
    · exact hd'.2 ((Δ.faceSet_iff _ _).mpr (Or.inr hd))
    · refine Δ.outer_inner d ?_ hd'.1
      rw [h]; exact List.mem_cons_of_mem _ hd
  phi_mem := by
    intro d hd
    rw [Finset.mem_sdiff] at hd ⊢
    refine ⟨Δ.phi_mem d hd.1, ?_⟩
    intro hf
    apply hd.2
    obtain ⟨j, hj, hjd⟩ := (Δ.mem_faceSet _ _).mp hf
    rw [Δ.mem_faceSet]
    cases j with
    | zero =>
      obtain ⟨k, hk⟩ : ∃ k, Sy.per (Δ.cl (Δ.alp d₁)) = k + 1 :=
        ⟨Sy.per (Δ.cl (Δ.alp d₁)) - 1, by omega⟩
      refine ⟨k, by omega, ?_⟩
      apply Δ.phi_inj _ _ (Δ.phi_iter_mem _ hi k) hd.1
      have e : Δ.phi (Δ.phi^[k] (Δ.alp d₁)) = Δ.alp d₁ := by
        have := Δ.phi_per _ hi
        rw [hk, Function.iterate_succ_apply'] at this
        exact this
      rw [e]
      exact hjd
    | succ i =>
      refine ⟨i, by omega, ?_⟩
      apply Δ.phi_inj _ _ (Δ.phi_iter_mem _ hi i) hd.1
      rw [← Function.iterate_succ_apply' Δ.phi i]
      exact hjd
  phi_cl := fun d hd => Δ.phi_cl d (Finset.mem_sdiff.mp hd).1
  phi_per := fun d hd => Δ.phi_per d (Finset.mem_sdiff.mp hd).1
  alp_mem := by
    intro d hd
    obtain ⟨hd1, a1, v1, v2, hch⟩ := del_facts Δ d₁ y L h hi
    obtain ⟨hd', n1, n2⟩ := (hch d).mp hd
    refine (hch _).mpr ⟨Δ.alp_mem d hd', ?_, ?_⟩
    · intro e; apply n2; rw [← e, Δ.alp_alp d hd']
    · intro e; apply n1; rw [← Δ.alp_alp d hd', e, a1]
  alp_alp := by
    intro d hd
    obtain ⟨hd1, a1, v1, v2, hch⟩ := del_facts Δ d₁ y L h hi
    exact Δ.alp_alp d ((hch d).mp hd).1
  alp_ne := by
    intro d hd
    obtain ⟨hd1, a1, v1, v2, hch⟩ := del_facts Δ d₁ y L h hi
    exact Δ.alp_ne d ((hch d).mp hd).1
  lab_inner := fun d hd => Δ.lab_inner d (Finset.mem_sdiff.mp hd).1
  lab_alp := by
    intro d hd
    obtain ⟨hd1, a1, v1, v2, hch⟩ := del_facts Δ d₁ y L h hi
    exact Δ.lab_alp d ((hch d).mp hd).1
  v_inner := fun d hd => Δ.v_inner d (Finset.mem_sdiff.mp hd).1
  v_outer := by
    intro p hp
    obtain ⟨hd1, a1, v1, v2, hch⟩ := del_facts Δ d₁ y L h hi
    have hold : ∀ q ∈ path y L d₁, Δ.v q.2 = Δ.v (Δ.alp q.1) := by
      intro q hq
      apply Δ.v_outer
      rw [h]
      exact List.mem_cons_of_mem _ hq
    obtain ⟨m, hm⟩ : ∃ m, Sy.per (Δ.cl (Δ.alp d₁)) - 1 = m + 1 :=
      ⟨Sy.per (Δ.cl (Δ.alp d₁)) - 2, by have := Sy.two_le_per (Δ.cl (Δ.alp d₁)); omega⟩
    have hT : Δ.faceTail (Δ.alp d₁) =
        Δ.phi (Δ.alp d₁) :: List.iterate Δ.phi (Δ.phi (Δ.phi (Δ.alp d₁))) m := by
      unfold faceTail
      rw [hm]
      rfl
    rw [hT] at hp
    have hc : cyc ((Δ.phi (Δ.alp d₁) :: List.iterate Δ.phi (Δ.phi (Δ.phi (Δ.alp d₁))) m) ++
        y :: L) = path (Δ.phi (Δ.alp d₁)) (List.iterate Δ.phi (Δ.phi (Δ.phi (Δ.alp d₁))) m) y ++
        path y L (Δ.phi (Δ.alp d₁)) := by
      show path _ (_ ++ y :: L) _ = _
      exact path_append _ _ _ _ _
    rw [hc, List.mem_append] at hp
    rcases hp with hp | hp
    · rcases path_iterate Δ.phi m (Δ.phi (Δ.alp d₁)) y p hp with ⟨i, hi', rfl⟩ | rfl
      · show Δ.v (Δ.phi^[i + 1] (Δ.phi (Δ.alp d₁))) = Δ.v (Δ.alp (Δ.phi^[i] (Δ.phi (Δ.alp d₁))))
        rw [Function.iterate_succ_apply']
        exact Δ.v_inner _ (Δ.phi_iter_mem _ (Δ.phi_mem _ hi) i)
      · show Δ.v y = Δ.v (Δ.alp (Δ.phi^[m] (Δ.phi (Δ.alp d₁))))
        rw [← Δ.v_inner _ (Δ.phi_iter_mem _ (Δ.phi_mem _ hi) m), v1]
        have e : Δ.phi (Δ.phi^[m] (Δ.phi (Δ.alp d₁))) = Δ.phi^[Sy.per (Δ.cl (Δ.alp d₁))] (Δ.alp d₁) := by
          have e2 : Sy.per (Δ.cl (Δ.alp d₁)) = m + 1 + 1 := by omega
          rw [e2, Function.iterate_succ_apply' Δ.phi (m + 1), Function.iterate_succ_apply Δ.phi m]
        rw [e, Δ.phi_per _ hi]
    · rcases path_end_change y L (Δ.phi (Δ.alp d₁)) d₁ p hp with hp' | ⟨hp1, hp2⟩
      · exact hold p hp'
      · have e := hold (p.1, d₁) hp2
        simp only at e
        rw [hp1, v2, e]
  red := fun d hd hd' => Δ.red d (Finset.mem_sdiff.mp hd).1 (Finset.mem_sdiff.mp hd').1

theorem delFace_chi (Δ : Dgm Sy) (d₁ y : ℕ) (L : List ℕ) (h : Δ.outer = d₁ :: y :: L)
    (hi : Δ.alp d₁ ∈ Δ.inner) : (Δ.delFace d₁ y L h hi).chi = Δ.chi := by
  obtain ⟨hd1, a1, v1, v2, hch⟩ := del_facts Δ d₁ y L h hi
  have hk := Sy.two_le_per (Δ.cl (Δ.alp d₁))
  have hnames : (Δ.delFace d₁ y L h hi).names = Δ.names := by
    apply Finset.Subset.antisymm
    · intro n hn
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
      rw [mem_darts] at hd
      exact Finset.mem_image.mpr ⟨d, (mem_darts _ _).mpr ((hch d).mp hd).1, rfl⟩
    · intro n hn
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
      rw [mem_darts] at hd
      have key : ∀ e, ((e ∈ Δ.inner ∨ e ∈ Δ.outer) ∧ e ≠ d₁ ∧ e ≠ Δ.alp d₁) →
          Δ.v e ∈ (Δ.delFace d₁ y L h hi).names := by
        intro e he
        exact Finset.mem_image.mpr ⟨e, (mem_darts _ _).mpr ((hch e).mpr he), rfl⟩
      by_cases c1 : d = d₁
      · rw [c1, ← v2]
        have hmem : Δ.phi (Δ.alp d₁) ∈ Δ.faceTail (Δ.alp d₁) :=
          (Δ.mem_faceTail _ _).mpr ⟨0, by omega, rfl⟩
        exact Finset.mem_image.mpr ⟨_, (mem_darts _ _).mpr
          (Or.inr (List.mem_append_left _ hmem)), rfl⟩
      · by_cases c2 : d = Δ.alp d₁
        · rw [c2, ← v1]
          exact Finset.mem_image.mpr ⟨y, (mem_darts _ _).mpr
            (Or.inr (List.mem_append_right _ List.mem_cons_self)), rfl⟩
        · exact key d ⟨hd, c1, c2⟩
  have hcard : ((Δ.inner \ Δ.faceSet (Δ.alp d₁)).card : ℚ) =
      (Δ.inner.card : ℚ) - (Sy.per (Δ.cl (Δ.alp d₁)) : ℚ) := by
    rw [Finset.card_sdiff_of_subset (Δ.faceSet_subset _ hi), Δ.faceSet_card _ hi,
      Nat.cast_sub]
    rw [← Δ.faceSet_card _ hi]
    exact Finset.card_le_card (Δ.faceSet_subset _ hi)
  have hsum : (∑ d ∈ Δ.inner \ Δ.faceSet (Δ.alp d₁), (1 : ℚ) / (Sy.per (Δ.cl d))) =
      Δ.faceSum - 1 := by
    have h1 := Finset.sum_sdiff (f := fun d => (1 : ℚ) / (Sy.per (Δ.cl d)))
      (Δ.faceSet_subset _ hi)
    have h2 : (∑ d ∈ Δ.faceSet (Δ.alp d₁), (1 : ℚ) / (Sy.per (Δ.cl d))) = 1 := by
      have h3 : ∀ d ∈ Δ.faceSet (Δ.alp d₁), (1 : ℚ) / (Sy.per (Δ.cl d)) =
          (1 : ℚ) / (Sy.per (Δ.cl (Δ.alp d₁))) := by
        intro d hd
        obtain ⟨j, -, rfl⟩ := (Δ.mem_faceSet _ _).mp hd
        rw [Δ.phi_iter_per _ hi]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, Δ.faceSet_card _ hi, nsmul_eq_mul]
      have : (Sy.per (Δ.cl (Δ.alp d₁)) : ℚ) ≠ 0 := by
        have : (2 : ℚ) ≤ (Sy.per (Δ.cl (Δ.alp d₁)) : ℚ) := by exact_mod_cast hk
        linarith
      field_simp
    unfold faceSum
    linarith
  have hlen : ((Δ.faceTail (Δ.alp d₁) ++ y :: L).length : ℚ) =
      (Sy.per (Δ.cl (Δ.alp d₁)) : ℚ) - 1 + ((L.length : ℚ) + 1) := by
    rw [List.length_append, Δ.faceTail_length, List.length_cons]
    push_cast [Nat.cast_sub (show 1 ≤ Sy.per (Δ.cl (Δ.alp d₁)) by omega)]
    ring
  have hlen0 : (Δ.outer.length : ℚ) = (L.length : ℚ) + 2 := by
    rw [h]; simp only [List.length_cons]; push_cast; ring
  unfold chi
  rw [hnames, hlen0]
  show 2 * (Δ.names.card : ℚ) +
    2 * (∑ d ∈ Δ.inner \ Δ.faceSet (Δ.alp d₁), (1 : ℚ) / (Sy.per (Δ.cl d))) + 2 -
    (((Δ.inner \ Δ.faceSet (Δ.alp d₁)).card : ℚ) +
      ((Δ.faceTail (Δ.alp d₁) ++ y :: L).length : ℚ)) = _
  rw [hsum, hcard, hlen]
  ring

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118Reduce.lean
section

/-!
Free reduction of the outer word of a reduced diagram.

If the outer word of a reduced diagram contains two consecutive inverse letters, then there is
a reduced diagram for the shorter word.  When the fold would create a cancelling pair of inner
faces, the two faces are deleted instead and the outer face is folded along their boundaries.
-/

namespace Kourovka1118Diagram

namespace Dgm

variable {A : Type} {Sy : SideSys A}

/-- Rotation of the outer word. -/
theorem rot_word (Δ : Dgm Sy) (U V : List (A × Bool)) (h : Δ.word = U ++ V) :
    ∃ Δ' : Dgm Sy, Δ'.word = V ++ U ∧ Δ'.inner = Δ.inner ∧ Δ'.chi = Δ.chi := by
  obtain ⟨l₁, l₂, h0, h1, h2⟩ := List.map_eq_append_iff.mp h
  refine ⟨Δ.rot l₁ l₂ h0, ?_, rfl, Δ.rot_chi l₁ l₂ h0⟩
  show (l₂ ++ l₁).map Δ.lab = V ++ U
  rw [List.map_append, h1, h2]

/-- Folding at the first two sides of the outer face, for diagrams with at most `N` inner
darts. -/
def StepP (Sy : SideSys A) (N : ℕ) : Prop :=
  ∀ Δ : Dgm Sy, Δ.inner.card ≤ N → ∀ (d₁ d₂ : ℕ) (L : List ℕ), Δ.outer = d₁ :: d₂ :: L → L ≠ [] →
    Δ.lab d₂ = invL (Δ.lab d₁) →
    ∃ Δ' : Dgm Sy, Δ'.word = L.map Δ.lab ∧ Δ'.inner.card ≤ Δ.inner.card ∧ Δ.chi ≤ Δ'.chi

/-- Free reduction of the outer word at an arbitrary position, for diagrams with at most `N`
inner darts. -/
def StepW (Sy : SideSys A) (N : ℕ) : Prop :=
  ∀ Δ : Dgm Sy, Δ.inner.card ≤ N → ∀ (X Z : List (A × Bool)) (b : A × Bool),
    Δ.word = X ++ b :: invL b :: Z → X ++ Z ≠ [] →
    ∃ Δ' : Dgm Sy, Δ'.word = X ++ Z ∧ Δ'.inner.card ≤ Δ.inner.card ∧ Δ.chi ≤ Δ'.chi

theorem stepW_of_stepP (N : ℕ) (hP : StepP Sy N) : StepW Sy N := by
  intro Δ hN X Z b hw hne
  obtain ⟨Δ₁, hw1, hi1, hc1⟩ := Δ.rot_word X (b :: invL b :: Z) hw
  have hw1' : Δ₁.outer.map Δ₁.lab = b :: invL b :: (Z ++ X) := hw1
  obtain ⟨d₁, T, hT, hb1, hT'⟩ := List.map_eq_cons_iff.mp hw1'
  obtain ⟨d₂, L, hL, hb2, hL'⟩ := List.map_eq_cons_iff.mp hT'
  have hout : Δ₁.outer = d₁ :: d₂ :: L := by rw [hT, hL]
  have hLne : L ≠ [] := by
    rintro rfl
    simp only [List.map_nil] at hL'
    apply hne
    have := hL'.symm
    simp only [List.append_eq_nil_iff] at this ⊢
    exact ⟨this.2, this.1⟩
  obtain ⟨Δ₂, hw2, hi2, hc2⟩ := hP Δ₁ (by rw [hi1]; exact hN) d₁ d₂ L hout hLne
    (by rw [hb2, hb1])
  rw [hL'] at hw2
  obtain ⟨Δ₃, hw3, hi3, hc3⟩ := Δ₂.rot_word Z X hw2
  refine ⟨Δ₃, hw3, ?_, ?_⟩
  · rw [hi3, ← hi1]; exact hi2
  · rw [hc3, ← hc1]; exact hc2

/-- Removing a subword `q q⁻¹` of the outer word. -/
theorem zipW (N : ℕ) (hW : StepW Sy N) : ∀ (q : List (A × Bool)) (Δ : Dgm Sy),
    Δ.inner.card ≤ N → ∀ (X Z : List (A × Bool)), Δ.word = X ++ q ++ invW q ++ Z → X ++ Z ≠ [] →
    ∃ Δ' : Dgm Sy, Δ'.word = X ++ Z ∧ Δ'.inner.card ≤ Δ.inner.card ∧ Δ.chi ≤ Δ'.chi := by
  intro q
  induction q with
  | nil =>
    intro Δ _ X Z hw _
    refine ⟨Δ, ?_, le_rfl, le_rfl⟩
    simpa using hw
  | cons b q ih =>
    intro Δ hN X Z hw hne
    have hw' : Δ.word = (X ++ [b]) ++ q ++ invW q ++ ([invL b] ++ Z) := by
      rw [hw]
      have : invW (b :: q) = invW q ++ [invL b] := by
        have := invW_append [b] q
        simpa using this
      rw [this]
      simp
    obtain ⟨Δ₁, hw1, hi1, hc1⟩ := ih Δ hN (X ++ [b]) ([invL b] ++ Z) hw' (by simp)
    have hw1' : Δ₁.word = X ++ b :: invL b :: Z := by
      rw [hw1]; simp
    obtain ⟨Δ₂, hw2, hi2, hc2⟩ := hW Δ₁ (hi1.trans hN) X Z b hw1' hne
    exact ⟨Δ₂, hw2, hi2.trans hi1, hc1.trans hc2⟩

/-- The main step: two consecutive inverse letters of the outer word can be removed. -/
theorem stepP_all (Sy : SideSys A) : ∀ N, StepP Sy N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro Δ hN d₁ d₂ L hout hL hl
    obtain ⟨y, L', rfl⟩ : ∃ y L', L = y :: L' := by
      cases L with
      | nil => exact absurd rfl hL
      | cons y L' => exact ⟨y, L', rfl⟩
    by_cases hs : Δ.alp d₁ = d₂
    · exact ⟨Δ.spur d₁ d₂ y L' hout hs, rfl, le_rfl, Δ.spur_chi d₁ d₂ y L' hout hs⟩
    · by_cases hB : Δ.alp d₁ ∈ Δ.inner ∧ Δ.alp d₂ ∈ Δ.inner ∧
          Δ.cl (Δ.alp d₂) = Sy.mir (Δ.cl (Δ.alp d₁))
      · obtain ⟨h1, h2, h3⟩ := hB
        -- delete the face at `d₁`
        have hc1 := Δ.delFace_chi d₁ d₂ (y :: L') hout h1
        have ho1 : (Δ.delFace d₁ d₂ (y :: L') hout h1).outer =
            Δ.faceTail (Δ.alp d₁) ++ d₂ :: y :: L' := rfl
        -- rotate
        have hc2 := (Δ.delFace d₁ d₂ (y :: L') hout h1).rot_chi _ _ ho1
        have ho2 : ((Δ.delFace d₁ d₂ (y :: L') hout h1).rot _ _ ho1).outer =
            d₂ :: y :: (L' ++ Δ.faceTail (Δ.alp d₁)) := rfl
        have hin2 : Δ.alp d₂ ∈ Δ.inner \ Δ.faceSet (Δ.alp d₁) := by
          rw [Finset.mem_sdiff]
          refine ⟨h2, ?_⟩
          intro hf
          obtain ⟨j, -, hj⟩ := (Δ.mem_faceSet _ _).mp hf
          apply Sy.mir_ne (Δ.cl (Δ.alp d₁)) j
          rw [← Δ.phi_iter_cl _ h1 j, hj, h3]
        -- delete the face at `d₂`
        have hc3 := ((Δ.delFace d₁ d₂ (y :: L') hout h1).rot _ _ ho1).delFace_chi d₂ y
          (L' ++ Δ.faceTail (Δ.alp d₁)) ho2 hin2
        obtain ⟨Δ₃, hΔ₃⟩ : ∃ Δ₃ : Dgm Sy, Δ₃ = ((Δ.delFace d₁ d₂ (y :: L') hout h1).rot _ _
          ho1).delFace d₂ y (L' ++ Δ.faceTail (Δ.alp d₁)) ho2 hin2 := ⟨_, rfl⟩
        rw [← hΔ₃] at hc3
        have hchi3 : Δ₃.chi = Δ.chi := by rw [hc3, hc2, hc1]
        have hw3 : Δ₃.word = invW (Sy.tailWord (Δ.cl (Δ.alp d₁))) ++
            ((y :: L').map Δ.lab ++ Sy.tailWord (Δ.cl (Δ.alp d₁))) := by
          rw [hΔ₃]
          show (Δ.faceTail (Δ.alp d₂) ++ y :: (L' ++ Δ.faceTail (Δ.alp d₁))).map Δ.lab = _
          rw [List.map_append, Δ.faceTail_word _ h2, h3, Sy.tailWord_mir,
            ← Δ.faceTail_word _ h1]
          simp
        have hcard3 : Δ₃.inner.card < Δ.inner.card := by
          rw [hΔ₃]
          show ((Δ.inner \ Δ.faceSet (Δ.alp d₁)) \ Δ.faceSet (Δ.alp d₂)).card < _
          have e1 : (Δ.inner \ Δ.faceSet (Δ.alp d₁)).card =
              Δ.inner.card - Sy.per (Δ.cl (Δ.alp d₁)) := by
            rw [Finset.card_sdiff_of_subset (Δ.faceSet_subset _ h1), Δ.faceSet_card _ h1]
          have e2 : Sy.per (Δ.cl (Δ.alp d₁)) ≤ Δ.inner.card := by
            rw [← Δ.faceSet_card _ h1]
            exact Finset.card_le_card (Δ.faceSet_subset _ h1)
          have e3 := Sy.two_le_per (Δ.cl (Δ.alp d₁))
          have e4 : ((Δ.inner \ Δ.faceSet (Δ.alp d₁)) \ Δ.faceSet (Δ.alp d₂)).card ≤
              (Δ.inner \ Δ.faceSet (Δ.alp d₁)).card :=
            Finset.card_le_card Finset.sdiff_subset
          omega
        -- rotate and zip
        obtain ⟨Δ₄, hw4, hi4, hc4⟩ := Δ₃.rot_word _ _ hw3
        have hM : Δ₃.inner.card < N := lt_of_lt_of_le hcard3 hN
        have hW := stepW_of_stepP Δ₃.inner.card (IH Δ₃.inner.card hM)
        have hw4' : Δ₄.word = (y :: L').map Δ.lab ++ Sy.tailWord (Δ.cl (Δ.alp d₁)) ++
            invW (Sy.tailWord (Δ.cl (Δ.alp d₁))) ++ [] := by
          rw [hw4]; simp
        obtain ⟨Δ₅, hw5, hi5, hc5⟩ := zipW Δ₃.inner.card hW _ Δ₄ (le_of_eq (by rw [hi4]))
          ((y :: L').map Δ.lab) [] hw4' (by simp)
        refine ⟨Δ₅, by simpa using hw5, ?_, ?_⟩
        · rw [hi4] at hi5
          exact hi5.trans (le_of_lt hcard3)
        · rw [← hchi3, ← hc4]; exact hc5
      · exact ⟨Δ.fold d₁ d₂ y L' hout hs hl hB, rfl, le_rfl,
          Δ.fold_chi d₁ d₂ y L' hout hs hl hB⟩

/-- Free reduction of the outer word of a reduced diagram. -/
theorem stepW_all (Sy : SideSys A) (Δ : Dgm Sy) (X Z : List (A × Bool)) (b : A × Bool)
    (hw : Δ.word = X ++ b :: invL b :: Z) (hne : X ++ Z ≠ []) :
    ∃ Δ' : Dgm Sy, Δ'.word = X ++ Z ∧ Δ.chi ≤ Δ'.chi := by
  obtain ⟨Δ', h1, -, h3⟩ := stepW_of_stepP Δ.inner.card (stepP_all Sy Δ.inner.card) Δ le_rfl X Z b
    hw hne
  exact ⟨Δ', h1, h3⟩

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118Spur.lean
section

/-!
The empty diagram and the insertion of a spur at the beginning of the outer face.
-/

namespace Kourovka1118Diagram

namespace Dgm

variable {A : Type} {Sy : SideSys A}

/-- A dart which is larger than all darts of the diagram. -/
def freshD (Δ : Dgm Sy) : ℕ := Δ.darts.sup id + 1

theorem lt_freshD (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner ∨ d ∈ Δ.outer) : d < Δ.freshD := by
  have h : d ≤ Δ.darts.sup id := Finset.le_sup (f := id) ((Δ.mem_darts d).mpr hd)
  unfold freshD
  omega

/-- A bound for `p` and all vertex names of the diagram. -/
def freshN (Δ : Dgm Sy) (p : ℕ) : ℕ := max p (Δ.names.sup id)

theorem le_freshN (Δ : Dgm Sy) (p : ℕ) : p ≤ Δ.freshN p := le_max_left _ _

theorem names_le_freshN (Δ : Dgm Sy) (p n : ℕ) (hn : n ∈ Δ.names) : n ≤ Δ.freshN p := by
  have h : n ≤ Δ.names.sup id := Finset.le_sup (f := id) hn
  exact h.trans (le_max_right _ _)

theorem v_le_freshN (Δ : Dgm Sy) (p d : ℕ) (hd : d ∈ Δ.inner ∨ d ∈ Δ.outer) :
    Δ.v d ≤ Δ.freshN p :=
  Δ.names_le_freshN p _ (Finset.mem_image.mpr ⟨d, (Δ.mem_darts d).mpr hd, rfl⟩)

/-- The diagram without darts. -/
def nil (Sy : SideSys A) [Inhabited Sy.S] [Inhabited A] : Dgm Sy where
  inner := ∅
  outer := []
  phi := id
  alp := id
  cl := fun _ => default
  lab := fun _ => default
  v := fun _ => 0
  outer_nodup := List.nodup_nil
  outer_inner := by simp
  phi_mem := by simp
  phi_cl := by simp
  phi_per := by simp
  alp_mem := by simp
  alp_alp := by simp
  alp_ne := by simp
  lab_inner := by simp
  lab_alp := by simp
  v_inner := by simp
  v_outer := by simp [cyc]
  red := by simp

/-- Insertion of a spur at the beginning of the outer face. -/
def insSpur (Δ : Dgm Sy) (a : A × Bool) (p : ℕ) (hp : ∀ y L, Δ.outer = y :: L → Δ.v y = p) :
    Dgm Sy where
  inner := Δ.inner
  outer := Δ.freshD :: (Δ.freshD + 1) :: Δ.outer
  phi := Δ.phi
  alp := fun d => if d = Δ.freshD then Δ.freshD + 1 else if d = Δ.freshD + 1 then Δ.freshD
    else Δ.alp d
  cl := Δ.cl
  lab := fun d => if d = Δ.freshD then a else if d = Δ.freshD + 1 then invL a else Δ.lab d
  v := fun d => if d = Δ.freshD then p else if d = Δ.freshD + 1 then Δ.freshN p + 1 else Δ.v d
  outer_nodup := by
    have h1 : ∀ d ∈ Δ.outer, d < Δ.freshD := fun d hd => Δ.lt_freshD d (Or.inr hd)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, Δ.outer_nodup⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      · have := h1 _ h; omega
    · intro h
      have := h1 _ h; omega
  outer_inner := by
    intro d hd hd'
    have := Δ.lt_freshD d (Or.inl hd')
    rcases List.mem_cons.mp hd with h | h
    · omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · exact Δ.outer_inner d h hd'
  phi_mem := Δ.phi_mem
  phi_cl := Δ.phi_cl
  phi_per := Δ.phi_per
  alp_mem := by
    intro d hd
    by_cases c1 : d = Δ.freshD
    · simp [c1]
    · by_cases c2 : d = Δ.freshD + 1
      · simp [c2]
      · simp only [c1, c2, ↓reduceIte]
        have hd' : d ∈ Δ.inner ∨ d ∈ Δ.outer := by
          rcases hd with hd | hd
          · exact Or.inl hd
          · rcases List.mem_cons.mp hd with h | h
            · exact absurd h c1
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h c2
              · exact Or.inr h
        rcases Δ.alp_mem d hd' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  alp_alp := by
    intro d hd
    by_cases c1 : d = Δ.freshD
    · simp [c1]
    · by_cases c2 : d = Δ.freshD + 1
      · simp [c2]
      · simp only [c1, c2, ↓reduceIte]
        have hd' : d ∈ Δ.inner ∨ d ∈ Δ.outer := by
          rcases hd with hd | hd
          · exact Or.inl hd
          · rcases List.mem_cons.mp hd with h | h
            · exact absurd h c1
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h c2
              · exact Or.inr h
        have hlt := Δ.lt_freshD _ (Δ.alp_mem d hd')
        have e1 : Δ.alp d ≠ Δ.freshD := by omega
        have e2 : Δ.alp d ≠ Δ.freshD + 1 := by omega
        simp only [e1, e2, ↓reduceIte]
        exact Δ.alp_alp d hd'
  alp_ne := by
    intro d hd
    by_cases c1 : d = Δ.freshD
    · simp [c1]
    · by_cases c2 : d = Δ.freshD + 1
      · simp [c2]
      · simp only [c1, c2, ↓reduceIte]
        have hd' : d ∈ Δ.inner ∨ d ∈ Δ.outer := by
          rcases hd with hd | hd
          · exact Or.inl hd
          · rcases List.mem_cons.mp hd with h | h
            · exact absurd h c1
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h c2
              · exact Or.inr h
        exact Δ.alp_ne d hd'
  lab_inner := by
    intro d hd
    have := Δ.lt_freshD d (Or.inl hd)
    have e1 : d ≠ Δ.freshD := by omega
    have e2 : d ≠ Δ.freshD + 1 := by omega
    simp only [e1, e2, ↓reduceIte]
    exact Δ.lab_inner d hd
  lab_alp := by
    intro d hd
    by_cases c1 : d = Δ.freshD
    · simp [c1]
    · by_cases c2 : d = Δ.freshD + 1
      · simp [c2]
      · simp only [c1, c2, ↓reduceIte]
        have hd' : d ∈ Δ.inner ∨ d ∈ Δ.outer := by
          rcases hd with hd | hd
          · exact Or.inl hd
          · rcases List.mem_cons.mp hd with h | h
            · exact absurd h c1
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h c2
              · exact Or.inr h
        have hlt := Δ.lt_freshD _ (Δ.alp_mem d hd')
        have e1 : Δ.alp d ≠ Δ.freshD := by omega
        have e2 : Δ.alp d ≠ Δ.freshD + 1 := by omega
        simp only [e1, e2, ↓reduceIte]
        exact Δ.lab_alp d hd'
  v_inner := by
    intro d hd
    have h0 := Δ.lt_freshD d (Or.inl hd)
    have h1 := Δ.lt_freshD _ (Or.inl (Δ.phi_mem d hd))
    have h2 := Δ.lt_freshD _ (Δ.alp_mem d (Or.inl hd))
    have e1 : d ≠ Δ.freshD := by omega
    have e2 : d ≠ Δ.freshD + 1 := by omega
    have e3 : Δ.phi d ≠ Δ.freshD := by omega
    have e4 : Δ.phi d ≠ Δ.freshD + 1 := by omega
    have e5 : Δ.alp d ≠ Δ.freshD := by omega
    have e6 : Δ.alp d ≠ Δ.freshD + 1 := by omega
    simp only [e1, e2, e3, e4, e5, e6, ↓reduceIte]
    exact Δ.v_inner d hd
  v_outer := by
    intro q hq
    have hold : ∀ z, z ∈ Δ.outer →
        (if z = Δ.freshD then Δ.freshD + 1 else if z = Δ.freshD + 1 then Δ.freshD
          else Δ.alp z) = Δ.alp z ∧
        (∀ w : ℕ, (if Δ.alp z = Δ.freshD then p else if Δ.alp z = Δ.freshD + 1 then w
          else Δ.v (Δ.alp z)) = Δ.v (Δ.alp z)) ∧
        (∀ w : ℕ, (if z = Δ.freshD then p else if z = Δ.freshD + 1 then w
          else Δ.v z) = Δ.v z) := by
      intro z hz
      have h0 := Δ.lt_freshD z (Or.inr hz)
      have h2 := Δ.lt_freshD _ (Δ.alp_mem z (Or.inr hz))
      have e1 : z ≠ Δ.freshD := by omega
      have e2 : z ≠ Δ.freshD + 1 := by omega
      have e5 : Δ.alp z ≠ Δ.freshD := by omega
      have e6 : Δ.alp z ≠ Δ.freshD + 1 := by omega
      simp only [e1, e2, e5, e6, ↓reduceIte]
      simp
    have hc : cyc (Δ.freshD :: (Δ.freshD + 1) :: Δ.outer) =
        (Δ.freshD, Δ.freshD + 1) :: path (Δ.freshD + 1) Δ.outer Δ.freshD := rfl
    rw [hc] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    · cases hout : Δ.outer with
      | nil =>
        rw [hout] at hq
        simp only [path, List.mem_singleton] at hq
        subst hq
        simp
      | cons y L =>
        rw [hout] at hq
        have hy : y ∈ Δ.outer := by rw [hout]; exact List.mem_cons_self
        have hpy := hp y L hout
        simp only [path, List.mem_cons] at hq
        rcases hq with rfl | hq
        · have := (hold y hy).2.2 (Δ.freshN p + 1)
          try dsimp only
          rw [this, hpy]
          simp
        · rcases path_end_change y L Δ.freshD y q hq with hq' | ⟨hq1, hq2⟩
          · have hq'' : q ∈ cyc Δ.outer := by rw [hout]; exact hq'
            have h1 := Δ.v_outer q hq''
            have hz1 := cyc_fst_mem _ q hq''
            have hz2 := cyc_snd_mem _ q hq''
            obtain ⟨a1, a2, -⟩ := hold q.1 hz1
            obtain ⟨-, -, a3⟩ := hold q.2 hz2
            rw [a1, a2, a3, h1]
          · have hq'' : (q.1, y) ∈ cyc Δ.outer := by rw [hout]; exact hq2
            have h1 := Δ.v_outer _ hq''
            have hz1 := cyc_fst_mem _ _ hq''
            obtain ⟨a1, a2, -⟩ := hold q.1 hz1
            try dsimp only at h1
            rw [a1, a2, hq1, ← h1, hpy]
            simp
  red := by
    intro d hd hd'
    have h0 := Δ.lt_freshD d (Or.inl hd)
    have e1 : d ≠ Δ.freshD := by omega
    have e2 : d ≠ Δ.freshD + 1 := by omega
    simp only [e1, e2, ↓reduceIte] at hd' ⊢
    exact Δ.red d hd hd'

theorem insSpur_word (Δ : Dgm Sy) (a : A × Bool) (p : ℕ)
    (hp : ∀ y L, Δ.outer = y :: L → Δ.v y = p) :
    (Δ.insSpur a p hp).word = a :: invL a :: Δ.word := by
  show (Δ.freshD :: (Δ.freshD + 1) :: Δ.outer).map (Δ.insSpur a p hp).lab = _
  rw [List.map_cons, List.map_cons]
  have h1 : (Δ.insSpur a p hp).lab Δ.freshD = a := by
    show (if Δ.freshD = Δ.freshD then a else _) = a
    simp
  have h2 : (Δ.insSpur a p hp).lab (Δ.freshD + 1) = invL a := by
    show (if Δ.freshD + 1 = Δ.freshD then a else if Δ.freshD + 1 = Δ.freshD + 1 then invL a
      else _) = invL a
    simp
  rw [h1, h2]
  congr 2
  apply List.map_congr_left
  intro d hd
  have := Δ.lt_freshD d (Or.inr hd)
  have e1 : d ≠ Δ.freshD := by omega
  have e2 : d ≠ Δ.freshD + 1 := by omega
  show (if d = Δ.freshD then a else if d = Δ.freshD + 1 then invL a else Δ.lab d) = Δ.lab d
  simp only [e1, e2, ↓reduceIte]

theorem insSpur_names (Δ : Dgm Sy) (a : A × Bool) (p : ℕ)
    (hp : ∀ y L, Δ.outer = y :: L → Δ.v y = p) :
    (Δ.insSpur a p hp).names = insert p (insert (Δ.freshN p + 1) Δ.names) := by
  ext n
  simp only [names, Finset.mem_image, Finset.mem_insert, mem_darts]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hv : (Δ.insSpur a p hp).v d =
        (if d = Δ.freshD then p else if d = Δ.freshD + 1 then Δ.freshN p + 1 else Δ.v d) := rfl
    rw [hv]
    by_cases c1 : d = Δ.freshD
    · simp [c1]
    · by_cases c2 : d = Δ.freshD + 1
      · simp [c2]
      · simp only [c1, c2, ↓reduceIte]
        right; right
        refine ⟨d, ?_, rfl⟩
        rcases hd with hd | hd
        · exact Or.inl hd
        · rcases List.mem_cons.mp hd with h | h
          · exact absurd h c1
          · rcases List.mem_cons.mp h with h | h
            · exact absurd h c2
            · exact Or.inr h
  · rintro (rfl | rfl | ⟨d, hd, rfl⟩)
    · refine ⟨Δ.freshD, Or.inr List.mem_cons_self, ?_⟩
      show (if Δ.freshD = Δ.freshD then _ else _) = _
      simp
    · refine ⟨Δ.freshD + 1, Or.inr (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      show (if Δ.freshD + 1 = Δ.freshD then _ else if Δ.freshD + 1 = Δ.freshD + 1 then _
        else _) = _
      simp
    · have := Δ.lt_freshD d hd
      have e1 : d ≠ Δ.freshD := by omega
      have e2 : d ≠ Δ.freshD + 1 := by omega
      refine ⟨d, ?_, ?_⟩
      · rcases hd with hd | hd
        · exact Or.inl hd
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
      · show (if d = Δ.freshD then p else if d = Δ.freshD + 1 then Δ.freshN p + 1 else Δ.v d) = _
        simp only [e1, e2, ↓reduceIte]

theorem insSpur_chi (Δ : Dgm Sy) (a : A × Bool) (p : ℕ)
    (hp : ∀ y L, Δ.outer = y :: L → Δ.v y = p) :
    Δ.chi ≤ (Δ.insSpur a p hp).chi ∧ (Δ.inner = ∅ → Δ.outer = [] → 4 ≤ (Δ.insSpur a p hp).chi) := by
  have hfresh : Δ.freshN p + 1 ∉ Δ.names := by
    intro h
    have := Δ.names_le_freshN p _ h
    omega
  have hne : p ≠ Δ.freshN p + 1 := by
    have := Δ.le_freshN p
    omega
  have hc1 : Δ.names.card + 1 ≤ (Δ.insSpur a p hp).names.card := by
    rw [insSpur_names]
    have : (insert (Δ.freshN p + 1) Δ.names).card = Δ.names.card + 1 :=
      Finset.card_insert_of_notMem hfresh
    rw [← this]
    exact Finset.card_le_card (Finset.subset_insert _ _)
  have hc1' : (Δ.names.card : ℚ) + 1 ≤ ((Δ.insSpur a p hp).names.card : ℚ) := by
    exact_mod_cast hc1
  have hlen : (((Δ.freshD :: (Δ.freshD + 1) :: Δ.outer).length : ℕ) : ℚ) =
      (Δ.outer.length : ℚ) + 2 := by
    simp only [List.length_cons]; push_cast; ring
  constructor
  · unfold chi
    show _ ≤ 2 * ((Δ.insSpur a p hp).names.card : ℚ) + 2 * Δ.faceSum + 2 -
      ((Δ.inner.card : ℚ) + (((Δ.freshD :: (Δ.freshD + 1) :: Δ.outer).length : ℕ) : ℚ))
    rw [hlen]
    linarith
  · intro hi ho
    have hc2 : 2 ≤ (Δ.insSpur a p hp).names.card := by
      rw [insSpur_names]
      have h1 : ({p, Δ.freshN p + 1} : Finset ℕ) ⊆ insert p (insert (Δ.freshN p + 1) Δ.names) := by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
        tauto
      have h2 : ({p, Δ.freshN p + 1} : Finset ℕ).card = 2 := Finset.card_pair hne
      rw [← h2]
      exact Finset.card_le_card h1
    have hc2' : (2 : ℚ) ≤ ((Δ.insSpur a p hp).names.card : ℚ) := by exact_mod_cast hc2
    unfold chi
    show 4 ≤ 2 * ((Δ.insSpur a p hp).names.card : ℚ) + 2 * Δ.faceSum + 2 -
      ((Δ.inner.card : ℚ) + (((Δ.freshD :: (Δ.freshD + 1) :: Δ.outer).length : ℕ) : ℚ))
    rw [hlen, ho]
    unfold faceSum
    rw [hi]
    simp only [Finset.sum_empty, Finset.card_empty, List.length_nil]
    push_cast
    linarith

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118Face.lean
section

/-!
Insertion of a new inner face at the beginning of the outer face.
-/

namespace Kourovka1118Diagram

theorem pred_iter (m a : ℕ) : (fun d : ℕ => d - 1)^[m] a = a - m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih]; omega

namespace SideSys

variable {A : Type} (Sy : SideSys A)

/-- The letters along all sides of a polygon, starting with the side `s`. -/
def fullWord (s : Sy.S) : List (A × Bool) :=
  (List.range (Sy.per s)).map (fun i => Sy.ltr (Sy.nxt^[i] s))

end SideSys

namespace Dgm

variable {A : Type} {Sy : SideSys A}

/-- The new sides of the outer face. -/
def fSeg (Δ : Dgm Sy) (s₀ : Sy.S) : List ℕ :=
  List.iterate (fun d => d - 1) (Δ.freshD + 2 * Sy.per s₀ - 1) (Sy.per s₀)

theorem mem_fSeg (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) :
    d ∈ Δ.fSeg s₀ ↔ Δ.freshD + Sy.per s₀ ≤ d ∧ d < Δ.freshD + 2 * Sy.per s₀ := by
  unfold fSeg
  rw [List.mem_iterate]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [pred_iter]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨Δ.freshD + 2 * Sy.per s₀ - 1 - d, by omega, ?_⟩
    rw [pred_iter]
    omega

theorem fSeg_nodup (Δ : Dgm Sy) (s₀ : Sy.S) : (Δ.fSeg s₀).Nodup := by
  unfold fSeg
  rw [iterate_eq_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  rw [pred_iter, pred_iter] at hij
  omega

/-- The face successor after inserting a face. -/
def fPhi (Δ : Dgm Sy) (s₀ : Sy.S) : ℕ → ℕ :=
  fun d => if d < Δ.freshD then Δ.phi d else Δ.freshD + ((d - Δ.freshD + 1) % Sy.per s₀)

/-- The edge involution after inserting a face. -/
def fAlp (Δ : Dgm Sy) (s₀ : Sy.S) : ℕ → ℕ :=
  fun d => if d < Δ.freshD then Δ.alp d else if d < Δ.freshD + Sy.per s₀ then d + Sy.per s₀
    else d - Sy.per s₀

/-- The side labels after inserting a face. -/
def fCl (Δ : Dgm Sy) (s₀ : Sy.S) : ℕ → Sy.S :=
  fun d => if d < Δ.freshD then Δ.cl d else Sy.nxt^[d - Δ.freshD] s₀

/-- The letters after inserting a face. -/
def fLab (Δ : Dgm Sy) (s₀ : Sy.S) : ℕ → A × Bool :=
  fun d => if d < Δ.freshD then Δ.lab d else if d < Δ.freshD + Sy.per s₀ then
    Sy.ltr (Sy.nxt^[d - Δ.freshD] s₀) else invL (Sy.ltr (Sy.nxt^[d - Δ.freshD - Sy.per s₀] s₀))

/-- The vertex names after inserting a face. -/
def fV (Δ : Dgm Sy) (s₀ : Sy.S) (p : ℕ) : ℕ → ℕ :=
  fun d => if d < Δ.freshD then Δ.v d else if d < Δ.freshD + Sy.per s₀ then
    (if d = Δ.freshD then p else Δ.freshN p + (d - Δ.freshD))
    else (if d = Δ.freshD + 2 * Sy.per s₀ - 1 then p
      else Δ.freshN p + (d - Δ.freshD - Sy.per s₀) + 1)

theorem fPhi_old (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : d < Δ.freshD) :
    Δ.fPhi s₀ d = Δ.phi d := by simp [fPhi, h]

theorem fPhi_new (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : Δ.freshD ≤ d) :
    Δ.fPhi s₀ d = Δ.freshD + ((d - Δ.freshD + 1) % Sy.per s₀) := by
  simp [fPhi, Nat.not_lt.mpr h]

theorem fAlp_old (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : d < Δ.freshD) :
    Δ.fAlp s₀ d = Δ.alp d := by simp [fAlp, h]

theorem fAlp_in (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : Δ.freshD ≤ d)
    (h' : d < Δ.freshD + Sy.per s₀) : Δ.fAlp s₀ d = d + Sy.per s₀ := by
  simp [fAlp, Nat.not_lt.mpr h, h']

theorem fAlp_out (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : Δ.freshD + Sy.per s₀ ≤ d) :
    Δ.fAlp s₀ d = d - Sy.per s₀ := by
  have h1 : ¬ d < Δ.freshD := by omega
  have h2 : ¬ d < Δ.freshD + Sy.per s₀ := by omega
  simp [fAlp, h1, h2]

theorem fCl_old (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : d < Δ.freshD) :
    Δ.fCl s₀ d = Δ.cl d := by simp [fCl, h]

theorem fCl_new (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : Δ.freshD ≤ d) :
    Δ.fCl s₀ d = Sy.nxt^[d - Δ.freshD] s₀ := by simp [fCl, Nat.not_lt.mpr h]

theorem fLab_old (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : d < Δ.freshD) :
    Δ.fLab s₀ d = Δ.lab d := by simp [fLab, h]

theorem fLab_in (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : Δ.freshD ≤ d)
    (h' : d < Δ.freshD + Sy.per s₀) : Δ.fLab s₀ d = Sy.ltr (Sy.nxt^[d - Δ.freshD] s₀) := by
  simp [fLab, Nat.not_lt.mpr h, h']

theorem fLab_out (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (h : Δ.freshD + Sy.per s₀ ≤ d) :
    Δ.fLab s₀ d = invL (Sy.ltr (Sy.nxt^[d - Δ.freshD - Sy.per s₀] s₀)) := by
  have h1 : ¬ d < Δ.freshD := by omega
  have h2 : ¬ d < Δ.freshD + Sy.per s₀ := by omega
  simp [fLab, h1, h2]

theorem fV_old (Δ : Dgm Sy) (s₀ : Sy.S) (p d : ℕ) (h : d < Δ.freshD) :
    Δ.fV s₀ p d = Δ.v d := by simp [fV, h]

theorem fV_base (Δ : Dgm Sy) (s₀ : Sy.S) (p : ℕ) : Δ.fV s₀ p Δ.freshD = p := by
  have := Sy.two_le_per s₀
  simp [fV]
  omega

theorem fV_in (Δ : Dgm Sy) (s₀ : Sy.S) (p d : ℕ) (h : Δ.freshD < d)
    (h' : d < Δ.freshD + Sy.per s₀) : Δ.fV s₀ p d = Δ.freshN p + (d - Δ.freshD) := by
  have h1 : ¬ d < Δ.freshD := by omega
  have h2 : d ≠ Δ.freshD := by omega
  simp [fV, h1, h', h2]

theorem fV_last (Δ : Dgm Sy) (s₀ : Sy.S) (p : ℕ) :
    Δ.fV s₀ p (Δ.freshD + 2 * Sy.per s₀ - 1) = p := by
  have := Sy.two_le_per s₀
  have h1 : ¬ Δ.freshD + 2 * Sy.per s₀ - 1 < Δ.freshD := by omega
  have h2 : ¬ Δ.freshD + 2 * Sy.per s₀ - 1 < Δ.freshD + Sy.per s₀ := by omega
  simp [fV, h1, h2]

theorem fV_out (Δ : Dgm Sy) (s₀ : Sy.S) (p d : ℕ) (h : Δ.freshD + Sy.per s₀ ≤ d)
    (h' : d ≠ Δ.freshD + 2 * Sy.per s₀ - 1) :
    Δ.fV s₀ p d = Δ.freshN p + (d - Δ.freshD - Sy.per s₀) + 1 := by
  have h1 : ¬ d < Δ.freshD := by omega
  have h2 : ¬ d < Δ.freshD + Sy.per s₀ := by omega
  simp [fV, h1, h2, h']

theorem fPhi_iter_old (Δ : Dgm Sy) (s₀ : Sy.S) (d : ℕ) (hd : d ∈ Δ.inner) (n : ℕ) :
    (Δ.fPhi s₀)^[n] d = Δ.phi^[n] d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      fPhi_old _ _ _ (Δ.lt_freshD _ (Or.inl (Δ.phi_iter_mem d hd n)))]

theorem fPhi_iter_new (Δ : Dgm Sy) (s₀ : Sy.S) (j : ℕ) (hj : j < Sy.per s₀) (n : ℕ) :
    (Δ.fPhi s₀)^[n] (Δ.freshD + j) = Δ.freshD + (j + n) % Sy.per s₀ := by
  have hk := Sy.two_le_per s₀
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, fPhi_new _ _ _ (by omega)]
    have e1 : Δ.freshD + (j + n) % Sy.per s₀ - Δ.freshD = (j + n) % Sy.per s₀ := by omega
    rw [e1]
    have e2 : (j + (n + 1)) % Sy.per s₀ = ((j + n) % Sy.per s₀ + 1 % Sy.per s₀) % Sy.per s₀ := by
      rw [← Nat.add_mod]; rfl
    rw [e2, Nat.mod_eq_of_lt (show 1 < Sy.per s₀ by omega)]

/-- Insertion of a new inner face with first side `s₀` at the beginning of the outer face. -/
def insFace (Δ : Dgm Sy) (s₀ : Sy.S) (p : ℕ) (hp : ∀ y L, Δ.outer = y :: L → Δ.v y = p) :
    Dgm Sy where
  inner := Δ.inner ∪ Finset.Ico Δ.freshD (Δ.freshD + Sy.per s₀)
  outer := Δ.fSeg s₀ ++ Δ.outer
  phi := Δ.fPhi s₀
  alp := Δ.fAlp s₀
  cl := Δ.fCl s₀
  lab := Δ.fLab s₀
  v := Δ.fV s₀ p
  outer_nodup := by
    rw [List.nodup_append]
    refine ⟨Δ.fSeg_nodup s₀, Δ.outer_nodup, ?_⟩
    intro a ha b hb
    have h1 := (Δ.mem_fSeg s₀ a).mp ha
    have h2 := Δ.lt_freshD b (Or.inr hb)
    omega
  outer_inner := by
    intro d hd hd'
    rw [Finset.mem_union, Finset.mem_Ico] at hd'
    rcases List.mem_append.mp hd with h | h
    · have h1 := (Δ.mem_fSeg s₀ d).mp h
      rcases hd' with h' | h'
      · have := Δ.lt_freshD d (Or.inl h'); omega
      · omega
    · rcases hd' with h' | h'
      · exact Δ.outer_inner d h h'
      · have := Δ.lt_freshD d (Or.inr h); omega
  phi_mem := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico] at hd ⊢
    rcases hd with h | h
    · left
      rw [fPhi_old _ _ _ (Δ.lt_freshD d (Or.inl h))]
      exact Δ.phi_mem d h
    · right
      rw [fPhi_new _ _ _ h.1]
      have := Nat.mod_lt (d - Δ.freshD + 1) (show 0 < Sy.per s₀ by have := Sy.two_le_per s₀; omega)
      omega
  phi_cl := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico] at hd
    rcases hd with h | h
    · rw [fPhi_old _ _ _ (Δ.lt_freshD d (Or.inl h)),
        fCl_old _ _ _ (Δ.lt_freshD _ (Or.inl (Δ.phi_mem d h))),
        fCl_old _ _ _ (Δ.lt_freshD d (Or.inl h))]
      exact Δ.phi_cl d h
    · have hk := Sy.two_le_per s₀
      rw [fPhi_new _ _ _ h.1, fCl_new _ _ _ (by omega), fCl_new _ _ _ h.1]
      have e1 : Δ.freshD + (d - Δ.freshD + 1) % Sy.per s₀ - Δ.freshD =
          (d - Δ.freshD + 1) % Sy.per s₀ := by omega
      rw [e1, ← Function.iterate_succ_apply' Sy.nxt]
      by_cases hc : d - Δ.freshD + 1 < Sy.per s₀
      · rw [Nat.mod_eq_of_lt hc]
      · have e2 : d - Δ.freshD + 1 = Sy.per s₀ := by omega
        have e3 : (d - Δ.freshD).succ = Sy.per s₀ := e2
        rw [e2, Nat.mod_self, e3, Sy.nxt_per, Function.iterate_zero_apply]
  phi_per := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico] at hd
    rcases hd with h | h
    · rw [fCl_old _ _ _ (Δ.lt_freshD d (Or.inl h)), fPhi_iter_old _ _ _ h]
      exact Δ.phi_per d h
    · rw [fCl_new _ _ _ h.1, per_nxt_iter]
      obtain ⟨j, rfl⟩ : ∃ j, d = Δ.freshD + j := ⟨d - Δ.freshD, by omega⟩
      rw [fPhi_iter_new _ _ _ (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  alp_mem := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico, List.mem_append, mem_fSeg] at hd
    rw [Finset.mem_union, Finset.mem_Ico, List.mem_append, mem_fSeg]
    have hold : ∀ e, (e ∈ Δ.inner ∨ e ∈ Δ.outer) →
        (Δ.fAlp s₀ e ∈ Δ.inner ∨
          Δ.freshD ≤ Δ.fAlp s₀ e ∧ Δ.fAlp s₀ e < Δ.freshD + Sy.per s₀) ∨
        (Δ.freshD + Sy.per s₀ ≤ Δ.fAlp s₀ e ∧ Δ.fAlp s₀ e < Δ.freshD + 2 * Sy.per s₀ ∨
          Δ.fAlp s₀ e ∈ Δ.outer) := by
      intro e he
      rw [fAlp_old _ _ _ (Δ.lt_freshD e he)]
      rcases Δ.alp_mem e he with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases hd with (h | h) | (h | h)
    · exact hold d (Or.inl h)
    · rw [fAlp_in _ _ _ h.1 h.2]
      right; left; omega
    · rw [fAlp_out _ _ _ h.1]
      left; right; omega
    · exact hold d (Or.inr h)
  alp_alp := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico, List.mem_append, mem_fSeg] at hd
    have hold : ∀ e, (e ∈ Δ.inner ∨ e ∈ Δ.outer) → Δ.fAlp s₀ (Δ.fAlp s₀ e) = e := by
      intro e he
      rw [fAlp_old _ _ _ (Δ.lt_freshD e he), fAlp_old _ _ _ (Δ.lt_freshD _ (Δ.alp_mem e he))]
      exact Δ.alp_alp e he
    rcases hd with (h | h) | (h | h)
    · exact hold d (Or.inl h)
    · rw [fAlp_in _ _ _ h.1 h.2, fAlp_out _ _ _ (by omega)]
      omega
    · rw [fAlp_out _ _ _ h.1, fAlp_in _ _ _ (by omega) (by omega)]
      omega
    · exact hold d (Or.inr h)
  alp_ne := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico, List.mem_append, mem_fSeg] at hd
    have hk := Sy.two_le_per s₀
    have hold : ∀ e, (e ∈ Δ.inner ∨ e ∈ Δ.outer) → Δ.fAlp s₀ e ≠ e := by
      intro e he
      rw [fAlp_old _ _ _ (Δ.lt_freshD e he)]
      exact Δ.alp_ne e he
    rcases hd with (h | h) | (h | h)
    · exact hold d (Or.inl h)
    · rw [fAlp_in _ _ _ h.1 h.2]; omega
    · rw [fAlp_out _ _ _ h.1]; omega
    · exact hold d (Or.inr h)
  lab_inner := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico] at hd
    rcases hd with h | h
    · rw [fLab_old _ _ _ (Δ.lt_freshD d (Or.inl h)), fCl_old _ _ _ (Δ.lt_freshD d (Or.inl h))]
      exact Δ.lab_inner d h
    · rw [fLab_in _ _ _ h.1 h.2, fCl_new _ _ _ h.1]
  lab_alp := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico, List.mem_append, mem_fSeg] at hd
    have hold : ∀ e, (e ∈ Δ.inner ∨ e ∈ Δ.outer) →
        Δ.fLab s₀ (Δ.fAlp s₀ e) = invL (Δ.fLab s₀ e) := by
      intro e he
      rw [fAlp_old _ _ _ (Δ.lt_freshD e he), fLab_old _ _ _ (Δ.lt_freshD _ (Δ.alp_mem e he)),
        fLab_old _ _ _ (Δ.lt_freshD e he)]
      exact Δ.lab_alp e he
    rcases hd with (h | h) | (h | h)
    · exact hold d (Or.inl h)
    · rw [fAlp_in _ _ _ h.1 h.2, fLab_out _ _ _ (by omega), fLab_in _ _ _ h.1 h.2]
      have e : d + Sy.per s₀ - Δ.freshD - Sy.per s₀ = d - Δ.freshD := by omega
      rw [e]
    · rw [fAlp_out _ _ _ h.1, fLab_in _ _ _ (by omega) (by omega), fLab_out _ _ _ h.1, invL_invL]
      have e : d - Sy.per s₀ - Δ.freshD = d - Δ.freshD - Sy.per s₀ := by omega
      rw [e]
    · exact hold d (Or.inr h)
  v_inner := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_Ico] at hd
    have hk := Sy.two_le_per s₀
    rcases hd with h | h
    · rw [fPhi_old _ _ _ (Δ.lt_freshD d (Or.inl h)), fAlp_old _ _ _ (Δ.lt_freshD d (Or.inl h)),
        fV_old _ _ _ _ (Δ.lt_freshD _ (Or.inl (Δ.phi_mem d h))),
        fV_old _ _ _ _ (Δ.lt_freshD _ (Δ.alp_mem d (Or.inl h)))]
      exact Δ.v_inner d h
    · rw [fPhi_new _ _ _ h.1, fAlp_in _ _ _ h.1 h.2]
      by_cases hc : d - Δ.freshD + 1 < Sy.per s₀
      · rw [Nat.mod_eq_of_lt hc, fV_in _ _ _ _ (by omega) (by omega),
          fV_out _ _ _ _ (by omega) (by omega)]
        omega
      · have e2 : d - Δ.freshD + 1 = Sy.per s₀ := by omega
        rw [e2, Nat.mod_self, Nat.add_zero, fV_base]
        have e3 : d + Sy.per s₀ = Δ.freshD + 2 * Sy.per s₀ - 1 := by omega
        rw [e3, fV_last]
  v_outer := by
    intro q hq
    have hk := Sy.two_le_per s₀
    obtain ⟨m, hm⟩ : ∃ m, Sy.per s₀ = m + 1 := ⟨Sy.per s₀ - 1, by omega⟩
    have hseg : Δ.fSeg s₀ = (Δ.freshD + 2 * Sy.per s₀ - 1) ::
        List.iterate (fun d => d - 1) ((fun d => d - 1) (Δ.freshD + 2 * Sy.per s₀ - 1)) m := by
      unfold fSeg
      rw [hm]
      rfl
    -- the pairs inside the new segment
    have hin : ∀ i, i < m →
        Δ.fV s₀ p (Δ.freshD + 2 * Sy.per s₀ - 1 - (i + 1)) =
          Δ.fV s₀ p (Δ.fAlp s₀ (Δ.freshD + 2 * Sy.per s₀ - 1 - i)) := by
      intro i hi
      rw [fAlp_out _ _ _ (by omega), fV_out _ _ _ _ (by omega) (by omega),
        fV_in _ _ _ _ (by omega) (by omega)]
      omega
    have hlast : Δ.fV s₀ p (Δ.fAlp s₀ (Δ.freshD + 2 * Sy.per s₀ - 1 - m)) = p := by
      rw [fAlp_out _ _ _ (by omega)]
      have e : Δ.freshD + 2 * Sy.per s₀ - 1 - m - Sy.per s₀ = Δ.freshD := by omega
      rw [e, fV_base]
    have hold : ∀ z, z ∈ Δ.outer → Δ.fV s₀ p (Δ.fAlp s₀ z) = Δ.v (Δ.alp z) ∧
        Δ.fV s₀ p z = Δ.v z := by
      intro z hz
      rw [fAlp_old _ _ _ (Δ.lt_freshD z (Or.inr hz)),
        fV_old _ _ _ _ (Δ.lt_freshD _ (Δ.alp_mem z (Or.inr hz))),
        fV_old _ _ _ _ (Δ.lt_freshD z (Or.inr hz))]
      exact ⟨rfl, rfl⟩
    rw [hseg] at hq
    cases hout : Δ.outer with
    | nil =>
      rw [hout, List.append_nil] at hq
      rcases path_iterate (fun d => d - 1) m _ _ q hq with ⟨i, hi, rfl⟩ | rfl
      · show Δ.fV s₀ p ((fun d => d - 1)^[i + 1] _) = Δ.fV s₀ p (Δ.fAlp s₀ ((fun d => d - 1)^[i] _))
        rw [pred_iter, pred_iter]
        exact hin i hi
      · show Δ.fV s₀ p _ = Δ.fV s₀ p (Δ.fAlp s₀ ((fun d => d - 1)^[m] _))
        rw [pred_iter, hlast, fV_last]
    | cons y L =>
      rw [hout] at hq
      have hy : y ∈ Δ.outer := by rw [hout]; exact List.mem_cons_self
      have hpy := hp y L hout
      have hc : cyc (((Δ.freshD + 2 * Sy.per s₀ - 1) ::
          List.iterate (fun d => d - 1) ((fun d => d - 1) (Δ.freshD + 2 * Sy.per s₀ - 1)) m) ++
          y :: L) = path (Δ.freshD + 2 * Sy.per s₀ - 1)
            (List.iterate (fun d => d - 1) ((fun d => d - 1) (Δ.freshD + 2 * Sy.per s₀ - 1)) m) y ++
          path y L (Δ.freshD + 2 * Sy.per s₀ - 1) := by
        show path _ (_ ++ y :: L) _ = _
        exact path_append _ _ _ _ _
      rw [hc, List.mem_append] at hq
      rcases hq with hq | hq
      · rcases path_iterate (fun d => d - 1) m _ _ q hq with ⟨i, hi, rfl⟩ | rfl
        · show Δ.fV s₀ p ((fun d => d - 1)^[i + 1] _) =
            Δ.fV s₀ p (Δ.fAlp s₀ ((fun d => d - 1)^[i] _))
          rw [pred_iter, pred_iter]
          exact hin i hi
        · show Δ.fV s₀ p y = Δ.fV s₀ p (Δ.fAlp s₀ ((fun d => d - 1)^[m] _))
          rw [pred_iter, hlast, (hold y hy).2, hpy]
      · rcases path_end_change y L _ y q hq with hq' | ⟨hq1, hq2⟩
        · have hq'' : q ∈ cyc Δ.outer := by rw [hout]; exact hq'
          rw [(hold _ (cyc_fst_mem _ q hq'')).1, (hold _ (cyc_snd_mem _ q hq'')).2]
          exact Δ.v_outer q hq''
        · have hq'' : (q.1, y) ∈ cyc Δ.outer := by rw [hout]; exact hq2
          have h1 := Δ.v_outer _ hq''
          rw [(hold _ (cyc_fst_mem _ _ hq'')).1, hq1, fV_last, ← h1]
          exact hpy.symm
  red := by
    intro d hd hd'
    rw [Finset.mem_union, Finset.mem_Ico] at hd hd'
    rcases hd with h | h
    · have hlt := Δ.lt_freshD d (Or.inl h)
      rw [fAlp_old _ _ _ hlt] at hd' ⊢
      have hlt' := Δ.lt_freshD _ (Δ.alp_mem d (Or.inl h))
      rw [fCl_old _ _ _ hlt', fCl_old _ _ _ hlt]
      rcases hd' with h' | h'
      · exact Δ.red d h h'
      · omega
    · rw [fAlp_in _ _ _ h.1 h.2] at hd'
      rcases hd' with h' | h'
      · have := Δ.lt_freshD _ (Or.inl h'); omega
      · omega

theorem range_reverse (k : ℕ) :
    (List.range k).reverse = (List.range k).map (fun i => k - 1 - i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem insFace_word (Δ : Dgm Sy) (s₀ : Sy.S) (p : ℕ)
    (hp : ∀ y L, Δ.outer = y :: L → Δ.v y = p) :
    (Δ.insFace s₀ p hp).word = invW (Sy.fullWord s₀) ++ Δ.word := by
  show (Δ.fSeg s₀ ++ Δ.outer).map (Δ.fLab s₀) = _
  rw [List.map_append]
  congr 1
  · unfold fSeg invW SideSys.fullWord
    rw [iterate_eq_map, List.map_map, List.map_map, ← List.map_reverse, range_reverse,
      List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hk := Sy.two_le_per s₀
    show Δ.fLab s₀ ((fun d => d - 1)^[i] _) = invL (Sy.ltr (Sy.nxt^[Sy.per s₀ - 1 - i] s₀))
    rw [pred_iter, fLab_out _ _ _ (by omega)]
    have e : Δ.freshD + 2 * Sy.per s₀ - 1 - i - Δ.freshD - Sy.per s₀ = Sy.per s₀ - 1 - i := by
      omega
    rw [e]
  · apply List.map_congr_left
    intro d hd
    exact fLab_old _ _ _ (Δ.lt_freshD d (Or.inr hd))

theorem insFace_chi (Δ : Dgm Sy) (s₀ : Sy.S) (p : ℕ)
    (hp : ∀ y L, Δ.outer = y :: L → Δ.v y = p) :
    Δ.chi ≤ (Δ.insFace s₀ p hp).chi ∧
      (Δ.inner = ∅ → Δ.outer = [] → 4 ≤ (Δ.insFace s₀ p hp).chi) := by
  have hk := Sy.two_le_per s₀
  have hin_new : ∀ d, Δ.freshD ≤ d → d < Δ.freshD + Sy.per s₀ →
      d ∈ (Δ.insFace s₀ p hp).inner := fun d h1 h2 =>
    Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h1, h2⟩)
  have hsub1 : Δ.names ∪ (Finset.Ico 1 (Sy.per s₀)).image (fun j => Δ.freshN p + j) ⊆
      (Δ.insFace s₀ p hp).names := by
    intro n hn
    rw [Finset.mem_union] at hn
    rcases hn with hn | hn
    · have hn' : n ∈ Δ.darts.image Δ.v := hn
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn'
      rw [mem_darts] at hd
      refine Finset.mem_image.mpr ⟨d, ?_, fV_old _ _ _ _ (Δ.lt_freshD d hd)⟩
      rw [mem_darts]
      rcases hd with hd | hd
      · exact Or.inl (Finset.mem_union_left _ hd)
      · exact Or.inr (List.mem_append_right _ hd)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      rw [Finset.mem_Ico] at hj
      refine Finset.mem_image.mpr ⟨Δ.freshD + j, ?_, ?_⟩
      · rw [mem_darts]; exact Or.inl (hin_new _ (by omega) (by omega))
      · show Δ.fV s₀ p (Δ.freshD + j) = _
        rw [fV_in _ _ _ _ (by omega) (by omega)]
        have e : Δ.freshD + j - Δ.freshD = j := by omega
        rw [e]
  have hdisj : Disjoint Δ.names
      ((Finset.Ico 1 (Sy.per s₀)).image (fun j => Δ.freshN p + j)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn'
    rw [Finset.mem_Ico] at hj
    have := Δ.names_le_freshN p _ hn
    omega
  have hcardI : ((Finset.Ico 1 (Sy.per s₀)).image (fun j => Δ.freshN p + j)).card =
      Sy.per s₀ - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h), Nat.card_Ico]
  have hc1 : Δ.names.card + Sy.per s₀ ≤ (Δ.insFace s₀ p hp).names.card + 1 := by
    have h1 := Finset.card_le_card hsub1
    rw [Finset.card_union_of_disjoint hdisj, hcardI] at h1
    omega
  have hdj : Disjoint Δ.inner (Finset.Ico Δ.freshD (Δ.freshD + Sy.per s₀)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    rw [Finset.mem_Ico] at hd'
    have := Δ.lt_freshD d (Or.inl hd)
    omega
  have hkq : (0 : ℚ) < (Sy.per s₀ : ℚ) := by exact_mod_cast (by omega : 0 < Sy.per s₀)
  have hfs : (Δ.insFace s₀ p hp).faceSum = Δ.faceSum + 1 := by
    unfold faceSum
    show ∑ d ∈ Δ.inner ∪ Finset.Ico Δ.freshD (Δ.freshD + Sy.per s₀),
      (1 : ℚ) / (Sy.per (Δ.fCl s₀ d)) = _
    rw [Finset.sum_union hdj]
    congr 1
    · apply Finset.sum_congr rfl
      intro d hd
      rw [fCl_old _ _ _ (Δ.lt_freshD d (Or.inl hd))]
    · have hcon : ∀ d ∈ Finset.Ico Δ.freshD (Δ.freshD + Sy.per s₀),
          (1 : ℚ) / (Sy.per (Δ.fCl s₀ d)) = (1 : ℚ) / (Sy.per s₀) := by
        intro d hd
        rw [Finset.mem_Ico] at hd
        rw [fCl_new _ _ _ hd.1, per_nxt_iter]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have e : Δ.freshD + Sy.per s₀ - Δ.freshD = Sy.per s₀ := by omega
      rw [e]
      exact mul_one_div_cancel (ne_of_gt hkq)
  have hic : (Δ.insFace s₀ p hp).inner.card = Δ.inner.card + Sy.per s₀ := by
    show (Δ.inner ∪ Finset.Ico Δ.freshD (Δ.freshD + Sy.per s₀)).card = _
    rw [Finset.card_union_of_disjoint hdj, Nat.card_Ico]
    omega
  have hol : (Δ.insFace s₀ p hp).outer.length = Sy.per s₀ + Δ.outer.length := by
    show (Δ.fSeg s₀ ++ Δ.outer).length = _
    rw [List.length_append]
    unfold fSeg
    rw [List.length_iterate]
  have hc1' : (Δ.names.card : ℚ) + (Sy.per s₀ : ℚ) ≤ ((Δ.insFace s₀ p hp).names.card : ℚ) + 1 := by
    exact_mod_cast hc1
  constructor
  · unfold chi
    rw [hfs, hic, hol]
    push_cast
    linarith
  · intro hi ho
    have hsub2 : insert p ((Finset.Ico 1 (Sy.per s₀)).image (fun j => Δ.freshN p + j)) ⊆
        (Δ.insFace s₀ p hp).names := by
      intro n hn
      rw [Finset.mem_insert] at hn
      rcases hn with hn | hn
      · rw [hn]
        refine Finset.mem_image.mpr ⟨Δ.freshD, ?_, fV_base _ _ _⟩
        rw [mem_darts]; exact Or.inl (hin_new _ (le_refl _) (by omega))
      · exact hsub1 (Finset.mem_union_right _ hn)
    have hpn : p ∉ (Finset.Ico 1 (Sy.per s₀)).image (fun j => Δ.freshN p + j) := by
      intro h
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Ico] at hj
      have := Δ.le_freshN p
      omega
    have hc2 : Sy.per s₀ ≤ (Δ.insFace s₀ p hp).names.card := by
      have h1 := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem hpn, hcardI] at h1
      omega
    have hc2' : (Sy.per s₀ : ℚ) ≤ ((Δ.insFace s₀ p hp).names.card : ℚ) := by exact_mod_cast hc2
    unfold chi
    rw [hfs, hic, hol, ho]
    unfold faceSum
    rw [hi]
    simp only [Finset.sum_empty, Finset.card_empty, List.length_nil]
    push_cast
    linarith

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118VanKampen.lean
section

/-!
The van Kampen lemma for reduced diagrams: a nonempty word which is trivial in the presented
group is the outer word of a reduced diagram `Δ` with `4 ≤ Δ.chi`.
-/

namespace Kourovka1118Diagram

variable {A : Type}

namespace Dgm

variable {Sy : SideSys A}

/-- The name of the vertex at the beginning of the outer face. -/
def headName (Δ : Dgm Sy) : ℕ :=
  match Δ.outer with
  | [] => 0
  | y :: _ => Δ.v y

theorem headName_spec (Δ : Dgm Sy) : ∀ y L, Δ.outer = y :: L → Δ.v y = Δ.headName := by
  intro y L h
  unfold headName
  rw [h]

end Dgm

namespace SideSys

variable (Sy : SideSys A)

theorem fullWord_eq (s : Sy.S) : Sy.fullWord s = Sy.ltr s :: Sy.tailWord s := by
  unfold fullWord tailWord
  obtain ⟨m, hm⟩ : ∃ m, Sy.per s = m + 1 := ⟨Sy.per s - 1, by have := Sy.two_le_per s; omega⟩
  rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem invW_fullWord_mir (s : Sy.S) :
    invW (Sy.fullWord (Sy.mir s)) = Sy.tailWord s ++ [Sy.ltr s] := by
  rw [fullWord_eq, Sy.ltr_mir, tailWord_mir]
  show invW ([invL (Sy.ltr s)] ++ invW (Sy.tailWord s)) = _
  rw [invW_append, invW_invW, invW_singleton, invL_invL]

end SideSys

/-- A word is good if it is empty or the outer word of a reduced diagram with `4 ≤ chi`. -/
def Good (Sy : SideSys A) (w : List (A × Bool)) : Prop :=
  w = [] ∨ ∃ Δ : Dgm Sy, Δ.word = w ∧ 4 ≤ Δ.chi

section good

variable (Sy : SideSys A)

theorem good_rot (U V : List (A × Bool)) (h : Good Sy (U ++ V)) : Good Sy (V ++ U) := by
  rcases h with h | ⟨Δ, hw, hc⟩
  · left
    rw [List.append_eq_nil_iff] at h ⊢
    exact ⟨h.2, h.1⟩
  · obtain ⟨Δ', hw', -, hc'⟩ := Dgm.rot_word Δ U V hw
    exact Or.inr ⟨Δ', hw', by rw [hc']; exact hc⟩

theorem good_cancel (b : A × Bool) (X Z : List (A × Bool))
    (h : Good Sy (X ++ b :: invL b :: Z)) : Good Sy (X ++ Z) := by
  by_cases hne : X ++ Z = []
  · exact Or.inl hne
  · rcases h with h | ⟨Δ, hw, hc⟩
    · simp at h
    · obtain ⟨Δ', hw', hc'⟩ := Dgm.stepW_all Sy Δ X Z b hw hne
      exact Or.inr ⟨Δ', hw', le_trans hc hc'⟩

variable [Inhabited Sy.S] [Inhabited A]

theorem good_spur_front (a : A × Bool) (w : List (A × Bool)) (h : Good Sy w) :
    Good Sy (a :: invL a :: w) := by
  right
  rcases h with rfl | ⟨Δ, hw, hc⟩
  · exact ⟨(Dgm.nil Sy).insSpur a 0 (fun y L h => absurd h.symm (List.cons_ne_nil y L)),
      Dgm.insSpur_word _ a 0 _, (Dgm.insSpur_chi _ a 0 _).2 rfl rfl⟩
  · refine ⟨Δ.insSpur a Δ.headName Δ.headName_spec, ?_, ?_⟩
    · rw [Dgm.insSpur_word, hw]
    · exact le_trans hc (Dgm.insSpur_chi _ a _ _).1

theorem good_face_front (s : Sy.S) (w : List (A × Bool)) (h : Good Sy w) :
    Good Sy (invW (Sy.fullWord s) ++ w) := by
  right
  rcases h with rfl | ⟨Δ, hw, hc⟩
  · exact ⟨(Dgm.nil Sy).insFace s 0 (fun y L h => absurd h.symm (List.cons_ne_nil y L)),
      Dgm.insFace_word _ s 0 _, (Dgm.insFace_chi _ s 0 _).2 rfl rfl⟩
  · refine ⟨Δ.insFace s Δ.headName Δ.headName_spec, ?_, ?_⟩
    · rw [Dgm.insFace_word, hw]
    · exact le_trans hc (Dgm.insFace_chi _ s _ _).1

theorem good_spur (a : A × Bool) (X Y : List (A × Bool)) (h : Good Sy (X ++ Y)) :
    Good Sy (X ++ a :: invL a :: Y) := by
  have h1 := good_rot Sy X Y h
  have h2 := good_spur_front Sy a _ h1
  exact good_rot Sy (a :: invL a :: Y) X h2

theorem good_face (s : Sy.S) (X Y : List (A × Bool)) (h : Good Sy (X ++ Y)) :
    Good Sy (X ++ invW (Sy.fullWord s) ++ Y) := by
  have h1 := good_rot Sy X Y h
  have h2 := good_face_front Sy s _ h1
  have h3 := good_rot Sy (invW (Sy.fullWord s) ++ Y) X (by rw [List.append_assoc]; exact h2)
  rw [List.append_assoc]
  exact h3

theorem good_face' (s : Sy.S) (X Y : List (A × Bool)) (h : Good Sy (X ++ Y)) :
    Good Sy (X ++ Sy.fullWord s ++ Y) := by
  have h1 : Good Sy (X ++ Sy.ltr s :: invL (Sy.ltr s) :: Y) := good_spur Sy _ X Y h
  have h2 : Good Sy ((X ++ [Sy.ltr s]) ++ invW (Sy.fullWord (Sy.mir s)) ++
      (invL (Sy.ltr s) :: Y)) :=
    good_face Sy (Sy.mir s) (X ++ [Sy.ltr s]) (invL (Sy.ltr s) :: Y) (by simpa using h1)
  rw [Sy.invW_fullWord_mir] at h2
  have h3 : Good Sy ((X ++ [Sy.ltr s] ++ Sy.tailWord s) ++ Y) :=
    good_cancel Sy (Sy.ltr s) (X ++ [Sy.ltr s] ++ Sy.tailWord s) Y (by simpa using h2)
  rw [Sy.fullWord_eq]
  simpa using h3

end good

/-- Derivations of words: insertion and deletion of cancelling pairs, insertion of relators. -/
inductive Der (Sy : SideSys A) : List (A × Bool) → Prop
  | nil : Der Sy []
  | spur (a : A × Bool) (X Y : List (A × Bool)) : Der Sy (X ++ Y) → Der Sy (X ++ a :: invL a :: Y)
  | cancel (a : A × Bool) (X Y : List (A × Bool)) :
      Der Sy (X ++ a :: invL a :: Y) → Der Sy (X ++ Y)
  | rel (s : Sy.S) (X Y : List (A × Bool)) :
      Der Sy (X ++ Y) → Der Sy (X ++ invW (Sy.fullWord s) ++ Y)
  | rel' (s : Sy.S) (X Y : List (A × Bool)) : Der Sy (X ++ Y) → Der Sy (X ++ Sy.fullWord s ++ Y)

section der

variable {Sy : SideSys A}

theorem der_good [Inhabited Sy.S] [Inhabited A] {w : List (A × Bool)} (h : Der Sy w) :
    Good Sy w := by
  induction h with
  | nil => exact Or.inl rfl
  | spur a X Y _ ih => exact good_spur Sy a X Y ih
  | cancel a X Y _ ih => exact good_cancel Sy a X Y ih
  | rel s X Y _ ih => exact good_face Sy s X Y ih
  | rel' s X Y _ ih => exact good_face' Sy s X Y ih

theorem der_ctx {u : List (A × Bool)} (hu : Der Sy u) :
    ∀ X Y : List (A × Bool), Der Sy (X ++ Y) → Der Sy (X ++ u ++ Y) := by
  induction hu with
  | nil => intro X Y h; simpa using h
  | spur a X' Y' _ ih =>
    intro X Y h
    have := Der.spur a (X ++ X') (Y' ++ Y) (by simpa using ih X Y h)
    simpa using this
  | cancel a X' Y' _ ih =>
    intro X Y h
    have := Der.cancel a (X ++ X') (Y' ++ Y) (by simpa using ih X Y h)
    simpa using this
  | rel s X' Y' _ ih =>
    intro X Y h
    have := Der.rel s (X ++ X') (Y' ++ Y) (by simpa using ih X Y h)
    simpa using this
  | rel' s X' Y' _ ih =>
    intro X Y h
    have := Der.rel' s (X ++ X') (Y' ++ Y) (by simpa using ih X Y h)
    simpa using this

theorem der_append {u v : List (A × Bool)} (hu : Der Sy u) (hv : Der Sy v) : Der Sy (u ++ v) := by
  simpa using der_ctx hu [] v (by simpa using hv)

theorem invW_pair (a : A × Bool) (X Y : List (A × Bool)) :
    invW (X ++ a :: invL a :: Y) = invW Y ++ a :: invL a :: invW X := by
  have e : X ++ a :: invL a :: Y = X ++ ([a] ++ ([invL a] ++ Y)) := rfl
  rw [e, invW_append, invW_append, invW_append, invW_singleton, invW_singleton, invL_invL]
  simp

theorem der_inv {u : List (A × Bool)} (hu : Der Sy u) : Der Sy (invW u) := by
  induction hu with
  | nil => exact Der.nil
  | spur a X Y _ ih =>
    rw [invW_pair]
    rw [invW_append] at ih
    exact Der.spur a _ _ ih
  | cancel a X Y _ ih =>
    rw [invW_pair] at ih
    rw [invW_append]
    exact Der.cancel a _ _ ih
  | rel s X Y _ ih =>
    rw [invW_append] at ih
    rw [invW_append, invW_append, invW_invW, ← List.append_assoc]
    exact Der.rel' s _ _ ih
  | rel' s X Y _ ih =>
    rw [invW_append] at ih
    rw [invW_append, invW_append, ← List.append_assoc]
    exact Der.rel s _ _ ih

theorem der_self_inv (Sy : SideSys A) (g : List (A × Bool)) : Der Sy (g ++ invW g) := by
  induction g using List.reverseRecOn with
  | nil => exact Der.nil
  | append_singleton g a ih =>
    have e : (g ++ [a]) ++ invW (g ++ [a]) = g ++ a :: invL a :: invW g := by
      rw [invW_append, invW_singleton]
      simp
    rw [e]
    exact Der.spur a _ _ ih

theorem der_step {L₁ L₂ : List (A × Bool)} (h : FreeGroup.Red.Step L₁ L₂) :
    Der Sy L₁ ↔ Der Sy L₂ := by
  cases h with
  | not => exact ⟨fun h => Der.cancel (_, _) _ _ h, fun h => Der.spur (_, _) _ _ h⟩

theorem der_red {L₁ L₂ : List (A × Bool)}
    (h : Relation.ReflTransGen FreeGroup.Red.Step L₁ L₂) : Der Sy L₁ ↔ Der Sy L₂ := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hs ih => exact ih.trans (der_step hs)

theorem der_mk_eq {L₁ L₂ : List (A × Bool)} (h : FreeGroup.mk L₁ = FreeGroup.mk L₂) :
    Der Sy L₁ ↔ Der Sy L₂ := by
  obtain ⟨c, h1, h2⟩ := FreeGroup.Red.exact.mp h
  exact (der_red h1).trans (der_red h2).symm

/-- The subgroup of the free group of all elements represented by derivable words. -/
def derSubgroup (Sy : SideSys A) : Subgroup (FreeGroup A) where
  carrier := {g | ∃ w, FreeGroup.mk w = g ∧ Der Sy w}
  mul_mem' := by
    rintro _ _ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    exact ⟨u ++ v, FreeGroup.mul_mk.symm, der_append hu hv⟩
  one_mem' := ⟨[], FreeGroup.one_eq_mk.symm, Der.nil⟩
  inv_mem' := by
    rintro _ ⟨u, rfl, hu⟩
    exact ⟨invW u, FreeGroup.inv_mk.symm, der_inv hu⟩

theorem mem_derSubgroup (Sy : SideSys A) (g : FreeGroup A) :
    g ∈ derSubgroup Sy ↔ ∃ w, FreeGroup.mk w = g ∧ Der Sy w := Iff.rfl

instance derSubgroup_normal (Sy : SideSys A) : (derSubgroup Sy).Normal := by
  constructor
  intro n hn g
  rw [mem_derSubgroup] at hn ⊢
  obtain ⟨u, rfl, hu⟩ := hn
  obtain ⟨L, rfl⟩ := Quot.exists_rep g
  show ∃ w, FreeGroup.mk w = FreeGroup.mk L * FreeGroup.mk u * (FreeGroup.mk L)⁻¹ ∧ Der Sy w
  refine ⟨L ++ u ++ invW L, ?_, der_ctx hu _ _ (der_self_inv Sy _)⟩
  have e : FreeGroup.mk (invW L) = (FreeGroup.mk L)⁻¹ := FreeGroup.inv_mk.symm
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, e]

theorem der_of_normalClosure (Sy : SideSys A) (R : Set (FreeGroup A))
    (hR : ∀ r ∈ R, ∃ s : Sy.S, r = FreeGroup.mk (Sy.fullWord s)) (w : List (A × Bool))
    (hw : FreeGroup.mk w ∈ Subgroup.normalClosure R) : Der Sy w := by
  have hle : Subgroup.normalClosure R ≤ derSubgroup Sy := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    obtain ⟨s, rfl⟩ := hR r hr
    exact (mem_derSubgroup Sy _).mpr
      ⟨Sy.fullWord s, rfl, by simpa using Der.rel' s [] [] Der.nil⟩
  obtain ⟨w', hw', hd⟩ := (mem_derSubgroup Sy _).mp (hle hw)
  exact (der_mk_eq hw').mp hd

/-- The van Kampen lemma for reduced diagrams with the Euler characteristic bound. -/
theorem vanKampen (Sy : SideSys A) [Inhabited Sy.S] [Inhabited A] (R : Set (FreeGroup A))
    (hR : ∀ r ∈ R, ∃ s : Sy.S, r = FreeGroup.mk (Sy.fullWord s)) (w : List (A × Bool))
    (hw : FreeGroup.mk w ∈ Subgroup.normalClosure R) (hne : w ≠ []) :
    ∃ Δ : Dgm Sy, Δ.word = w ∧ 4 ≤ Δ.chi := by
  rcases der_good (der_of_normalClosure Sy R hR w hw) with h | h
  · exact absurd h hne
  · exact h

end der

end Kourovka1118Diagram

end

-- Kourovka1118Weight.lean
section

/-!
The weight count: a reduced diagram whose outer word is a power of a generator `x` and which
carries a weight certificate satisfies `chi ≤ 2`.
-/

namespace Kourovka1118Diagram

variable {A : Type}

theorem path_exists (b : ℕ) (L : List ℕ) (a e : ℕ) (he : e ∈ b :: L) :
    ∃ c, (e, c) ∈ path b L a := by
  induction L generalizing b with
  | nil =>
    rw [List.mem_singleton] at he
    exact ⟨a, by rw [he]; exact List.mem_singleton.mpr rfl⟩
  | cons c L ih =>
    rcases List.mem_cons.mp he with h | h
    · exact ⟨c, by rw [h]; exact List.mem_cons_self⟩
    · obtain ⟨c', hc'⟩ := ih c h
      exact ⟨c', List.mem_cons_of_mem _ hc'⟩

theorem cyc_exists (L : List ℕ) (e : ℕ) (he : e ∈ L) : ∃ c, (e, c) ∈ cyc L := by
  cases L with
  | nil => simp at he
  | cons a L => exact path_exists a L a e he

theorem sum_seq_le (F : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ d ∈ F, 0 ≤ w d) (e : ℕ → ℕ) (k : ℕ)
    (hin : ∀ i, i < k → e i ∈ F) (hinj : ∀ i j, i < j → j < k → e i ≠ e j) :
    ∑ i ∈ Finset.range k, w (e i) ≤ ∑ d ∈ F, w d := by
  have himg : ∑ d ∈ (Finset.range k).image e, w d = ∑ i ∈ Finset.range k, w (e i) := by
    apply Finset.sum_image
    intro i hi j hj hij
    have hi' : i < k := by simpa using hi
    have hj' : j < k := by simpa using hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hinj i j h hj' hij
    · exact hinj j i h hi' hij.symm
  rw [← himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    exact hin i (Finset.mem_range.mp hi)
  · intro d hd _
    exact hw d hd

theorem path_exists_snd (b : ℕ) (L : List ℕ) (a e : ℕ) (he : e = a ∨ e ∈ L) :
    ∃ c, (c, e) ∈ path b L a := by
  induction L generalizing b with
  | nil =>
    rcases he with h | h
    · exact ⟨b, by rw [h]; exact List.mem_singleton.mpr rfl⟩
    · simp at h
  | cons c L ih =>
    rcases he with h | h
    · obtain ⟨c', hc'⟩ := ih c (Or.inl h)
      exact ⟨c', List.mem_cons_of_mem _ hc'⟩
    · rcases List.mem_cons.mp h with h | h
      · exact ⟨b, by rw [h]; exact List.mem_cons_self⟩
      · obtain ⟨c', hc'⟩ := ih c (Or.inr h)
        exact ⟨c', List.mem_cons_of_mem _ hc'⟩

theorem cyc_exists_fst (L : List ℕ) (e : ℕ) (he : e ∈ L) : ∃ c, (c, e) ∈ cyc L := by
  cases L with
  | nil => simp at he
  | cons a L => exact path_exists_snd a L a e (List.mem_cons.mp he)

/-- A weight certificate for the generator `x`: angles `α` at the corners of the polygons, with
the face inequalities (up to the potential `ψ`), antisymmetric corrections `ω` across the edges,
lower bounds `D` for the weights of walks in the link graph which force closed walks to have
weight at least `2 * S`, and a potential `P` which forces the walks between two ends of edges
labelled `x` to have weight at least `S`. -/
structure Cert (Sy : SideSys A) (x : A) where
  S : ℚ
  S_pos : 0 < S
  α : Sy.S → ℚ
  ψ : Sy.S → ℚ
  face : ∀ s, α s ≤ S * (1 - 2 / (Sy.per s : ℚ)) + ψ s - ψ (Sy.nxt s)
  ω : Sy.S → Sy.S → ℚ
  ω_anti : ∀ s t, ω t s = -ω s t
  D : Sy.S → Sy.S → ℚ
  D1 : ∀ s, D s s ≤ 0
  D2 : ∀ s₀ s t, Sy.ltr t = invL (Sy.ltr s) → t ≠ Sy.mir s →
    D s₀ (Sy.nxt t) ≤ D s₀ s + (α s + ω s t)
  D3 : ∀ s t, Sy.ltr t = invL (Sy.ltr s) → t ≠ Sy.mir s →
    2 * S ≤ D (Sy.nxt t) s + (α s + ω s t)
  P : Sy.S → ℚ
  P1 : ∀ t, Sy.ltr t = (x, false) → P (Sy.nxt t) ≤ 0
  P2 : ∀ s t, Sy.ltr t = invL (Sy.ltr s) → t ≠ Sy.mir s → P (Sy.nxt t) ≤ P s + (α s + ω s t)
  P3 : ∀ s, Sy.ltr s = (x, false) → S ≤ P s + α s

namespace Dgm

variable {Sy : SideSys A}

/-- The rotation around a vertex. -/
def sig (Δ : Dgm Sy) (d : ℕ) : ℕ := Δ.phi (Δ.alp d)

theorem sig_inner (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner ∨ d ∈ Δ.outer)
    (ha : Δ.alp d ∈ Δ.inner) : Δ.sig d ∈ Δ.inner ∧ Δ.v (Δ.sig d) = Δ.v d := by
  refine ⟨Δ.phi_mem _ ha, ?_⟩
  unfold sig
  rw [Δ.v_inner _ ha, Δ.alp_alp d hd]

theorem sig_inj (Δ : Dgm Sy) (d d' : ℕ) (hd : d ∈ Δ.inner ∨ d ∈ Δ.outer)
    (hd' : d' ∈ Δ.inner ∨ d' ∈ Δ.outer) (ha : Δ.alp d ∈ Δ.inner) (ha' : Δ.alp d' ∈ Δ.inner)
    (h : Δ.sig d = Δ.sig d') : d = d' := by
  have h1 := Δ.phi_inj _ _ ha ha' h
  calc d = Δ.alp (Δ.alp d) := (Δ.alp_alp d hd).symm
    _ = Δ.alp (Δ.alp d') := by rw [h1]
    _ = d' := Δ.alp_alp d' hd'

theorem sig_iter (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner ∨ d ∈ Δ.outer) (N : ℕ)
    (H : ∀ i, i < N → Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) :
    ∀ i, i ≤ N → (Δ.sig^[i] d ∈ Δ.inner ∨ Δ.sig^[i] d ∈ Δ.outer) ∧
      Δ.v (Δ.sig^[i] d) = Δ.v d ∧ (1 ≤ i → Δ.sig^[i] d ∈ Δ.inner) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨hd, rfl, fun h => absurd h (by omega)⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, -⟩ := ih (by omega)
    have h3 := Δ.sig_inner _ h1 (H i (by omega))
    rw [Function.iterate_succ_apply']
    exact ⟨Or.inl h3.1, h3.2.trans h2, fun _ => h3.1⟩

theorem sig_desc (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner ∨ d ∈ Δ.outer) (N : ℕ)
    (H : ∀ i, i < N → Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) :
    ∀ i k, i + k ≤ N → Δ.sig^[i] d = Δ.sig^[i + k] d → Δ.sig^[k] d = d := by
  intro i
  induction i with
  | zero => intro k _ h; simpa using h.symm
  | succ i ih =>
    intro k hk h
    apply ih k (by omega)
    have e1 : Δ.sig^[i + 1] d = Δ.sig (Δ.sig^[i] d) := Function.iterate_succ_apply' _ _ _
    have e2 : Δ.sig^[i + 1 + k] d = Δ.sig (Δ.sig^[i + k] d) := by
      rw [show i + 1 + k = (i + k) + 1 by omega]
      exact Function.iterate_succ_apply' _ _ _
    rw [e1, e2] at h
    exact Δ.sig_inj _ _ (Δ.sig_iter d hd N H i (by omega)).1
      (Δ.sig_iter d hd N H (i + k) (by omega)).1 (H i (by omega)) (H (i + k) (by omega)) h

theorem sig_no_return (Δ : Dgm Sy) (o : ℕ) (ho : o ∈ Δ.outer) (N : ℕ)
    (H : ∀ i, i < N → Δ.alp (Δ.sig^[i] o) ∈ Δ.inner) :
    ∀ i j, i < j → j ≤ N → Δ.sig^[i] o ≠ Δ.sig^[j] o := by
  intro i j hij hj h
  have h1 := Δ.sig_desc o (Or.inr ho) N H i (j - i) (by omega)
    (by rw [show i + (j - i) = j by omega]; exact h)
  have h2 := (Δ.sig_iter o (Or.inr ho) N H (j - i) (by omega)).2.2 (by omega)
  rw [h1] at h2
  exact Δ.outer_inner o ho h2

theorem arc_facts (Δ : Dgm Sy) (e : ℕ) (he : e ∈ Δ.inner) (ha : Δ.alp e ∈ Δ.inner) :
    Sy.ltr (Δ.cl (Δ.alp e)) = invL (Sy.ltr (Δ.cl e)) ∧ Δ.cl (Δ.alp e) ≠ Sy.mir (Δ.cl e) ∧
      Sy.nxt (Δ.cl (Δ.alp e)) = Δ.cl (Δ.sig e) := by
  refine ⟨?_, Δ.red e he ha, (Δ.phi_cl _ ha).symm⟩
  rw [← Δ.lab_inner _ ha, Δ.lab_alp e (Or.inl he), Δ.lab_inner e he]

theorem walk_le (Δ : Dgm Sy) (c : Sy.S → Sy.S → ℚ) (Q : Sy.S → ℚ)
    (hQ : ∀ s t, Sy.ltr t = invL (Sy.ltr s) → t ≠ Sy.mir s → Q (Sy.nxt t) ≤ Q s + c s t)
    (d a : ℕ) : ∀ n, (∀ i, a ≤ i → i < a + n →
        Δ.sig^[i] d ∈ Δ.inner ∧ Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) →
      Q (Δ.cl (Δ.sig^[a + n] d)) ≤ Q (Δ.cl (Δ.sig^[a] d)) +
        ∑ i ∈ Finset.Ico a (a + n), c (Δ.cl (Δ.sig^[i] d)) (Δ.cl (Δ.alp (Δ.sig^[i] d))) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro H
    have h1 := ih (fun i hi hi' => H i hi (by omega))
    obtain ⟨h2, h3⟩ := H (a + n) (by omega) (by omega)
    obtain ⟨f1, f2, f3⟩ := Δ.arc_facts _ h2 h3
    have h4 := hQ _ _ f1 f2
    rw [f3] at h4
    rw [show a + (n + 1) = (a + n) + 1 by omega, Function.iterate_succ_apply',
      Finset.sum_Ico_succ_top (by omega)]
    linarith

theorem sum_phi (Δ : Dgm Sy) (f : ℕ → ℚ) :
    ∑ d ∈ Δ.inner, f (Δ.phi d) = ∑ d ∈ Δ.inner, f d := by
  have hcardimg := Finset.card_image_of_injOn (s := Δ.inner) (f := Δ.phi)
    (fun a ha b hb h => Δ.phi_inj a b ha hb h)
  have himg : Δ.inner.image Δ.phi = Δ.inner := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      exact Δ.phi_mem d hd
    · exact le_of_eq hcardimg.symm
  have h1 : ∑ e ∈ Δ.inner.image Δ.phi, f e = ∑ d ∈ Δ.inner, f (Δ.phi d) := by
    apply Finset.sum_image
    intro a ha b hb h
    exact Δ.phi_inj a b ha hb h
  rw [← h1, himg]

theorem alp_outer_inner (Δ : Dgm Sy) (x : A) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (o : ℕ) (ho : o ∈ Δ.outer) : Δ.alp o ∈ Δ.inner := by
  rcases Δ.alp_mem o (Or.inr ho) with h | h
  · exact h
  · exfalso
    have h1 := Δ.lab_alp o (Or.inr ho)
    rw [hlab _ h, hlab _ ho] at h1
    simp [invL] at h1

/-- The modified weight of a dart. -/
def mw (Δ : Dgm Sy) {x : A} (C : Cert Sy x) (d : ℕ) : ℚ :=
  (if d ∈ Δ.inner then C.α (Δ.cl d) + C.P (Δ.cl d) else C.S) +
    (if d ∈ Δ.inner ∧ Δ.alp d ∈ Δ.inner then C.ω (Δ.cl d) (Δ.cl (Δ.alp d)) else 0) -
    (if Δ.alp d ∈ Δ.inner then C.P (Δ.cl (Δ.sig d)) else 0)

theorem mw_mid (Δ : Dgm Sy) {x : A} (C : Cert Sy x) (d : ℕ) (hd : d ∈ Δ.inner)
    (ha : Δ.alp d ∈ Δ.inner) :
    Δ.mw C d = (C.α (Δ.cl d) + C.ω (Δ.cl d) (Δ.cl (Δ.alp d))) +
      (C.P (Δ.cl d) - C.P (Δ.cl (Δ.sig d))) := by
  simp only [mw, hd, ha, and_self, ↓reduceIte]
  ring

theorem mw_end (Δ : Dgm Sy) (x : A) (C : Cert Sy x) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (d : ℕ) (hd : d ∈ Δ.inner) (ha : Δ.alp d ∈ Δ.outer) : C.S ≤ Δ.mw C d := by
  have hn : Δ.alp d ∉ Δ.inner := Δ.outer_inner _ ha
  have e : Δ.mw C d = C.α (Δ.cl d) + C.P (Δ.cl d) := by
    simp only [mw, hd, hn, and_false, ↓reduceIte]
    ring
  rw [e]
  have h1 := Δ.lab_alp _ (Or.inr ha)
  rw [Δ.alp_alp _ (Or.inl hd), hlab _ ha, Δ.lab_inner _ hd] at h1
  have h2 := C.P3 (Δ.cl d) (by rw [h1]; rfl)
  linarith

theorem mw_outer (Δ : Dgm Sy) (x : A) (C : Cert Sy x)
    (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true)) (o : ℕ) (ho : o ∈ Δ.outer) :
    C.S ≤ Δ.mw C o := by
  have hn : o ∉ Δ.inner := Δ.outer_inner _ ho
  have ha := Δ.alp_outer_inner x hlab o ho
  have e : Δ.mw C o = C.S - C.P (Δ.cl (Δ.sig o)) := by
    simp only [mw, hn, ha, false_and, ↓reduceIte]
    ring
  rw [e]
  have h1 : Δ.cl (Δ.sig o) = Sy.nxt (Δ.cl (Δ.alp o)) := Δ.phi_cl _ ha
  have h2 := C.P1 (Δ.cl (Δ.alp o)) (by
    rw [← Δ.lab_inner _ ha, Δ.lab_alp o (Or.inr ho), hlab o ho]
    rfl)
  rw [h1]
  linarith

theorem mw_nonneg (Δ : Dgm Sy) (x : A) (C : Cert Sy x)
    (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true)) (d : ℕ) (hd : d ∈ Δ.inner ∨ d ∈ Δ.outer) :
    0 ≤ Δ.mw C d := by
  have hS := C.S_pos
  rcases hd with hd | hd
  · rcases Δ.alp_mem d (Or.inl hd) with ha | ha
    · rw [Δ.mw_mid C d hd ha]
      obtain ⟨f1, f2, f3⟩ := Δ.arc_facts d hd ha
      have h := C.P2 _ _ f1 f2
      rw [f3] at h
      linarith
    · have := Δ.mw_end x C hlab d hd ha
      linarith
  · have := Δ.mw_outer x C hlab d hd
    linarith

theorem sum_mw (Δ : Dgm Sy) (x : A) (C : Cert Sy x) :
    ∑ d ∈ Δ.darts, Δ.mw C d = ∑ d ∈ Δ.inner, C.α (Δ.cl d) + C.S * (Δ.outer.length : ℚ) := by
  have hdisj : Disjoint Δ.inner Δ.outer.toFinset := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    exact Δ.outer_inner d (List.mem_toFinset.mp hd') hd
  have h1 : ∑ d ∈ Δ.darts, (if d ∈ Δ.inner then C.α (Δ.cl d) + C.P (Δ.cl d) else C.S) =
      ∑ d ∈ Δ.inner, (C.α (Δ.cl d) + C.P (Δ.cl d)) + C.S * (Δ.outer.length : ℚ) := by
    unfold darts
    rw [Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl (fun d hd => by simp only [hd, ↓reduceIte])
    · have hc : ∀ d ∈ Δ.outer.toFinset,
          (if d ∈ Δ.inner then C.α (Δ.cl d) + C.P (Δ.cl d) else C.S) = C.S := by
        intro d hd
        have := Δ.outer_inner d (List.mem_toFinset.mp hd)
        simp only [this, ↓reduceIte]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
        List.toFinset_card_of_nodup Δ.outer_nodup]
      ring
  have h2 : ∑ d ∈ Δ.darts, (if d ∈ Δ.inner ∧ Δ.alp d ∈ Δ.inner then
      C.ω (Δ.cl d) (Δ.cl (Δ.alp d)) else 0) = 0 := by
    rw [← Finset.sum_filter]
    have hre : ∑ d ∈ Δ.darts.filter (fun d => d ∈ Δ.inner ∧ Δ.alp d ∈ Δ.inner),
        C.ω (Δ.cl d) (Δ.cl (Δ.alp d)) =
        ∑ d ∈ Δ.darts.filter (fun d => d ∈ Δ.inner ∧ Δ.alp d ∈ Δ.inner),
          C.ω (Δ.cl (Δ.alp d)) (Δ.cl d) := by
      apply Finset.sum_nbij' Δ.alp Δ.alp
      · intro d hd
        rw [Finset.mem_filter, mem_darts] at hd ⊢
        exact ⟨Or.inl hd.2.2, hd.2.2, by rw [Δ.alp_alp d hd.1]; exact hd.2.1⟩
      · intro d hd
        rw [Finset.mem_filter, mem_darts] at hd ⊢
        exact ⟨Or.inl hd.2.2, hd.2.2, by rw [Δ.alp_alp d hd.1]; exact hd.2.1⟩
      · intro d hd
        rw [Finset.mem_filter, mem_darts] at hd
        exact Δ.alp_alp d hd.1
      · intro d hd
        rw [Finset.mem_filter, mem_darts] at hd
        exact Δ.alp_alp d hd.1
      · intro d hd
        rw [Finset.mem_filter, mem_darts] at hd
        rw [Δ.alp_alp d hd.1]
    have hneg : ∑ d ∈ Δ.darts.filter (fun d => d ∈ Δ.inner ∧ Δ.alp d ∈ Δ.inner),
        C.ω (Δ.cl (Δ.alp d)) (Δ.cl d) =
        -∑ d ∈ Δ.darts.filter (fun d => d ∈ Δ.inner ∧ Δ.alp d ∈ Δ.inner),
          C.ω (Δ.cl d) (Δ.cl (Δ.alp d)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d _
      exact C.ω_anti _ _
    linarith
  have h3 : ∑ d ∈ Δ.darts, (if Δ.alp d ∈ Δ.inner then C.P (Δ.cl (Δ.sig d)) else 0) =
      ∑ d ∈ Δ.inner, C.P (Δ.cl d) := by
    rw [← Finset.sum_filter, ← Δ.sum_phi (fun d => C.P (Δ.cl d))]
    apply Finset.sum_nbij' Δ.alp Δ.alp
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact hd.2
    · intro e he
      rw [Finset.mem_filter, mem_darts]
      exact ⟨Δ.alp_mem e (Or.inl he), by rw [Δ.alp_alp e (Or.inl he)]; exact he⟩
    · intro d hd
      rw [Finset.mem_filter, mem_darts] at hd
      exact Δ.alp_alp d hd.1
    · intro e he
      exact Δ.alp_alp e (Or.inl he)
    · intro d _
      rfl
  unfold mw
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3, Finset.sum_add_distrib]
  ring

theorem fiber_ge (Δ : Dgm Sy) (x : A) (C : Cert Sy x)
    (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true)) (p : ℕ) (hp : p ∈ Δ.names) :
    2 * C.S ≤ ∑ d ∈ Δ.darts.filter (fun d => Δ.v d = p), Δ.mw C d := by
  have hSpos := C.S_pos
  have hwt : ∀ d ∈ Δ.darts.filter (fun d => Δ.v d = p), 0 ≤ Δ.mw C d := fun d hd =>
    Δ.mw_nonneg x C hlab d ((Δ.mem_darts d).mp (Finset.mem_filter.mp hd).1)
  have hmemF : ∀ d, (d ∈ Δ.inner ∨ d ∈ Δ.outer) → Δ.v d = p →
      d ∈ Δ.darts.filter (fun d => Δ.v d = p) := by
    intro d hd hv
    exact Finset.mem_filter.mpr ⟨(Δ.mem_darts d).mpr hd, hv⟩
  by_cases hA : ∃ o ∈ Δ.outer, Δ.v o = p
  · obtain ⟨o, ho, hvo⟩ := hA
    obtain ⟨c, hc⟩ := cyc_exists_fst Δ.outer o ho
    have hco : c ∈ Δ.outer := cyc_fst_mem _ _ hc
    have hv : Δ.v o = Δ.v (Δ.alp c) := Δ.v_outer _ hc
    have hac : Δ.alp c ∈ Δ.inner := Δ.alp_outer_inner x hlab c hco
    have he : C.S ≤ Δ.mw C (Δ.alp c) :=
      Δ.mw_end x C hlab _ hac (by rw [Δ.alp_alp c (Or.inr hco)]; exact hco)
    have ho' : C.S ≤ Δ.mw C o := Δ.mw_outer x C hlab o ho
    have hne : o ≠ Δ.alp c := by
      intro h
      apply Δ.outer_inner o ho
      rw [h]
      exact hac
    have hsub : ({o, Δ.alp c} : Finset ℕ) ⊆ Δ.darts.filter (fun d => Δ.v d = p) := by
      intro d hd
      rw [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h | h
      · rw [h]
        exact hmemF _ (Or.inr ho) hvo
      · rw [h]
        exact hmemF _ (Or.inl hac) (hv.symm.trans hvo)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => hwt d hd)
    rw [Finset.sum_pair hne] at h1
    linarith
  · have hA' : ∀ o ∈ Δ.outer, Δ.v o ≠ p := fun o ho hv => hA ⟨o, ho, hv⟩
    obtain ⟨d₀, hd₀, hv₀⟩ := Finset.mem_image.mp hp
    rw [mem_darts] at hd₀
    have hd₀i : d₀ ∈ Δ.inner := by
      rcases hd₀ with h | h
      · exact h
      · exact absurd hv₀ (hA' d₀ h)
    have hnoout : ∀ e, e ∈ Δ.inner → Δ.v e = p → Δ.alp e ∈ Δ.inner := by
      intro e he hv
      rcases Δ.alp_mem e (Or.inl he) with h | h
      · exact h
      · exfalso
        obtain ⟨c, hc⟩ := cyc_exists Δ.outer _ h
        have h1 : Δ.v c = Δ.v (Δ.alp (Δ.alp e)) := Δ.v_outer _ hc
        rw [Δ.alp_alp e (Or.inl he)] at h1
        exact hA' c (cyc_snd_mem _ _ hc) (h1.trans hv)
    have hall : ∀ i, Δ.sig^[i] d₀ ∈ Δ.inner ∧ Δ.v (Δ.sig^[i] d₀) = p ∧
        Δ.alp (Δ.sig^[i] d₀) ∈ Δ.inner := by
      intro i
      induction i with
      | zero => exact ⟨hd₀i, hv₀, hnoout _ hd₀i hv₀⟩
      | succ i ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        have h4 := Δ.sig_inner _ (Or.inl h1) h3
        rw [Function.iterate_succ_apply']
        exact ⟨h4.1, h4.2.trans h2, hnoout _ h4.1 (h4.2.trans h2)⟩
    have H : ∀ N i, i < N → Δ.alp (Δ.sig^[i] d₀) ∈ Δ.inner := fun _ i _ => (hall i).2.2
    have hexB : ∃ k, 1 ≤ k ∧ Δ.sig^[k] d₀ = d₀ := by
      obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (Δ.inner.card + 1)) (t := Δ.inner) (f := fun i => Δ.sig^[i] d₀)
        (by simp) (fun i _ => (hall i).1)
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact ⟨j - i, by omega, Δ.sig_desc d₀ (Or.inl hd₀i) j (H j) i (j - i) (by omega)
          (by rw [show i + (j - i) = j by omega]; exact heq)⟩
      · exact ⟨i - j, by omega, Δ.sig_desc d₀ (Or.inl hd₀i) i (H i) j (i - j) (by omega)
          (by rw [show j + (i - j) = i by omega]; exact heq.symm)⟩
    obtain ⟨m, hm1, hm2, hmin⟩ : ∃ m, 1 ≤ m ∧ Δ.sig^[m] d₀ = d₀ ∧
        ∀ k, 1 ≤ k → k < m → Δ.sig^[k] d₀ ≠ d₀ := by
      refine ⟨Nat.find hexB, (Nat.find_spec hexB).1, (Nat.find_spec hexB).2, ?_⟩
      intro k hk1 hk2 hc
      exact Nat.find_min hexB hk2 ⟨hk1, hc⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hseq := sum_seq_le _ (Δ.mw C) hwt (fun i => Δ.sig^[i] d₀) (k + 1)
      (fun i _ => hmemF _ (Or.inl (hall i).1) (hall i).2.1)
      (fun i j hij hj h => hmin (j - i) (by omega) (by omega)
        (Δ.sig_desc d₀ (Or.inl hd₀i) j (H j) i (j - i) (by omega)
          (by rw [show i + (j - i) = j by omega]; exact h)))
    have hmid : ∀ i, Δ.mw C (Δ.sig^[i] d₀) =
        (C.α (Δ.cl (Δ.sig^[i] d₀)) +
          C.ω (Δ.cl (Δ.sig^[i] d₀)) (Δ.cl (Δ.alp (Δ.sig^[i] d₀)))) +
        (C.P (Δ.cl (Δ.sig^[i] d₀)) - C.P (Δ.cl (Δ.sig^[i + 1] d₀))) := by
      intro i
      rw [Δ.mw_mid C _ (hall i).1 (hall i).2.2, Function.iterate_succ_apply']
    have hsum : ∑ i ∈ Finset.range (k + 1), Δ.mw C (Δ.sig^[i] d₀) =
        ∑ i ∈ Finset.Ico 0 k, (C.α (Δ.cl (Δ.sig^[i] d₀)) +
          C.ω (Δ.cl (Δ.sig^[i] d₀)) (Δ.cl (Δ.alp (Δ.sig^[i] d₀)))) +
        (C.α (Δ.cl (Δ.sig^[k] d₀)) +
          C.ω (Δ.cl (Δ.sig^[k] d₀)) (Δ.cl (Δ.alp (Δ.sig^[k] d₀)))) := by
      rw [Finset.sum_congr rfl (fun i _ => hmid i), Finset.sum_add_distrib,
        Finset.sum_range_sub', hm2, Finset.sum_range_succ, Finset.range_eq_Ico]
      simp
    have hwalk := Δ.walk_le (fun s t => C.α s + C.ω s t) (C.D (Δ.cl d₀)) (C.D2 (Δ.cl d₀)) d₀ 0 k
      (fun i _ _ => ⟨(hall i).1, (hall i).2.2⟩)
    rw [Nat.zero_add] at hwalk
    have hstart : C.D (Δ.cl d₀) (Δ.cl (Δ.sig^[0] d₀)) ≤ 0 := C.D1 _
    obtain ⟨f1, f2, f3⟩ := Δ.arc_facts _ (hall k).1 (hall k).2.2
    have hend := C.D3 _ _ f1 f2
    have e : Δ.sig (Δ.sig^[k] d₀) = d₀ := by
      have h := hm2
      rw [Function.iterate_succ_apply'] at h
      exact h
    rw [f3, e] at hend
    linarith

/-- The weight count. -/
theorem cert_chi (Δ : Dgm Sy) (x : A) (C : Cert Sy x)
    (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true)) : Δ.chi ≤ 2 := by
  have hV : 2 * C.S * (Δ.names.card : ℚ) ≤ ∑ d ∈ Δ.darts, Δ.mw C d := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Δ.darts) (t := Δ.names) (g := Δ.v)
      (fun d hd => Finset.mem_image_of_mem _ hd) (Δ.mw C)
    rw [← h1]
    have h2 : ∑ _p ∈ Δ.names, (2 * C.S) ≤
        ∑ p ∈ Δ.names, ∑ d ∈ Δ.darts.filter (fun d => Δ.v d = p), Δ.mw C d :=
      Finset.sum_le_sum (fun p hp => Δ.fiber_ge x C hlab p hp)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hT := Δ.sum_mw x C
  have hbij := Δ.sum_phi (fun d => C.ψ (Δ.cl d))
  have hF : ∑ d ∈ Δ.inner, C.α (Δ.cl d) ≤
      C.S * (Δ.inner.card : ℚ) - 2 * C.S * Δ.faceSum := by
    have h1 : ∑ d ∈ Δ.inner, C.α (Δ.cl d) ≤ ∑ d ∈ Δ.inner,
        ((C.S - 2 * C.S * ((1 : ℚ) / (Sy.per (Δ.cl d) : ℚ))) +
          (C.ψ (Δ.cl d) - C.ψ (Δ.cl (Δ.phi d)))) := by
      apply Finset.sum_le_sum
      intro d hd
      have h := C.face (Δ.cl d)
      rw [Δ.phi_cl d hd]
      have e : C.S * (1 - 2 / (Sy.per (Δ.cl d) : ℚ)) =
          C.S - 2 * C.S * ((1 : ℚ) / (Sy.per (Δ.cl d) : ℚ)) := by ring
      linarith
    have h2 : ∑ d ∈ Δ.inner, ((C.S - 2 * C.S * ((1 : ℚ) / (Sy.per (Δ.cl d) : ℚ))) +
          (C.ψ (Δ.cl d) - C.ψ (Δ.cl (Δ.phi d)))) =
        C.S * (Δ.inner.card : ℚ) - 2 * C.S * Δ.faceSum := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hbij,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      unfold faceSum
      ring
    linarith
  have hc : 2 * C.S * (Δ.names.card : ℚ) ≤
      C.S * (Δ.inner.card : ℚ) - 2 * C.S * Δ.faceSum + C.S * (Δ.outer.length : ℚ) := by
    linarith
  have hS := C.S_pos
  by_contra hcon
  rw [not_le] at hcon
  unfold chi at hcon
  have h3 : 0 < C.S * (2 * (Δ.names.card : ℚ) + 2 * Δ.faceSum -
      ((Δ.inner.card : ℚ) + (Δ.outer.length : ℚ))) := mul_pos hS (by linarith)
  nlinarith

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118Infinite.lean
section

/-!
A weight certificate for a generator `x` shows that `x` has infinite order in the presented
group; in particular the group is infinite.
-/

namespace Kourovka1118Diagram

variable {A : Type}

theorem of_pow_eq_mk (x : A) (n : ℕ) :
    (FreeGroup.of x) ^ n = FreeGroup.mk (List.replicate n (x, true)) := by
  induction n with
  | zero => exact (pow_zero _).trans FreeGroup.one_eq_mk
  | succ n ih =>
    rw [pow_succ, ih, List.replicate_succ']
    exact FreeGroup.mul_mk

theorem pow_ne_one_of_cert (Sy : SideSys A) [Inhabited Sy.S] [Inhabited A]
    (R : Set (FreeGroup A)) (hR : ∀ r ∈ R, ∃ s : Sy.S, r = FreeGroup.mk (Sy.fullWord s))
    (x : A) (C : Cert Sy x) (n : ℕ) (hn : 0 < n) :
    (PresentedGroup.of x : PresentedGroup R) ^ n ≠ 1 := by
  intro h
  have h0 : (PresentedGroup.mk R) ((FreeGroup.of x) ^ n) = 1 := by
    rw [map_pow]
    exact h
  have h1 : (FreeGroup.of x) ^ n ∈ Subgroup.normalClosure R :=
    (QuotientGroup.eq_one_iff _).mp h0
  rw [of_pow_eq_mk] at h1
  have hne : List.replicate n (x, true) ≠ [] := by
    intro h2
    have h3 := congrArg List.length h2
    simp at h3
    omega
  obtain ⟨Δ, hw, hc⟩ := vanKampen Sy R hR _ h1 hne
  have hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true) := by
    intro d hd
    have h2 : Δ.lab d ∈ Δ.word := List.mem_map_of_mem hd
    rw [hw] at h2
    exact List.eq_of_mem_replicate h2
  have h4 := Δ.cert_chi x C hlab
  linarith

/-- A presented group with a weight certificate is infinite. -/
theorem infinite_of_cert (Sy : SideSys A) [Inhabited Sy.S] [Inhabited A]
    (R : Set (FreeGroup A)) (hR : ∀ r ∈ R, ∃ s : Sy.S, r = FreeGroup.mk (Sy.fullWord s))
    (x : A) (C : Cert Sy x) : Infinite (PresentedGroup R) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (PresentedGroup.of x : PresentedGroup R))
  exact pow_ne_one_of_cert Sy R hR x C n hn h

end Kourovka1118Diagram

end

-- Kourovka1118Pent.lean
section

/-!
The side system of a family of pentagons.
-/

namespace Kourovka1118Diagram

/-- The next side of a pentagon; the sides are positions with an orientation. -/
def pstep (q : Fin 5 × Bool) : Fin 5 × Bool := (if q.2 then q.1 + 1 else q.1 - 1, q.2)

/-- The same side with the other orientation. -/
def pflip (q : Fin 5 × Bool) : Fin 5 × Bool := (q.1, !q.2)

theorem pstep_iter5 : ∀ q : Fin 5 × Bool, pstep^[5] q = q := by decide

theorem pstep_inj : ∀ (q : Fin 5 × Bool) (i j : Fin 5),
    pstep^[i.val] q = pstep^[j.val] q → i = j := by decide

theorem pstep_flip : ∀ q : Fin 5 × Bool, pstep (pflip (pstep q)) = pflip q := by decide

theorem pflip_flip : ∀ q : Fin 5 × Bool, pflip (pflip q) = q := by decide

theorem pstep_snd (j : ℕ) (q : Fin 5 × Bool) : (pstep^[j] q).2 = q.2 := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

theorem pent_iter {Rel : Type} (i : ℕ) (r : Rel) (q : Fin 5 × Bool) :
    (fun s : Rel × (Fin 5 × Bool) => (s.1, pstep s.2))^[i] (r, q) = (r, pstep^[i] q) := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (pstep q)

variable {A : Type}

/-- The side system of the pentagons with the words `w r`. -/
def pentSys {Rel : Type} (w : Rel → Fin 5 → A × Bool) : SideSys A where
  S := Rel × (Fin 5 × Bool)
  nxt := fun s => (s.1, pstep s.2)
  mir := fun s => (s.1, pflip s.2)
  ltr := fun s => if s.2.2 then w s.1 s.2.1 else invL (w s.1 s.2.1)
  per := fun _ => 5
  two_le_per := fun _ => by norm_num
  per_nxt := fun _ => rfl
  nxt_per := by
    rintro ⟨r, q⟩
    show (fun s : Rel × (Fin 5 × Bool) => (s.1, pstep s.2))^[5] (r, q) = (r, q)
    rw [pent_iter, pstep_iter5]
  nxt_inj := by
    rintro ⟨r, q⟩ i j hi hj h
    have h' : (fun s : Rel × (Fin 5 × Bool) => (s.1, pstep s.2))^[i] (r, q) =
        (fun s : Rel × (Fin 5 × Bool) => (s.1, pstep s.2))^[j] (r, q) := h
    rw [pent_iter, pent_iter] at h'
    have h2 := (Prod.mk.inj h').2
    exact congrArg Fin.val (pstep_inj q ⟨i, hi⟩ ⟨j, hj⟩ h2)
  mir_mir := by
    rintro ⟨r, q⟩
    show (r, pflip (pflip q)) = (r, q)
    rw [pflip_flip]
  per_mir := fun _ => rfl
  ltr_mir := by
    rintro ⟨r, p, sg⟩
    cases sg
    · exact (invL_invL _).symm
    · rfl
  nxt_mir := by
    rintro ⟨r, q⟩
    show (r, pstep (pflip (pstep q))) = (r, pflip q)
    rw [pstep_flip]
  mir_ne := by
    rintro ⟨r, q⟩ j h
    have h' : (fun s : Rel × (Fin 5 × Bool) => (s.1, pstep s.2))^[j] (r, q) = (r, pflip q) := h
    rw [pent_iter] at h'
    have h3 : (pstep^[j] q).2 = !q.2 := congrArg (fun s : Fin 5 × Bool => s.2) (Prod.mk.inj h').2
    rw [pstep_snd] at h3
    revert h3
    cases q.2 <;> simp

theorem pentSys_fullWord {Rel : Type} (w : Rel → Fin 5 → A × Bool) (r : Rel) :
    (pentSys w).fullWord (r, ((0 : Fin 5), true)) = [w r 0, w r 1, w r 2, w r 3, w r 4] := by
  rfl

end Kourovka1118Diagram

end

-- Kourovka1118PentGroup.lean
section

/-!
The pentagon presentation of `G(a, b)` as a side system, with generators indexed by natural
numbers, and the transfer of a weight certificate to the infiniteness of the pentagon group.
-/

namespace Kourovka1118Diagram

open Kourovka1118Pentagon

/-- Generators with natural indices: `U a` is `x`, `U 1` is `c`, `V b` is `y`. -/
inductive Gen : Type
  | U (n : ℕ) : Gen
  | V (n : ℕ) : Gen
  deriving DecidableEq

instance : Inhabited Gen := ⟨Gen.U 0⟩

/-- The pentagons: `xr i` for `i < a` and `yr j` for `1 ≤ j < b`. -/
inductive Rel (a b : ℕ) : Type
  | xr (i : ℕ) (h : i < a) : Rel a b
  | yr (j : ℕ) (h1 : 1 ≤ j) (h2 : j < b) : Rel a b

/-- The letter `u_i`, with `u₀ = x`. -/
def uL (a i : ℕ) : Gen × Bool := if i = 0 then (Gen.U a, true) else (Gen.U i, true)

/-- The letter `v_j`, with `v₁ = c⁻¹`. -/
def vL (j : ℕ) : Gen × Bool := if j = 1 then (Gen.U 1, false) else (Gen.V j, true)

/-- The words of the pentagons. -/
def pword (a b : ℕ) : Rel a b → Fin 5 → Gen × Bool
  | Rel.xr i _ =>
    ![invL (uL a i), (Gen.V b, false), uL a i, (Gen.V b, true), invL (uL a (i + 1))]
  | Rel.yr j _ _ =>
    ![invL (vL j), (Gen.U a, false), vL j, (Gen.U a, true), invL (vL (j + 1))]

/-- The side system of the pentagon presentation. -/
abbrev PSys (a b : ℕ) : SideSys Gen := pentSys (pword a b)

/-- The relators of the pentagon presentation over the generators `Gen`. -/
def pRels (a b : ℕ) : Set (FreeGroup Gen) :=
  {r | ∃ q : Rel a b, r = FreeGroup.mk
    [pword a b q 0, pword a b q 1, pword a b q 2, pword a b q 3, pword a b q 4]}

theorem pRels_side (a b : ℕ) :
    ∀ r ∈ pRels a b, ∃ s : (PSys a b).S, r = FreeGroup.mk ((PSys a b).fullWord s) := by
  rintro r ⟨q, rfl⟩
  exact ⟨(q, ((0 : Fin 5), true)), by rw [pentSys_fullWord]⟩

/-- The element of the presented group given by a letter. -/
def el (a b : ℕ) (l : Gen × Bool) : PresentedGroup (pRels a b) :=
  PresentedGroup.mk (pRels a b) (FreeGroup.mk [l])

theorem el_inv (a b : ℕ) (l : Gen × Bool) : (el a b l)⁻¹ = el a b (invL l) :=
  (map_inv (PresentedGroup.mk (pRels a b)) (FreeGroup.mk [l])).symm.trans
    (congrArg (PresentedGroup.mk (pRels a b)) FreeGroup.inv_mk)

theorem mk_word5 (a b : ℕ) (l0 l1 l2 l3 l4 : Gen × Bool) :
    PresentedGroup.mk (pRels a b) (FreeGroup.mk [l0, l1, l2, l3, l4]) =
      el a b l0 * el a b l1 * el a b l2 * el a b l3 * el a b l4 := by
  unfold el
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk,
    FreeGroup.mul_mk, FreeGroup.mul_mk]
  rfl

/-- The images of the generators of the pentagon presentation. -/
def gmap (a b : ℕ) : PGen a b → PresentedGroup (pRels a b)
  | Sum.inl i => ![el a b (Gen.U a, true), el a b (Gen.V b, true), el a b (Gen.U 1, true)] i
  | Sum.inr (Sum.inl k) => el a b (Gen.U (k.val + 2), true)
  | Sum.inr (Sum.inr k) => el a b (Gen.V (k.val + 2), true)

theorem glift_pX (a b : ℕ) :
    FreeGroup.lift (gmap a b) (pX a b) = el a b (Gen.U a, true) := by
  simp [pX, gmap]

theorem glift_pY (a b : ℕ) :
    FreeGroup.lift (gmap a b) (pY a b) = el a b (Gen.V b, true) := by
  simp [pY, gmap]

theorem glift_pC (a b : ℕ) :
    FreeGroup.lift (gmap a b) (pC a b) = el a b (Gen.U 1, true) := by
  simp [pC, gmap]

theorem glift_pU (a b i : ℕ) (ha : 2 ≤ a) (hi : i ≤ a) :
    FreeGroup.lift (gmap a b) (pU a b i) = el a b (uL a i) := by
  by_cases h : a ≤ i
  · obtain rfl : i = a := le_antisymm hi h
    rw [pU_self, glift_pX]
    simp [uL, show i ≠ 0 by omega]
  · by_cases h0 : i = 0
    · subst h0
      rw [pU_zero, glift_pX]
      simp [uL]
    · by_cases h1 : i = 1
      · subst h1
        rw [pU_one a b (by omega), glift_pC]
        simp [uL]
      · have e : pU a b i = FreeGroup.of (Sum.inr (Sum.inl ⟨i - 2, by omega⟩)) := by
          simp [pU, h, h0, h1]
        rw [e, FreeGroup.lift_apply_of]
        show el a b (Gen.U (i - 2 + 2), true) = _
        rw [show i - 2 + 2 = i by omega]
        simp [uL, h0]

theorem glift_pV (a b j : ℕ) (hb : 2 ≤ b) (hj1 : 1 ≤ j) (hj : j ≤ b) :
    FreeGroup.lift (gmap a b) (pV a b j) = el a b (vL j) := by
  by_cases h : b ≤ j
  · obtain rfl : j = b := le_antisymm hj h
    rw [pV_self, glift_pY]
    simp [vL, show j ≠ 1 by omega]
  · by_cases h1 : j = 1
    · subst h1
      rw [pV_one a b (by omega), map_inv, glift_pC, el_inv]
      simp [vL, invL]
    · have h0 : j ≠ 0 := by omega
      have e : pV a b j = FreeGroup.of (Sum.inr (Sum.inr ⟨j - 2, by omega⟩)) := by
        simp [pV, h, h0, h1]
      rw [e, FreeGroup.lift_apply_of]
      show el a b (Gen.V (j - 2 + 2), true) = _
      rw [show j - 2 + 2 = j by omega]
      simp [vL, h1]

theorem gmap_rel (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∀ r ∈ pentagonRels a b, FreeGroup.lift (gmap a b) r = 1 := by
  rintro r (⟨i, hi, rfl⟩ | ⟨j, hj1, hj, rfl⟩)
  · rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv,
      glift_pU a b i ha (by omega), glift_pU a b (i + 1) ha (by omega), glift_pY,
      el_inv, el_inv, el_inv, ← mk_word5]
    exact PresentedGroup.one_of_mem ⟨Rel.xr i hi, rfl⟩
  · rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv,
      glift_pV a b j hb hj1 (by omega), glift_pV a b (j + 1) hb (by omega) (by omega), glift_pX,
      el_inv, el_inv, el_inv, ← mk_word5]
    exact PresentedGroup.one_of_mem ⟨Rel.yr j hj1 hj, rfl⟩

/-- A weight certificate for `x` on the pentagon side system shows that the pentagon group is
infinite. -/
theorem pentagon_infinite_of_cert (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (C : Cert (PSys a b) (Gen.U a)) : Infinite (PresentedGroup (pentagonRels a b)) := by
  have : Inhabited (PSys a b).S := ⟨(Rel.xr 0 (by omega), ((0 : Fin 5), true))⟩
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite
      (PresentedGroup.of (Sum.inl 0) : PresentedGroup (pentagonRels a b)))
  have h2 := congrArg (PresentedGroup.toGroup (gmap_rel a b ha hb)) h
  rw [map_pow, PresentedGroup.toGroup.of, map_one] at h2
  exact pow_ne_one_of_cert (PSys a b) (pRels a b) (pRels_side a b) (Gen.U a) C n hn h2

end Kourovka1118Diagram

end

-- Kourovka1118Names.lean
section

/-!
Names of the corners of the pentagon side system and a rule which contains all pairs of names of
sides which can be glued along an edge of a reduced diagram.
-/

namespace Kourovka1118Diagram

/-- Classes of generators at the sides of the pentagons. -/
inductive RC : Type
  | X | Y | C | A4 | Imid | I4 | Dlast | B4 | F02 | F4 | Jmid | J4 | Elast
  deriving DecidableEq

/-- The kind of a pentagon: `R, A, I, D, A2, B, F, J, E` are `0, …, 8`. -/
def kindOf (a b : ℕ) : Rel a b → ℕ
  | Rel.xr i _ =>
    if i = 0 then 0 else if a = 2 then 4 else if i = 1 then 1 else if i = a - 1 then 3 else 2
  | Rel.yr j _ _ => if j = 1 then 5 else if j = b - 1 then 8 else if j = 2 then 6 else 7

/-- The index of the generator at a position of a pentagon. -/
def idxOf (a b : ℕ) : Rel a b → ℕ → ℕ
  | Rel.xr i _, p => if p = 4 then i + 1 else i
  | Rel.yr j _ _, p => if p = 4 then j + 1 else j

/-- The class of the generator at a position of a pentagon of a given kind. -/
def gclass (k p : ℕ) : RC :=
  if p = 1 ∨ p = 3 then (if k ≤ 4 then RC.Y else RC.X)
  else if p = 4 then
    (match k with
      | 0 => RC.C | 1 => RC.A4 | 2 => RC.I4 | 3 => RC.X | 4 => RC.X | 5 => RC.B4 | 6 => RC.F4
      | 7 => RC.J4 | _ => RC.Y)
  else
    (match k with
      | 0 => RC.X | 1 => RC.C | 2 => RC.Imid | 3 => RC.Dlast | 4 => RC.C | 5 => RC.C
      | 6 => RC.F02 | 7 => RC.Jmid | _ => RC.Elast)

/-- The sign of the letter at a position of a pentagon of a given kind. -/
def wsg (k p : ℕ) : Bool :=
  if k = 5 ∧ p = 0 then true else if k = 5 ∧ p = 2 then false else decide (p = 2 ∨ p = 3)

/-- The generator of a class with an index. -/
def genRC (a b : ℕ) : RC → ℕ → Gen
  | RC.X, _ => Gen.U a
  | RC.Y, _ => Gen.V b
  | RC.C, _ => Gen.U 1
  | RC.A4, _ => Gen.U 2
  | RC.Imid, n => Gen.U n
  | RC.I4, n => Gen.U n
  | RC.Dlast, _ => Gen.U (a - 1)
  | RC.B4, _ => Gen.V 2
  | RC.F02, _ => Gen.V 2
  | RC.F4, _ => Gen.V 3
  | RC.Jmid, n => Gen.V n
  | RC.J4, n => Gen.V n
  | RC.Elast, _ => Gen.V (b - 1)

/-- The range of the index of a class. -/
def rngOK (a b : ℕ) : RC → ℕ → Prop
  | RC.A4, _ => 3 ≤ a
  | RC.Imid, n => 2 ≤ n ∧ n + 2 ≤ a
  | RC.I4, n => 3 ≤ n ∧ n + 1 ≤ a
  | RC.Dlast, _ => 3 ≤ a
  | RC.F02, _ => 4 ≤ b
  | RC.F4, _ => 4 ≤ b
  | RC.Jmid, n => 3 ≤ n ∧ n + 2 ≤ b
  | RC.J4, n => 4 ≤ n ∧ n + 1 ≤ b
  | _, _ => True

theorem kind_x (a b i : ℕ) (h : i < a) (ha : 2 ≤ a) :
    (i = 0 ∧ kindOf a b (Rel.xr i h) = 0) ∨ (a = 2 ∧ i = 1 ∧ kindOf a b (Rel.xr i h) = 4) ∨
    (3 ≤ a ∧ i = 1 ∧ kindOf a b (Rel.xr i h) = 1) ∨
    (3 ≤ a ∧ 2 ≤ i ∧ i + 2 ≤ a ∧ kindOf a b (Rel.xr i h) = 2) ∨
    (3 ≤ a ∧ 2 ≤ i ∧ i + 1 = a ∧ kindOf a b (Rel.xr i h) = 3) := by
  simp only [kindOf]
  split_ifs <;> omega

theorem kind_y (a b j : ℕ) (h1 : 1 ≤ j) (h2 : j < b) (hb : 3 ≤ b) :
    (j = 1 ∧ kindOf a b (Rel.yr j h1 h2) = 5) ∨
    (2 ≤ j ∧ j + 1 = b ∧ kindOf a b (Rel.yr j h1 h2) = 8) ∨
    (j = 2 ∧ 4 ≤ b ∧ kindOf a b (Rel.yr j h1 h2) = 6) ∨
    (3 ≤ j ∧ j + 2 ≤ b ∧ kindOf a b (Rel.yr j h1 h2) = 7) := by
  simp only [kindOf]
  split_ifs <;> omega

theorem kind_x_le (a b i : ℕ) (h : i < a) (ha : 2 ≤ a) : kindOf a b (Rel.xr i h) ≤ 4 := by
  rcases kind_x a b i h ha with h | h | h | h | h <;> omega

theorem kind_y_ge (a b j : ℕ) (h1 : 1 ≤ j) (h2 : j < b) (hb : 3 ≤ b) :
    5 ≤ kindOf a b (Rel.yr j h1 h2) ∧ kindOf a b (Rel.yr j h1 h2) ≤ 8 := by
  rcases kind_y a b j h1 h2 hb with h | h | h | h <;> omega

theorem word_desc (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (r : Rel a b) (p : Fin 5) :
    pword a b r p = (genRC a b (gclass (kindOf a b r) p.val) (idxOf a b r p.val),
        wsg (kindOf a b r) p.val) ∧
      rngOK a b (gclass (kindOf a b r) p.val) (idxOf a b r p.val) := by
  cases r with
  | xr i h =>
    rcases kind_x a b i h ha with ⟨hi, hk⟩ | ⟨h2, hi, hk⟩ | ⟨h3, hi, hk⟩ | ⟨h3, hi1, hi2, hk⟩ |
      ⟨h3, hi1, hi2, hk⟩
    · rw [hk]
      subst hi
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, uL, invL]
    · rw [hk]
      subst hi
      subst h2
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, uL, invL]
    · rw [hk]
      subst hi
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, uL, invL]
      omega
    · rw [hk]
      have hi0 : i ≠ 0 := by omega
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, uL, invL, hi0] <;> omega
    · rw [hk]
      have hi0 : i ≠ 0 := by omega
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, uL, invL, hi0] <;> omega
  | yr j h1 h2 =>
    rcases kind_y a b j h1 h2 hb with ⟨hj, hk⟩ | ⟨hj1, hj2, hk⟩ | ⟨hj, hj2, hk⟩ | ⟨hj1, hj2, hk⟩
    · rw [hk]
      subst hj
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, vL, invL]
    · rw [hk]
      have hj0 : j ≠ 1 := by omega
      have hj00 : j ≠ 0 := by omega
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, vL, invL, hj0, hj00] <;>
        omega
    · rw [hk]
      subst hj
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, vL, invL] <;> omega
    · rw [hk]
      have hj0 : j ≠ 1 := by omega
      have hj00 : j ≠ 0 := by omega
      fin_cases p <;> simp [pword, idxOf, gclass, wsg, genRC, rngOK, vL, invL, hj0, hj00] <;>
        omega

end Kourovka1118Diagram

end

-- Kourovka1118Arcs.lean
section

/-!
The arc rule: every pair of sides which is glued along an edge of a reduced diagram has names
which satisfy `arcOK`.
-/

namespace Kourovka1118Diagram

/-- The code of the corner at the origin of a side of a pentagon. -/
def psc (q : Fin 5 × Bool) : ℕ := if q.2 then 2 * q.1.val else 2 * ((q.1.val + 1) % 5) + 1

/-- The position of the side with a given corner code. -/
def posOf (c : ℕ) : ℕ := [0, 4, 1, 0, 2, 1, 3, 2, 4, 3].getD c 0

/-- The corner code of the next side. -/
def pscNxt (c : ℕ) : ℕ := [2, 9, 4, 1, 6, 3, 8, 5, 0, 7].getD c 0

/-- The corner code of the mirror side. -/
def pscMir (c : ℕ) : ℕ := [3, 8, 5, 0, 7, 2, 9, 4, 1, 6].getD c 0

theorem psc_lt : ∀ q : Fin 5 × Bool, psc q < 10 := by decide

theorem posOf_psc : ∀ q : Fin 5 × Bool, posOf (psc q) = q.1.val := by decide

theorem psc_odd : ∀ q : Fin 5 × Bool, decide (psc q % 2 = 1) = !q.2 := by decide

theorem psc_step : ∀ q : Fin 5 × Bool, psc (pstep q) = pscNxt (psc q) := by decide

theorem psc_flip : ∀ q : Fin 5 × Bool, psc (pflip q) = pscMir (psc q) := by decide

theorem psc_inj : ∀ q q' : Fin 5 × Bool, psc q = psc q' → q = q' := by decide

/-- The name of a side: the kind of its pentagon and its corner code. -/
def nm (a b : ℕ) (s : (PSys a b).S) : ℕ × ℕ := (kindOf a b s.1, psc s.2)

/-- The class of the generator of a name. -/
def rcN (n : ℕ × ℕ) : RC := gclass n.1 (posOf n.2)

/-- The sign of the letter of a name. -/
def lsN (n : ℕ × ℕ) : Bool := wsg n.1 (posOf n.2) != decide (n.2 % 2 = 1)

/-- The name of the next side. -/
def nmNxt (n : ℕ × ℕ) : ℕ × ℕ := (n.1, pscNxt n.2)

/-- The name of the mirror side. -/
def nmMir (n : ℕ × ℕ) : ℕ × ℕ := (n.1, pscMir n.2)

theorem nm_nxt (a b : ℕ) (s : (PSys a b).S) : nm a b ((PSys a b).nxt s) = nmNxt (nm a b s) :=
  Prod.ext rfl (psc_step s.2)

theorem nm_mir (a b : ℕ) (s : (PSys a b).S) : nm a b ((PSys a b).mir s) = nmMir (nm a b s) :=
  Prod.ext rfl (psc_flip s.2)

theorem side_desc (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (s : (PSys a b).S) :
    (PSys a b).ltr s = (genRC a b (rcN (nm a b s)) (idxOf a b s.1 s.2.1.val), lsN (nm a b s)) ∧
      rngOK a b (rcN (nm a b s)) (idxOf a b s.1 s.2.1.val) := by
  obtain ⟨r, p, sg⟩ := s
  obtain ⟨hw, hr⟩ := word_desc a b ha hb r p
  have e1 : posOf (psc (p, sg)) = p.val := posOf_psc (p, sg)
  have e2 : decide (psc (p, sg) % 2 = 1) = !sg := psc_odd (p, sg)
  refine ⟨?_, ?_⟩
  · show (if sg = true then pword a b r p else invL (pword a b r p)) =
      (genRC a b (gclass (kindOf a b r) (posOf (psc (p, sg)))) (idxOf a b r p.val),
        (wsg (kindOf a b r) (posOf (psc (p, sg))) != decide (psc (p, sg) % 2 = 1)))
    rw [e1, e2, hw]
    cases sg <;> simp [invL]
  · show rngOK a b (gclass (kindOf a b r) (posOf (psc (p, sg)))) (idxOf a b r p.val)
    rw [e1]
    exact hr

/-- Compatibility of classes of generators; `e3` allows the coincidence which needs `b = 3`. -/
def compat (e3 : Bool) : RC → RC → Bool
  | RC.A4, RC.Imid => true
  | RC.Imid, RC.A4 => true
  | RC.A4, RC.Dlast => true
  | RC.Dlast, RC.A4 => true
  | RC.Imid, RC.I4 => true
  | RC.I4, RC.Imid => true
  | RC.I4, RC.Dlast => true
  | RC.Dlast, RC.I4 => true
  | RC.B4, RC.F02 => true
  | RC.F02, RC.B4 => true
  | RC.B4, RC.Elast => e3
  | RC.Elast, RC.B4 => e3
  | RC.F4, RC.Jmid => true
  | RC.Jmid, RC.F4 => true
  | RC.F4, RC.Elast => true
  | RC.Elast, RC.F4 => true
  | RC.Jmid, RC.J4 => true
  | RC.J4, RC.Jmid => true
  | RC.J4, RC.Elast => true
  | RC.Elast, RC.J4 => true
  | u, v => decide (u = v)

theorem compat_mono (u v : RC) : compat false u v = true → compat true u v = true := by
  cases u <;> cases v <;> decide

theorem compat_sound (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (u v : RC) (n m : ℕ)
    (h : genRC a b u n = genRC a b v m) (hu : rngOK a b u n) (hv : rngOK a b v m) :
    compat (decide (b = 3)) u v = true := by
  cases u <;> cases v <;>
    first
    | rfl
    | (exfalso; simp [genRC, rngOK] at h hu hv; done)
    | (exfalso; simp [genRC, rngOK] at h hu hv; omega)
    | (simp [genRC, rngOK, compat] at h hu hv ⊢; omega)

theorem kind_unique (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (r r' : Rel a b)
    (h : kindOf a b r = kindOf a b r') (hk : kindOf a b r ≠ 2 ∧ kindOf a b r ≠ 7) : r = r' := by
  cases r with
  | xr i hi =>
    cases r' with
    | xr i' hi' =>
      have e : i = i' := by
        rcases kind_x a b i hi ha with k | k | k | k | k <;>
          rcases kind_x a b i' hi' ha with k' | k' | k' | k' | k' <;> omega
      subst e
      rfl
    | yr j' h1' h2' =>
      exfalso
      have k1 := kind_x_le a b i hi ha
      have k2 := kind_y_ge a b j' h1' h2' hb
      omega
  | yr j h1 h2 =>
    cases r' with
    | xr i' hi' =>
      exfalso
      have k1 := kind_x_le a b i' hi' ha
      have k2 := kind_y_ge a b j h1 h2 hb
      omega
    | yr j' h1' h2' =>
      have e : j = j' := by
        rcases kind_y a b j h1 h2 hb with k | k | k | k <;>
          rcases kind_y a b j' h1' h2' hb with k' | k' | k' | k' <;> omega
      subst e
      rfl

theorem word_inj (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (r r' : Rel a b) (p : Fin 5)
    (hp : p.val = 0 ∨ p.val = 2 ∨ p.val = 4) (hk : kindOf a b r = kindOf a b r')
    (hg : kindOf a b r = 2 ∨ kindOf a b r = 7) (hw : pword a b r' p = pword a b r p) :
    r = r' := by
  obtain ⟨w1, -⟩ := word_desc a b ha hb r p
  obtain ⟨w2, -⟩ := word_desc a b ha hb r' p
  rw [w1, w2, ← hk] at hw
  have hgen := (Prod.mk.inj hw).1
  cases r with
  | xr i hi =>
    cases r' with
    | xr i' hi' =>
      have k1 := kind_x_le a b i hi ha
      have e : i = i' := by
        rcases hg with hg | hg
        · rw [hg] at hgen
          rcases hp with hp | hp | hp <;> rw [hp] at hgen <;>
            simp [gclass, genRC, idxOf] at hgen <;> omega
        · omega
      subst e
      rfl
    | yr j' h1' h2' =>
      exfalso
      have k1 := kind_x_le a b i hi ha
      have k2 := kind_y_ge a b j' h1' h2' hb
      omega
  | yr j h1 h2 =>
    cases r' with
    | xr i' hi' =>
      exfalso
      have k1 := kind_x_le a b i' hi' ha
      have k2 := kind_y_ge a b j h1 h2 hb
      omega
    | yr j' h1' h2' =>
      have k2 := kind_y_ge a b j h1 h2 hb
      have e : j = j' := by
        rcases hg with hg | hg
        · omega
        · rw [hg] at hgen
          rcases hp with hp | hp | hp <;> rw [hp] at hgen <;>
            simp [gclass, genRC, idxOf] at hgen <;> omega
      subst e
      rfl

/-- A pair of mirror names of this name comes from mirror sides. -/
def forced (n : ℕ × ℕ) : Bool :=
  decide (n.1 ≠ 2 ∧ n.1 ≠ 7) || decide (posOf n.2 = 0 ∨ posOf n.2 = 2 ∨ posOf n.2 = 4)

/-- The arc rule for the names of two sides which are glued along an edge. -/
def arcOK (e3 : Bool) (p q : ℕ × ℕ) : Bool :=
  (lsN q != lsN p) && compat e3 (rcN p) (rcN q) && !(decide (q = nmMir p) && forced p)

theorem mirror_forced (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (s t : (PSys a b).S)
    (h1 : (PSys a b).ltr t = invL ((PSys a b).ltr s)) (hn : nm a b t = nmMir (nm a b s))
    (hf : forced (nm a b s) = true) : t = (PSys a b).mir s := by
  obtain ⟨r, q⟩ := s
  obtain ⟨r', q'⟩ := t
  have hk : kindOf a b r' = kindOf a b r := congrArg Prod.fst hn
  have hc : psc q' = pscMir (psc q) := congrArg Prod.snd hn
  rw [← psc_flip] at hc
  have hq : q' = pflip q := psc_inj _ _ hc
  subst hq
  have hr : r = r' := by
    by_cases hu : kindOf a b r ≠ 2 ∧ kindOf a b r ≠ 7
    · exact kind_unique a b ha hb r r' hk.symm hu
    · have hf' : (decide (kindOf a b r ≠ 2 ∧ kindOf a b r ≠ 7) ||
          decide (posOf (psc q) = 0 ∨ posOf (psc q) = 2 ∨ posOf (psc q) = 4)) = true := hf
      rw [posOf_psc] at hf'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hf'
      have hpos : q.1.val = 0 ∨ q.1.val = 2 ∨ q.1.val = 4 := by
        rcases hf' with h | h
        · exact absurd h hu
        · exact h
      apply word_inj a b ha hb r r' q.1 hpos hk.symm (by omega)
      have e1 : (PSys a b).ltr (r', pflip q) = invL ((PSys a b).ltr (r', q)) :=
        (PSys a b).ltr_mir (r', q)
      rw [e1] at h1
      have e2 : (PSys a b).ltr (r', q) = (PSys a b).ltr (r, q) := by
        have h := congrArg invL h1
        rwa [invL_invL, invL_invL] at h
      obtain ⟨p, sg⟩ := q
      cases sg
      · have e3 : invL (pword a b r' p) = invL (pword a b r p) := e2
        have h := congrArg invL e3
        rwa [invL_invL, invL_invL] at h
      · exact e2
  subst hr
  rfl

theorem arc_sound (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (s t : (PSys a b).S)
    (h1 : (PSys a b).ltr t = invL ((PSys a b).ltr s)) (h2 : t ≠ (PSys a b).mir s) :
    arcOK (decide (b = 3)) (nm a b s) (nm a b t) = true := by
  have h1' := h1
  obtain ⟨ds, rs⟩ := side_desc a b ha hb s
  obtain ⟨dt, rt⟩ := side_desc a b ha hb t
  rw [ds, dt] at h1
  have hg : genRC a b (rcN (nm a b t)) (idxOf a b t.1 t.2.1.val) =
      genRC a b (rcN (nm a b s)) (idxOf a b s.1 s.2.1.val) := (Prod.mk.inj h1).1
  have hl : lsN (nm a b t) = !lsN (nm a b s) := (Prod.mk.inj h1).2
  have hc := compat_sound a b ha hb _ _ _ _ hg.symm rs rt
  have hm : (decide (nm a b t = nmMir (nm a b s)) && forced (nm a b s)) = false := by
    by_contra hcon
    rw [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hcon
    exact h2 (mirror_forced a b ha hb s t h1' hcon.1 hcon.2)
  unfold arcOK
  rw [hl, hc, hm]
  cases lsN (nm a b s) <;> rfl

theorem arcOK_of (e e' : Bool) (h : e = true → e' = true) (p q : ℕ × ℕ)
    (ha : arcOK e p q = true) : arcOK e' p q = true := by
  cases e with
  | true => rw [h rfl]; exact ha
  | false =>
    cases e' with
    | false => exact ha
    | true =>
      unfold arcOK at ha ⊢
      simp only [Bool.and_eq_true] at ha ⊢
      exact ⟨⟨ha.1.1, compat_mono _ _ ha.1.2⟩, ha.2⟩

theorem x_side (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (s : (PSys a b).S)
    (h : (PSys a b).ltr s = (Gen.U a, false)) :
    rcN (nm a b s) = RC.X ∧ lsN (nm a b s) = false := by
  obtain ⟨ds, rs⟩ := side_desc a b ha hb s
  rw [ds] at h
  refine ⟨?_, (Prod.mk.inj h).2⟩
  have hg := (Prod.mk.inj h).1
  generalize rcN (nm a b s) = u at hg rs
  cases u <;> simp [genRC, rngOK] at hg rs ⊢ <;> omega

theorem nm_lt (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (s : (PSys a b).S) :
    (nm a b s).1 < 9 ∧ (nm a b s).2 < 10 := by
  obtain ⟨r, q⟩ := s
  refine ⟨?_, psc_lt q⟩
  show kindOf a b r < 9
  cases r with
  | xr i hi =>
    have := kind_x_le a b i hi ha
    omega
  | yr j h1 h2 =>
    have := kind_y_ge a b j h1 h2 hb
    omega

end Kourovka1118Diagram

end

-- Kourovka1118Tabs.lean
section

/-!
Tables for a weight certificate on the pentagon side system, the finite checks of the tables,
and the certificate given by tables which pass the checks.
-/

namespace Kourovka1118Diagram

/-- Entry `i` of a table packed into a natural number with `4096` as the base. -/
def ent (N i : ℕ) : ℕ := N / 4096 ^ i % 4096

/-- Tables of natural numbers indexed by names, packed with `ent`. -/
structure Tabs where
  S0 : ℕ
  shD : ℕ
  shP : ℕ
  vk : ℕ → Bool
  e3 : Bool
  al : ℕ
  ps : ℕ
  W : ℕ
  D : ℕ
  P : ℕ

namespace Tabs

/-- The index of a name. -/
def ix (n : ℕ × ℕ) : ℕ := 10 * n.1 + n.2

/-- All names. -/
def allNames : List (ℕ × ℕ) :=
  (List.range 9).flatMap (fun k => (List.range 10).map (fun c => (k, c)))

variable (T : Tabs)

/-- The angle of a name. -/
def alN (n : ℕ × ℕ) : ℕ := ent T.al (ix n)

/-- The face potential of a name. -/
def psN (n : ℕ × ℕ) : ℕ := ent T.ps (ix n)

/-- The shifted correction of a pair of names. -/
def WN (p q : ℕ × ℕ) : ℕ := ent T.W (90 * ix p + ix q)

/-- The shifted lower bound for the walks between two names. -/
def DN (z n : ℕ × ℕ) : ℕ := ent T.D (90 * ix z + ix n)

/-- The shifted boundary potential of a name. -/
def PN (n : ℕ × ℕ) : ℕ := ent T.P (ix n)

/-- The names whose kinds occur. -/
def vnames : List (ℕ × ℕ) := allNames.filter (fun n => T.vk n.1)

/-- The face inequalities. -/
def chkFace : Bool :=
  T.vnames.all fun n => decide (T.alN n + T.psN (nmNxt n) ≤ 3 * T.S0 + T.psN n)

/-- The lower bounds vanish on the diagonal. -/
def chkD1 : Bool := T.vnames.all fun z => decide (T.DN z z ≤ T.shD)

/-- The inequalities along the arcs. -/
def chkArc : Bool :=
  T.vnames.all fun p => T.vnames.all fun q =>
    !arcOK T.e3 p q ||
      (decide (2 * (5 * T.S0) + T.shD + T.WN q (nmMir p) ≤
          T.DN (nmNxt q) p + T.alN p + T.WN p (nmMir q)) &&
        (decide (T.PN (nmNxt q) + T.WN q (nmMir p) ≤ T.PN p + T.alN p + T.WN p (nmMir q)) &&
          T.vnames.all fun z =>
            decide (T.DN z (nmNxt q) + T.WN q (nmMir p) ≤
              T.DN z p + T.alN p + T.WN p (nmMir q))))

/-- The inequalities at the ends of the edges labelled `x`. -/
def chkX : Bool :=
  T.vnames.all fun n =>
    !(decide (rcN n = RC.X) && !lsN n) ||
      (decide (T.PN (nmNxt n) ≤ T.shP) && decide (5 * T.S0 + T.shP ≤ T.PN n + T.alN n))

theorem mem_vnames (k c : ℕ) (hk : k < 9) (hc : c < 10) (hv : T.vk k = true) :
    (k, c) ∈ T.vnames := by
  unfold vnames allNames
  rw [List.mem_filter]
  refine ⟨?_, hv⟩
  rw [List.mem_flatMap]
  exact ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩

theorem face_of (h : T.chkFace = true) (n : ℕ × ℕ) (hn : n ∈ T.vnames) :
    T.alN n + T.psN (nmNxt n) ≤ 3 * T.S0 + T.psN n :=
  of_decide_eq_true (List.all_eq_true.mp h n hn)

theorem d1_of (h : T.chkD1 = true) (z : ℕ × ℕ) (hz : z ∈ T.vnames) : T.DN z z ≤ T.shD :=
  of_decide_eq_true (List.all_eq_true.mp h z hz)

theorem arc_of (h : T.chkArc = true) (p q : ℕ × ℕ) (hp : p ∈ T.vnames) (hq : q ∈ T.vnames)
    (ha : arcOK T.e3 p q = true) :
    2 * (5 * T.S0) + T.shD + T.WN q (nmMir p) ≤ T.DN (nmNxt q) p + T.alN p + T.WN p (nmMir q) ∧
    T.PN (nmNxt q) + T.WN q (nmMir p) ≤ T.PN p + T.alN p + T.WN p (nmMir q) ∧
    ∀ z ∈ T.vnames, T.DN z (nmNxt q) + T.WN q (nmMir p) ≤
      T.DN z p + T.alN p + T.WN p (nmMir q) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  rw [ha] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h1
  exact h1

theorem x_of (h : T.chkX = true) (n : ℕ × ℕ) (hn : n ∈ T.vnames) (h1 : rcN n = RC.X)
    (h2 : lsN n = false) :
    T.PN (nmNxt n) ≤ T.shP ∧ 5 * T.S0 + T.shP ≤ T.PN n + T.alN n := by
  have h3 := List.all_eq_true.mp h n hn
  rw [h1, h2] at h3
  simp only [decide_true, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq] at h3
  exact h3

theorem nm_mem (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b)
    (hv : ∀ r : Rel a b, T.vk (kindOf a b r) = true) (s : (PSys a b).S) :
    nm a b s ∈ T.vnames :=
  T.mem_vnames (kindOf a b s.1) (psc s.2) (nm_lt a b ha hb s).1 (nm_lt a b ha hb s).2 (hv s.1)

theorem arc_ok (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (he : T.e3 = true ∨ b ≠ 3)
    (s t : (PSys a b).S) (hl : (PSys a b).ltr t = invL ((PSys a b).ltr s))
    (hm : t ≠ (PSys a b).mir s) : arcOK T.e3 (nm a b s) (nm a b t) = true := by
  refine arcOK_of (decide (b = 3)) T.e3 ?_ _ _ (arc_sound a b ha hb s t hl hm)
  intro h
  rcases he with he | he
  · exact he
  · exact absurd (of_decide_eq_true h) he

/-- The weight certificate given by tables which pass the checks. -/
def cert (a b : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b) (hS : 0 < T.S0)
    (hv : ∀ r : Rel a b, T.vk (kindOf a b r) = true) (he : T.e3 = true ∨ b ≠ 3)
    (h1 : T.chkFace = true) (h2 : T.chkD1 = true) (h3 : T.chkArc = true)
    (h4 : T.chkX = true) : Cert (PSys a b) (Gen.U a) where
  S := 5 * (T.S0 : ℚ)
  S_pos := by
    have : (0 : ℚ) < (T.S0 : ℚ) := by exact_mod_cast hS
    linarith
  α := fun s => (T.alN (nm a b s) : ℚ)
  ψ := fun s => (T.psN (nm a b s) : ℚ)
  face := by
    intro s
    have h := T.face_of h1 _ (T.nm_mem a b ha hb hv s)
    have h' : (T.alN (nm a b s) : ℚ) + (T.psN (nmNxt (nm a b s)) : ℚ) ≤
        3 * (T.S0 : ℚ) + (T.psN (nm a b s) : ℚ) := by exact_mod_cast h
    show (T.alN (nm a b s) : ℚ) ≤ 5 * (T.S0 : ℚ) * (1 - 2 / ((5 : ℕ) : ℚ)) +
      (T.psN (nm a b s) : ℚ) - (T.psN (nm a b ((PSys a b).nxt s)) : ℚ)
    rw [nm_nxt]
    have e : 5 * (T.S0 : ℚ) * (1 - 2 / ((5 : ℕ) : ℚ)) = 3 * (T.S0 : ℚ) := by
      push_cast
      ring
    rw [e]
    linarith
  ω := fun s t => (T.WN (nm a b s) (nmMir (nm a b t)) : ℚ) -
    (T.WN (nm a b t) (nmMir (nm a b s)) : ℚ)
  ω_anti := fun s t => by ring
  D := fun s₀ s => (T.DN (nm a b s₀) (nm a b s) : ℚ) - (T.shD : ℚ)
  D1 := by
    intro s
    have h := T.d1_of h2 _ (T.nm_mem a b ha hb hv s)
    have h' : (T.DN (nm a b s) (nm a b s) : ℚ) ≤ (T.shD : ℚ) := by exact_mod_cast h
    show (T.DN (nm a b s) (nm a b s) : ℚ) - (T.shD : ℚ) ≤ 0
    linarith
  D2 := by
    intro s₀ s t hl hm
    have harc := T.arc_ok a b ha hb he s t hl hm
    obtain ⟨-, -, h⟩ := T.arc_of h3 _ _ (T.nm_mem a b ha hb hv s) (T.nm_mem a b ha hb hv t) harc
    have h' := h _ (T.nm_mem a b ha hb hv s₀)
    have h'' : (T.DN (nm a b s₀) (nmNxt (nm a b t)) : ℚ) +
        (T.WN (nm a b t) (nmMir (nm a b s)) : ℚ) ≤
        (T.DN (nm a b s₀) (nm a b s) : ℚ) + (T.alN (nm a b s) : ℚ) +
          (T.WN (nm a b s) (nmMir (nm a b t)) : ℚ) := by exact_mod_cast h'
    show (T.DN (nm a b s₀) (nm a b ((PSys a b).nxt t)) : ℚ) - (T.shD : ℚ) ≤
      (T.DN (nm a b s₀) (nm a b s) : ℚ) - (T.shD : ℚ) + ((T.alN (nm a b s) : ℚ) +
        ((T.WN (nm a b s) (nmMir (nm a b t)) : ℚ) - (T.WN (nm a b t) (nmMir (nm a b s)) : ℚ)))
    rw [nm_nxt]
    linarith
  D3 := by
    intro s t hl hm
    have harc := T.arc_ok a b ha hb he s t hl hm
    obtain ⟨h, -, -⟩ := T.arc_of h3 _ _ (T.nm_mem a b ha hb hv s) (T.nm_mem a b ha hb hv t) harc
    have h'' : 2 * (5 * (T.S0 : ℚ)) + (T.shD : ℚ) + (T.WN (nm a b t) (nmMir (nm a b s)) : ℚ) ≤
        (T.DN (nmNxt (nm a b t)) (nm a b s) : ℚ) + (T.alN (nm a b s) : ℚ) +
          (T.WN (nm a b s) (nmMir (nm a b t)) : ℚ) := by exact_mod_cast h
    show 2 * (5 * (T.S0 : ℚ)) ≤
      (T.DN (nm a b ((PSys a b).nxt t)) (nm a b s) : ℚ) - (T.shD : ℚ) + ((T.alN (nm a b s) : ℚ) +
        ((T.WN (nm a b s) (nmMir (nm a b t)) : ℚ) - (T.WN (nm a b t) (nmMir (nm a b s)) : ℚ)))
    rw [nm_nxt]
    linarith
  P := fun s => (T.PN (nm a b s) : ℚ) - (T.shP : ℚ)
  P1 := by
    intro t ht
    obtain ⟨x1, x2⟩ := x_side a b ha hb t ht
    obtain ⟨h, -⟩ := T.x_of h4 _ (T.nm_mem a b ha hb hv t) x1 x2
    have h'' : (T.PN (nmNxt (nm a b t)) : ℚ) ≤ (T.shP : ℚ) := by exact_mod_cast h
    show (T.PN (nm a b ((PSys a b).nxt t)) : ℚ) - (T.shP : ℚ) ≤ 0
    rw [nm_nxt]
    linarith
  P2 := by
    intro s t hl hm
    have harc := T.arc_ok a b ha hb he s t hl hm
    obtain ⟨-, h, -⟩ := T.arc_of h3 _ _ (T.nm_mem a b ha hb hv s) (T.nm_mem a b ha hb hv t) harc
    have h'' : (T.PN (nmNxt (nm a b t)) : ℚ) + (T.WN (nm a b t) (nmMir (nm a b s)) : ℚ) ≤
        (T.PN (nm a b s) : ℚ) + (T.alN (nm a b s) : ℚ) +
          (T.WN (nm a b s) (nmMir (nm a b t)) : ℚ) := by exact_mod_cast h
    show (T.PN (nm a b ((PSys a b).nxt t)) : ℚ) - (T.shP : ℚ) ≤
      (T.PN (nm a b s) : ℚ) - (T.shP : ℚ) + ((T.alN (nm a b s) : ℚ) +
        ((T.WN (nm a b s) (nmMir (nm a b t)) : ℚ) - (T.WN (nm a b t) (nmMir (nm a b s)) : ℚ)))
    rw [nm_nxt]
    linarith
  P3 := by
    intro s hs
    obtain ⟨x1, x2⟩ := x_side a b ha hb s hs
    obtain ⟨-, h⟩ := T.x_of h4 _ (T.nm_mem a b ha hb hv s) x1 x2
    have h'' : 5 * (T.S0 : ℚ) + (T.shP : ℚ) ≤ (T.PN (nm a b s) : ℚ) + (T.alN (nm a b s) : ℚ) := by
      exact_mod_cast h
    show 5 * (T.S0 : ℚ) ≤ (T.PN (nm a b s) : ℚ) - (T.shP : ℚ) + (T.alN (nm a b s) : ℚ)
    linarith

end Tabs

end Kourovka1118Diagram

end

-- Kourovka1118TabA.lean
section

/-!
The tables of the weight certificate for `a, b ≥ 3`, generated from the certificate of the informal
proof, and their checks by kernel computation.
-/

namespace Kourovka1118Diagram

/-- The tables of the certificate for `a, b ≥ 3`. -/
def tabA : Tabs where
  S0 := 10
  shD := 25
  shP := 15
  vk := fun k => decide (k ≠ 4)
  e3 := true
  al := 0x1901901901901901901901903203201901901901901901901901903203201901901901901901901901903203201901901901901901901901903203200000000000000000000000000000001901901901901901901901903203201901901901901901901901903203201901901e01e01401401e01e02d02d01e01e01901901901901901902d02d
  ps := 0x1400f01900a01e00502300002801401400f01900a01e00502300002801401400f01900a01e00502300002801401400f01900a01e00502300002801400000000000000000000000000000001400f01900a01e00502300002801401400f01900a01e00502300002801401400f01900f01900502300502301401401401400f01900a01e005023014
  W := 0x3203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203200003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203c03203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203200a03203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203201e03203203203203203201e03203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203201403203203203203203203203203203203203201e03200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203c03203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203201400000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203202803203203203203203201403203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200a03203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203202803203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203201e03203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203c03203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203c03203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203200000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203201403203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203201e00000000000000000000000000000003203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203203201e032032000000000000000000000000000000032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032032
  D := 0x1909606404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206405f04b06403207d04b04b00000000000000000000000000000006407d04b06407804b07d06406403206407d04b08c07804b07d06406406406407305506905f05505f05f04b06405f07307d03206404b05f06403206909601904b06406404b04b06406406406404b04b06406404b04b06406406406404b04b06406404b04b06406406406404b05507805005f04b06405006400000000000000000000000000000007d03206404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206405005006403207805004b07803206404b04b06403207d04b05006404b01906406407d04b08c03206403204b07d06406407d04b09606406403204b07d06406407d04b08c06406403204b07d06e06407d04b09605a06400000000000000000000000000000004b06406407d07d06406407d07d04b07d06406407d07d06406407d07d07d07d06406408206e06406406e06407d07806406404b07d06406407d04107804b06406401907303206404b07d04b04b06403207d07d03206404b04b04b04b06403207d07303206404b04b04b04b06403205f05f03205004b04104b00000000000000000000000000000006404b04b03205004b04b05006400003204b04b06405004b04b05006406403204b04b04b04b04b02d05f02306404b04104b05003204b04b03205004b04b06403207d01908206407d04b04b04b06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403207306903205004b04b04b00000000000000000000000000000006404b04b06405004b04b05006403206404b04b06405004b04b05006406406404b04b04b04b06902d07302306404b04b04b05003206906903205004b06404b07306409601907d03206405a06404b07d06406407d04b09606403206404b07d06406407d04b09606403206404b07d06406407d04b09606403200000000000000000000000000000004b06405a07d07d05a06407307304b07306405a07d07d05a06407307307307306405a08204606e06406406407307806406404b07d06406407d04b05006407d04b08c03207d01909606405a06407d04b06409604b07d06406403206407d04b06409604b07d06406403206407304b06407804b06906406403200000000000000000000000000000007d06405a07d06905a06406907304b07306405a07d06905a06406907307307306405a06404608204606403c07306406406406904b07806404b06905004b03206404b07d06406401904b04b07d03206404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206405f04b06403207d04b04b00000000000000000000000000000003204b04b06406404b04b06406403206404b04b06406404b04b06406406406404b05506905f05504b05f04b06405f04b07d03206404b04b06403206907d06406407d07306406407301909107d06406407d07d06406407d07d07d07d06406407d07306406407307d07d07d06406405f06907805008704107d00000000000000000000000000000006407d04b09609604b07d06406406406407d04b09609604b07d06406406406407d04b08707d04b05f05f06906406907304b08c07804b05f06406405f07d06409604b07d06406407d07d01904b06406407d07d06406407d07d07d04b06406407d07d06406407d07d07d04b06406408707d06406407d07307d00000000000000000000000000000006407d07d06408207d07d08209603206407d07d09608207d07d08209609606407d07d07d07d07d05f08705509607d07307d06406407d07d06405a07d04b03206404b04b06403207d04b04b01903206404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206405f04b06403207d04b04b00000000000000000000000000000003204b04b06406404b04b06406403206404b04b06406404b04b06406406406404b05506905f05504b05f04b06405f04b07d03206404b04b06403206906407d04b03206404b07d06403206406401904b03206404b07d06403206406407d04b09608c04b07d06406406406407d04b07807804b06906405a06400000000000000000000000000000007d06406404b06906406406907d01904b06406407d06906406406907d07d04b06406406406406404607803c07d06405a06406904b06406404b06906406404b07d06406407d04b06406406403204b01906406407d04b06403206403204b07d06406407d04b09606406409604b07d07806407d04b09606406400000000000000000000000000000004b06406407d07d06406407d07d04b07d06406407d07d06406407d07d07d07d06406e08207806e06407806407d07806409604b07d06406407d04b08204b06403207d07d03206404b04b04b04b06403201907d03206404b04b04b04b06403207d07d03206404b04b04b04b06403207306903205004b04b04b00000000000000000000000000000006404b04b06405004b04b05006403206404b04b06405004b04b05006406406404b04b04b04b06902d07302306404b04b04b05003206906903205004b04b06403207d07d03206404b04b04b04b06403207d01903206404b04b04b04b06403207d07d03206404b04b04b04b06403207306903205004b04b04b00000000000000000000000000000006404b04b06405004b04b05006403206404b04b06405004b04b05006406406404b04b04b04b06902d07302306404b04b04b05003206906903205004b06404b07d06406407d04b09606406406404b07d06406401904b03206403206404b07d06406407d04b09606403206404b07d07806407d04b09606406400000000000000000000000000000004b06406407d07d06406407d07d04b07d06406407d07d06406407d07d07d07d06406e08207806e06407806407d07806409604b07d06406407d04b08206407d04b09609604b07d06406406406407d04b06403204b01906406403206407d04b06409604b07d06406403206407d04b08c08204b06906406406400000000000000000000000000000007d06406407d06906406406907d04b07d06406407d06906406406907d07d07d06406406406408204608c03c07d06406406406904b08208204b06906404b03206404b04b06403207d04b04b07d03206404b04b06403201904b04b07d03206404b04b06403207d04b04b07d03206405f04b06403207d04b04b00000000000000000000000000000003204b04b06406404b04b06406403206404b04b06406404b04b06406406406404b05506905f05504b05f04b06405f04b07d03206404b04b06403206907d06406407d04b06406404b07d07d07d06406407d04b06406404b01907d07d06406407d07d06406407d07d07d07d06406409107d06406407d07d07d00000000000000000000000000000006407d07d09608207d07d08209606409607d07d09608207d07d08209609609607d07d07d07d08705f09105509607d07d07d06406407d07d06406407d07d06406407d07d06406407d07d07d04b06406404b07d06406407d07d01904b06406407d07d06406407d07d07d07d06406409107d06406407d07d07d00000000000000000000000000000006407d07d09608207d07d08209606409607d07d09608207d07d08209609609607d07d07d07d08705f09105509607d07d07d06406407d07d06406407d04b03206404b04b06403207d04b04b07d03206404b04b06403207d04b04b01906406404b04b06403207d04b04b07d03206405f04b06403207d04b04b00000000000000000000000000000003204b04b06406404b04b06406403206404b04b06406404b04b06406406406404b05506905f05504b05f04b06405f04b07d03206404b04b06403206906407d04b03206404b07d06403206406407d04b03206404b07d06403206406401904b09608c04b07d06406406406407d04b07807804b06906405a06400000000000000000000000000000007d06406404b06906406406907d01904b06406407d06906406406907d07d04b06406406406406404607803c07d06405a06406904b06406404b06906406404b07d06406407d04b06406406409604b07d06406407d04b06406406409604b01909606407d04b08c03206403207d07d06e06407d04b09605a06400000000000000000000000000000004b06406407d07d06406407d07d04b07d06406407d07d06406407d07d07d07d06406e08206e06e06406e06407d07806408c04b07d06406407d04108204b06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06408201907d03206404b07d04b04b06403207306903205004b04b04b00000000000000000000000000000006404b04b06405004b04b05006403206404b04b06405004b04b05006406406404b04b04b04b06902d07302306404b04b04b05003206906903205004b04b06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403207d01908206407d04b04b04b06403207306903205004b04b04b00000000000000000000000000000006404b04b06405004b04b05006403206404b04b06405004b04b05006406406404b04b04b04b06902d07302306404b04b04b05003206906903205004b06404b07306406407d04b09606405a08c04b07d06406407d04b09606406408c04b07d06409601907d03206406408c04b07d06406407d04b09606403200000000000000000000000000000004b06405a07d07d05a06407307304b07306405a07d07d05a06407307307307306405a08204606e06406406407307806406404b07d06406407d04b05006407d04b08c09604b07d06406405a06407d04b09609604b07d06406406406407d04b08c03207d01909606406406407304b06407804b06906406403200000000000000000000000000000007d06405a07d06905a06406907304b07306405a07d06905a06406907307307306405a06404608204606403c07306406406406904b07806404b06905004b03206404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206404b07d06406401904b04b07d03206405f04b06403207d04b04b00000000000000000000000000000003204b04b06406404b04b06406403206404b04b06406404b04b06406406406404b05506905f05504b05f04b06405f04b07d03206404b04b06403206907d06406407d04b06406404b07d07d07d06406407d04b06406404b07d07d07d06406407d07d06406407d01907d07d06406409107d06406407d07d07d00000000000000000000000000000006407d07d09608207d07d08209606409607d07d09608207d07d08209609609607d07d07d07d08705f09105509607d07d07d06406407d07d06406407d07d06406407d07d06406407d07d07d07d06406407d07d06406407d07d07d07d06409604b07d06406407d0af01904b09606408707d06406407d07307d00000000000000000000000000000006407d07d09608207d07d08209606409607d07d09608207d07d08209609609607d07d07d07d08705f08705509607d07d07d06406407d07d06405a07d04b03206404b04b06403207304b04b07d03206404b04b06403207d04b04b07d03206407d04b06403207307d04b01906406405504b06403207d04104b00000000000000000000000000000003204b04b06406404b04b06406403206404b04b06406404b04b06406406406404b05506905505504b05504b06405f04b07303206404b04b06402806906407d04b03206404b07d06403206406407d04b09606404b07d06406406406407d04b03208c04b07d06403206406401904b07807804b06906405a06400000000000000000000000000000007d06406404b06906406406907d01904b06406407d06906406406907d07d04b06406406406406404607803c07d06405a06406904b06406404b06906407805f05f06e06407305f06406e04607805f07307807807305f08c07807807805f07306e06407305f06406e07807805501909606407d04b08203207800000000000000000000000000000005f07804608709104607805f05f05505f07804609109104607805f05f05f05f07804608203208207805a06405f06406e05005f07306405a07d06903205506403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06408201906903205004b05504b00000000000000000000000000000006405504b06405004b05505006403206405504b06e05004b05505006406406405504b04b05506903707d02306404b05504b05003206906903c05005505f06403207d07d03206404b04b05f04b06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403207d01909606409104b04b00000000000000000000000000000006405f05f06407805f05f07807803206405f05f07807805f05f07807807806405f05f07d04b07d04107307d07807d05f05f06404607d07304605a04b05004b05f06406406904b07806405007804b06906406406904b08206406407804b06906406406904b07806406407804b06906406e01905503204606400000000000000000000000000000004b05005005f03705005003705f04b06905005005f03705005003705f06906904605003206405004606400a06903205005003706905005006903706406407d04b09609604b07d06406406e06407d04b09609604b07d06406406406407d04b09609604b07d06406406406407d04b0820320910190aa06406400000000000000000000000000000007d06406e07305f06e06405f07304b07d06406e07305f06e06405f07307d07d05a07805006406e05a08203207d04607807807d05f06e06405f07306404b03205004b04b05003206904b03706903205004b04b05003206904b04b06903205004b04b05003206904b04b06903205004b05506406401903704b00000000000000000000000000000003204b03706406403704b05005003205004b03706406403704b05005005005004b04106904b04104b04b05505005f04b06901e06403704b05001e05507d06406407d04b06406404b07d07d07d06406407d07d06406407d07d07d07d06406407d04b06406404b07d07d07d06406409107d06406407d01907d00000000000000000000000000000006407d07d09608207d07d08209606409607d07d09608207d07d08209609609607d07d07d07d08705f09105509607d07d07d06406407d07d06406407d06906405a07307d06406407d07304107306406407d07d06406407d07d07d07306406407307d06406407d07307d07305a06e04b05f06405007d07d01900000000000000000000000000000006406904108208204106905a05a05a05a06904108208204106905a05a05a05a06904107d02d08706904b05505a05f05f04b06406405f04b06e06403700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003207d04b06406404b04b06406406406404b04b06406404b04b06406406406404b04b06406404b04b06406406406404b05507805005f04b06405006400000000000000000000000000000001909606404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206405005006403207805004b07803206404b04b06403207d04b05007d06406404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206404b04b06403207d04b04b07d03206405f04b06403207d04b04b00000000000000000000000000000009601904b06407804b07d06406403206407d04b08c07804b07d06406406406407305506905f05505f05f04b06405f07307d03206404b05f06403206904b06403207d07d06406407d04b07d04b06406407d07d06406407d07d07d04b06406407d07d06406407d07d07d04b06406408705f06406407306907d00000000000000000000000000000006404b01906406407d04b08203206403204b07d06406407d04b08206406403204b07d05f06907d04b08705506407d04107d06406407d04b06405a06906404b04b06405a04b04b05a06403206404b04b06406404b04b06406406406404b04b06405a04b04b05a06406406404b04b04605005f03706e02806400000000000000000000000000000004b06407801907d03206404b07d04b04b06403207d07d03206404b04b04b04b06403206e06403204604605004b05005a03207305f03204604b04b04606404b04b06405a04b04b05a06403206404b04b06406404b04b06406406406404b04b06405a04b04b05a06406406404b04b04605005f03706e02806400000000000000000000000000000004b06403207d01907806407d04b04b04b06403207d07d03206404b04b04b04b06403206e06403204604605004b05005a03207305f03204604b04b04604b07805007d07d05006406906907d06906405007d07d05006406906906906906405007d07d05006406906906906906405009103707806405f06906900000000000000000000000000000007804b07d06409601907d03206405006404b07d06406407d04b09606403206404b07d05f06907d04b09106903205f04b07d06406407d04b06406406907d06405007d07305006406906904b06906405007d07d05006406906906906906405007d07305006406906906906906405005f03707805005f04106900000000000000000000000000000006407d04b08203207d01909606405006407d04b06409604b07d06406403206407304b05f06904b05f05f06903205f07304b06406404b05f06406405f03207d04b06406404b04b06406406406404b04b06406404b04b06406406406404b04b06406404b04b06406406406404b05507805005f04b06405006400000000000000000000000000000007d03206404b07d06409601904b04b07d03206404b04b06403207d04b04b07d03206405005006403207805004b07803206404b04b06403207d04b05006404b01906406404b04b06403206403204b04b06406404b04b06406406403204b04b06406404b04b06406406403204b04b06e06404b04b06405a06400000000000000000000000000000004b06406407d06906406406901904b07d06406407d06906406406907d07d07d06406406406406404606e03c07d06406406404b04b06406404b04106406407d07d09608c07d07d08c09606409607d07d09609607d07d09609609609607d07d09608c07d07d08c09609609607d07d07807809106908c05a09600000000000000000000000000000007d06409604b07d06406407d07d01904b06406407d07d06406407d07d07d04b06406407808206406407807807d08205a06407d07d06406407d07d07803207d04b06406404b04b06406406406404b04b06406404b04b06406406406404b04b06406404b04b06406406406404b05507805005f04b06405006400000000000000000000000000000007d03206404b04b06403207d04b04b01903206404b04b06403207d04b04b07d03206405005006403207805004b07803206404b04b06403207d04b05007d06403207d07306406407304b04b04b06406407d07d06406407d07d07d04b06406407d07306406407307d07d04b06406405f06906405007d04107d00000000000000000000000000000006407d04b03206404b07d06403206406401904b03206404b07d06403206406407d04b07d07d04b05f05f05506406907304b06406404b05f06405a05f04b08c06407d07d06406407d07d07d07d06406407d07d06406407d07d07d07d06406407d07d06406407d07d07d07d06406e09105f07806407306907d00000000000000000000000000000008c04b07d06406407d04b06406406403204b01906406407d04b06403206403204b07d05f06907d04b09105f06409104107d06406407d04b08c06406906404b04b06405a04b04b05a06403206404b04b06406404b04b06406406406404b04b06405a04b04b05a06406406404b04b04605005f03706e02806400000000000000000000000000000004b06403207d07d03206404b04b04b04b06403201907d03206404b04b04b04b06403206e06403204604605004b05005a03207305f03204604b04b04606404b04b06405a04b04b05a06403206404b04b06406404b04b06406406406404b04b06405a04b04b05a06406406404b04b04605005f03706e02806400000000000000000000000000000004b06403207d07d03206404b04b04b04b06403207d01903206404b04b04b04b06403206e06403204604605004b05005a03207305f03204604b04b04604b07805007d07d05006406906907d06906405007d07d05006406906906906906405007d07d05006406906906906906405009103707806405f06906900000000000000000000000000000007804b07d06406407d04b09606405006404b07d06406401904b03206403206404b07d05f06907d04b09106903205f04b07d06406407d04b06406406907d06405007d07305006406906904b06906405007d07d05006406906906906906405007d07305006406906906906906405005f03707805005f04106900000000000000000000000000000006407d04b08209604b07d06406405006407d04b06403204b01906406403206407304b05f06904b05f05f06903205f07304b06406404b05f06406405f03207d04b06406404b04b06406406406404b04b06406404b04b06406406406404b04b06406404b04b06406406406404b05507805005f04b06405006400000000000000000000000000000007d03206404b04b06403207d04b04b07d03206404b04b06403201904b04b07d03206405005006403207805004b07803206404b04b06403207d04b05006407d07d09608c07d07d08c09606409607d07d09609607d07d09609609609607d07d09608c07d07d08c09609609607d07d07808209106909605a09600000000000000000000000000000007d06406407d04b06406404b07d07d07d06406407d04b06406404b01907d07d06406408208206406407808207d08206406407d07d06406407d07d07806407d07d09608c07d07d08c09606409607d07d09609607d07d09609609609607d07d09608c07d07d08c09609609607d07d07807809106908c05a09600000000000000000000000000000007d06406407d07d06406407d07d07d04b06406404b07d06406407d07d01904b06406407808206406407807807d08205a06407d07d06406407d07d07803207304b06406404b04b06406406406404b04b06406404b04b06406406406404b04b06406404b04b06406406406404b05507804605f04b05a05006400000000000000000000000000000007303206404b04b06403207304b04b07d03206404b04b06403207304b04b01908c06404605006403207804604b07802806404b04b06403207304b05007d06403207d07306406407304b04b04b06406407d07d06406407d07d07d04b06406407d07306406407307d07d04b06406405f06906405007d04107d00000000000000000000000000000006407d04b03206404b07d06403206406407d04b03206404b07d06403206406401904b07d07d04b05f05f05506406907304b06406404b05f06405a05f05506e05008708705006e06906907306906e05008708705006e06906906906906e05008708705006e06906906906906e05008703708206e05506906900000000000000000000000000000006e05507306406407305506406405008205507306406407305506406406e08204b01909b06907d04b08703706e03707d07d05a06407305506405a06906905a05006905f05005a05f06903706905a05007307305005a06906906906905a05007305f05005a05f06906906905a05004b05506404607d02d06900000000000000000000000000000005a06903708208203706905005005005006903708208203706905005005005006907d01906903704b04b05505007305f04107806403704b05005a04b05f05004605f06906405007d05f02d05f05006406906906405007d06906905f05006406906906405007d06906905f05006407d04b07803c06906906900000000000000000000000000000005005f02d07807802d05f04604604604605f02d07807802d05f04604604604605f02d07301909105f07d04b04604b05503706e07804b05f06405007d04b05a04606904104605a04105f05f05f05a04607307304605a05f05f05f05f05a04606904104605a04105f05f05f05005002d05f04604605f00f05f00000000000000000000000000000005a04b05f06406405f04b06406404607804b05f06406405f04b06406406407804b05f05f06901904b02d03706405f04105f05a04607302d05005a02d07d06406407306907806406907304b07d06407807d07d07806409107d07d07d06407807306907806406907307d07d05a08205f06907805008703707d00000000000000000000000000000006407d04b08c09604b07d06406405a06407d04b09609604b07d06406406406407d04b08703708701909b06906406907305506407806907d08206e03703706403206906903205004b04b04b04b05003206906903205004b04b04b04b05003206906903205004b04b04b04b05003c07d04b04605005f05504b00000000000000000000000000000006403704b05005004b03706405003206403704b05005004b03706405005006403704b04b05506907301903705005f02d04b05003206901907805005505f07807809108707807808709105f09107807809109107807809109109109107807809108707807808709109109107807807307d08c06409105509100000000000000000000000000000007805f05f07804605f05f04607807807805f05f07804605f05f04607807807805f05f07d07d05f05f07301907807d05f05f07807805f05f07807807306405f03707807803705f05005006405005f03707807803705f05005005005005f03707807803705f05005005005005f03707801e09106904605005000000000000000000000000000000005f06406406907d06406407d07303706906406407307d06406407d07307d06905a06404605006404607808201904606406404b04b06406404b04b05003707804606906905005006905f05f05f05005006906905005006906906905f05005006906905005006906906905f05005a07305506405007d04b06900000000000000000000000000000007803705f04605005f03707804605007803705f04605005f03707804605007802d05f07d04b05f02d07305505001908705f05005005f03707805004b07d06405007d07d05006406906905506906405007d07d05006406906906906906405007d07d05006406906906906906405006903708206404b04b06900000000000000000000000000000006407d05508206405507d06406e05006e07d05509606405507d06406e06e06e07d07303706905505f06903706e09101905f05006405506906405006904b03205004b04b05003206904b07306903205004b04b05003206904b04b06903205004b04b05003206904b04b06903205005f03706401e07d04b04b00000000000000000000000000000003204b07306406407304b06406403206404b07306406407304b06406406406404b07305505f07304b05f03706404b04b01906406407304b06403206906407d04b06406404b07d06406403206407d04b09609604b07d06406406406407d04b08c06404b07d06406406406407304b05005005f06907803206400000000000000000000000000000007d06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403c07806403c04605005004b05a05a08201906903205004b07305006404b04b06406406904b07806403206404b06906406406904b08206406406404b06906406406904b07806406406404b06906405007d03706e04606400000000000000000000000000000004b06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403206e07805006406405004b05005a03207301908c06407d04b06404b06403207d07d03206404b04b05f04b06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403207306904606405f04b04b00000000000000000000000000000006404b05f06406405f04b06406403206404b05f06406405f04b06406406406404b05f05f04b07d02d07303706405f04b06906408c01907303205a04b07d06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403207d07d03206404b04b04b04b06403c07d06904605005f05504b00000000000000000000000000000006407d04b06406404b07d06406403206407d04b08c06404b07d06406406406407304b05f05506907307d03706405f07304b06403207d01909605a05503205f04b06406406904b06406404606404b06906406406904b08206406406404b06906406406904b06406406406404b06905a05007304b06403206400000000000000000000000000000005f03204604b04b04603205f04b04b05f03204604b04b04603205f04b04b05f03204605003206401407805004b06403205004b07306407801904b03206407d05f08c06405f07d06407805a07807d05f09609605f07d07807807807807d05f09606405f07d06407807807807d06904607805f06907803207800000000000000000000000000000007d06405a07d07d05a06407307305f07306405a07d07d05a06407307307307306405a07804609606404605007307805a06407d05f07804606901908205f04606405505f06404607d05505f07d04606405f05f06404607d05f05f07d04606405505f06404607d05505f07d03c06407d04b06e03208705f05f00000000000000000000000000000004605f05f06e07805f05f07807803c06e05f05f07807805f05f07807807806e05f06906907306905f07d04b07805f05f08704606e05f05f06e078019
  P := 0x2804100f05a05a00f04102802802802804100f05a05a00f04102802802802804100f05a05a00f04102802802802804100f05004600f02d02802802800000000000000000000000000000004102802804102d02802802d04100f04102802804102d02802802d04104104102802802802804600a05000004102802802802d00f04604600f02d028

mutual
  theorem tabA_face : tabA.chkFace = true := by decide +kernel

  theorem tabA_d1 : tabA.chkD1 = true := by decide +kernel

  theorem tabA_x : tabA.chkX = true := by decide +kernel

  theorem tabA_arc : tabA.chkArc = true := by decide +kernel
end

end Kourovka1118Diagram

end

-- Kourovka1118TabB.lean
section

/-!
The tables of the weight certificate for `a = 2, b ≥ 4`, generated from the certificate of the informal
proof, and their checks by kernel computation.
-/

namespace Kourovka1118Diagram

/-- The tables of the certificate for `a = 2, b ≥ 4`. -/
def tabB : Tabs where
  S0 := 54
  shD := 90
  shP := 20
  vk := fun k => decide (k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3)
  e3 := false
  al := 0x9109108708708708708708710410408708708708708708708708710e10e0870870a50a50870870870870f00f00a50a50780780960960960960e10e10dc0dc0870870870870870870b90b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b09b07d07d0910910c80c80b90b9
  ps := 0x6c05b07d0400980250b300a0ce06c06c0510870360a201b0bd0000d806c06c05108705408403909f01e0ba06c06c06f06904509303909f02d0ab06c06c0a603208b04d07006805508306c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c06507304009802f0a905508306c
  W := 0x8c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0aa08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0d708c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c04b08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c01e08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c0a008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0fa08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0fa08c08c08c08c08c08c08c08c08c08c08c08c08c08c04108c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c05a08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c09608c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08208c08c08c08c08c08c0d708c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00008c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0fa0fa08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0f508c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c0fa18b08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0cd08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c11800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c0aa08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c09608c08c00008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c0b408c08c08c08c08c08c06908c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c05a08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c03208c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c03c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c01e08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c12208c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c03208c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c0d708c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007808c08c08c08c08c08c06e08c08c08c08c08c04b08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c04108c08c08c08c08c08c08c08c0f50cd08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c04108c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c11808c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c07808c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08208c08c08c08c08c08c08c08c08c0b408c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c0d708c08c08c08c08c08c08c08c0a008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c12208c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0fa08c08c08c08c08c08c08c08c08c08c08c08c08c08c04108c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c18b08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c06e08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c03c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c08c0d708c08c08c08c08c08c08c08c08c06908c08c08c08c08c08c08c08c08c08c08c08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c08c0d708c08c08c08c08c08c08c
  D := 0x5a2bc1f91721721f90eb28017217c2800eb1f91721721f90eb2801721722800eb1f91c21721ef0eb2351901722620eb1f91a419f1d110924915417212c1e01681f91a417c2081a419f1ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef20823f0eb1ef1681721ae0eb2032f305a1a928f2bc1a923523023018b2302351a92bc2bc1a92352302302302302351b324e26c1682621ef21c23028a1772941311721d61f41c21bd1bd2171592441721bd1f91362801721b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c0d71f926c1682620eb22b2301bd28516805a1ef1ef27616828f0e11f90e11682761ef1ef27616828f1ef1ef0e11682761d11ef22b1682a819f1ef2df0fa2762211fe24e1682581c71ef16825d17725822119a2442211fe22b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe1e51f916822b1e51ae22b16822119f1ef1fe05a2760e11ef1682761721681ef0e12762760e11ef1681681681681ef0e11ea2080e11e51681861681b81130e11861db0c31ae1591591361ae1131e015915919018b0cd1db0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001591401721e50e11fe1360e115e15919f1ef0e127605a1fe1ef2761681721681ef0e12762760e11ef1681681681681ef0e11ea2080e11e51681861681b81130e11861db0e11ae1771591361cc1131e017715919018b0cd1db0e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001771401721e50e11fe1360e115e1592b21682761ef2fd05a2760e11ef1f91ef1682761ef1ef2761682fd1ef0e11ef1682761d11ef22b1682b220d0e11d11682762211fe24e1682c61d11ef16825d1e52582211f92442211fe22b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e1e52bc16822b1e51ae22b16828022627616828f0e127605a2fd1ef1f91ef2761681ef2fd1682761ef1ef0e11ef2081681d128f1682081ef20d0e11d119a16820d2621681ea1fe1e01bd20d19a2671fe1e02172121542621680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe1c71f92081682851bd1681771e022b0e11ef1682761ef2b205a1681722760e11ef1681681ef0e12761681682760e11ef1b81681a40e122b1861682580e11ef19a1771c70e123f14a1680e11d615e1d119a1721bd19a1771a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c715e2350e11a415e1271a40e11f91fe1ef1ef2762761ef1ef27605a2762761ef1ef2762761ef1ef2762762762761ef1ef22b1ef1e51e52211f92762c615425d19a1771c72171d114023a2261d60f025d2851131fe19a1771a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017720d17228f1e515e2031a423a19a2a31e52f315e26c1e51e526c26c05a15e1e51e526c26c1e51e526c26c26c15e1e51e524e26c1e51e526c21c26c2bc1771e528a27b1c71e525d24e23a1e521726225d25d27628f1d127b1a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025d2442761e51e526222b1e51e525d22b0e11ef1681681ef0e127616817205a0e11ef1681681ef0e12761681682760e11ef1b81681a40e122b1861682580e11ef19a1771c70e123f14a1680e11d615e1d119a1721bd19a1771a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c715e2350e11a415e1271a40e11f92262761680e11ef1682761ef0e11f91ef05a1680e11ef1682761ef0e11ef1ef27616827127616826c1ef20d1ef23f19a16820d1fe14a2351e01c71bd23519a1771e01e019a2121541fe1270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e01c71f926c1681e51bd1681e51e02b21682761ef1ef2761681ef1ef1f90e116805a1ef1ef2761681ef0e11ef0e11682761d11ef22b1682b219f1ef2df0fa2762211fe24e1682c61d11ef16825d1e52582211f92442211fe22b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e1e52bc16822b1e51ae22b16828019f1ef0e12762760e11ef1681681721681ef0e105a2760e11ef1681681681681ef0e11ea2080e11e51681861681b81130e11861db0e11ae1771591361cc1131e017715919018b0cd1db0e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001771401721e50e11fe1360e115e15919f1ef0e12762760e11ef1681681721681ef0e127605a0e11ef1681681681681ef0e11ea2080e11e51681861681b81130e11861db0e11ae1771591361cc1131e017715919018b0cd1db0e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001771401721e50e11fe1360e115e1592b21682761ef1ef2761682fd1ef1f91ef1682761ef1ef05a1680e11ef0e11ef1682761d11ef22b1682b220d0e11d11682762211fe24e1682c61d11ef16825d1e52582211f92442211fe22b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e1e52bc16822b1e51ae22b16828022627616828f2fd1682761ef1ef1f91ef2761681ef0e116805a1ef1ef0e11ef2081681d128f1682081ef20d0e11d119a16820d2621681ea1fe1e01bd20d19a2671fe1e02172121542621680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe1c71f92081682851bd1681771e022b0e11ef1681681ef0e12761681722760e11ef1681681ef0e105a1681682760e11ef1b81681a40e122b1861682580e11ef19a1771c70e123f14a1680e11d615e1d119a1721bd19a1771a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c715e2350e11a415e1271a40e11f92ad1ef1ef2761681ef1ef1682762802761ef1ef2761681ef1ef16805a2762761ef1ef2c62761ef1ef2762942762c61ef1ef2942851ef1ef2852582441ef22126c2852672802991db2851ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028524e2801ef1ef26c2351ef1ef2672ad1ef1ef2762761ef1ef2762762801681ef1ef1682761ef1ef27627605a1681ef1ef2582761ef1ef2762262762c61811ef2942851ef1ef2852582441ef22126c2852672802991db2851ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028524e2801ef1ef26c2351ef1ef26722b0e11ef1681681ef0e12081681722760e11ef1681681ef0e120816816805a28f1ef14a1681a40e122b1181682580731ef19a1771c70e123f14a1680e11d615e1d119a1721bd19a1771a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c715e2350e11a415e1271a40e11f92262761680e11ef1682761ef0e11f91ef2761680e11ef1682761ef0e11ef1ef05a16827127616826c1ef20d1ef23f19a16820d1fe14a2351e01c71bd23519a1771e01e019a2121541fe1270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e01c71f926c1681e51bd1681e51e02621d62081ef1ef2081d61ef1ef1cc28f1d62081ef1ef2081d61ef1ef25d28f16805a3111ef2301682210ff25d13123a2761901e024e14a2c61401ef16d2171e523a1901f92491901e022b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023020322b1682301e51b322b0d72801c720d0ff2942940ff20d18618619018620d0ff2942940ff20d18618618618620d28a05a28a0ff20318624418627619f16d1a42440ff1cc1951db1541ea13121c1951db1ae1a91592210ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001951c71902030ff2801c20ff2081e515e1e50e122b22b0e11a41681681681681a40e122b22b0e11a41681681681681a40e121205a2211ef2a81861681b813b14f13b1db0d716314f1c72761a40c81fe14f1c719a14013b1f909600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f15e17c1ef0eb26c1a409615e1c72621682081ef1ef20816828f1ef1722761682081ef1ef20816828f1ef1ef27616826c1d12cb05a2440e119f1ef2df0fa27619020824417229e21c0af1b32171bd2621361ef2441902082210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002441e51d115e2761db1f92211b31401e522b1682a82b216822b1ef1ef1a41ef22b1682b22b216822b1ef1ef1ef1ef22b1682030e12a805a32f1d11ef23f12c1d61c226215e1ea1d624e0e122b14f1ef1d61682211c71c227611d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d61e520327617220d22b11d1e51722580e11e51681681e50e120816816826c0e11e51681681e50e120816816826c0e11e514a2441ef28f05a1181682580731ef1b81811bd0eb23519524412c1cc1541db1e51681bd1db18119a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d115e2620d71ef15417219a12c1ef28f1d11d125814a1d11d114a2582622581d11d125814a1d11d114a2582582581d11d12a82581d11d125805a2582a81d11d12762671d11d126723a2261d120324e26724926227b1bd2671d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002672302621d11d124e2171d11d124927b1ef1ef2082761ef1ef2762081e52761ef1ef2082761ef1ef27620827627618128f14a2081ef18123a2f805a14a25325d1a91f91ef1632851592081862211fe2531a92122621a91f91ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024921c2441811ef1fe1cc1ef0f029918b0ff1311181861310ff1b81180f51b80ff1311181861310ff1b81181861b809119f23a11815909114a20818605a16319f0b91091770731ef06911809614010e1630b91221720b910915400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015912c15409115910e0dc1540001a929e2761d62fd1ef1d62761ef25d26725d2761d62fd1ef1d62761ef25d25d25d2762761312fd1d627625d0ff25d34d05a24427b30c1d627626c2b222b2762082f326c2b22852802302f81d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c29e2672761d62f32991d62762bc11818b17721221217718b1fe1fe10e1fe18b17721221217718b1fe1fe1fe1fe18b17716318112c1a91b31311fe24e08c05a26215419a1681a40d218118b0cd1591540d21db2670461541770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00b916d1a912c1770af1bd1a90d227b1e00d22672670d21e01591591d11591e00d22672670d21e01591591591591e01402492671401e01c71e51592171722ee05a27615e1e01f421c1951e02031ef1f421c1ef27b27627613b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f425d1d11e014025d2261d11bd2261db1d60d225d25d0f01d61771591591591d60f025d25d0f01d61771771771591d60f023f2530e61cc16d1951771c716817c1b805a2bc1e01ea1a413b1e01451ef1ea1c21771bd1682761310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea1db1591e00c825d1d111316d1cc1771a41ea20d20d1ea18627120d10920d1861ea20d20d1ea18627120d20d20d1862351d12171ea19027119f20d2fd0fa2941722b205a21c0f01a421714518b22b0f01fe1771771fe17c2530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f02211771ae1ea20d18b2351631fe1c724e1682672d518624e20d1ef1631ef24e1862d52d518624e20d20d20d1ef24e1862b72ad15e2441e522b20d25d1e02121c20f01ea05a2801fe1b32761db28514a23a1d11c71fe0f01c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001402711d125815e2671db1a92032441f910e1bd1771771bd0f01f91771a92440f01bd1771771bd0f01f91771772440f01bd13b1811720fa1f91091772670641fe18621c1e028005a1361810af1ef1952261861a918b18621c1bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c18b2031181721950f51bd0cd21220d1c21902492491901c22172172172171c21902492491901c22172172172171c219022b1092d029e13b1f92172671541fe1ea2621861cc1fe05a32520d1772351fe2762491ef1ea2621450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe20d22b1b819a23525314520d27620d1a41b322122b1b31a423a22b11d2211a41b322b22b1b31a423a22b22b2211a421717c2762211ef2a814a22b2ee0a528513b1ef1ef1812492ad05a1a41c21682490e128027613b1ef1cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef1ae17c1ef2211861a41cc2440eb1a422b1682b22b216822b1ef1ef1ae1ef22b1682b22b216822b1ef1ef1ef1ef22b16824e26c11d2211a420d1ef23f1772671311d118b2352211bd17205a2bc2441d11bd1cc1362531d11680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002211361ae22111d2620a028a1e51bd2621772031bd1bd2211362621bd1fe28a1362211bd1bd2211362621bd1bd28a1362211a42081f91812801721bd2ad0cd2441ef18b2260f52bc19f2082e905a1fe1e51ef2122531ef18b2030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db1f426c1811f91fe2082441362991681ef1592582581771d11fe1e01e01e01d11772582581771d11fe1fe1fe1e01d117721c26214f1db1d61ea1fe24e1452031630e11db21713b1ef1a419017c05a2711ef1fe1681ef0e11b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e12621e01f914f27617c19a1ae1ef23a15e1e01771e51e015e2671e507317715e1e01e51e51e015e2671e51e517715e1fe1c71bd1fe1541ef1951e52d50f01fe16821c1e018627610e1db1a91ef27b05a2620e123a16821c1bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c1db0e11fe1fe1771d11bd1a91681ef17219019a1f91901722171f909619a1721901f91f91901722171f91f919a1721901db1ef19a1682211a91f92671041fe1ea16816819a1c22261ef1bd1770e11fe05a2851ef1ea1681450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001681ef0f52211d60ff2031451bd2761b319a15922122115919a1e01e02081e019a15922122115919a1e01e01e01e019a1bd1721361c71e51681401e029409b22b0e11ef1b317722b08721c19a1682621ef2a305a21c0e11ef17200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b1542581e51c726214a17223a0e127619a0cd2212210cd19a15415411d15419a0cd2212210cd19a15415415415419a13b17219013b1db1c214015421209b2850551ef1591771ef0e119019a1fe1681ef0e11ea05a2711ef1360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef21717c1db13b1861e01cc1b80e112c1fe18b24424418b1bd2122121812121bd18b24424418b1bd2122122122121bd18b22b2441401bd1c71f921226215428a2761681ae17c1b821c1951fe0e123a16821c1ef2cb05a16818b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002440cd1d11bd14023a0c32211bd2261db1d60d225d25d1131d619a1591591591d611325d25d1131d619a19a19a1591d611323f2530c81cc14f1b819a1ea16817c1b82761541e01ea1a411d1e01451ef1ea1a41771bd16805a28f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea1db1591cc0c82491d11131901ae19a1c720d23023020d1a929423012c2301a920d23023020d1a92942302302301a92351f423a22b1b32a81c223030c11d2b719519f29923f1131c723a1681ae24e11322119a19a2212d505a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011324419a1d120d2301ae2581862210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e12121541f91f91541721db1db1a41db1721541f91f91541721db1db1db1db1721bd1f91f91721721f91c71db2941222800dc2261e01902761681c71b30f51ef2761682030e122b2261bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a28f2031721721ef0f52351721682761f916d21226218b1db2121f410e1f41db18b26226218b1db2122122121f41db18b2262581631e51ea1f421226214f2172030f51ef2211451a91b819a1e02800f523f17c2582030f51cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028505a17c2031632121e01ae1b82032580d71db15e15e1db0d71fe15e2082620d71db15e15e1db0d71fe15e15e2620d71db1401541e50cd26c10e15e24e0691e51ae1951c70ff23f18b1541221c21f41ef1db2171b31d11951900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e515405a2851e52621681901221e51e522b1681ef2b216822b1ef1ef0eb1ef22b1682b22b216822b1ef1ef1ef1ef22b1682031c71722581f91d11ef23f12c1d617215e1401ea1b81181c720d14f0d71d624e0eb1c717215e11d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e1e525d05a1cc0d71db11d1e51722621682081ef1ef20816828f1ef0eb1ef1682081ef1ef20816828f1ef1ef1ef16826c1d11e527615e21719f1ef2df0fa2761902082581902621361e51b321718128026c1092441902082210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002081e50eb27605a2f31f92211b31901681ef0eb2352350eb1ae1721721721721ae0eb2352350eb1ae1721721721721ae0eb21c2800f51f917c1901721c21451591451e50c316d1591d114a1ae0d22081591d11e014a1451e50a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001591681e01f922b05a1ae0a01681d12621e512226c26c1221e51a91a91681a91e512226c26c1221e51a91a91a91a91e512224e2620d71db15e1c71a91f917722120d2671451ef1db1b312c2302761fe1db1b318626220d2671220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db2621681db0d725805a29e19f1bd1221a91771ef1ef1771681fe1ef1c71fe1681771ef1ef1771681fe1ef1ef1fe1681e51d623a1e51b326c1a41ef2bc0ff2760ff1bd20312720d18b23a1f408c2121bd18b2441042211bd1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d1222261b31e523023a05a16818b1e522b18b2532b218b22b21221214f21222b18b2b22b218b22b21221221221222b1f92941721f92211a42622122d01bd2671132211ef2352670c324e27619a19a2211132a82581132211ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002211861ae2211f91b817c1ae05a2df25811319019a19a1901131a919a1ef21711319019a19a1901131a919a19a21711321c0eb1e519015e2170b919a28a0141fe1ea1861900f022621c1e51131c21db1e026c1ef1ef1ea1861900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d619022115e1901db15919023005a
  P := 0xd21220141a91a901412209b09b0a509b1220141a91a901412209b09b09b09b12201411d13b01411809b0b909b0eb0460140b910e0140e10aa08c0690ff0461130aa08c0c30be00010e0140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa0730a511801413106901409108c

mutual
  theorem tabB_face : tabB.chkFace = true := by decide +kernel

  theorem tabB_d1 : tabB.chkD1 = true := by decide +kernel

  theorem tabB_x : tabB.chkX = true := by decide +kernel

  theorem tabB_arc : tabB.chkArc = true := by decide +kernel
end

end Kourovka1118Diagram

end

-- Kourovka1118Families.lean
section

/-!
The pentagon groups of the two unbounded families are infinite: `a, b ≥ 3` and `a = 2`, `b ≥ 4`.
-/

namespace Kourovka1118Diagram

open Kourovka1118Pentagon Kourovka1118Finite

theorem tabA_vk (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (r : Rel a b) :
    tabA.vk (kindOf a b r) = true := by
  show decide (kindOf a b r ≠ 4) = true
  rw [decide_eq_true_eq]
  cases r with
  | xr i hi =>
    rcases kind_x a b i hi (by omega) with k | k | k | k | k <;> omega
  | yr j h1 h2 =>
    have := kind_y_ge a b j h1 h2 hb
    omega

theorem tabB_vk (b : ℕ) (hb : 3 ≤ b) (r : Rel 2 b) :
    tabB.vk (kindOf 2 b r) = true := by
  show decide (kindOf 2 b r ≠ 1 ∧ kindOf 2 b r ≠ 2 ∧ kindOf 2 b r ≠ 3) = true
  rw [decide_eq_true_eq]
  cases r with
  | xr i hi =>
    rcases kind_x 2 b i hi (by omega) with k | k | k | k | k <;> omega
  | yr j h1 h2 =>
    have := kind_y_ge 2 b j h1 h2 hb
    omega

/-- The pentagon group is infinite for `a, b ≥ 3`. -/
theorem pentagon_infinite_A (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Infinite (PresentedGroup (pentagonRels a b)) :=
  pentagon_infinite_of_cert a b (by omega) (by omega)
    (tabA.cert a b (by omega) hb (by decide) (tabA_vk a b ha hb) (Or.inl rfl)
      tabA_face tabA_d1 tabA_arc tabA_x)

/-- The pentagon group is infinite for `a = 2` and `b ≥ 4`. -/
theorem pentagon_infinite_B (b : ℕ) (hb : 4 ≤ b) :
    Infinite (PresentedGroup (pentagonRels 2 b)) :=
  pentagon_infinite_of_cert 2 b (by omega) (by omega)
    (tabB.cert 2 b (by omega) (by omega) (by decide) (tabB_vk b (by omega)) (Or.inr (by omega))
      tabB_face tabB_d1 tabB_arc tabB_x)

/-- `G(a, b)` is infinite for `a, b ≥ 3`. -/
theorem infinite_A (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Infinite (PresentedGroup (rels a b)) :=
  (infinite_iff_pentagon a b (by omega) (by omega)).mpr (pentagon_infinite_A a b ha hb)

/-- `G(2, b)` is infinite for `b ≥ 4`. -/
theorem infinite_B (b : ℕ) (hb : 4 ≤ b) : Infinite (PresentedGroup (rels 2 b)) :=
  (infinite_iff_pentagon 2 b (by omega) (by omega)).mpr (pentagon_infinite_B b hb)

end Kourovka1118Diagram

end

-- Kourovka1118Q6.lean
section

/-!
The six-relator presentation used for `G(2, 3)`.

Generators `0 = x`, `1 = y`, `2 = c`, `3 = m`, `4 = p`, `5 = q`; relators (capital letters are
inverses) `XYxyC`, `pYcy`, `pxMc`, `QMXm`, `XCP`, `yXQ`.  The 23 positions of the relators are the
"corners" `1, …, 23` of the informal certificate: the position `i : Fin 23` is the corner `i + 1`,
the side `(i, true)` is the positive corner `i + 1` and the side `(i, false)` is the negative
corner `-(N (i + 1))`, where `N` is the next position of the same relator.

The presented group is a quotient of `G(2, 3)`, so `G(2, 3)` is infinite as soon as this group is.
-/

namespace Kourovka1118Q6

open Kourovka1118Diagram Kourovka1118Finite

/-- The letters before which the 23 corners stand. -/
def ltrList : List (Fin 6 × Bool) :=
  [(0, false), (1, false), (0, true), (1, true), (2, false),
   (4, true), (1, false), (2, true), (1, true),
   (4, true), (0, true), (3, false), (2, true),
   (5, false), (3, false), (0, false), (3, true),
   (0, false), (2, false), (4, false),
   (1, true), (0, false), (5, false)]

/-- The letter after the position `p`. -/
def lt (p : Fin 23) : Fin 6 × Bool := ltrList.getD p.val (0, true)

/-- The next position of the same relator. -/
def nx (p : Fin 23) : Fin 23 :=
  if p = 4 then 0 else if p = 8 then 5 else if p = 12 then 9 else if p = 16 then 13
  else if p = 19 then 17 else if p = 22 then 20 else p + 1

/-- The previous position of the same relator. -/
def pv (p : Fin 23) : Fin 23 :=
  if p = 0 then 4 else if p = 5 then 8 else if p = 9 then 12 else if p = 13 then 16
  else if p = 17 then 19 else if p = 20 then 22 else p - 1

/-- The length of the relator of the position `p`. -/
def ln (p : Fin 23) : ℕ := if p.val < 5 then 5 else if p.val < 17 then 4 else 3

/-- The next side. -/
def qstep (s : Fin 23 × Bool) : Fin 23 × Bool := (if s.2 then nx s.1 else pv s.1, s.2)

/-- The mirror side. -/
def qflip (s : Fin 23 × Bool) : Fin 23 × Bool := (s.1, !s.2)

/-- The letter of a side. -/
def qltr (s : Fin 23 × Bool) : Fin 6 × Bool := if s.2 then lt s.1 else invL (lt s.1)

theorem ln_le : ∀ p : Fin 23, ln p ≤ 5 := by decide

theorem two_le_ln : ∀ p : Fin 23, 2 ≤ ln p := by decide

mutual
  theorem ln_qstep : ∀ s : Fin 23 × Bool, ln (qstep s).1 = ln s.1 := by decide +kernel

  theorem qstep_per : ∀ s : Fin 23 × Bool, qstep^[ln s.1] s = s := by decide +kernel

  theorem qstep_inj : ∀ (s : Fin 23 × Bool) (i j : Fin 5), i.val < ln s.1 → j.val < ln s.1 →
      qstep^[i.val] s = qstep^[j.val] s → i = j := by decide +kernel

  theorem qflip_flip : ∀ s : Fin 23 × Bool, qflip (qflip s) = s := by decide +kernel

  theorem qltr_flip : ∀ s : Fin 23 × Bool, qltr (qflip s) = invL (qltr s) := by decide +kernel
end

theorem qstep_flip : ∀ s : Fin 23 × Bool, qstep (qflip (qstep s)) = qflip s := by decide +kernel

theorem qstep_snd (j : ℕ) (s : Fin 23 × Bool) : (qstep^[j] s).2 = s.2 := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

/-- The side system of the six relators. -/
def q6Sys : SideSys (Fin 6) where
  S := Fin 23 × Bool
  nxt := qstep
  mir := qflip
  ltr := qltr
  per := fun s => ln s.1
  two_le_per := fun s => two_le_ln s.1
  per_nxt := ln_qstep
  nxt_per := qstep_per
  nxt_inj := by
    intro s i j hi hj h
    have h5 := ln_le s.1
    exact congrArg Fin.val (qstep_inj s ⟨i, by omega⟩ ⟨j, by omega⟩ hi hj h)
  mir_mir := qflip_flip
  per_mir := fun _ => rfl
  ltr_mir := qltr_flip
  nxt_mir := qstep_flip
  mir_ne := by
    intro s j h
    have h3 : (qstep^[j] s).2 = (qflip s).2 := congrArg Prod.snd h
    rw [qstep_snd] at h3
    revert h3
    show s.2 = !s.2 → False
    cases s.2 <;> simp

instance : Inhabited q6Sys.S := ⟨((0 : Fin 23), true)⟩

/-- The relators: all cyclic rotations of the six words. -/
def q6Rels : Set (FreeGroup (Fin 6)) :=
  {r | ∃ p : Fin 23, r = FreeGroup.mk (q6Sys.fullWord (p, true))}

theorem q6Rels_side :
    ∀ r ∈ q6Rels, ∃ s : q6Sys.S, r = FreeGroup.mk (q6Sys.fullWord s) := by
  rintro r ⟨p, rfl⟩
  exact ⟨(p, true), rfl⟩

/-- The value of a letter in a group. -/
def lval {G : Type*} [Group G] (f : Fin 6 → G) (l : Fin 6 × Bool) : G :=
  if l.2 then f l.1 else (f l.1)⁻¹

theorem lift_mk {G : Type*} [Group G] (f : Fin 6 → G) (L : List (Fin 6 × Bool)) :
    FreeGroup.lift f (FreeGroup.mk L) = (L.map (lval f)).prod := by
  induction L with
  | nil => exact map_one _
  | cons l L ih =>
    have e : (FreeGroup.mk (l :: L) : FreeGroup (Fin 6)) = FreeGroup.mk [l] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [e, map_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    obtain ⟨a, b⟩ := l
    cases b
    · have e2 : (FreeGroup.mk [(a, false)] : FreeGroup (Fin 6)) = (FreeGroup.of a)⁻¹ := rfl
      rw [e2, map_inv, FreeGroup.lift_apply_of]
      rfl
    · have e2 : (FreeGroup.mk [(a, true)] : FreeGroup (Fin 6)) = FreeGroup.of a := rfl
      rw [e2, FreeGroup.lift_apply_of]
      rfl

theorem mk_word (L : List (Fin 6 × Bool)) :
    PresentedGroup.mk q6Rels (FreeGroup.mk L) =
      (L.map (lval (fun i => (PresentedGroup.of i : PresentedGroup q6Rels)))).prod := by
  have h := lift_mk (fun i => (PresentedGroup.of i : PresentedGroup q6Rels)) L
  rw [← h]
  have e : (PresentedGroup.mk q6Rels : FreeGroup (Fin 6) →* PresentedGroup q6Rels) =
      FreeGroup.lift (fun i => (PresentedGroup.of i : PresentedGroup q6Rels)) := by
    ext i
    simp [PresentedGroup.of]
  rw [e]

theorem rel_word (p : Fin 23) :
    ((q6Sys.fullWord (p, true)).map
      (lval (fun i => (PresentedGroup.of i : PresentedGroup q6Rels)))).prod = 1 := by
  rw [← mk_word]
  exact PresentedGroup.one_of_mem ⟨p, rfl⟩

mutual
  theorem fullWord_0 : q6Sys.fullWord ((0 : Fin 23), true) =
      [(0, false), (1, false), (0, true), (1, true), (2, false)] := by decide +kernel

  theorem fullWord_5 : q6Sys.fullWord ((5 : Fin 23), true) =
      [(4, true), (1, false), (2, true), (1, true)] := by decide +kernel

  theorem fullWord_9 : q6Sys.fullWord ((9 : Fin 23), true) =
      [(4, true), (0, true), (3, false), (2, true)] := by decide +kernel

  theorem fullWord_13 : q6Sys.fullWord ((13 : Fin 23), true) =
      [(5, false), (3, false), (0, false), (3, true)] := by decide +kernel

  theorem fullWord_17 : q6Sys.fullWord ((17 : Fin 23), true) =
      [(0, false), (2, false), (4, false)] := by decide +kernel
end

theorem fullWord_20 : q6Sys.fullWord ((20 : Fin 23), true) =
    [(1, true), (0, false), (5, false)] := by decide +kernel

section Relations

/-- The six generators in the presented group. -/
abbrev gen (i : Fin 6) : PresentedGroup q6Rels := PresentedGroup.of i

theorem r1 : (gen 0)⁻¹ * (gen 1)⁻¹ * gen 0 * gen 1 * (gen 2)⁻¹ = 1 := by
  have h := rel_word 0
  rw [fullWord_0] at h
  simpa [lval, mul_assoc] using h

theorem r2 : gen 4 * (gen 1)⁻¹ * gen 2 * gen 1 = 1 := by
  have h := rel_word 5
  rw [fullWord_5] at h
  simpa [lval, mul_assoc] using h

theorem r3 : gen 4 * gen 0 * (gen 3)⁻¹ * gen 2 = 1 := by
  have h := rel_word 9
  rw [fullWord_9] at h
  simpa [lval, mul_assoc] using h

theorem r4 : (gen 5)⁻¹ * (gen 3)⁻¹ * (gen 0)⁻¹ * gen 3 = 1 := by
  have h := rel_word 13
  rw [fullWord_13] at h
  simpa [lval, mul_assoc] using h

theorem r5 : (gen 0)⁻¹ * (gen 2)⁻¹ * (gen 4)⁻¹ = 1 := by
  have h := rel_word 17
  rw [fullWord_17] at h
  simpa [lval, mul_assoc] using h

theorem r6 : gen 1 * (gen 0)⁻¹ * (gen 5)⁻¹ = 1 := by
  have h := rel_word 20
  rw [fullWord_20] at h
  simpa [lval, mul_assoc] using h

theorem c_eq : gen 2 = (gen 0)⁻¹ * (gen 1)⁻¹ * gen 0 * gen 1 := by
  have h := r1
  calc gen 2 = ((gen 0)⁻¹ * (gen 1)⁻¹ * gen 0 * gen 1 * (gen 2)⁻¹) * gen 2 := by rw [h, one_mul]
    _ = (gen 0)⁻¹ * (gen 1)⁻¹ * gen 0 * gen 1 := by group

theorem p_inv_eq : (gen 4)⁻¹ = gen 2 * gen 0 := by
  have h := r5
  calc (gen 4)⁻¹ = (gen 2 * gen 0) * ((gen 0)⁻¹ * (gen 2)⁻¹ * (gen 4)⁻¹) := by group
    _ = gen 2 * gen 0 := by rw [h, mul_one]

theorem conj_c : (gen 1)⁻¹ * gen 2 * gen 1 = gen 2 * gen 0 := by
  have h := r2
  calc (gen 1)⁻¹ * gen 2 * gen 1 = (gen 4)⁻¹ * (gen 4 * (gen 1)⁻¹ * gen 2 * gen 1) := by group
    _ = (gen 4)⁻¹ := by rw [h, mul_one]
    _ = gen 2 * gen 0 := p_inv_eq

theorem m_eq : gen 3 = gen 2 * (gen 0)⁻¹ * (gen 2)⁻¹ * gen 0 := by
  have h := r3
  have hp : gen 4 = (gen 0)⁻¹ * (gen 2)⁻¹ := by
    calc gen 4 = ((gen 4)⁻¹)⁻¹ := by group
      _ = (gen 2 * gen 0)⁻¹ := by rw [p_inv_eq]
      _ = (gen 0)⁻¹ * (gen 2)⁻¹ := by group
  calc gen 3 = gen 2 * (gen 4 * gen 0 * (gen 3)⁻¹ * gen 2)⁻¹ * gen 4 * gen 0 := by group
    _ = gen 2 * gen 4 * gen 0 := by rw [h]; group
    _ = gen 2 * ((gen 0)⁻¹ * (gen 2)⁻¹) * gen 0 := by rw [hp]
    _ = gen 2 * (gen 0)⁻¹ * (gen 2)⁻¹ * gen 0 := by group

theorem q_eq : gen 5 = gen 1 * (gen 0)⁻¹ := by
  have h := r6
  calc gen 5 = (gen 1 * (gen 0)⁻¹ * (gen 5)⁻¹) * gen 5 := by rw [h, one_mul]
    _ = gen 1 * (gen 0)⁻¹ := by group

theorem conj_m : (gen 3)⁻¹ * (gen 0)⁻¹ * gen 3 = gen 5 := by
  have h := r4
  calc (gen 3)⁻¹ * (gen 0)⁻¹ * gen 3 = gen 5 * ((gen 5)⁻¹ * (gen 3)⁻¹ * (gen 0)⁻¹ * gen 3) := by
        group
    _ = gen 5 := by rw [h, mul_one]

/-- The relation `x = [x, y, y]`. -/
theorem engel_x : gen 0 = engel (gen 0) (gen 1) 2 := by
  have e1 : engel (gen 0) (gen 1) 1 = gen 2 := by
    rw [c_eq]
    rfl
  have e2 : engel (gen 0) (gen 1) 2 =
      (engel (gen 0) (gen 1) 1)⁻¹ * (gen 1)⁻¹ * engel (gen 0) (gen 1) 1 * gen 1 := rfl
  rw [e2, e1]
  calc gen 0 = (gen 2)⁻¹ * (gen 2 * gen 0) := by group
    _ = (gen 2)⁻¹ * ((gen 1)⁻¹ * gen 2 * gen 1) := by rw [conj_c]
    _ = (gen 2)⁻¹ * (gen 1)⁻¹ * gen 2 * gen 1 := by group

/-- The relation `y = [y, x, x, x]`. -/
theorem engel_y : gen 1 = engel (gen 1) (gen 0) 3 := by
  have e1 : engel (gen 1) (gen 0) 1 = (gen 2)⁻¹ := by
    rw [c_eq]
    show (gen 1)⁻¹ * (gen 0)⁻¹ * gen 1 * gen 0 = _
    group
  have e2 : engel (gen 1) (gen 0) 2 = gen 3 := by
    have e : engel (gen 1) (gen 0) 2 =
        (engel (gen 1) (gen 0) 1)⁻¹ * (gen 0)⁻¹ * engel (gen 1) (gen 0) 1 * gen 0 := rfl
    rw [e, e1, m_eq]
    group
  have e3 : engel (gen 1) (gen 0) 3 =
      (engel (gen 1) (gen 0) 2)⁻¹ * (gen 0)⁻¹ * engel (gen 1) (gen 0) 2 * gen 0 := rfl
  rw [e3, e2, conj_m, q_eq]
  group

end Relations

/-- The images of the two generators of `G(2, 3)`. -/
def twoGen : Fin 2 → PresentedGroup q6Rels := ![gen 0, gen 1]

theorem twoGen_rel : ∀ r ∈ rels 2 3, FreeGroup.lift twoGen r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · rw [map_mul, map_inv, map_engel]
    simp only [genX, genY, FreeGroup.lift_apply_of, twoGen, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact inv_mul_eq_one.mpr engel_x
  · rw [map_mul, map_inv, map_engel]
    simp only [genX, genY, FreeGroup.lift_apply_of, twoGen, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact inv_mul_eq_one.mpr engel_y

/-- The homomorphism from `G(2, 3)` onto the six-relator group. -/
def twoHom : PresentedGroup (rels 2 3) →* PresentedGroup q6Rels :=
  PresentedGroup.toGroup twoGen_rel

theorem twoHom_x : twoHom (PresentedGroup.of 0) = gen 0 := by
  simp [twoHom, PresentedGroup.toGroup.of, twoGen]

theorem twoHom_y : twoHom (PresentedGroup.of 1) = gen 1 := by
  simp [twoHom, PresentedGroup.toGroup.of, twoGen]

theorem twoHom_surjective : Function.Surjective twoHom := by
  have hx : gen 0 ∈ twoHom.range := ⟨_, twoHom_x⟩
  have hy : gen 1 ∈ twoHom.range := ⟨_, twoHom_y⟩
  have hc : gen 2 ∈ twoHom.range := by
    rw [c_eq]
    exact mul_mem (mul_mem (mul_mem (inv_mem hx) (inv_mem hy)) hx) hy
  have hm : gen 3 ∈ twoHom.range := by
    rw [m_eq]
    exact mul_mem (mul_mem (mul_mem hc (inv_mem hx)) (inv_mem hc)) hx
  have hp : gen 4 ∈ twoHom.range := by
    have h : gen 4 = ((gen 4)⁻¹)⁻¹ := by group
    rw [h, p_inv_eq]
    exact inv_mem (mul_mem hc hx)
  have hq : gen 5 ∈ twoHom.range := by
    rw [q_eq]
    exact mul_mem hy (inv_mem hx)
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hc
  · exact hm
  · exact hp
  · exact hq

/-- If the six-relator group is infinite, then so is `G(2, 3)`. -/
theorem infinite_of_q6 (h : Infinite (PresentedGroup q6Rels)) :
    Infinite (PresentedGroup (rels 2 3)) :=
  Infinite.of_surjective _ twoHom_surjective

/-- If every reduced diagram over the six relators whose boundary is a power of `x` has
characteristic at most `2`, then `G(2, 3)` is infinite. -/
theorem infinite_of_chi
    (H : ∀ Δ : Dgm q6Sys, (∀ d ∈ Δ.outer, Δ.lab d = ((0 : Fin 6), true)) → Δ.chi ≤ 2) :
    Infinite (PresentedGroup (rels 2 3)) := by
  apply infinite_of_q6
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (PresentedGroup.of 0 : PresentedGroup q6Rels))
  have h0 : (PresentedGroup.mk q6Rels) ((FreeGroup.of 0) ^ n) = 1 := by
    rw [map_pow]
    exact h
  have h1 : (FreeGroup.of (0 : Fin 6)) ^ n ∈ Subgroup.normalClosure q6Rels :=
    (QuotientGroup.eq_one_iff _).mp h0
  rw [of_pow_eq_mk] at h1
  have hne : List.replicate n ((0 : Fin 6), true) ≠ [] := by
    intro h2
    have h3 := congrArg List.length h2
    simp at h3
    omega
  obtain ⟨Δ, hw, hc⟩ := vanKampen q6Sys q6Rels q6Rels_side _ h1 hne
  have hlab : ∀ d ∈ Δ.outer, Δ.lab d = ((0 : Fin 6), true) := by
    intro d hd
    have h2 : Δ.lab d ∈ Δ.word := List.mem_map_of_mem hd
    rw [hw] at h2
    exact List.eq_of_mem_replicate h2
  have h4 := H Δ hlab
  linarith

end Kourovka1118Q6

end

-- Kourovka1118Curv.lean
section

/-!
A curvature count for reduced diagrams with weights attached to the darts themselves.

In `Kourovka1118Weight` the weight of a corner is a function of its side and of the side glued
to it.  Here the weight `wt d` of the corner of an inner dart `d` (the corner at the initial
vertex of `d`, in the face of `d`) is an arbitrary function of the dart, so that it may depend on
the whole diagram.  The hypotheses are: a face inequality, antisymmetric transfers across the
edges, the inequality `2 S ≤` (sum of the weights) around every vertex not on the boundary, and
a potential along the corners of the vertices on the boundary.
-/

namespace Kourovka1118Diagram

/-- A classical case distinction. -/
noncomputable def ind (p : Prop) (a b : ℚ) : ℚ := @ite _ p (Classical.propDecidable p) a b

theorem ind_pos {p : Prop} (h : p) (a b : ℚ) : ind p a b = a := by
  simp [ind, h]

theorem ind_neg {p : Prop} (h : ¬ p) (a b : ℚ) : ind p a b = b := by
  simp [ind, h]

namespace Dgm

variable {A : Type} {Sy : SideSys A}

/-- The corner of the dart `d` lies at a vertex of the outer face: going around the vertex one
reaches the outer face. -/
def exits (Δ : Dgm Sy) (d : ℕ) : Prop :=
  ∃ j, (∀ i, i < j → Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) ∧ Δ.alp (Δ.sig^[j] d) ∈ Δ.outer

theorem exits_of_outer (Δ : Dgm Sy) (d : ℕ) (h : Δ.alp d ∈ Δ.outer) : Δ.exits d :=
  ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), h⟩

theorem exits_sig (Δ : Dgm Sy) (d : ℕ) (ha : Δ.alp d ∈ Δ.inner) :
    Δ.exits (Δ.sig d) ↔ Δ.exits d := by
  constructor
  · rintro ⟨j, h1, h2⟩
    refine ⟨j + 1, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ha
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact h1 i (by omega)
    · rw [Function.iterate_succ_apply]
      exact h2
  · rintro ⟨j, h1, h2⟩
    cases j with
    | zero => exact absurd ha (Δ.outer_inner _ h2)
    | succ j =>
      refine ⟨j, ?_, ?_⟩
      · intro i hi
        have h3 := h1 (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at h3
      · rwa [Function.iterate_succ_apply] at h2

theorem stay_of_not_exits (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (hne : ¬ Δ.exits d) :
    ∀ i, Δ.alp (Δ.sig^[i] d) ∈ Δ.inner := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hi := (Δ.sig_iter d (Or.inl hd) i (fun k hk => ih k hk) i le_rfl).1
    rcases Δ.alp_mem _ hi with h | h
    · exact h
    · exact absurd ⟨i, fun k hk => ih k hk, h⟩ hne

theorem stay_mem (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (hne : ¬ Δ.exits d) (i : ℕ) :
    Δ.sig^[i] d ∈ Δ.inner ∧ Δ.v (Δ.sig^[i] d) = Δ.v d := by
  have H := Δ.stay_of_not_exits d hd hne
  have h := Δ.sig_iter d (Or.inl hd) i (fun k _ => H k) i le_rfl
  cases i with
  | zero => exact ⟨hd, rfl⟩
  | succ i => exact ⟨h.2.2 (by omega), h.2.1⟩

theorem exits_sig_outer (Δ : Dgm Sy) (o : ℕ) (ho : o ∈ Δ.outer) (ha : Δ.alp o ∈ Δ.inner) :
    Δ.exits (Δ.sig o) := by
  by_contra hne
  have hs : Δ.sig o ∈ Δ.inner := (Δ.sig_inner o (Or.inr ho) ha).1
  have H1 := Δ.stay_of_not_exits _ hs hne
  have H : ∀ N i, i < N → Δ.alp (Δ.sig^[i] o) ∈ Δ.inner := by
    intro N i _
    cases i with
    | zero => exact ha
    | succ i =>
      have h3 := H1 i
      rwa [← Function.iterate_succ_apply] at h3
  have hmem : ∀ i, Δ.sig^[i + 1] o ∈ Δ.inner := by
    intro i
    exact (Δ.sig_iter o (Or.inr ho) (i + 1) (H (i + 1)) (i + 1) le_rfl).2.2 (by omega)
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Δ.inner.card + 1)) (t := Δ.inner) (f := fun i => Δ.sig^[i + 1] o)
    (by simp) (fun i _ => hmem i)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact Δ.sig_no_return o ho (j + 1) (H (j + 1)) (i + 1) (j + 1) (by omega) le_rfl heq
  · exact Δ.sig_no_return o ho (i + 1) (H (i + 1)) (j + 1) (i + 1) (by omega) le_rfl heq.symm

theorem sum_phi_iter (Δ : Dgm Sy) (f : ℕ → ℚ) (i : ℕ) :
    ∑ d ∈ Δ.inner, f (Δ.phi^[i] d) = ∑ d ∈ Δ.inner, f d := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply]
    exact (Δ.sum_phi (fun d => f (Δ.phi^[i] d))).trans (ih f)

/-- The sum of a function over the inner darts is the sum of its averages over the faces. -/
theorem sum_face_avg (Δ : Dgm Sy) (g : ℕ → ℚ) :
    ∑ d ∈ Δ.inner, (1 / (Sy.per (Δ.cl d) : ℚ)) *
        ∑ i ∈ Finset.range (Sy.per (Δ.cl d)), g (Δ.phi^[i] d) = ∑ d ∈ Δ.inner, g d := by
  set M := ∑ d ∈ Δ.inner, Sy.per (Δ.cl d) with hM
  have hle : ∀ d ∈ Δ.inner, Sy.per (Δ.cl d) ≤ M := fun d hd =>
    Finset.single_le_sum (f := fun d => Sy.per (Δ.cl d)) (fun _ _ => Nat.zero_le _) hd
  have hfil : ∀ d ∈ Δ.inner, (Finset.range M).filter (fun i => i < Sy.per (Δ.cl d)) =
      Finset.range (Sy.per (Δ.cl d)) := by
    intro d hd
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hle d hd
    omega
  have key : ∀ i, ∑ d ∈ Δ.inner,
      (if i < Sy.per (Δ.cl d) then g (Δ.phi^[i] d) / (Sy.per (Δ.cl d) : ℚ) else 0) =
      ∑ d ∈ Δ.inner, (if i < Sy.per (Δ.cl d) then g d / (Sy.per (Δ.cl d) : ℚ) else 0) := by
    intro i
    have h := Δ.sum_phi_iter
      (fun e => if i < Sy.per (Δ.cl e) then g e / (Sy.per (Δ.cl e) : ℚ) else 0) i
    rw [← h]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Δ.phi_iter_per d hd i]
  calc ∑ d ∈ Δ.inner, (1 / (Sy.per (Δ.cl d) : ℚ)) *
        ∑ i ∈ Finset.range (Sy.per (Δ.cl d)), g (Δ.phi^[i] d)
      = ∑ d ∈ Δ.inner, ∑ i ∈ Finset.range M,
          (if i < Sy.per (Δ.cl d) then g (Δ.phi^[i] d) / (Sy.per (Δ.cl d) : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mul_sum, ← Finset.sum_filter, hfil d hd]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ i ∈ Finset.range M, ∑ d ∈ Δ.inner,
          (if i < Sy.per (Δ.cl d) then g (Δ.phi^[i] d) / (Sy.per (Δ.cl d) : ℚ) else 0) :=
        Finset.sum_comm
    _ = ∑ i ∈ Finset.range M, ∑ d ∈ Δ.inner,
          (if i < Sy.per (Δ.cl d) then g d / (Sy.per (Δ.cl d) : ℚ) else 0) :=
        Finset.sum_congr rfl (fun i _ => key i)
    _ = ∑ d ∈ Δ.inner, ∑ i ∈ Finset.range M,
          (if i < Sy.per (Δ.cl d) then g d / (Sy.per (Δ.cl d) : ℚ) else 0) := Finset.sum_comm
    _ = ∑ d ∈ Δ.inner, g d := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter, hfil d hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hp : (0 : ℚ) < (Sy.per (Δ.cl d) : ℚ) := by
          have := Sy.two_le_per (Δ.cl d)
          exact_mod_cast (by omega : 0 < Sy.per (Δ.cl d))
        field_simp

/-- Antisymmetric transfers cancel. -/
theorem sum_tr (Δ : Dgm Sy) (tr : ℕ → ℚ)
    (hT : ∀ d ∈ Δ.inner, Δ.alp d ∈ Δ.inner → tr (Δ.alp d) = -tr d)
    (hT0 : ∀ d ∈ Δ.inner, Δ.alp d ∉ Δ.inner → tr d = 0) : ∑ d ∈ Δ.inner, tr d = 0 := by
  have h1 : ∑ d ∈ Δ.inner, tr d = ∑ d ∈ Δ.inner.filter (fun d => Δ.alp d ∈ Δ.inner), tr d := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : Δ.alp d ∈ Δ.inner
    · simp [h]
    · simp [h, hT0 d hd h]
  have h2 : ∑ d ∈ Δ.inner.filter (fun d => Δ.alp d ∈ Δ.inner), tr d =
      ∑ d ∈ Δ.inner.filter (fun d => Δ.alp d ∈ Δ.inner), tr (Δ.alp d) := by
    apply Finset.sum_nbij' Δ.alp Δ.alp
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.2, by rw [Δ.alp_alp d (Or.inl hd.1)]; exact hd.1⟩
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.2, by rw [Δ.alp_alp d (Or.inl hd.1)]; exact hd.1⟩
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact Δ.alp_alp d (Or.inl hd.1)
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact Δ.alp_alp d (Or.inl hd.1)
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Δ.alp_alp d (Or.inl hd.1)]
  have h3 : ∑ d ∈ Δ.inner.filter (fun d => Δ.alp d ∈ Δ.inner), tr (Δ.alp d) =
      -∑ d ∈ Δ.inner.filter (fun d => Δ.alp d ∈ Δ.inner), tr d := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter] at hd
    exact hT d hd.1 hd.2
  linarith

/-- The face inequalities bound the total weight. -/
theorem sum_wt_le (Δ : Dgm Sy) (S : ℚ) (wt tr : ℕ → ℚ)
    (hF : ∀ d ∈ Δ.inner, ∑ i ∈ Finset.range (Sy.per (Δ.cl d)),
      (wt (Δ.phi^[i] d) - tr (Δ.phi^[i] d)) ≤ S * ((Sy.per (Δ.cl d) : ℚ) - 2))
    (hT : ∀ d ∈ Δ.inner, Δ.alp d ∈ Δ.inner → tr (Δ.alp d) = -tr d)
    (hT0 : ∀ d ∈ Δ.inner, Δ.alp d ∉ Δ.inner → tr d = 0) :
    ∑ d ∈ Δ.inner, wt d ≤ S * (Δ.inner.card : ℚ) - 2 * S * Δ.faceSum := by
  have h1 := Δ.sum_face_avg (fun d => wt d - tr d)
  have h2 := Δ.sum_tr tr hT hT0
  have h3 : ∑ d ∈ Δ.inner, (1 / (Sy.per (Δ.cl d) : ℚ)) *
      ∑ i ∈ Finset.range (Sy.per (Δ.cl d)), (wt (Δ.phi^[i] d) - tr (Δ.phi^[i] d)) ≤
      ∑ d ∈ Δ.inner, (S - 2 * S * ((1 : ℚ) / (Sy.per (Δ.cl d) : ℚ))) := by
    apply Finset.sum_le_sum
    intro d hd
    have hp : (0 : ℚ) < (Sy.per (Δ.cl d) : ℚ) := by
      have := Sy.two_le_per (Δ.cl d)
      exact_mod_cast (by omega : 0 < Sy.per (Δ.cl d))
    have h4 := mul_le_mul_of_nonneg_left (hF d hd) (le_of_lt (one_div_pos.mpr hp))
    have e : 1 / (Sy.per (Δ.cl d) : ℚ) * (S * ((Sy.per (Δ.cl d) : ℚ) - 2)) =
        S - 2 * S * ((1 : ℚ) / (Sy.per (Δ.cl d) : ℚ)) := by
      field_simp
    linarith
  have h5 : ∑ d ∈ Δ.inner, (S - 2 * S * ((1 : ℚ) / (Sy.per (Δ.cl d) : ℚ))) =
      S * (Δ.inner.card : ℚ) - 2 * S * Δ.faceSum := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    unfold faceSum
    ring
  have h6 : ∑ d ∈ Δ.inner, (wt d - tr d) = ∑ d ∈ Δ.inner, wt d := by
    rw [Finset.sum_sub_distrib, h2, sub_zero]
  linarith

/-- The weights around the vertices which are not on the outer face. -/
theorem sum_closed_ge (Δ : Dgm Sy) (S : ℚ) (hS : 0 ≤ S) (wt : ℕ → ℚ)
    (hV : ∀ d ∈ Δ.inner, ∀ k, 1 ≤ k → (∀ i, Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) → Δ.sig^[k] d = d →
      (∀ j, 1 ≤ j → j < k → Δ.sig^[j] d ≠ d) → 2 * S ≤ ∑ i ∈ Finset.range k, wt (Δ.sig^[i] d)) :
    ∀ (n : ℕ) (F : Finset ℕ), F.card = n →
      (∀ d ∈ F, d ∈ Δ.inner ∧ ¬ Δ.exits d ∧ Δ.sig d ∈ F) →
      0 ≤ ∑ d ∈ F, wt d ∧ (F.Nonempty → 2 * S ≤ ∑ d ∈ F, wt d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hcard hF
    rcases F.eq_empty_or_nonempty with he | ⟨d₀, hd₀⟩
    · subst he
      simp
    · obtain ⟨hd₀i, hd₀e, -⟩ := hF d₀ hd₀
      have hall : ∀ i, Δ.sig^[i] d₀ ∈ F := by
        intro i
        induction i with
        | zero => exact hd₀
        | succ i ihi =>
          rw [Function.iterate_succ_apply']
          exact (hF _ ihi).2.2
      have Halp := Δ.stay_of_not_exits d₀ hd₀i hd₀e
      have hexB : ∃ k, 1 ≤ k ∧ Δ.sig^[k] d₀ = d₀ := by
        obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
          (s := Finset.range (F.card + 1)) (t := F) (f := fun i => Δ.sig^[i] d₀)
          (by simp) (fun i _ => hall i)
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · exact ⟨j - i, by omega, Δ.sig_desc d₀ (Or.inl hd₀i) j (fun k _ => Halp k) i (j - i)
            (by omega) (by rw [show i + (j - i) = j by omega]; exact heq)⟩
        · exact ⟨i - j, by omega, Δ.sig_desc d₀ (Or.inl hd₀i) i (fun k _ => Halp k) j (i - j)
            (by omega) (by rw [show j + (i - j) = i by omega]; exact heq.symm)⟩
      obtain ⟨m, hm1, hm2, hmin⟩ : ∃ m, 1 ≤ m ∧ Δ.sig^[m] d₀ = d₀ ∧
          ∀ k, 1 ≤ k → k < m → Δ.sig^[k] d₀ ≠ d₀ := by
        refine ⟨Nat.find hexB, (Nat.find_spec hexB).1, (Nat.find_spec hexB).2, ?_⟩
        intro k hk1 hk2 hc
        exact Nat.find_min hexB hk2 ⟨hk1, hc⟩
      have hinj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
          Δ.sig^[i] d₀ = Δ.sig^[j] d₀ → i = j := by
        intro i hi j hj h
        rw [Finset.mem_range] at hi hj
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h' | h'
        · exact hmin (j - i) (by omega) (by omega)
            (Δ.sig_desc d₀ (Or.inl hd₀i) j (fun k _ => Halp k) i (j - i) (by omega)
              (by rw [show i + (j - i) = j by omega]; exact h))
        · exact hmin (i - j) (by omega) (by omega)
            (Δ.sig_desc d₀ (Or.inl hd₀i) i (fun k _ => Halp k) j (i - j) (by omega)
              (by rw [show j + (i - j) = i by omega]; exact h.symm))
      have hsumOb : ∑ d ∈ (Finset.range m).image (fun i => Δ.sig^[i] d₀), wt d =
          ∑ i ∈ Finset.range m, wt (Δ.sig^[i] d₀) := Finset.sum_image hinj
      have hObF : (Finset.range m).image (fun i => Δ.sig^[i] d₀) ⊆ F := by
        intro d hd
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        exact hall i
      have hge := hV d₀ hd₀i m hm1 Halp hm2 hmin
      have hF' : ∀ d ∈ F \ (Finset.range m).image (fun i => Δ.sig^[i] d₀),
          d ∈ Δ.inner ∧ ¬ Δ.exits d ∧
            Δ.sig d ∈ F \ (Finset.range m).image (fun i => Δ.sig^[i] d₀) := by
        intro d hd
        rw [Finset.mem_sdiff] at hd
        obtain ⟨h1, h2, h3⟩ := hF d hd.1
        refine ⟨h1, h2, Finset.mem_sdiff.mpr ⟨h3, ?_⟩⟩
        intro hin
        obtain ⟨i, hi, hiq⟩ := Finset.mem_image.mp hin
        rw [Finset.mem_range] at hi
        apply hd.2
        have hda : Δ.alp d ∈ Δ.inner := Δ.stay_of_not_exits d h1 h2 0
        cases i with
        | zero =>
          have e : Δ.sig (Δ.sig^[m - 1] d₀) = Δ.sig d := by
            rw [← Function.iterate_succ_apply' Δ.sig (m - 1) d₀, show (m - 1).succ = m by omega,
              hm2]
            exact hiq
          have h4 := Δ.sig_inj _ _ (Or.inl (hF _ (hall (m - 1))).1) (Or.inl h1) (Halp (m - 1))
            hda e
          rw [← h4]
          exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
        | succ i =>
          have e : Δ.sig (Δ.sig^[i] d₀) = Δ.sig d := by
            rw [← Function.iterate_succ_apply' Δ.sig i d₀]
            exact hiq
          have h4 := Δ.sig_inj _ _ (Or.inl (hF _ (hall i)).1) (Or.inl h1) (Halp i) hda e
          rw [← h4]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
      have hcard' : (F \ (Finset.range m).image (fun i => Δ.sig^[i] d₀)).card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        exact Finset.sdiff_ssubset hObF
          ⟨d₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
      have hrec := (ih _ hcard' (F \ (Finset.range m).image (fun i => Δ.sig^[i] d₀)) rfl hF').1
      have hsplit := Finset.sum_sdiff (f := wt) hObF
      constructor
      · linarith
      · intro _
        linarith

theorem sum_sig (Δ : Dgm Sy) (f : ℕ → ℚ) :
    ∑ d ∈ Δ.darts, (if Δ.alp d ∈ Δ.inner then f (Δ.sig d) else 0) = ∑ d ∈ Δ.inner, f d := by
  rw [← Finset.sum_filter, ← Δ.sum_phi f]
  apply Finset.sum_nbij' Δ.alp Δ.alp
  · intro d hd
    rw [Finset.mem_filter] at hd
    exact hd.2
  · intro e he
    rw [Finset.mem_filter, mem_darts]
    exact ⟨Δ.alp_mem e (Or.inl he), by rw [Δ.alp_alp e (Or.inl he)]; exact he⟩
  · intro d hd
    rw [Finset.mem_filter, mem_darts] at hd
    exact Δ.alp_alp d hd.1
  · intro e he
    exact Δ.alp_alp e (Or.inl he)
  · intro d _
    rfl

/-- The modified weight of a dart: the potential `Pd` is used along the corners of the vertices
of the outer face, and `π` across the edges of the outer face. -/
noncomputable def cw (Δ : Dgm Sy) (S : ℚ) (wt Pd : ℕ → ℚ) (π : Sy.S → ℚ) (d : ℕ) : ℚ :=
  (if d ∈ Δ.inner then wt d + ind (Δ.exits d) (Pd d) 0 else S) -
    (if Δ.alp d ∈ Δ.inner then ind (Δ.exits (Δ.sig d)) (Pd (Δ.sig d)) 0 else 0) +
    (if d ∈ Δ.inner then (if Δ.alp d ∈ Δ.inner then 0 else -π (Δ.cl d))
      else π (Δ.cl (Δ.alp d)))

theorem cw_mid (Δ : Dgm Sy) (S : ℚ) (wt Pd : ℕ → ℚ) (π : Sy.S → ℚ) (d : ℕ) (hd : d ∈ Δ.inner)
    (ha : Δ.alp d ∈ Δ.inner) (he : Δ.exits d) :
    Δ.cw S wt Pd π d = wt d + Pd d - Pd (Δ.sig d) := by
  simp only [cw, hd, ha, ↓reduceIte, ind_pos he, ind_pos ((Δ.exits_sig d ha).mpr he)]
  ring

theorem cw_end (Δ : Dgm Sy) (S : ℚ) (wt Pd : ℕ → ℚ) (π : Sy.S → ℚ) (d : ℕ) (hd : d ∈ Δ.inner)
    (ha : Δ.alp d ∈ Δ.outer) : Δ.cw S wt Pd π d = wt d + Pd d - π (Δ.cl d) := by
  have hn : Δ.alp d ∉ Δ.inner := Δ.outer_inner _ ha
  simp only [cw, hd, hn, ↓reduceIte, ind_pos (Δ.exits_of_outer d ha)]
  ring

theorem cw_outer (Δ : Dgm Sy) (S : ℚ) (wt Pd : ℕ → ℚ) (π : Sy.S → ℚ) (o : ℕ) (ho : o ∈ Δ.outer)
    (ha : Δ.alp o ∈ Δ.inner) :
    Δ.cw S wt Pd π o = S - Pd (Δ.sig o) + π (Δ.cl (Δ.alp o)) := by
  have hn : o ∉ Δ.inner := Δ.outer_inner _ ho
  simp only [cw, hn, ha, ↓reduceIte, ind_pos (Δ.exits_sig_outer o ho ha)]

theorem cw_closed (Δ : Dgm Sy) (S : ℚ) (wt Pd : ℕ → ℚ) (π : Sy.S → ℚ) (d : ℕ) (hd : d ∈ Δ.inner)
    (he : ¬ Δ.exits d) : Δ.cw S wt Pd π d = wt d := by
  have ha : Δ.alp d ∈ Δ.inner := Δ.stay_of_not_exits d hd he 0
  have he' : ¬ Δ.exits (Δ.sig d) := fun h => he ((Δ.exits_sig d ha).mp h)
  simp only [cw, hd, ha, ↓reduceIte, ind_neg he, ind_neg he']
  ring

theorem sum_cw (Δ : Dgm Sy) (x : A) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true)) (S : ℚ)
    (wt Pd : ℕ → ℚ) (π : Sy.S → ℚ) :
    ∑ d ∈ Δ.darts, Δ.cw S wt Pd π d = ∑ d ∈ Δ.inner, wt d + S * (Δ.outer.length : ℚ) := by
  have hdisj : Disjoint Δ.inner Δ.outer.toFinset := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    exact Δ.outer_inner d (List.mem_toFinset.mp hd') hd
  have h1 : ∑ d ∈ Δ.darts, (if d ∈ Δ.inner then wt d + ind (Δ.exits d) (Pd d) 0 else S) =
      ∑ d ∈ Δ.inner, (wt d + ind (Δ.exits d) (Pd d) 0) + S * (Δ.outer.length : ℚ) := by
    unfold darts
    rw [Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl (fun d hd => by simp only [hd, ↓reduceIte])
    · have hc : ∀ d ∈ Δ.outer.toFinset,
          (if d ∈ Δ.inner then wt d + ind (Δ.exits d) (Pd d) 0 else S) = S := by
        intro d hd
        have := Δ.outer_inner d (List.mem_toFinset.mp hd)
        simp only [this, ↓reduceIte]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
        List.toFinset_card_of_nodup Δ.outer_nodup]
      ring
  have h2 : ∑ d ∈ Δ.darts,
      (if Δ.alp d ∈ Δ.inner then ind (Δ.exits (Δ.sig d)) (Pd (Δ.sig d)) 0 else 0) =
      ∑ d ∈ Δ.inner, ind (Δ.exits d) (Pd d) 0 := Δ.sum_sig (fun e => ind (Δ.exits e) (Pd e) 0)
  have h3 : ∑ d ∈ Δ.darts, (if d ∈ Δ.inner then (if Δ.alp d ∈ Δ.inner then 0 else -π (Δ.cl d))
      else π (Δ.cl (Δ.alp d))) = 0 := by
    unfold darts
    rw [Finset.sum_union hdisj]
    have ha : ∑ d ∈ Δ.inner, (if d ∈ Δ.inner then (if Δ.alp d ∈ Δ.inner then 0 else -π (Δ.cl d))
        else π (Δ.cl (Δ.alp d))) =
        -∑ d ∈ Δ.inner.filter (fun d => Δ.alp d ∉ Δ.inner), π (Δ.cl d) := by
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : Δ.alp d ∈ Δ.inner
      · simp [hd, h]
      · simp [hd, h]
    have hb : ∑ d ∈ Δ.outer.toFinset,
        (if d ∈ Δ.inner then (if Δ.alp d ∈ Δ.inner then 0 else -π (Δ.cl d))
          else π (Δ.cl (Δ.alp d))) = ∑ d ∈ Δ.outer.toFinset, π (Δ.cl (Δ.alp d)) := by
      apply Finset.sum_congr rfl
      intro d hd
      have := Δ.outer_inner d (List.mem_toFinset.mp hd)
      simp only [this, ↓reduceIte]
    have hc : ∑ d ∈ Δ.inner.filter (fun d => Δ.alp d ∉ Δ.inner), π (Δ.cl d) =
        ∑ d ∈ Δ.outer.toFinset, π (Δ.cl (Δ.alp d)) := by
      apply Finset.sum_nbij' Δ.alp Δ.alp
      · intro d hd
        rw [Finset.mem_filter] at hd
        rcases Δ.alp_mem d (Or.inl hd.1) with h | h
        · exact absurd h hd.2
        · exact List.mem_toFinset.mpr h
      · intro o ho
        have ho' := List.mem_toFinset.mp ho
        rw [Finset.mem_filter]
        refine ⟨Δ.alp_outer_inner x hlab o ho', ?_⟩
        rw [Δ.alp_alp o (Or.inr ho')]
        exact Δ.outer_inner o ho'
      · intro d hd
        rw [Finset.mem_filter] at hd
        exact Δ.alp_alp d (Or.inl hd.1)
      · intro o ho
        exact Δ.alp_alp o (Or.inr (List.mem_toFinset.mp ho))
      · intro d hd
        rw [Finset.mem_filter] at hd
        rw [Δ.alp_alp d (Or.inl hd.1)]
    rw [ha, hb, hc]
    ring
  unfold cw
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, Finset.sum_add_distrib]
  ring

theorem fiber_cw_ge (Δ : Dgm Sy) (x : A) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (S : ℚ) (hS : 0 < S) (wt Pd : ℕ → ℚ) (π : Sy.S → ℚ)
    (hV : ∀ d ∈ Δ.inner, ∀ k, 1 ≤ k → (∀ i, Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) → Δ.sig^[k] d = d →
      (∀ j, 1 ≤ j → j < k → Δ.sig^[j] d ≠ d) → 2 * S ≤ ∑ i ∈ Finset.range k, wt (Δ.sig^[i] d))
    (hP1 : ∀ o ∈ Δ.outer, Pd (Δ.sig o) ≤ π (Δ.cl (Δ.alp o)))
    (hP2 : ∀ d ∈ Δ.inner, Δ.alp d ∈ Δ.inner → Δ.exits d → Pd (Δ.sig d) ≤ Pd d + wt d)
    (hP3 : ∀ d ∈ Δ.inner, Δ.alp d ∈ Δ.outer → S + π (Δ.cl d) ≤ Pd d + wt d)
    (p : ℕ) (hp : p ∈ Δ.names) :
    2 * S ≤ ∑ d ∈ Δ.darts.filter (fun d => Δ.v d = p), Δ.cw S wt Pd π d := by
  classical
  obtain ⟨Fp, hFp⟩ : ∃ F, F = Δ.darts.filter (fun d => Δ.v d = p) := ⟨_, rfl⟩
  rw [← hFp]
  obtain ⟨Fc, hFc⟩ : ∃ F, F = Fp.filter (fun d => d ∈ Δ.inner ∧ ¬ Δ.exits d) := ⟨_, rfl⟩
  have mFp : ∀ d, d ∈ Fp ↔ ((d ∈ Δ.inner ∨ d ∈ Δ.outer) ∧ Δ.v d = p) := by
    intro d
    rw [hFp, Finset.mem_filter, mem_darts]
  have mFc : ∀ d, d ∈ Fc ↔
      (((d ∈ Δ.inner ∨ d ∈ Δ.outer) ∧ Δ.v d = p) ∧ d ∈ Δ.inner ∧ ¬ Δ.exits d) := by
    intro d
    rw [hFc, Finset.mem_filter, mFp]
  have hsub : Fc ⊆ Fp := by
    rw [hFc]
    exact Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff (f := Δ.cw S wt Pd π) hsub
  have hFcprop : ∀ d ∈ Fc, d ∈ Δ.inner ∧ ¬ Δ.exits d ∧ Δ.sig d ∈ Fc := by
    intro d hd
    rw [mFc] at hd
    obtain ⟨⟨-, hv⟩, hdi, hde⟩ := hd
    have ha : Δ.alp d ∈ Δ.inner := Δ.stay_of_not_exits d hdi hde 0
    have hs := Δ.sig_inner d (Or.inl hdi) ha
    refine ⟨hdi, hde, ?_⟩
    rw [mFc]
    exact ⟨⟨Or.inl hs.1, hs.2.trans hv⟩, hs.1, fun h => hde ((Δ.exits_sig d ha).mp h)⟩
  have hclosed := Δ.sum_closed_ge S (le_of_lt hS) wt hV Fc.card Fc rfl hFcprop
  have hcw_c : ∑ d ∈ Fc, Δ.cw S wt Pd π d = ∑ d ∈ Fc, wt d := by
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hdi, hde, -⟩ := hFcprop d hd
    exact Δ.cw_closed S wt Pd π d hdi hde
  have hnn : ∀ d ∈ Fp \ Fc, 0 ≤ Δ.cw S wt Pd π d := by
    intro d hd
    rw [Finset.mem_sdiff, mFc, mFp] at hd
    obtain ⟨⟨hdX, hv⟩, hnot⟩ := hd
    rcases hdX with hdi | hdo
    · have he : Δ.exits d := by
        by_contra hne
        exact hnot ⟨⟨Or.inl hdi, hv⟩, hdi, hne⟩
      rcases Δ.alp_mem d (Or.inl hdi) with ha | ha
      · rw [Δ.cw_mid S wt Pd π d hdi ha he]
        have := hP2 d hdi ha he
        linarith
      · rw [Δ.cw_end S wt Pd π d hdi ha]
        have := hP3 d hdi ha
        linarith
    · have ha := Δ.alp_outer_inner x hlab d hdo
      rw [Δ.cw_outer S wt Pd π d hdo ha]
      have := hP1 d hdo
      linarith
  by_cases hA : ∃ o ∈ Δ.outer, Δ.v o = p
  · obtain ⟨o, ho, hvo⟩ := hA
    obtain ⟨c, hc⟩ := cyc_exists_fst Δ.outer o ho
    have hco : c ∈ Δ.outer := cyc_fst_mem _ _ hc
    have hv : Δ.v o = Δ.v (Δ.alp c) := Δ.v_outer _ hc
    have hac : Δ.alp c ∈ Δ.inner := Δ.alp_outer_inner x hlab c hco
    have hacc : Δ.alp (Δ.alp c) ∈ Δ.outer := by
      rw [Δ.alp_alp c (Or.inr hco)]
      exact hco
    have h1 : S ≤ Δ.cw S wt Pd π (Δ.alp c) := by
      rw [Δ.cw_end S wt Pd π _ hac hacc]
      have := hP3 _ hac hacc
      linarith
    have hao := Δ.alp_outer_inner x hlab o ho
    have h2 : S ≤ Δ.cw S wt Pd π o := by
      rw [Δ.cw_outer S wt Pd π o ho hao]
      have := hP1 o ho
      linarith
    have hne : o ≠ Δ.alp c := by
      intro h
      apply Δ.outer_inner o ho
      rw [h]
      exact hac
    have hsub2 : ({o, Δ.alp c} : Finset ℕ) ⊆ Fp \ Fc := by
      intro d hd
      rw [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Finset.mem_sdiff, mFc, mFp]
      rcases hd with h | h
      · rw [h]
        exact ⟨⟨Or.inr ho, hvo⟩, fun h3 => Δ.outer_inner o ho h3.2.1⟩
      · rw [h]
        exact ⟨⟨Or.inl hac, hv.symm.trans hvo⟩, fun h3 => h3.2.2 (Δ.exits_of_outer _ hacc)⟩
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun d hd _ => hnn d hd)
    rw [Finset.sum_pair hne] at h3
    have h4 := hclosed.1
    rw [← hcw_c] at h4
    linarith
  · have hA' : ∀ o ∈ Δ.outer, Δ.v o ≠ p := fun o ho hv => hA ⟨o, ho, hv⟩
    have hempty : Fp \ Fc = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      rw [Finset.mem_sdiff, mFc, mFp] at hd
      obtain ⟨⟨hdX, hv⟩, hnot⟩ := hd
      rcases hdX with hdi | hdo
      · apply hnot
        refine ⟨⟨Or.inl hdi, hv⟩, hdi, ?_⟩
        rintro ⟨j, hj1, hj2⟩
        have h1 := Δ.sig_iter d (Or.inl hdi) j hj1 j le_rfl
        obtain ⟨c, hc⟩ := cyc_exists Δ.outer _ hj2
        have h2 : Δ.v c = Δ.v (Δ.alp (Δ.alp (Δ.sig^[j] d))) := Δ.v_outer _ hc
        rw [Δ.alp_alp _ h1.1] at h2
        exact hA' c (cyc_snd_mem _ _ hc) (h2.trans (h1.2.1.trans hv))
      · exact hA' d hdo hv
    have hne : Fc.Nonempty := by
      obtain ⟨d₀, hd₀, hv₀⟩ := Finset.mem_image.mp hp
      have hd₀F : d₀ ∈ Fp := by
        rw [hFp, Finset.mem_filter]
        exact ⟨hd₀, hv₀⟩
      by_contra hcon
      have h5 : d₀ ∈ Fp \ Fc := Finset.mem_sdiff.mpr ⟨hd₀F, fun h => hcon ⟨d₀, h⟩⟩
      rw [hempty] at h5
      simp at h5
    rw [hempty, Finset.sum_empty, zero_add] at hsplit
    rw [← hsplit, hcw_c]
    exact hclosed.2 hne

/-- The curvature count: weights on the darts satisfying the face, vertex and boundary
conditions force `chi ≤ 2`. -/
theorem weights_chi (Δ : Dgm Sy) (x : A) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (S : ℚ) (hS : 0 < S) (wt tr Pd : ℕ → ℚ) (π : Sy.S → ℚ)
    (hF : ∀ d ∈ Δ.inner, ∑ i ∈ Finset.range (Sy.per (Δ.cl d)),
      (wt (Δ.phi^[i] d) - tr (Δ.phi^[i] d)) ≤ S * ((Sy.per (Δ.cl d) : ℚ) - 2))
    (hT : ∀ d ∈ Δ.inner, Δ.alp d ∈ Δ.inner → tr (Δ.alp d) = -tr d)
    (hT0 : ∀ d ∈ Δ.inner, Δ.alp d ∉ Δ.inner → tr d = 0)
    (hV : ∀ d ∈ Δ.inner, ∀ k, 1 ≤ k → (∀ i, Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) → Δ.sig^[k] d = d →
      (∀ j, 1 ≤ j → j < k → Δ.sig^[j] d ≠ d) → 2 * S ≤ ∑ i ∈ Finset.range k, wt (Δ.sig^[i] d))
    (hP1 : ∀ o ∈ Δ.outer, Pd (Δ.sig o) ≤ π (Δ.cl (Δ.alp o)))
    (hP2 : ∀ d ∈ Δ.inner, Δ.alp d ∈ Δ.inner → Δ.exits d → Pd (Δ.sig d) ≤ Pd d + wt d)
    (hP3 : ∀ d ∈ Δ.inner, Δ.alp d ∈ Δ.outer → S + π (Δ.cl d) ≤ Pd d + wt d) :
    Δ.chi ≤ 2 := by
  have hVn : 2 * S * (Δ.names.card : ℚ) ≤ ∑ d ∈ Δ.darts, Δ.cw S wt Pd π d := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Δ.darts) (t := Δ.names) (g := Δ.v)
      (fun d hd => Finset.mem_image_of_mem _ hd) (Δ.cw S wt Pd π)
    rw [← h1]
    have h2 : ∑ _p ∈ Δ.names, (2 * S) ≤
        ∑ p ∈ Δ.names, ∑ d ∈ Δ.darts.filter (fun d => Δ.v d = p), Δ.cw S wt Pd π d :=
      Finset.sum_le_sum (fun p hp => Δ.fiber_cw_ge x hlab S hS wt Pd π hV hP1 hP2 hP3 p hp)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hsum := Δ.sum_cw x hlab S wt Pd π
  have hface := Δ.sum_wt_le S wt tr hF hT hT0
  by_contra hcon
  rw [not_le] at hcon
  unfold chi at hcon
  have h3 : 0 < S * (2 * (Δ.names.card : ℚ) + 2 * Δ.faceSum -
      ((Δ.inner.card : ℚ) + (Δ.outer.length : ℚ))) := mul_pos hS (by linarith)
  nlinarith

end Dgm

end Kourovka1118Diagram

end

-- Kourovka1118Typed.lean
section

/-!
Typed weight certificates for diagrams with boundary word a power of one letter.

A `TCert Sy x` packages a finite certificate of the kind used for `G(2, 3)`: every vertex not on
the boundary gets a *type* read off from the cyclic walk of side labels around it (`rd`), a type
may be *refined* by the type of the neighbour across one distinguished edge (`refine`, with the
edge given by the offset component of `rd`), a vertex *sees* each neighbour through `see`, and
the weight of a corner (`wtf`) depends on the refined type of its vertex, on the corner, on the
two neighbouring corners around the vertex (`none` beyond a boundary edge) and on the two views.
Transfers across edges are differences of `U`, and `h` is a potential along the corners of a
vertex on the boundary.  The fields `face`, `vert`, `vgen`, `run_mid`, `run_end` are finite
statements about the tables.  The file `Kourovka1118TypedMain` proves `Dgm.chi ≤ 2` from them.
-/

namespace Kourovka1118Diagram

/-- The list `f 0, …, f (k - 1)`. -/
def wlist {α : Type} (k : ℕ) (f : ℕ → α) : List α := (List.range k).map f

theorem wlist_congr {α : Type} (k : ℕ) (f g : ℕ → α) (h : ∀ i, i < k → f i = g i) :
    wlist k f = wlist k g := by
  unfold wlist
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem mod_pred_succ (k i : ℕ) (hi : i < k) : ((i + k - 1) % k + 1) % k = i := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [Nat.zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega),
      show k - 1 + 1 = k by omega, Nat.mod_self]
  · rw [show i + k - 1 = (i - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i - 1 < k by omega), show i - 1 + 1 = i by omega,
      Nat.mod_eq_of_lt hi]

theorem iter_mod_succ {α : Type} (g : α → α) (d : α) (k i : ℕ) (hk : g^[k] d = d) (hi : i < k) :
    g^[(i + 1) % k] d = g (g^[i] d) := by
  by_cases h : i + 1 < k
  · rw [Nat.mod_eq_of_lt h, Function.iterate_succ_apply']
  · have h1 : i + 1 = k := by omega
    have h2 : g (g^[i] d) = g^[k] d := by
      rw [← h1, Function.iterate_succ_apply']
    rw [h2, hk, h1, Nat.mod_self]
    rfl

theorem iter_mod_pred {α : Type} (g : α → α) (d : α) (k i : ℕ) (hk : g^[k] d = d) (hi : i < k) :
    g (g^[(i + k - 1) % k] d) = g^[i] d := by
  rw [← iter_mod_succ g d k ((i + k - 1) % k) hk (Nat.mod_lt _ (by omega)), mod_pred_succ k i hi]

theorem iter_mod {α : Type} (g : α → α) (d : α) (k a : ℕ) (hk : g^[k] d = d) :
    g^[a] d = g^[a % k] d := by
  have h1 : ∀ q, g^[k * q] d = d := by
    intro q
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hk q
  conv_lhs => rw [← Nat.mod_add_div a k]
  rw [Function.iterate_add_apply, h1]

/-- The sum of a function along a periodic orbit does not depend on the starting point. -/
theorem sum_iter_shift {α : Type} (g : α → α) (F : α → ℚ) (k : ℕ) (d : α) (hk : g^[k] d = d)
    (j : ℕ) :
    ∑ i ∈ Finset.range k, F (g^[i] (g^[j] d)) = ∑ i ∈ Finset.range k, F (g^[i] d) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hk' : g^[k] (g^[j] d) = g^[j] d := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hk]
    have h1 : ∑ i ∈ Finset.range (k + 1), F (g^[i] (g^[j] d)) =
        ∑ i ∈ Finset.range k, F (g^[i] (g^[j] d)) + F (g^[k] (g^[j] d)) :=
      Finset.sum_range_succ _ k
    have h2 : ∑ i ∈ Finset.range (k + 1), F (g^[i] (g^[j] d)) =
        ∑ i ∈ Finset.range k, F (g^[i + 1] (g^[j] d)) + F (g^[j] d) :=
      Finset.sum_range_succ' _ k
    have h3 : ∀ i, g^[i] (g^[j + 1] d) = g^[i + 1] (g^[j] d) := by
      intro i
      rw [Function.iterate_succ_apply' g j d, ← Function.iterate_succ_apply g i (g^[j] d)]
    simp only [h3]
    rw [hk'] at h1
    linarith

/-- The admissible predecessors of a corner around a vertex: `none` stands for a boundary edge,
which must carry the letter `x⁻¹` read along the face. -/
def PrevAdm {A : Type} (Sy : SideSys A) (x : A) : Option Sy.S → Sy.S → Prop
  | none, s => ∃ s', Sy.nxt s' = s ∧ Sy.ltr s' = (x, false)
  | some a, s => ∃ t, Sy.ltr t = invL (Sy.ltr a) ∧ t ≠ Sy.mir a ∧ s = Sy.nxt t

/-- The side glued to the side `s`: `none` for a boundary edge. -/
def EdgeAdm {A : Type} (Sy : SideSys A) (x : A) (s : Sy.S) : Option Sy.S → Prop
  | none => Sy.ltr s = (x, false)
  | some t => Sy.ltr t = invL (Sy.ltr s) ∧ t ≠ Sy.mir s

/-- The transfer across the edge of the side `s` glued to `e`, with refined types `L`, `R` at its
ends. -/
def trv {A : Type} {Sy : SideSys A} (U : Sy.S → Sy.S → ℕ → ℕ → ℚ) (s : Sy.S) :
    Option Sy.S → ℕ → ℕ → ℚ
  | none, _, _ => 0
  | some t, L, R => U s t L R - U t s R L

/-- The local data at a corner of a face: the side `s`, the sides `em`, `ei` glued to the previous
side and to `s`, the types `vm`, `vi`, `vp` of the previous vertex, of the vertex of the corner
and of the next vertex, and the refined type `zi` of the vertex of the corner. -/
def FaceAdm {A : Type} (Sy : SideSys A) (x : A) (rd : List Sy.S → ℕ × ℕ) (refine : ℕ → ℕ → ℕ)
    (s : Sy.S) (em ei : Option Sy.S) (vm vi vp zi : ℕ) : Prop :=
  EdgeAdm Sy x s ei ∧
  ((ei = none ∨ em = none) → vi = 0) ∧
  (vi = 0 → zi = 0) ∧
  (vi ≠ 0 → ∃ (k : ℕ) (f : ℕ → Sy.S), 1 ≤ k ∧ (rd (wlist k f)).1 = vi ∧ f 0 = s ∧
      some (f (k - 1)) = em ∧ some (f (1 % k)) = ei.map Sy.nxt ∧
      (∃ w, zi = refine vi w) ∧
      ((rd (wlist k f)).2 = 0 → zi = refine vi vp) ∧
      ((rd (wlist k f)).2 + 1 = k → zi = refine vi vm))

/-- The refined type `y` of the neighbour across the edge between the consecutive corners `s`, `b`
of a vertex. -/
def NbrAdm {A : Type} (Sy : SideSys A) (rd : List Sy.S → ℕ × ℕ) (refine : ℕ → ℕ → ℕ)
    (s b : Sy.S) (y : ℕ) : Prop :=
  ∃ u w, y = refine u w ∧ (u = 0 ∨ ∃ (k : ℕ) (f : ℕ → Sy.S), 1 ≤ k ∧ (rd (wlist k f)).1 = u ∧
    Sy.nxt (f 0) = b ∧ f (1 % k) = Sy.nxt s)

/-- A typed weight certificate for diagrams whose boundary word is a power of the letter `x`. -/
structure TCert {A : Type} (Sy : SideSys A) (x : A) where
  /-- The unit of angle: `S` stands for the angle `π`. -/
  S : ℚ
  S_pos : 0 < S
  /-- The type and the offset of the distinguished edge of a closed walk of side labels. -/
  rd : List Sy.S → ℕ × ℕ
  /-- The refined type of a vertex of type `v` whose distinguished neighbour has type `w`. -/
  refine : ℕ → ℕ → ℕ
  /-- The type underlying a refined type. -/
  orig : ℕ → ℕ
  /-- The view a vertex of type `v` has of a neighbour of refined type `z`. -/
  see : ℕ → ℕ → ℕ
  /-- The weight of a corner. -/
  wtf : ℕ → Sy.S → Option Sy.S → Option Sy.S → ℕ → ℕ → ℚ
  /-- The table of the transfers. -/
  U : Sy.S → Sy.S → ℕ → ℕ → ℚ
  /-- The potential along the corners of a vertex on the boundary. -/
  h : Option Sy.S → Sy.S → ℚ
  refine_zero : ∀ w, refine 0 w = 0
  orig_refine : ∀ v w, orig (refine v w) = v
  see_zero : ∀ z, see 0 z = 0
  rd_rot : ∀ (k : ℕ) (f : ℕ → Sy.S), 1 ≤ k →
    (rd (wlist k fun i => f ((i + 1) % k))).1 = (rd (wlist k f)).1
  rd_off : ∀ (k : ℕ) (f : ℕ → Sy.S), 1 ≤ k → (rd (wlist k f)).1 ≠ 0 →
    (∃ w w', refine (rd (wlist k f)).1 w ≠ refine (rd (wlist k f)).1 w') →
    (rd (wlist k f)).2 < k ∧
      (rd (wlist k fun i => f ((i + 1) % k))).2 = ((rd (wlist k f)).2 + k - 1) % k
  /-- The sides at which the face inequality is checked: one in every polygon suffices. -/
  rep : Sy.S → Prop
  rep_orbit : ∀ s, ∃ j, rep (Sy.nxt^[j] s)
  /-- The closed walks at which the vertex inequalities are checked: one rotation of every
  closed walk suffices. -/
  wrep : List Sy.S → Prop
  wrep_rot : ∀ (k : ℕ) (f : ℕ → Sy.S), 1 ≤ k →
    ∃ j, j < k ∧ wrep (wlist k fun i => f ((i + j) % k))
  face : ∀ (s : Sy.S) (e : ℕ → Option Sy.S) (v z : ℕ → ℕ), rep s →
    (∀ i, i < Sy.per s → FaceAdm Sy x rd refine (Sy.nxt^[i] s)
      (e ((i + Sy.per s - 1) % Sy.per s)) (e i)
      (v ((i + Sy.per s - 1) % Sy.per s)) (v i) (v ((i + 1) % Sy.per s)) (z i)) →
    ∑ i ∈ Finset.range (Sy.per s),
      (wtf (z i) (Sy.nxt^[i] s) (e ((i + Sy.per s - 1) % Sy.per s)) ((e i).map Sy.nxt)
          (see (v i) (z ((i + Sy.per s - 1) % Sy.per s))) (see (v i) (z ((i + 1) % Sy.per s)))
        - trv U (Sy.nxt^[i] s) (e i) (z i) (z ((i + 1) % Sy.per s))) ≤
      S * ((Sy.per s : ℚ) - 2)
  vert : ∀ (k : ℕ) (f : ℕ → Sy.S) (y : ℕ → ℕ), 1 ≤ k → wrep (wlist k f) →
    (rd (wlist k f)).1 ≠ 0 →
    (∀ i, i < k → NbrAdm Sy rd refine (f i) (f ((i + 1) % k)) (y i)) →
    2 * S ≤ ∑ i ∈ Finset.range k,
      wtf (refine (rd (wlist k f)).1 (orig (y (rd (wlist k f)).2))) (f i)
        (some (f ((i + k - 1) % k))) (some (f ((i + 1) % k)))
        (see (rd (wlist k f)).1 (y ((i + k - 1) % k))) (see (rd (wlist k f)).1 (y i))
  vgen : ∀ (k : ℕ) (f : ℕ → Sy.S), 1 ≤ k → wrep (wlist k f) → (rd (wlist k f)).1 = 0 →
    (∀ i, i < k → PrevAdm Sy x (some (f i)) (f ((i + 1) % k))) →
    2 * S ≤ ∑ i ∈ Finset.range k,
      wtf 0 (f i) (some (f ((i + k - 1) % k))) (some (f ((i + 1) % k))) 0 0
  run_mid : ∀ (s : Sy.S) (a : Option Sy.S) (t : Sy.S), Sy.ltr t = invL (Sy.ltr s) →
    t ≠ Sy.mir s → PrevAdm Sy x a s →
    h (some s) (Sy.nxt t) ≤ h a s + wtf 0 s a (some (Sy.nxt t)) 0 0
  run_end : ∀ (s : Sy.S) (a : Option Sy.S), Sy.ltr s = (x, false) → PrevAdm Sy x a s →
    S + h none (Sy.nxt s) ≤ h a s + wtf 0 s a none 0 0

namespace Dgm

variable {A : Type} {Sy : SideSys A}

/-- The previous side on an inner face. -/
def pphi (Δ : Dgm Sy) (d : ℕ) : ℕ := Δ.phi^[Sy.per (Δ.cl d) - 1] d

theorem pphi_mem (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) : Δ.pphi d ∈ Δ.inner :=
  Δ.phi_iter_mem d hd _

theorem phi_pphi (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) : Δ.phi (Δ.pphi d) = d := by
  obtain ⟨k, hk⟩ : ∃ k, Sy.per (Δ.cl d) = k + 1 :=
    ⟨Sy.per (Δ.cl d) - 1, by have := Sy.two_le_per (Δ.cl d); omega⟩
  have h1 := Δ.phi_per d hd
  rw [hk, Function.iterate_succ_apply'] at h1
  unfold pphi
  rw [hk, Nat.add_sub_cancel]
  exact h1

theorem pphi_phi (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) : Δ.pphi (Δ.phi d) = d :=
  Δ.phi_inj _ _ (Δ.pphi_mem _ (Δ.phi_mem d hd)) hd (Δ.phi_pphi _ (Δ.phi_mem d hd))

theorem nxt_cl_pphi (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) :
    Sy.nxt (Δ.cl (Δ.pphi d)) = Δ.cl d := by
  rw [← Δ.phi_cl _ (Δ.pphi_mem d hd), Δ.phi_pphi d hd]

/-- The side glued to an inner dart: `none` on the boundary. -/
def eo (Δ : Dgm Sy) (d : ℕ) : Option Sy.S :=
  if Δ.alp d ∈ Δ.inner then some (Δ.cl (Δ.alp d)) else none

theorem eo_inner (Δ : Dgm Sy) (d : ℕ) (h : Δ.alp d ∈ Δ.inner) :
    Δ.eo d = some (Δ.cl (Δ.alp d)) := by
  simp [eo, h]

theorem eo_not_inner (Δ : Dgm Sy) (d : ℕ) (h : Δ.alp d ∉ Δ.inner) : Δ.eo d = none := by
  simp [eo, h]

/-- The previous corner around the initial vertex of an inner dart. -/
def ao (Δ : Dgm Sy) (d : ℕ) : Option Sy.S := Δ.eo (Δ.pphi d)

/-- The next corner around the initial vertex of an inner dart. -/
def bo (Δ : Dgm Sy) (d : ℕ) : Option Sy.S := (Δ.eo d).map Sy.nxt

theorem sig_comm (Δ : Dgm Sy) (i d : ℕ) : Δ.sig^[i] (Δ.sig d) = Δ.sig (Δ.sig^[i] d) :=
  (Function.iterate_succ_apply Δ.sig i d).symm.trans (Function.iterate_succ_apply' Δ.sig i d)

open Classical in
/-- The period of an inner dart under the rotation around its initial vertex (`0` if there is
none). -/
noncomputable def K (Δ : Dgm Sy) (d : ℕ) : ℕ :=
  if h : ∃ k, 1 ≤ k ∧ Δ.sig^[k] d = d then Nat.find h else 0

theorem K_spec (Δ : Dgm Sy) (d : ℕ) (hK : Δ.K d ≠ 0) : 1 ≤ Δ.K d ∧ Δ.sig^[Δ.K d] d = d := by
  unfold K at hK ⊢
  split_ifs at hK ⊢ with h
  · exact Nat.find_spec h
  · exact absurd rfl hK

theorem K_min (Δ : Dgm Sy) (d j : ℕ) (hj : 1 ≤ j) (h : Δ.sig^[j] d = d) :
    1 ≤ Δ.K d ∧ Δ.K d ≤ j := by
  have hex : ∃ k, 1 ≤ k ∧ Δ.sig^[k] d = d := ⟨j, hj, h⟩
  unfold K
  split_ifs
  exact ⟨(Nat.find_spec hex).1, Nat.find_min' hex ⟨hj, h⟩⟩

theorem K_eq (Δ : Dgm Sy) (d k : ℕ) (hk : 1 ≤ k) (h : Δ.sig^[k] d = d)
    (hmin : ∀ j, 1 ≤ j → j < k → Δ.sig^[j] d ≠ d) : Δ.K d = k := by
  have h1 := Δ.K_min d k hk h
  have hK : Δ.K d ≠ 0 := by omega
  have h2 := Δ.K_spec d hK
  by_contra hne
  exact hmin _ h2.1 (by omega) h2.2

theorem K_sig (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (hne : ¬ Δ.exits d) :
    Δ.K (Δ.sig d) = Δ.K d := by
  have H := Δ.stay_of_not_exits d hd hne
  have hback : ∀ j, Δ.sig^[j] (Δ.sig d) = Δ.sig d → Δ.sig^[j] d = d := by
    intro j hj
    rw [Δ.sig_comm] at hj
    exact Δ.sig_inj _ _ (Or.inl (Δ.stay_mem d hd hne j).1) (Or.inl hd) (H j) (H 0) hj
  by_cases hK : Δ.K d = 0
  · rw [hK]
    by_contra h
    obtain ⟨h1, h2⟩ := Δ.K_spec _ h
    have := (Δ.K_min d _ h1 (hback _ h2)).1
    omega
  · obtain ⟨h1, h2⟩ := Δ.K_spec d hK
    apply Δ.K_eq _ _ h1
    · rw [Δ.sig_comm, h2]
    · intro j hj1 hj2 hj
      have := (Δ.K_min d j hj1 (hback j hj)).2
      omega

theorem walk_sig (Δ : Dgm Sy) (d k : ℕ) (hk : Δ.sig^[k] d = d) :
    wlist k (fun i => Δ.cl (Δ.sig^[i] (Δ.sig d))) =
      wlist k (fun i => (fun m => Δ.cl (Δ.sig^[m] d)) ((i + 1) % k)) := by
  apply wlist_congr
  intro i hi
  show Δ.cl (Δ.sig^[i] (Δ.sig d)) = Δ.cl (Δ.sig^[(i + 1) % k] d)
  rw [iter_mod_succ Δ.sig d k i hk hi, Δ.sig_comm]

/-- The admissible predecessor of the corner of an inner dart. -/
theorem prevAdm (Δ : Dgm Sy) (x : A) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true)) (d : ℕ)
    (hd : d ∈ Δ.inner) : PrevAdm Sy x (Δ.ao d) (Δ.cl d) := by
  have hp := Δ.pphi_mem d hd
  have hcl := Δ.nxt_cl_pphi d hd
  by_cases ha : Δ.alp (Δ.pphi d) ∈ Δ.inner
  · have h0 : Δ.ao d = some (Δ.cl (Δ.alp (Δ.pphi d))) := Δ.eo_inner _ ha
    rw [h0]
    have haa : Δ.alp (Δ.alp (Δ.pphi d)) = Δ.pphi d := Δ.alp_alp _ (Or.inl hp)
    have hf := Δ.arc_facts (Δ.alp (Δ.pphi d)) ha (by rw [haa]; exact hp)
    rw [haa] at hf
    show ∃ t, Sy.ltr t = invL (Sy.ltr (Δ.cl (Δ.alp (Δ.pphi d)))) ∧
      t ≠ Sy.mir (Δ.cl (Δ.alp (Δ.pphi d))) ∧ Δ.cl d = Sy.nxt t
    exact ⟨Δ.cl (Δ.pphi d), hf.1, hf.2.1, hcl.symm⟩
  · have h0 : Δ.ao d = none := Δ.eo_not_inner _ ha
    rw [h0]
    have ho : Δ.alp (Δ.pphi d) ∈ Δ.outer := by
      rcases Δ.alp_mem _ (Or.inl hp) with h | h
      · exact absurd h ha
      · exact h
    have h1 := Δ.lab_alp _ (Or.inl hp)
    rw [hlab _ ho, Δ.lab_inner _ hp] at h1
    have h2 := congrArg invL h1
    rw [invL_invL] at h2
    show ∃ s', Sy.nxt s' = Δ.cl d ∧ Sy.ltr s' = (x, false)
    exact ⟨Δ.cl (Δ.pphi d), hcl, h2.symm⟩

end Dgm

namespace TCert

variable {A : Type} {Sy : SideSys A} {x : A}

open Classical in
/-- The type of the initial vertex of an inner dart: `0` on the boundary. -/
noncomputable def ty (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) : ℕ :=
  if Δ.exits d ∨ Δ.K d = 0 then 0
  else (C.rd (wlist (Δ.K d) fun i => Δ.cl (Δ.sig^[i] d))).1

theorem ty_exits (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (h : Δ.exits d) : C.ty Δ d = 0 := by
  simp [ty, h]

theorem ty_eq (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (h1 : ¬ Δ.exits d) (h2 : Δ.K d ≠ 0) :
    C.ty Δ d = (C.rd (wlist (Δ.K d) fun i => Δ.cl (Δ.sig^[i] d))).1 := by
  simp [ty, h1, h2]

theorem ty_ne (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (h : C.ty Δ d ≠ 0) :
    ¬ Δ.exits d ∧ Δ.K d ≠ 0 := by
  unfold ty at h
  split_ifs at h with h'
  · exact absurd rfl h
  · exact ⟨fun a => h' (Or.inl a), fun a => h' (Or.inr a)⟩

/-- The offset of the distinguished edge from an inner dart. -/
noncomputable def soff (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) : ℕ :=
  (C.rd (wlist (Δ.K d) fun i => Δ.cl (Δ.sig^[i] d))).2

/-- The refined type of the initial vertex of an inner dart. -/
noncomputable def zt (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) : ℕ :=
  C.refine (C.ty Δ d) (C.ty Δ (Δ.alp (Δ.sig^[C.soff Δ d] d)))

theorem zt_zero (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (h : C.ty Δ d = 0) : C.zt Δ d = 0 := by
  unfold zt
  rw [h, C.refine_zero]

theorem ty_sig (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner)
    (ha : Δ.alp d ∈ Δ.inner) : C.ty Δ (Δ.sig d) = C.ty Δ d := by
  by_cases he : Δ.exits d
  · rw [C.ty_exits Δ d he, C.ty_exits Δ _ ((Δ.exits_sig d ha).mpr he)]
  · have he' : ¬ Δ.exits (Δ.sig d) := fun h => he ((Δ.exits_sig d ha).mp h)
    have hK := Δ.K_sig d hd he
    by_cases hK0 : Δ.K d = 0
    · simp [ty, hK, hK0]
    · obtain ⟨h1, h2⟩ := Δ.K_spec d hK0
      rw [C.ty_eq Δ d he hK0, C.ty_eq Δ _ he' (by rw [hK]; exact hK0), hK, Δ.walk_sig d _ h2]
      exact C.rd_rot (Δ.K d) (fun m => Δ.cl (Δ.sig^[m] d)) h1

theorem zt_sig (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner)
    (ha : Δ.alp d ∈ Δ.inner) : C.zt Δ (Δ.sig d) = C.zt Δ d := by
  have hty := C.ty_sig Δ d hd ha
  by_cases h0 : C.ty Δ d = 0
  · rw [C.zt_zero Δ d h0, C.zt_zero Δ _ (hty.trans h0)]
  · obtain ⟨he, hK0⟩ := C.ty_ne Δ d h0
    obtain ⟨h1, h2⟩ := Δ.K_spec d hK0
    have hK := Δ.K_sig d hd he
    have hrd : (C.rd (wlist (Δ.K d) fun i => Δ.cl (Δ.sig^[i] d))).1 ≠ 0 := by
      rw [← C.ty_eq Δ d he hK0]; exact h0
    by_cases hsp : ∃ w w', C.refine (C.ty Δ d) w ≠ C.refine (C.ty Δ d) w'
    · have hsp' : ∃ w w', C.refine (C.rd (wlist (Δ.K d) fun i => Δ.cl (Δ.sig^[i] d))).1 w ≠
          C.refine (C.rd (wlist (Δ.K d) fun i => Δ.cl (Δ.sig^[i] d))).1 w' := by
        rw [← C.ty_eq Δ d he hK0]; exact hsp
      obtain ⟨hlt, hoff⟩ := C.rd_off _ _ h1 hrd hsp'
      have hs : C.soff Δ (Δ.sig d) = (C.soff Δ d + Δ.K d - 1) % Δ.K d := by
        unfold soff
        rw [hK, Δ.walk_sig d _ h2]
        exact hoff
      have hdart : Δ.sig^[C.soff Δ (Δ.sig d)] (Δ.sig d) = Δ.sig^[C.soff Δ d] d := by
        rw [Δ.sig_comm, hs]
        exact iter_mod_pred Δ.sig d _ _ h2 hlt
      unfold zt
      rw [hdart, hty]
    · have hall : ∀ w w', C.refine (C.ty Δ d) w = C.refine (C.ty Δ d) w' := by
        intro w w'
        by_contra hne
        exact hsp ⟨w, w', hne⟩
      unfold zt
      rw [hty]
      exact hall _ _

theorem ty_alp (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner)
    (ha : Δ.alp d ∈ Δ.inner) : C.ty Δ (Δ.phi d) = C.ty Δ (Δ.alp d) := by
  have haa : Δ.alp (Δ.alp d) = d := Δ.alp_alp d (Or.inl hd)
  have h := C.ty_sig Δ (Δ.alp d) ha (by rw [haa]; exact hd)
  unfold Dgm.sig at h
  rwa [haa] at h

theorem zt_alp (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner)
    (ha : Δ.alp d ∈ Δ.inner) : C.zt Δ (Δ.phi d) = C.zt Δ (Δ.alp d) := by
  have haa : Δ.alp (Δ.alp d) = d := Δ.alp_alp d (Or.inl hd)
  have h := C.zt_sig Δ (Δ.alp d) ha (by rw [haa]; exact hd)
  unfold Dgm.sig at h
  rwa [haa] at h

/-- The weight of the corner at the initial vertex of an inner dart. -/
noncomputable def wt (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) : ℚ :=
  C.wtf (C.zt Δ d) (Δ.cl d) (Δ.ao d) (Δ.bo d)
    (C.see (C.ty Δ d) (C.zt Δ (Δ.pphi d))) (C.see (C.ty Δ d) (C.zt Δ (Δ.phi d)))

/-- The transfer across the edge of an inner dart. -/
noncomputable def tr (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) : ℚ :=
  trv C.U (Δ.cl d) (Δ.eo d) (C.zt Δ d) (C.zt Δ (Δ.phi d))

/-- The potential at the corner of an inner dart. -/
noncomputable def pd (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) : ℚ := C.h (Δ.ao d) (Δ.cl d)

/-- The potential at the beginning of a run of corners of a vertex on the boundary. -/
noncomputable def ps (C : TCert Sy x) (s : Sy.S) : ℚ := C.h none (Sy.nxt s)

theorem tr_alp (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner)
    (ha : Δ.alp d ∈ Δ.inner) : C.tr Δ (Δ.alp d) = -C.tr Δ d := by
  have h1 : Δ.eo d = some (Δ.cl (Δ.alp d)) := Δ.eo_inner d ha
  have haa : Δ.alp (Δ.alp d) = d := Δ.alp_alp d (Or.inl hd)
  have h2 : Δ.eo (Δ.alp d) = some (Δ.cl d) := by
    rw [Δ.eo_inner (Δ.alp d) (by rw [haa]; exact hd), haa]
  have h3 : C.zt Δ (Δ.phi (Δ.alp d)) = C.zt Δ d := C.zt_sig Δ d hd ha
  have h4 := C.zt_alp Δ d hd ha
  unfold tr
  rw [h1, h2, h3, h4]
  simp only [trv]
  ring

theorem tr_zero (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (ha : Δ.alp d ∉ Δ.inner) :
    C.tr Δ d = 0 := by
  unfold tr
  rw [Δ.eo_not_inner d ha]
  rfl

theorem wt_exits (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (he : Δ.exits d) :
    C.wt Δ d = C.wtf 0 (Δ.cl d) (Δ.ao d) (Δ.bo d) 0 0 := by
  unfold wt
  rw [C.zt_zero Δ d (C.ty_exits Δ d he), C.ty_exits Δ d he, C.see_zero, C.see_zero]

theorem pd_start (C : TCert Sy x) (Δ : Dgm Sy) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (o : ℕ) (ho : o ∈ Δ.outer) : C.pd Δ (Δ.sig o) ≤ C.ps (Δ.cl (Δ.alp o)) := by
  have ha := Δ.alp_outer_inner x hlab o ho
  have h1 : Δ.ao (Δ.sig o) = none := by
    unfold Dgm.ao Dgm.sig
    rw [Δ.pphi_phi _ ha]
    apply Δ.eo_not_inner
    rw [Δ.alp_alp o (Or.inr ho)]
    exact Δ.outer_inner o ho
  have h2 : Δ.cl (Δ.sig o) = Sy.nxt (Δ.cl (Δ.alp o)) := Δ.phi_cl _ ha
  unfold pd ps
  rw [h1, h2]

theorem pd_mid (C : TCert Sy x) (Δ : Dgm Sy) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (d : ℕ) (hd : d ∈ Δ.inner) (ha : Δ.alp d ∈ Δ.inner) (he : Δ.exits d) :
    C.pd Δ (Δ.sig d) ≤ C.pd Δ d + C.wt Δ d := by
  have haa : Δ.alp (Δ.alp d) = d := Δ.alp_alp d (Or.inl hd)
  have h1 : Δ.ao (Δ.sig d) = some (Δ.cl d) := by
    unfold Dgm.ao Dgm.sig
    rw [Δ.pphi_phi _ ha, Δ.eo_inner _ (by rw [haa]; exact hd), haa]
  have h2 : Δ.cl (Δ.sig d) = Sy.nxt (Δ.cl (Δ.alp d)) := Δ.phi_cl _ ha
  have h3 : Δ.bo d = some (Sy.nxt (Δ.cl (Δ.alp d))) := by
    unfold Dgm.bo
    rw [Δ.eo_inner d ha]
    rfl
  have hf := Δ.arc_facts d hd ha
  rw [C.wt_exits Δ d he, h3]
  unfold pd
  rw [h1, h2]
  exact C.run_mid _ _ _ hf.1 hf.2.1 (Δ.prevAdm x hlab d hd)

theorem pd_end (C : TCert Sy x) (Δ : Dgm Sy) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (d : ℕ) (hd : d ∈ Δ.inner) (ha : Δ.alp d ∈ Δ.outer) :
    C.S + C.ps (Δ.cl d) ≤ C.pd Δ d + C.wt Δ d := by
  have hn : Δ.alp d ∉ Δ.inner := Δ.outer_inner _ ha
  have h3 : Δ.bo d = none := by
    unfold Dgm.bo
    rw [Δ.eo_not_inner d hn]
    rfl
  have h1 := Δ.lab_alp d (Or.inl hd)
  rw [hlab _ ha, Δ.lab_inner d hd] at h1
  have h2 := congrArg invL h1
  rw [invL_invL] at h2
  rw [C.wt_exits Δ d (Δ.exits_of_outer d ha), h3]
  exact C.run_end _ _ h2.symm (Δ.prevAdm x hlab d hd)

end TCert

end Kourovka1118Diagram

end

-- Kourovka1118TypedMain.lean
section

/-!
The curvature count for a typed weight certificate: if `C : TCert Sy x`, then every reduced
diagram over `Sy` whose boundary word is a power of the letter `x` has `Dgm.chi ≤ 2`.
-/

namespace Kourovka1118Diagram

namespace TCert

variable {A : Type} {Sy : SideSys A} {x : A}

theorem orig_zt (C : TCert Sy x) (Δ : Dgm Sy) (e : ℕ) : C.orig (C.zt Δ e) = C.ty Δ e :=
  C.orig_refine _ _

/-- The inequality around a vertex which is not on the boundary, for a base dart whose walk is
one of the checked walks. -/
theorem vertex_core (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (k : ℕ)
    (hk1 : 1 ≤ k) (H : ∀ i, Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) (hk : Δ.sig^[k] d = d)
    (hmin : ∀ j, 1 ≤ j → j < k → Δ.sig^[j] d ≠ d)
    (hrep : C.wrep (wlist k fun i => Δ.cl (Δ.sig^[i] d))) :
    2 * C.S ≤ ∑ i ∈ Finset.range k, C.wt Δ (Δ.sig^[i] d) := by
  have hne : ¬ Δ.exits d := by
    rintro ⟨j, _, hj⟩
    exact Δ.outer_inner _ hj (H j)
  have hK : Δ.K d = k := Δ.K_eq d k hk1 hk hmin
  have hK0 : Δ.K d ≠ 0 := by omega
  have hmem : ∀ i, Δ.sig^[i] d ∈ Δ.inner := fun i => (Δ.stay_mem d hd hne i).1
  have hinv : ∀ i, C.ty Δ (Δ.sig^[i] d) = C.ty Δ d ∧ C.zt Δ (Δ.sig^[i] d) = C.zt Δ d := by
    intro i
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(C.ty_sig Δ _ (hmem i) (H i)).trans ih.1, (C.zt_sig Δ _ (hmem i) (H i)).trans ih.2⟩
  have hterm : ∀ i, i < k → C.wt Δ (Δ.sig^[i] d) =
      C.wtf (C.zt Δ d) (Δ.cl (Δ.sig^[i] d)) (some (Δ.cl (Δ.sig^[(i + k - 1) % k] d)))
        (some (Δ.cl (Δ.sig^[(i + 1) % k] d)))
        (C.see (C.ty Δ d) (C.zt Δ (Δ.alp (Δ.sig^[(i + k - 1) % k] d))))
        (C.see (C.ty Δ d) (C.zt Δ (Δ.alp (Δ.sig^[i] d)))) := by
    intro i hi
    have hdi := hmem i
    have hai := H i
    have hpm := Δ.pphi_mem _ hdi
    have hps : Δ.alp (Δ.pphi (Δ.sig^[i] d)) = Δ.sig^[(i + k - 1) % k] d := by
      refine Δ.sig_inj _ _ (Δ.alp_mem _ (Or.inl hpm)) (Or.inl (hmem _)) ?_ (H _) ?_
      · rw [Δ.alp_alp _ (Or.inl hpm)]; exact hpm
      · rw [iter_mod_pred Δ.sig d k i hk hi]
        show Δ.phi (Δ.alp (Δ.alp (Δ.pphi (Δ.sig^[i] d)))) = Δ.sig^[i] d
        rw [Δ.alp_alp _ (Or.inl hpm), Δ.phi_pphi _ hdi]
    have hao : Δ.ao (Δ.sig^[i] d) = some (Δ.cl (Δ.sig^[(i + k - 1) % k] d)) := by
      unfold Dgm.ao
      rw [Δ.eo_inner _ (by rw [hps]; exact hmem _), hps]
    have hbo : Δ.bo (Δ.sig^[i] d) = some (Δ.cl (Δ.sig^[(i + 1) % k] d)) := by
      unfold Dgm.bo
      rw [Δ.eo_inner _ hai, iter_mod_succ Δ.sig d k i hk hi]
      show some (Sy.nxt (Δ.cl (Δ.alp (Δ.sig^[i] d)))) =
        some (Δ.cl (Δ.phi (Δ.alp (Δ.sig^[i] d))))
      rw [Δ.phi_cl _ hai]
    have hzp : C.zt Δ (Δ.pphi (Δ.sig^[i] d)) =
        C.zt Δ (Δ.alp (Δ.sig^[(i + k - 1) % k] d)) := by
      rw [← hps, Δ.alp_alp _ (Or.inl hpm)]
    have hzn : C.zt Δ (Δ.phi (Δ.sig^[i] d)) = C.zt Δ (Δ.alp (Δ.sig^[i] d)) :=
      C.zt_alp Δ _ hdi hai
    unfold wt
    rw [(hinv i).1, (hinv i).2, hao, hbo, hzp, hzn]
  have hty : C.ty Δ d = (C.rd (wlist k fun i => Δ.cl (Δ.sig^[i] d))).1 := by
    rw [C.ty_eq Δ d hne hK0, hK]
  by_cases h0 : C.ty Δ d = 0
  · have hrd0 : (C.rd (wlist k fun i => Δ.cl (Δ.sig^[i] d))).1 = 0 := by
      rw [← hty]; exact h0
    have hz0 : C.zt Δ d = 0 := C.zt_zero Δ d h0
    have hadm : ∀ i, i < k → PrevAdm Sy x (some ((fun i => Δ.cl (Δ.sig^[i] d)) i))
        ((fun i => Δ.cl (Δ.sig^[i] d)) ((i + 1) % k)) := by
      intro i hi
      have hf := Δ.arc_facts _ (hmem i) (H i)
      show ∃ t, Sy.ltr t = invL (Sy.ltr (Δ.cl (Δ.sig^[i] d))) ∧
        t ≠ Sy.mir (Δ.cl (Δ.sig^[i] d)) ∧ Δ.cl (Δ.sig^[(i + 1) % k] d) = Sy.nxt t
      refine ⟨_, hf.1, hf.2.1, ?_⟩
      rw [iter_mod_succ Δ.sig d k i hk hi]
      exact hf.2.2.symm
    calc 2 * C.S ≤ _ := C.vgen k (fun i => Δ.cl (Δ.sig^[i] d)) hk1 hrep hrd0 hadm
      _ = _ := Finset.sum_congr rfl (fun i hi => by
        rw [hterm i (Finset.mem_range.mp hi), hz0, h0, C.see_zero, C.see_zero])
  · have hrd : (C.rd (wlist k fun i => Δ.cl (Δ.sig^[i] d))).1 ≠ 0 := by
      rw [← hty]; exact h0
    have hso : C.soff Δ d = (C.rd (wlist k fun i => Δ.cl (Δ.sig^[i] d))).2 := by
      unfold soff
      rw [hK]
    have hz : C.zt Δ d = C.refine (C.rd (wlist k fun i => Δ.cl (Δ.sig^[i] d))).1
        (C.orig (C.zt Δ (Δ.alp
          (Δ.sig^[(C.rd (wlist k fun i => Δ.cl (Δ.sig^[i] d))).2] d)))) := by
      rw [C.orig_zt, ← hty, ← hso]
      rfl
    have hadm : ∀ i, i < k → NbrAdm Sy C.rd C.refine ((fun i => Δ.cl (Δ.sig^[i] d)) i)
        ((fun i => Δ.cl (Δ.sig^[i] d)) ((i + 1) % k))
        ((fun i => C.zt Δ (Δ.alp (Δ.sig^[i] d))) i) := by
      intro i hi
      refine ⟨C.ty Δ (Δ.alp (Δ.sig^[i] d)),
        C.ty Δ (Δ.alp (Δ.sig^[C.soff Δ (Δ.alp (Δ.sig^[i] d))] (Δ.alp (Δ.sig^[i] d)))), rfl, ?_⟩
      by_cases hu : C.ty Δ (Δ.alp (Δ.sig^[i] d)) = 0
      · left; exact hu
      · right
        obtain ⟨hne', hK0'⟩ := C.ty_ne Δ _ hu
        obtain ⟨h1', h2'⟩ := Δ.K_spec _ hK0'
        refine ⟨Δ.K (Δ.alp (Δ.sig^[i] d)), fun m => Δ.cl (Δ.sig^[m] (Δ.alp (Δ.sig^[i] d))), h1',
          (C.ty_eq Δ _ hne' hK0').symm, ?_, ?_⟩
        · show Sy.nxt (Δ.cl (Δ.alp (Δ.sig^[i] d))) = Δ.cl (Δ.sig^[(i + 1) % k] d)
          rw [iter_mod_succ Δ.sig d k i hk hi]
          exact (Δ.phi_cl _ (H i)).symm
        · have hse : Δ.sig (Δ.alp (Δ.sig^[i] d)) = Δ.phi (Δ.sig^[i] d) := by
            show Δ.phi (Δ.alp (Δ.alp (Δ.sig^[i] d))) = Δ.phi (Δ.sig^[i] d)
            rw [Δ.alp_alp _ (Or.inl (hmem i))]
          have h1m : Δ.sig^[1 % Δ.K (Δ.alp (Δ.sig^[i] d))] (Δ.alp (Δ.sig^[i] d)) =
              Δ.sig (Δ.alp (Δ.sig^[i] d)) :=
            iter_mod_succ Δ.sig (Δ.alp (Δ.sig^[i] d)) _ 0 h2' (by omega)
          show Δ.cl (Δ.sig^[1 % Δ.K (Δ.alp (Δ.sig^[i] d))] (Δ.alp (Δ.sig^[i] d))) =
            Sy.nxt (Δ.cl (Δ.sig^[i] d))
          rw [h1m, hse, Δ.phi_cl _ (hmem i)]
    calc 2 * C.S ≤ _ := C.vert k (fun i => Δ.cl (Δ.sig^[i] d))
          (fun i => C.zt Δ (Δ.alp (Δ.sig^[i] d))) hk1 hrep hrd hadm
      _ = _ := Finset.sum_congr rfl (fun i hi => by
        rw [hterm i (Finset.mem_range.mp hi), hz, hty])

/-- The inequality around a vertex which is not on the boundary. -/
theorem vertex_ge (C : TCert Sy x) (Δ : Dgm Sy) (d : ℕ) (hd : d ∈ Δ.inner) (k : ℕ) (hk1 : 1 ≤ k)
    (H : ∀ i, Δ.alp (Δ.sig^[i] d) ∈ Δ.inner) (hk : Δ.sig^[k] d = d)
    (hmin : ∀ j, 1 ≤ j → j < k → Δ.sig^[j] d ≠ d) :
    2 * C.S ≤ ∑ i ∈ Finset.range k, C.wt Δ (Δ.sig^[i] d) := by
  have hne : ¬ Δ.exits d := by
    rintro ⟨j, _, hj⟩
    exact Δ.outer_inner _ hj (H j)
  obtain ⟨j, hjk, hj⟩ := C.wrep_rot k (fun i => Δ.cl (Δ.sig^[i] d)) hk1
  have hadd : ∀ i, Δ.sig^[i] (Δ.sig^[j] d) = Δ.sig^[i + j] d := fun i =>
    (Function.iterate_add_apply Δ.sig i j d).symm
  have hk' : Δ.sig^[k] (Δ.sig^[j] d) = Δ.sig^[j] d := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hk]
  have hmin' : ∀ m, 1 ≤ m → m < k → Δ.sig^[m] (Δ.sig^[j] d) ≠ Δ.sig^[j] d := by
    intro m hm1 hmk hm
    apply hmin m hm1 hmk
    have h1 : Δ.sig^[k - j] (Δ.sig^[m] (Δ.sig^[j] d)) = Δ.sig^[m] d := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show k - j + m + j = m + k by omega, Function.iterate_add_apply, hk]
    have h2 : Δ.sig^[k - j] (Δ.sig^[j] d) = d := by
      rw [← Function.iterate_add_apply, show k - j + j = k by omega, hk]
    rw [← h1, hm, h2]
  have hrep : C.wrep (wlist k fun i => Δ.cl (Δ.sig^[i] (Δ.sig^[j] d))) := by
    have hw : wlist k (fun i => Δ.cl (Δ.sig^[i] (Δ.sig^[j] d))) =
        wlist k (fun i => (fun i => Δ.cl (Δ.sig^[i] d)) ((i + j) % k)) := by
      apply wlist_congr
      intro i _
      show Δ.cl (Δ.sig^[i] (Δ.sig^[j] d)) = Δ.cl (Δ.sig^[(i + j) % k] d)
      rw [hadd i, iter_mod Δ.sig d k (i + j) hk]
    rw [hw]
    exact hj
  have hcore := C.vertex_core Δ (Δ.sig^[j] d) (Δ.stay_mem d hd hne j).1 k hk1
    (fun i => by rw [hadd i]; exact H (i + j)) hk' hmin' hrep
  rw [sum_iter_shift Δ.sig (C.wt Δ) k d hk j] at hcore
  exact hcore

/-- The local data at the corner of an inner dart are admissible. -/
theorem faceAdm (C : TCert Sy x) (Δ : Dgm Sy) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (d : ℕ) (hd : d ∈ Δ.inner) :
    FaceAdm Sy x C.rd C.refine (Δ.cl d) (Δ.eo (Δ.pphi d)) (Δ.eo d)
      (C.ty Δ (Δ.pphi d)) (C.ty Δ d) (C.ty Δ (Δ.phi d)) (C.zt Δ d) := by
  have hp := Δ.pphi_mem d hd
  have hphi := Δ.phi_pphi d hd
  have hout : ∀ e, e ∈ Δ.inner → Δ.alp e ∉ Δ.inner → Δ.alp e ∈ Δ.outer := by
    intro e he ha
    rcases Δ.alp_mem _ (Or.inl he) with h | h
    · exact absurd h ha
    · exact h
  have hs : Δ.sig (Δ.alp (Δ.pphi d)) = d := by
    show Δ.phi (Δ.alp (Δ.alp (Δ.pphi d))) = d
    rw [Δ.alp_alp _ (Or.inl hp), hphi]
  have hprevexit : Δ.alp (Δ.pphi d) ∉ Δ.inner → Δ.exits d := by
    intro ha
    have h3 := Δ.exits_sig_outer _ (hout _ hp ha) (by rw [Δ.alp_alp _ (Or.inl hp)]; exact hp)
    rwa [hs] at h3
  refine ⟨?_, ?_, fun h => C.zt_zero Δ d h, ?_⟩
  · by_cases ha : Δ.alp d ∈ Δ.inner
    · rw [Δ.eo_inner d ha]
      have hf := Δ.arc_facts d hd ha
      exact ⟨hf.1, hf.2.1⟩
    · rw [Δ.eo_not_inner d ha]
      have h1 := Δ.lab_alp d (Or.inl hd)
      rw [hlab _ (hout d hd ha), Δ.lab_inner d hd] at h1
      have h2 := congrArg invL h1
      rw [invL_invL] at h2
      exact h2.symm
  · rintro (h | h)
    · apply C.ty_exits
      by_cases ha : Δ.alp d ∈ Δ.inner
      · rw [Δ.eo_inner d ha] at h
        exact absurd h (by simp)
      · exact Δ.exits_of_outer d (hout d hd ha)
    · apply C.ty_exits
      by_cases ha : Δ.alp (Δ.pphi d) ∈ Δ.inner
      · rw [Δ.eo_inner _ ha] at h
        exact absurd h (by simp)
      · exact hprevexit ha
  · intro h0
    obtain ⟨hne, hK0⟩ := C.ty_ne Δ d h0
    obtain ⟨h1, h2⟩ := Δ.K_spec d hK0
    have H := Δ.stay_of_not_exits d hd hne
    have hmem := fun i => (Δ.stay_mem d hd hne i).1
    have ha : Δ.alp d ∈ Δ.inner := H 0
    have hap : Δ.alp (Δ.pphi d) ∈ Δ.inner := by
      by_contra hcon
      exact hne (hprevexit hcon)
    obtain ⟨m, hm⟩ : ∃ m, Δ.K d = m + 1 := ⟨Δ.K d - 1, by omega⟩
    have hm' : Δ.K d - 1 = m := by omega
    have h2' : Δ.sig (Δ.sig^[m] d) = d := by
      have h3 := h2
      rw [hm, Function.iterate_succ_apply'] at h3
      exact h3
    have hps : Δ.alp (Δ.pphi d) = Δ.sig^[m] d := by
      refine Δ.sig_inj _ _ (Or.inl hap) (Or.inl (hmem _)) ?_ (H _) ?_
      · rw [Δ.alp_alp _ (Or.inl hp)]; exact hp
      · rw [hs, h2']
    refine ⟨Δ.K d, fun j => Δ.cl (Δ.sig^[j] d), h1, (C.ty_eq Δ d hne hK0).symm, rfl, ?_, ?_,
      ⟨_, rfl⟩, ?_, ?_⟩
    · show some (Δ.cl (Δ.sig^[Δ.K d - 1] d)) = Δ.eo (Δ.pphi d)
      rw [Δ.eo_inner _ hap, hps, hm']
    · have h1m : Δ.sig^[1 % Δ.K d] d = Δ.sig d := iter_mod_succ Δ.sig d _ 0 h2 (by omega)
      show some (Δ.cl (Δ.sig^[1 % Δ.K d] d)) = (Δ.eo d).map Sy.nxt
      rw [h1m, Δ.eo_inner d ha]
      show some (Δ.cl (Δ.phi (Δ.alp d))) = some (Sy.nxt (Δ.cl (Δ.alp d)))
      rw [Δ.phi_cl _ ha]
    · intro hs0
      have hso : C.soff Δ d = 0 := hs0
      show C.refine (C.ty Δ d) (C.ty Δ (Δ.alp (Δ.sig^[C.soff Δ d] d))) =
        C.refine (C.ty Δ d) (C.ty Δ (Δ.phi d))
      rw [hso, C.ty_alp Δ d hd ha]
      rfl
    · intro hs1
      have hso : C.soff Δ d = m := by
        have h4 : C.soff Δ d + 1 = Δ.K d := hs1
        omega
      show C.refine (C.ty Δ d) (C.ty Δ (Δ.alp (Δ.sig^[C.soff Δ d] d))) =
        C.refine (C.ty Δ d) (C.ty Δ (Δ.pphi d))
      rw [hso, ← hps, Δ.alp_alp _ (Or.inl hp)]

/-- The inequality around an inner face, read from a side at which it is checked. -/
theorem face_core (C : TCert Sy x) (Δ : Dgm Sy) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (d : ℕ) (hd : d ∈ Δ.inner) (hrep : C.rep (Δ.cl d)) :
    ∑ i ∈ Finset.range (Sy.per (Δ.cl d)), (C.wt Δ (Δ.phi^[i] d) - C.tr Δ (Δ.phi^[i] d)) ≤
      C.S * ((Sy.per (Δ.cl d) : ℚ) - 2) := by
  have hface := C.face (Δ.cl d) (fun i => Δ.eo (Δ.phi^[i] d)) (fun i => C.ty Δ (Δ.phi^[i] d))
    (fun i => C.zt Δ (Δ.phi^[i] d))
  obtain ⟨n, hn⟩ : ∃ n, Sy.per (Δ.cl d) = n := ⟨_, rfl⟩
  have hper : Δ.phi^[n] d = d := by rw [← hn]; exact Δ.phi_per d hd
  have hn2 : 2 ≤ n := by rw [← hn]; exact Sy.two_le_per _
  rw [hn] at hface ⊢
  have hmem : ∀ i, Δ.phi^[i] d ∈ Δ.inner := fun i => Δ.phi_iter_mem d hd i
  have hcl : ∀ i, Δ.cl (Δ.phi^[i] d) = Sy.nxt^[i] (Δ.cl d) := fun i => Δ.phi_iter_cl d hd i
  have hnext : ∀ i, i < n → Δ.phi (Δ.phi^[i] d) = Δ.phi^[(i + 1) % n] d := fun i hi =>
    (iter_mod_succ Δ.phi d n i hper hi).symm
  have hprev : ∀ i, i < n → Δ.pphi (Δ.phi^[i] d) = Δ.phi^[(i + n - 1) % n] d := by
    intro i hi
    apply Δ.phi_inj _ _ (Δ.pphi_mem _ (hmem i)) (hmem _)
    rw [Δ.phi_pphi _ (hmem i), iter_mod_pred Δ.phi d n i hper hi]
  have hadm : ∀ i, i < n → FaceAdm Sy x C.rd C.refine (Sy.nxt^[i] (Δ.cl d))
      ((fun i => Δ.eo (Δ.phi^[i] d)) ((i + n - 1) % n)) ((fun i => Δ.eo (Δ.phi^[i] d)) i)
      ((fun i => C.ty Δ (Δ.phi^[i] d)) ((i + n - 1) % n)) ((fun i => C.ty Δ (Δ.phi^[i] d)) i)
      ((fun i => C.ty Δ (Δ.phi^[i] d)) ((i + 1) % n)) ((fun i => C.zt Δ (Δ.phi^[i] d)) i) := by
    intro i hi
    show FaceAdm Sy x C.rd C.refine (Sy.nxt^[i] (Δ.cl d))
      (Δ.eo (Δ.phi^[(i + n - 1) % n] d)) (Δ.eo (Δ.phi^[i] d))
      (C.ty Δ (Δ.phi^[(i + n - 1) % n] d)) (C.ty Δ (Δ.phi^[i] d))
      (C.ty Δ (Δ.phi^[(i + 1) % n] d)) (C.zt Δ (Δ.phi^[i] d))
    rw [← hcl i, ← hprev i hi, ← hnext i hi]
    exact C.faceAdm Δ hlab (Δ.phi^[i] d) (hmem i)
  refine le_trans (le_of_eq ?_) (hface hrep hadm)
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  unfold wt tr Dgm.ao Dgm.bo
  rw [hcl i, hprev i hi', hnext i hi']

/-- The inequality around an inner face. -/
theorem face_le (C : TCert Sy x) (Δ : Dgm Sy) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true))
    (d : ℕ) (hd : d ∈ Δ.inner) :
    ∑ i ∈ Finset.range (Sy.per (Δ.cl d)), (C.wt Δ (Δ.phi^[i] d) - C.tr Δ (Δ.phi^[i] d)) ≤
      C.S * ((Sy.per (Δ.cl d) : ℚ) - 2) := by
  obtain ⟨j, hj⟩ := C.rep_orbit (Δ.cl d)
  have hrep : C.rep (Δ.cl (Δ.phi^[j] d)) := by
    rw [Δ.phi_iter_cl d hd j]
    exact hj
  have h := C.face_core Δ hlab (Δ.phi^[j] d) (Δ.phi_iter_mem d hd j) hrep
  rw [Δ.phi_iter_per d hd j] at h
  have hs := sum_iter_shift Δ.phi (fun e => C.wt Δ e - C.tr Δ e) (Sy.per (Δ.cl d)) d
    (Δ.phi_per d hd) j
  calc ∑ i ∈ Finset.range (Sy.per (Δ.cl d)), (C.wt Δ (Δ.phi^[i] d) - C.tr Δ (Δ.phi^[i] d))
      = ∑ i ∈ Finset.range (Sy.per (Δ.cl d)),
          (C.wt Δ (Δ.phi^[i] (Δ.phi^[j] d)) - C.tr Δ (Δ.phi^[i] (Δ.phi^[j] d))) := hs.symm
    _ ≤ _ := h

/-- A typed weight certificate bounds the Euler characteristic of every reduced diagram whose
boundary word is a power of `x`. -/
theorem chi_le (C : TCert Sy x) (Δ : Dgm Sy) (hlab : ∀ d ∈ Δ.outer, Δ.lab d = (x, true)) :
    Δ.chi ≤ 2 :=
  Δ.weights_chi x hlab C.S C.S_pos (C.wt Δ) (C.tr Δ) (C.pd Δ) C.ps
    (fun d hd => C.face_le Δ hlab d hd)
    (fun d hd ha => C.tr_alp Δ d hd ha)
    (fun d _ ha => C.tr_zero Δ d ha)
    (fun d hd k hk1 H hk hmin => C.vertex_ge Δ d hd k hk1 H hk hmin)
    (fun o ho => C.pd_start Δ hlab o ho)
    (fun d hd ha he => C.pd_mid Δ hlab d hd ha he)
    (fun d hd ha => C.pd_end Δ hlab d hd ha)

end TCert

end Kourovka1118Diagram

end

-- Kourovka1118G23.lean
section

/-!
The case `G(2, 3)` of Kourovka 11.18, reduced to a typed weight certificate: a term of
`TCert q6Sys 0` (a typed weight certificate for the six-relator presentation of `G(2, 3)` and
boundary words which are powers of the generator `x`) proves that `G(2, 3)` is infinite.
-/

namespace Kourovka1118Q6

open Kourovka1118Diagram Kourovka1118Finite

/-- A typed weight certificate for the six-relator presentation and the letter `x` proves that
`G(2, 3)` is infinite. -/
theorem infinite_of_tcert (C : TCert q6Sys (0 : Fin 6)) :
    Infinite (PresentedGroup (rels 2 3)) :=
  infinite_of_chi (fun Δ hΔ => C.chi_le Δ hΔ)

end Kourovka1118Q6

end

