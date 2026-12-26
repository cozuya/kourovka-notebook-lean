module
public import Mathlib

/-
Kourovka Notebook 17.87: a finitely generated group of intermediate growth whose Schur
multiplier is trivial. The main theorem has no hypotheses; everything is proved here from
Mathlib.

The growth of the first Grigorchuk group is estimated in the sections Contraction and
TreeGrowth. The upper bound is Grigorchuk's contraction argument, with the weights 3, 3, 4, 5
for the letters a, d, c, b: the two halves of a word weigh at most 5/6 of the word, up to a
constant. The lower bound comes from lifting a pair of words through the two halves, which gives
v(n)² ≤ 64 v(6n + 2). Bartholdi's sharper estimates are not needed.

The Schur multiplier of H is Mathlib's group homology H₂(H; ℤ) with trivial coefficients,
`groupHomology (Rep.trivial ℤ H ℤ) 2`, computed from the inhomogeneous chains of H. It is not
defined through Hopf's formula, and Hopf's formula is not used.
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

noncomputable section

namespace Grig

/- Subexponential growth from a contraction. `Reach a κ ω n g` says that g is a product of
   letters of total weight at most n, where the letter a weighs 3 and κ i weighs ω i. -/
section Contraction

variable {G ι : Type} [Group G]

inductive Reach (a : G) (κ : ι → G) (ω : ι → ℕ) : ℕ → G → Prop
  | one (n : ℕ) : Reach a κ ω n 1
  | swap {n : ℕ} {g : G} : Reach a κ ω n g → Reach a κ ω (n + 3) (a * g)
  | letter {n : ℕ} {g : G} (i : ι) : Reach a κ ω n g → Reach a κ ω (n + ω i) (κ i * g)

variable {a : G} {κ : ι → G} {ω : ι → ℕ}

theorem Reach.mono {m n : ℕ} {g : G} (h : Reach a κ ω m g) (hmn : m ≤ n) : Reach a κ ω n g := by
  induction h generalizing n with
  | one => exact .one n
  | @swap m g _ ih =>
    have h := (ih (show m ≤ n - 3 by omega)).swap
    rwa [Nat.sub_add_cancel (by omega)] at h
  | @letter m g i _ ih =>
    have h := (ih (show m ≤ n - ω i by omega)).letter i
    rwa [Nat.sub_add_cancel (by omega)] at h

theorem Reach.mul {m n : ℕ} {g h : G} (hg : Reach a κ ω m g) (hh : Reach a κ ω n h) :
    Reach a κ ω (m + n) (g * h) := by
  induction hg with
  | one m => rw [one_mul]; exact hh.mono (by omega)
  | @swap m g _ ih =>
    rw [mul_assoc, show m + 3 + n = m + n + 3 by omega]
    exact ih.swap
  | @letter m g i _ ih =>
    rw [mul_assoc, show m + ω i + n = m + n + ω i by omega]
    exact ih.letter i

/-- Letters that can be merged without increasing the weight; e stands for the identity. -/
structure Merging (κ : ι → G) (ω : ι → ℕ) (e : ι) : Prop where
  one : κ e = 1
  weight : ω e = 0
  mul : ∀ i j, ∃ k, κ k = κ i * κ j ∧ ω k ≤ ω i + ω j

/-- Every product can be written as κ y · (a κ x₁) ⋯ (a κ xₖ) without increasing the weight. -/
theorem Reach.blocks {e : ι} (hm : Merging κ ω e) {n : ℕ} {g : G} (h : Reach a κ ω n g) :
    ∃ (y : ι) (xs : List ι), g = κ y * (xs.map (fun x => a * κ x)).prod ∧
      ω y + (xs.map (fun x => 3 + ω x)).sum ≤ n := by
  induction h with
  | one n => exact ⟨e, [], by simp [hm.one], by simp [hm.weight]⟩
  | swap _ ih =>
    obtain ⟨y, xs, rfl, hw⟩ := ih
    refine ⟨e, y :: xs, ?_, ?_⟩
    · rw [hm.one, one_mul, List.map_cons, List.prod_cons, mul_assoc]
    · rw [hm.weight, List.map_cons, List.sum_cons]; omega
  | letter i _ ih =>
    obtain ⟨y, xs, rfl, hw⟩ := ih
    obtain ⟨k, hk, hkw⟩ := hm.mul i y
    exact ⟨k, xs, by rw [hk, mul_assoc], by omega⟩

/-- How an element acts on the two halves of a binary tree: `Dec g σ u v` says that g exchanges
the halves when σ is true, and acts as u on the first half and as v on the second. -/
structure SelfSimilar (a : G) (κ : ι → G) (ω : ι → ℕ) where
  Dec : G → Bool → G → G → Prop
  s₀ : ι → G
  s₁ : ι → G
  m₀ : ι → ℕ
  m₁ : ι → ℕ
  one : Dec 1 false 1 1
  swap : ∀ {g σ u v}, Dec g σ u v → Dec (a * g) (!σ) u v
  letter : ∀ (i : ι) {g σ u v}, Dec g σ u v →
    Dec (κ i * g) σ (cond σ (s₁ i) (s₀ i) * u) (cond σ (s₀ i) (s₁ i) * v)
  inj : ∀ {g h σ u v}, Dec g σ u v → Dec h σ u v → g = h
  reach₀ : ∀ i, Reach a κ ω (m₀ i) (s₀ i)
  reach₁ : ∀ i, Reach a κ ω (m₁ i) (s₁ i)
  weight : ∀ i, 6 * (m₀ i + m₁ i) ≤ 5 * (3 + ω i)

theorem SelfSimilar.letter_reach (D : SelfSimilar a κ ω) (i : ι) {g u v : G} {σ : Bool}
    {k l : ℕ} (h : D.Dec g σ u v) (hu : Reach a κ ω k u) (hv : Reach a κ ω l v) :
    ∃ u' v' k' l', D.Dec (κ i * g) σ u' v' ∧ Reach a κ ω k' u' ∧ Reach a κ ω l' v' ∧
      6 * (k' + l') ≤ 6 * (k + l) + 5 * (3 + ω i) := by
  have hw := D.weight i
  cases σ with
  | false =>
    exact ⟨_, _, _, _, D.letter i h, (D.reach₀ i).mul hu, (D.reach₁ i).mul hv, by omega⟩
  | true =>
    exact ⟨_, _, _, _, D.letter i h, (D.reach₁ i).mul hu, (D.reach₀ i).mul hv, by omega⟩

theorem SelfSimilar.contract (D : SelfSimilar a κ ω) {e : ι} (hm : Merging κ ω e)
    {n : ℕ} {g : G} (h : Reach a κ ω n g) :
    ∃ σ u v, D.Dec g σ u v ∧ ∃ k ≤ 5 * (n + 3) / 6,
      Reach a κ ω k u ∧ Reach a κ ω (5 * (n + 3) / 6 - k) v := by
  obtain ⟨y, xs, rfl, hw⟩ := h.blocks hm
  have hxs : ∀ xs : List ι, ∃ σ u v k l, D.Dec (xs.map (fun x => a * κ x)).prod σ u v ∧
      Reach a κ ω k u ∧ Reach a κ ω l v ∧
      6 * (k + l) ≤ 5 * (xs.map (fun x => 3 + ω x)).sum := by
    intro xs
    induction xs with
    | nil => exact ⟨false, 1, 1, 0, 0, D.one, .one _, .one _, by simp⟩
    | cons x xs ih =>
      obtain ⟨σ, u, v, k, l, hd, hu, hv, hkl⟩ := ih
      obtain ⟨u', v', k', l', hd', hu', hv', hkl'⟩ := D.letter_reach x hd hu hv
      refine ⟨!σ, u', v', k', l', ?_, hu', hv', ?_⟩
      · rw [List.map_cons, List.prod_cons, mul_assoc]
        exact D.swap hd'
      · rw [List.map_cons, List.sum_cons]; omega
  obtain ⟨σ, u, v, k, l, hd, hu, hv, hkl⟩ := hxs xs
  obtain ⟨u', v', k', l', hd', hu', hv', hkl'⟩ := D.letter_reach y hd hu hv
  exact ⟨σ, u', v', hd', k', by omega, hu', hv'.mono (by omega)⟩

variable (a κ ω) in
def reached (n : ℕ) : Set G := {g | Reach a κ ω n g}

theorem reached_sub_pow {e : ι} (hm : Merging κ ω e) (n : ℕ) :
    reached a κ ω n ⊆ (insert 1 (Set.range κ ∪ Set.range (fun i => a * κ i))) ^ (n + 1) := by
  intro g hg
  obtain ⟨y, xs, rfl, hw⟩ := Reach.blocks hm hg
  have h1 : (1 : G) ∈ insert 1 (Set.range κ ∪ Set.range (fun i => a * κ i)) :=
    Set.mem_insert _ _
  have hlen : ∀ xs : List ι, xs.length ≤ (xs.map (fun x => 3 + ω x)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => rw [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hp : ∀ xs : List ι, (xs.map (fun x => a * κ x)).prod ∈
      (insert 1 (Set.range κ ∪ Set.range (fun i => a * κ i))) ^ xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact Set.mul_mem_mul (Or.inr (Or.inr ⟨x, rfl⟩)) ih
  rw [pow_succ']
  refine Set.mul_mem_mul (Or.inr (Or.inl ⟨y, rfl⟩)) ?_
  exact Set.pow_subset_pow_right h1 (by have := hlen xs; omega) (hp xs)

theorem finite_set_pow {T : Set G} (hT : T.Finite) (n : ℕ) : (T ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ n ih => rw [pow_succ]; exact ih.mul hT

theorem ncard_set_pow_le (T : Set G) (n : ℕ) : (T ^ n).ncard ≤ T.ncard ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (Set.ncard_singleton (1 : G)).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    simp only [← Nat.card_coe_set_eq]
    exact Set.natCard_mul_le

theorem reached_finite [Finite ι] {e : ι} (hm : Merging κ ω e) (n : ℕ) :
    (reached a κ ω n).Finite :=
  (finite_set_pow (((Set.finite_range κ).union (Set.finite_range _)).insert 1) (n + 1)).subset
    (reached_sub_pow hm n)

theorem reached_exp [Finite ι] {e : ι} (hm : Merging κ ω e) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ n, ((reached a κ ω n).ncard : ℝ) ≤ c ^ (n + 1) := by
  let T : Set G := insert 1 (Set.range κ ∪ Set.range (fun i => a * κ i))
  have hT : T.Finite := ((Set.finite_range κ).union (Set.finite_range _)).insert 1
  refine ⟨T.ncard, ?_, fun n => ?_⟩
  · exact_mod_cast (Set.ncard_pos hT).mpr ⟨1, Set.mem_insert _ _⟩
  · have h1 := Set.ncard_le_ncard (reached_sub_pow (a := a) hm n) (finite_set_pow hT (n + 1))
    have h2 := ncard_set_pow_le T (n + 1)
    exact_mod_cast h1.trans h2

/-- Counting: an element is determined by the exchange and by its two halves. -/
theorem reached_rec [Finite ι] (D : SelfSimilar a κ ω) {e : ι} (hm : Merging κ ω e) (n : ℕ) :
    (reached a κ ω n).ncard ≤ 2 * ∑ k ∈ Finset.range (5 * (n + 3) / 6 + 1),
      (reached a κ ω k).ncard * (reached a κ ω (5 * (n + 3) / 6 - k)).ncard := by
  classical
  let M := 5 * (n + 3) / 6
  let R : ℕ → Finset G := fun k => (reached_finite (a := a) hm k).toFinset
  let U : Finset (Bool × (Σ _ : ℕ, G × G)) :=
    (Finset.univ : Finset Bool) ×ˢ ((Finset.range (M + 1)).sigma fun k => R k ×ˢ R (M - k))
  have hU : U.card = 2 * ∑ k ∈ Finset.range (M + 1),
      (reached a κ ω k).ncard * (reached a κ ω (M - k)).ncard := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_sigma]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [Finset.card_product, Set.ncard_eq_toFinset_card _ (reached_finite (a := a) hm k),
      Set.ncard_eq_toFinset_card _ (reached_finite (a := a) hm (M - k))]
  rw [← hU]
  have hc : ∀ g ∈ reached a κ ω n, ∃ z ∈ U, D.Dec g z.1 z.2.2.1 z.2.2.2 := by
    intro g hg
    obtain ⟨σ, u, v, hd, k, hk, hu, hv⟩ := D.contract hm hg
    refine ⟨(σ, ⟨k, (u, v)⟩), ?_, hd⟩
    simp only [U, R, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_sigma,
      Finset.mem_range, Set.Finite.mem_toFinset]
    exact ⟨Nat.lt_succ_of_le hk, hu, hv⟩
  choose! f hfU hf using hc
  rw [Set.ncard_eq_toFinset_card _ (reached_finite (a := a) hm n)]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro g hg
    exact hfU g (by simpa using hg)
  · intro g hg h hh e
    have hg' := hf g (by simpa using hg)
    have hh' := hf h (by simpa using hh)
    rw [e] at hg'
    exact D.inj hg' hh'

theorem rate_step {N : ℕ → ℕ}
    (hrec : ∀ n, N n ≤ 2 * ∑ k ∈ Finset.range (5 * (n + 3) / 6 + 1),
      N k * N (5 * (n + 3) / 6 - k)) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ n, (N n : ℝ) ≤ C * Real.exp (c * n)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n, (N n : ℝ) ≤ C' * Real.exp (11 / 12 * c * n) := by
  refine ⟨2 * (12 / c + 4) * C ^ 2 * Real.exp (5 / 2 * c), by positivity, fun n => ?_⟩
  let M := 5 * (n + 3) / 6
  have hM : (M : ℝ) ≤ 5 * (n + 3) / 6 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (Nat.div_mul_le_self (5 * (n + 3)) 6)
  have hsum : (N n : ℝ) ≤ 2 * ((M + 1) * (C ^ 2 * Real.exp (c * M))) := by
    have h1 : (N n : ℝ) ≤ 2 * ∑ k ∈ Finset.range (M + 1), (N k : ℝ) * N (M - k) := by
      exact_mod_cast hrec n
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have h2 : ∀ k ∈ Finset.range (M + 1), (N k : ℝ) * N (M - k) ≤ C ^ 2 * Real.exp (c * M) := by
      intro k hk
      have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc (N k : ℝ) * N (M - k) ≤
            (C * Real.exp (c * k)) * (C * Real.exp (c * (M - k : ℕ))) :=
              mul_le_mul (h k) (h _) (Nat.cast_nonneg _) (by positivity)
        _ = C ^ 2 * Real.exp (c * M) := by
          rw [Nat.cast_sub hk', show c * (M : ℝ) = c * k + c * (M - k) by ring, Real.exp_add]
          ring
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have h3 : (M : ℝ) + 1 ≤ (12 / c + 4) * Real.exp (c / 12 * n) := by
    have e1 : c / 12 * n ≤ Real.exp (c / 12 * n) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have e2 : 1 ≤ Real.exp (c / 12 * n) := Real.one_le_exp (by positivity)
    have e3 : (n : ℝ) = 12 / c * (c / 12 * n) := by field_simp
    have e4 : (n : ℝ) ≤ 12 / c * Real.exp (c / 12 * n) := by
      calc (n : ℝ) = 12 / c * (c / 12 * n) := e3
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)
    have e5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h4 : Real.exp (c * M) ≤ Real.exp (5 / 2 * c) * Real.exp (5 / 6 * c * n) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hM hc.le
    linarith
  calc (N n : ℝ) ≤ 2 * ((M + 1) * (C ^ 2 * Real.exp (c * M))) := hsum
    _ ≤ 2 * (((12 / c + 4) * Real.exp (c / 12 * n)) *
        (C ^ 2 * (Real.exp (5 / 2 * c) * Real.exp (5 / 6 * c * n)))) := by gcongr
    _ = 2 * (12 / c + 4) * C ^ 2 * Real.exp (5 / 2 * c) *
        (Real.exp (c / 12 * n) * Real.exp (5 / 6 * c * n)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem rate_zero {N : ℕ → ℕ}
    (hrec : ∀ n, N n ≤ 2 * ∑ k ∈ Finset.range (5 * (n + 3) / 6 + 1),
      N k * N (5 * (n + 3) / 6 - k)) {b : ℝ} (hb : 1 ≤ b) (h : ∀ n, (N n : ℝ) ≤ b ^ (n + 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ n, (N n : ℝ) ≤ C * Real.exp (ε * n) := by
  have hb0 : 0 < b := one_pos.trans_le hb
  let c := Real.log b + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (Real.log_nonneg hb) one_pos
  have hj : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n, (N n : ℝ) ≤ C * Real.exp ((11 / 12) ^ j * c * n) := by
    intro j
    induction j with
    | zero =>
      refine ⟨b, hb0, fun n => (h n).trans ?_⟩
      rw [pow_succ', pow_zero, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ hb0.le
      calc b ^ n = Real.exp (Real.log b * n) := by
            rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb0]
        _ ≤ _ := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg n))
    | succ j ih =>
      obtain ⟨C, hC, hn⟩ := ih
      obtain ⟨C', hC', hn'⟩ := rate_step hrec (by positivity) hC hn
      refine ⟨C', hC', fun n => (hn' n).trans (le_of_eq ?_)⟩
      congr 2
      ring
  have ht : Tendsto (fun j : ℕ => ((11 : ℝ) / 12) ^ j * c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (11 : ℝ) / 12)
      (by norm_num) (by norm_num)).mul_const c
  obtain ⟨j, hlt⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨C, hC, hn⟩ := hj j
  refine ⟨C, hC, fun n => (hn n).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg n))) hC.le

/-- A self-similar system of letters has subexponential growth. -/
theorem SelfSimilar.subexponential [Finite ι] (D : SelfSimilar a κ ω) {e : ι}
    (hm : Merging κ ω e) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ((reached a κ ω n).ncard : ℝ) ≤ C * Real.exp (ε * n) := by
  obtain ⟨b, hb, h⟩ := reached_exp (a := a) hm
  exact rate_zero (reached_rec D hm) hb h hε

end Contraction

end Grig

namespace Kourovka1787

abbrev TreePerm := Equiv.Perm (List Bool)

def flipHead : List Bool → List Bool
  | [] => []
  | x :: w => (!x) :: w

theorem flipHead_twice : Function.Involutive flipHead := by
  intro w
  cases w with
  | nil => rfl
  | cons x w => cases x <;> rfl

def branch : Fin 3 → List Bool → List Bool
  | _, [] => []
  | k, false :: w => false :: (if k = 2 then w else flipHead w)
  | k, true :: w => true :: branch (k + 1) w

theorem branch_twice (k : Fin 3) : Function.Involutive (branch k) := by
  intro w
  induction w generalizing k with
  | nil => rfl
  | cons x w ih =>
    cases x
    · by_cases h : k = 2
      · simp [branch, h]
      · simp [branch, h, flipHead_twice w]
    · simp [branch, ih]

def a : TreePerm := ⟨flipHead, flipHead, flipHead_twice, flipHead_twice⟩

def bcd (k : Fin 3) : TreePerm :=
  ⟨branch k, branch k, branch_twice k, branch_twice k⟩

def S : Set TreePerm := {a, bcd 0, bcd 1, bcd 2}

abbrev A5 := ↥(alternatingGroup (Fin 5))

def reindex (σ : A5) : MulAut (Fin 5 → TreePerm) where
  toFun f i := f (σ.val.symm i)
  invFun f i := f (σ.val i)
  left_inv f := by
    funext i
    exact congrArg f (σ.val.symm_apply_apply i)
  right_inv f := by
    funext i
    exact congrArg f (σ.val.apply_symm_apply i)
  map_mul' _ _ := rfl

def permAction : A5 →* MulAut (Fin 5 → TreePerm) where
  toFun := reindex
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev W := SemidirectProduct (Fin 5 → TreePerm) A5 permAction

def move (i j : Fin 5) (s : TreePerm) : W :=
  ⟨fun k => if k = i then s else if k = j then s⁻¹ else 1, 1⟩

def T : Set W := {w |
  (∃ σ : A5, σ ≠ 1 ∧ w = ⟨1, σ⟩) ∨
  (∃ i j : Fin 5, i ≠ j ∧ ∃ s ∈ S, w = move i j s)}

abbrev F := FreeGroup ↥T

def evaluation : F →* W := FreeGroup.lift (fun t : ↥T => t.val)

abbrev C := F ⧸ ⁅(⊤ : Subgroup F), evaluation.ker⁆

abbrev E := ↥(commutator C)

def generates {H : Type} [Group H] (X : Set H) : Prop :=
  X.Finite ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧ Subgroup.closure X = ⊤

def volume {H : Type} [Group H] (X : Set H) (n : ℕ) : ℕ :=
  ((insert (1 : H) X) ^ n).ncard

def superpolynomial {H : Type} [Group H] (X : Set H) : Prop :=
  ∀ d : ℕ, Tendsto (fun n : ℕ => (volume X n : ℝ) / (n : ℝ) ^ d) atTop atTop

def subexponential {H : Type} [Group H] (X : Set H) : Prop :=
  Tendsto (fun n : ℕ => Real.log (volume X n : ℝ) / (n : ℝ)) atTop (𝓝 0)

def intermediateGrowth (H : Type) [Group H] : Prop :=
  ∃ L : Set H, generates L ∧ superpolynomial L ∧ subexponential L

def trivialSchurMultiplier (H : Type) [Group H] : Prop :=
  Subsingleton (groupHomology (Rep.trivial ℤ H ℤ) 2)

def centralSurjection {U P : Type} [Group U] [Group P] (p : U →* P) : Prop :=
  Function.Surjective p ∧ p.ker ≤ Subgroup.center U

def universalCentralExtension {U P : Type} [Group U] [Group P] (p : U →* P) : Prop :=
  centralSurjection p ∧
    ∀ (Y : Type) [Group Y] (q : Y →* P), centralSurjection q →
      ∃! f : U →* Y, q.comp f = p

open scoped commutatorElement

/- Central covers. In a central extension the commutator of two lifts
   does not depend on either choice of lift. -/
section Covers

variable {D P Y : Type} [Group D] [Group P] [Group Y]

theorem lifts_comm (p : D →* P) (hc : p.ker ≤ Subgroup.center D)
    {x x' y y' : D} (hx : p x = p x') (hy : p y = p y') :
    ⁅x, y⁆ = ⁅x', y'⁆ := by
  have cx : x'⁻¹ * x ∈ Subgroup.center D :=
    hc (by simp [MonoidHom.mem_ker, hx])
  have cy : y'⁻¹ * y ∈ Subgroup.center D :=
    hc (by simp [MonoidHom.mem_ker, hy])
  have ex : ⁅x'⁻¹ * x, y⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp cx y).symm
  have ey : ⁅x', y'⁻¹ * y⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp cy x')
  calc
    ⁅x, y⁆ = ⁅x' * (x'⁻¹ * x), y⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅x', y⁆ := by rw [commutatorElement_mul_left_eq_conj_mul, ex]; simp
    _ = ⁅x', y' * (y'⁻¹ * y)⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅x', y'⁆ := by rw [commutatorElement_mul_right_eq_mul_conj, ey]; simp

theorem derived_le_of_map_top (p : D →* P) (hc : p.ker ≤ Subgroup.center D)
    (M : Subgroup D) (hm : M.map p = ⊤) : commutator D ≤ ⁅M, M⁆ := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  obtain ⟨x', hx', hx⟩ := Subgroup.mem_map.mp (show p x ∈ M.map p by rw [hm]; trivial)
  obtain ⟨y', hy', hy⟩ := Subgroup.mem_map.mp (show p y ∈ M.map p by rw [hm]; trivial)
  rw [← lifts_comm p hc hx hy]
  exact Subgroup.commutator_mem_commutator hx' hy'

theorem central_unique (hd : commutator D = ⊤) (q : Y →* P)
    (hc : q.ker ≤ Subgroup.center Y) {f g : D →* Y} (h : q.comp f = q.comp g) : f = g := by
  have he : commutator D ≤ f.eqLocus g := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change f ⁅x, y⁆ = g ⁅x, y⁆
    rw [map_commutatorElement, map_commutatorElement]
    exact lifts_comm q hc (DFunLike.congr_fun h x) (DFunLike.congr_fun h y)
  rw [hd] at he
  exact DFunLike.ext _ _ fun x => he (Subgroup.mem_top x)

-- Passing to the derived subgroup makes the lifting property unique.
theorem derived_cover (p : D →* P) (hc : centralSurjection p) (hp : commutator P = ⊤)
    (hl : ∀ (Z : Type) [Group Z] (q : Z →* P), centralSurjection q →
      ∃ f : D →* Z, q.comp f = p) :
    commutator ↥(commutator D) = ⊤ ∧
      universalCentralExtension (p.comp (commutator D).subtype) := by
  have hm : (commutator D).map p = ⊤ := (map_commutator_of_surjective hc.1).trans hp
  have hd : commutator ↥(commutator D) = ⊤ := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.map_subtype_commutator, Subgroup.map_top, Subgroup.subtype_range]
    exact le_antisymm (Subgroup.commutator_le_self _) (derived_le_of_map_top p hc.2 _ hm)
  refine ⟨hd, ⟨?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, hy, e⟩ := Subgroup.mem_map.mp (show x ∈ (commutator D).map p by rw [hm]; trivial)
    exact ⟨⟨y, hy⟩, e⟩
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hc.2 (show x.val ∈ p.ker from hx)) y.val)
  · intro Z _ q hq
    obtain ⟨f, hf⟩ := hl Z q hq
    have e : q.comp (f.comp (commutator D).subtype) = p.comp (commutator D).subtype :=
      congrArg (fun u : D →* P => u.comp (commutator D).subtype) hf
    exact ⟨_, e, fun g hg => central_unique hd q hq.2 (hg.trans e.symm)⟩

-- For a free presentation of P, quotient by the commutators with the relations.
theorem free_cover {I : Type} (r : FreeGroup I →* P) (hr : Function.Surjective r)
    (hp : commutator P = ⊤) (R : Subgroup (FreeGroup I)) [R.Normal] (hR : R = r.ker) :
    let D₀ := FreeGroup I ⧸ ⁅(⊤ : Subgroup (FreeGroup I)), R⁆
    commutator ↥(commutator D₀) = ⊤ ∧
      ∃ p : ↥(commutator D₀) →* P, universalCentralExtension p := by
  let N := ⁅(⊤ : Subgroup (FreeGroup I)), R⁆
  have hn : N ≤ r.ker := (Subgroup.commutator_le_right _ R).trans hR.le
  let π := QuotientGroup.mk' N
  let p := QuotientGroup.lift N r hn
  have cp : centralSurjection p := by
    constructor
    · intro x
      obtain ⟨z, rfl⟩ := hr x
      exact ⟨π z, rfl⟩
    · intro x hx
      obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N x
      have hv : v ∈ R := hR.ge (show v ∈ r.ker from hx)
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N y
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) hv)
  have hl : ∀ (Z : Type) [Group Z] (q : Z →* P), centralSurjection q →
      ∃ f : (FreeGroup I ⧸ N) →* Z, q.comp f = p := by
    intro Z _ q hq
    obtain ⟨s, hs⟩ := hq.1.hasRightInverse
    let f := FreeGroup.lift (fun i : I => s (r (FreeGroup.of i)))
    have he : q.comp f = r := by
      apply FreeGroup.ext_hom
      intro i
      simp only [MonoidHom.comp_apply, f, FreeGroup.lift_apply_of]
      exact hs _
    have hk : N ≤ f.ker := by
      apply Subgroup.commutator_le.mpr
      intro x _ y hy
      have hy' : f y ∈ Subgroup.center Z := by
        apply hq.2
        change (q.comp f) y = 1
        rw [he]
        exact hR.le hy
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact Subgroup.mem_center_iff.mp hy' _
    refine ⟨QuotientGroup.lift N f hk, DFunLike.ext _ _ ?_⟩
    intro z
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact DFunLike.congr_fun he u
  have hd := derived_cover p cp hp hl
  exact ⟨hd.1, _, hd.2⟩

-- No condition on the size of the central kernel is needed here.
theorem lift_generators (p : D →* P) (hc : centralSurjection p)
    (hd : commutator D = ⊤) {X : Set P} (hx : generates X) :
    ∃ L : Set D, generates L ∧ p '' L = X := by
  obtain ⟨s, hs⟩ := hc.1.hasRightInverse
  let L := (s '' X) ∪ ((fun x => (s x)⁻¹) '' X)
  have hi : p '' L = X := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨x, h, rfl⟩ | ⟨x, h, rfl⟩
      · rwa [hs x]
      · rw [map_inv, hs x]
        exact hx.2.1 x h
    · intro x h
      exact ⟨s x, Or.inl ⟨x, h, rfl⟩, hs x⟩
  have hm : (Subgroup.closure L).map p = ⊤ := by
    rw [MonoidHom.map_closure, hi, hx.2.2]
  refine ⟨L, ⟨(hx.1.image s).union (hx.1.image _), ?_, ?_⟩, hi⟩
  · rintro _ (⟨x, h, rfl⟩ | ⟨x, h, rfl⟩)
    · exact Or.inr ⟨x, h, rfl⟩
    · exact Or.inl ⟨x, h, (inv_inv _).symm⟩
  · exact top_unique (hd.ge.trans ((derived_le_of_map_top p hc.2 _ hm).trans
      (Subgroup.commutator_le_self _)))

end Covers

/- The second homology of a universal central extension.
   Step 1: every central surjection onto the total group splits.
   Step 2: applied to the extension given by the universal 2-cocycle, with values in the
   2-chains modulo the 2-boundaries, a splitting writes the class of a 2-chain as a function
   of its boundary, so every 2-cycle is a boundary. -/
section Multiplier

variable {U P Y : Type} [Group U] [Group P] [Group Y]

theorem composite_central (p : U →* P) (hp : centralSurjection p) (hd : commutator U = ⊤)
    (q : Y →* U) (hq : centralSurjection q) : centralSurjection (p.comp q) := by
  refine ⟨hp.1.comp hq.1, ?_⟩
  have h₁ : ⁅(p.comp q).ker, (⊤ : Subgroup Y)⁆ ≤ Subgroup.center Y := by
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    apply hq.2
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hp.2 (show q x ∈ p.ker from hx)) (q y)).symm
  have h₂ : ⁅⁅(p.comp q).ker, (⊤ : Subgroup Y)⁆, (⊤ : Subgroup Y)⁆ = ⊥ := by
    apply eq_bot_iff.mpr
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (h₁ hx) y).symm)
  have h₃ : ⁅⁅(⊤ : Subgroup Y), (⊤ : Subgroup Y)⁆, (p.comp q).ker⁆ = ⊥ := by
    apply Subgroup.commutator_commutator_eq_bot_of_rotate
    · rwa [Subgroup.commutator_comm (⊤ : Subgroup Y)]
    · exact h₂
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hy : q y ∈ (commutator Y).map q := by
    rw [map_commutator_of_surjective hq.1, hd]
    trivial
  obtain ⟨z, hz, e⟩ := Subgroup.mem_map.mp hy
  have hzx : z * x = x * z := commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (h₃.le (Subgroup.commutator_mem_commutator hz hx)))
  have hw : z⁻¹ * y ∈ Subgroup.center Y := hq.2 (by simp [MonoidHom.mem_ker, e])
  have hwx : x * (z⁻¹ * y) = z⁻¹ * y * x := Subgroup.mem_center_iff.mp hw x
  calc
    y * x = z * (z⁻¹ * y * x) := by group
    _ = z * x * (z⁻¹ * y) := by rw [← hwx, mul_assoc]
    _ = x * y := by rw [hzx]; group

theorem universal_splits (p : U →* P) (hp : universalCentralExtension p)
    (hd : commutator U = ⊤) (q : Y →* U) (hq : centralSurjection q) :
    ∃ f : U →* Y, q.comp f = MonoidHom.id U := by
  obtain ⟨f, hf, _⟩ := hp.2 Y (p.comp q) (composite_central p hp.1 hd q hq)
  obtain ⟨g, _, hg⟩ := hp.2 U p hp.1
  exact ⟨f, (hg _ hf).trans (hg _ (MonoidHom.comp_id p)).symm⟩

-- The central extension attached to a 2-cocycle with values in a trivial module.
structure Twisted (A U : Type) where
  coeff : A
  base : U

variable {A : Type} [AddCommGroup A]

theorem Twisted.ext {A U : Type} {x y : Twisted A U} (h : x.coeff = y.coeff)
    (h' : x.base = y.base) : x = y := by
  cases x; cases y; cases h; cases h'; rfl

theorem cocycle_one_left {c : U → U → A}
    (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) (k : U) : c 1 k = c 1 1 := by
  have h := hc 1 1 k
  simp only [one_mul] at h
  exact (add_right_cancel h).symm

theorem cocycle_one_right {c : U → U → A}
    (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) (g : U) : c g 1 = c 1 1 := by
  have h := hc g 1 1
  simp only [mul_one] at h
  exact add_right_cancel h

abbrev twistedGroup (c : U → U → A)
    (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) : Group (Twisted A U) :=
  letI : Mul (Twisted A U) := ⟨fun x y => ⟨x.coeff + y.coeff + c x.base y.base, x.base * y.base⟩⟩
  letI : One (Twisted A U) := ⟨⟨-c 1 1, 1⟩⟩
  letI : Inv (Twisted A U) := ⟨fun x => ⟨-x.coeff - c x.base⁻¹ x.base - c 1 1, x.base⁻¹⟩⟩
  Group.ofLeftAxioms
    (fun x y z => Twisted.ext
      (by
        change x.coeff + y.coeff + c x.base y.base + z.coeff + c (x.base * y.base) z.base =
          x.coeff + (y.coeff + z.coeff + c y.base z.base) + c x.base (y.base * z.base)
        have h := hc x.base y.base z.base
        calc
          _ = x.coeff + y.coeff + z.coeff +
              (c x.base y.base + c (x.base * y.base) z.base) := by abel
          _ = _ := by rw [h]; abel)
      (mul_assoc x.base y.base z.base))
    (fun x => Twisted.ext
      (by
        change -c 1 1 + x.coeff + c 1 x.base = x.coeff
        rw [cocycle_one_left hc x.base]
        abel)
      (one_mul x.base))
    (fun x => Twisted.ext
      (by
        change -x.coeff - c x.base⁻¹ x.base - c 1 1 + x.coeff + c x.base⁻¹ x.base = -c 1 1
        abel)
      (inv_mul_cancel x.base))

-- If every central extension splits, a 2-cocycle is the coboundary of a function.
theorem cocycle_splits
    (hs : ∀ (Y : Type) [Group Y] (q : Y →* U), centralSurjection q →
      ∃ f : U →* Y, q.comp f = MonoidHom.id U)
    (c : U → U → A) (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) :
    ∃ b : U → A, ∀ g h, c g h = b (g * h) - b g - b h := by
  let := twistedGroup c hc
  let q : Twisted A U →* U :=
    { toFun := Twisted.base
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hq : centralSurjection q := by
    refine ⟨fun g => ⟨⟨0, g⟩, rfl⟩, ?_⟩
    intro x hx
    have hx' : x.base = 1 := hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Twisted.ext
    · change y.coeff + x.coeff + c y.base x.base = x.coeff + y.coeff + c x.base y.base
      rw [hx', cocycle_one_left hc, cocycle_one_right hc, add_comm y.coeff]
    · change y.base * x.base = x.base * y.base
      rw [hx', mul_one, one_mul]
  obtain ⟨f, hf⟩ := hs _ q hq
  have hb : ∀ g, (f g).base = g := fun g => DFunLike.congr_fun hf g
  refine ⟨fun g => (f g).coeff, fun g h => ?_⟩
  have e : (f (g * h)).coeff = (f g).coeff + (f h).coeff + c (f g).base (f h).base :=
    congrArg Twisted.coeff (map_mul f g h)
  rw [hb, hb] at e
  change c g h = (f (g * h)).coeff - (f g).coeff - (f h).coeff
  rw [e]
  abel

open groupHomology in
theorem multiplier_trivial_of_splits
    (hs : ∀ (Y : Type) [Group Y] (q : Y →* U), centralSurjection q →
      ∃ f : U →* Y, q.comp f = MonoidHom.id U) : trivialSchurMultiplier U := by
  let M := Rep.trivial ℤ U ℤ
  let π : (U × U →₀ ℤ) →ₗ[ℤ] (U × U →₀ ℤ) ⧸ boundaries₂ M := (boundaries₂ M).mkQ
  let c : U → U → (U × U →₀ ℤ) ⧸ boundaries₂ M := fun g h => π (Finsupp.single (g, h) 1)
  have hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k) := by
    intro g h k
    have hz : π ((d₃₂ M).hom (Finsupp.single (g, h, k) (1 : ℤ))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    have he : (d₃₂ M).hom (Finsupp.single (g, h, k) (1 : ℤ)) =
        Finsupp.single (h, k) (1 : ℤ) - Finsupp.single (g * h, k) 1 +
          Finsupp.single (g, h * k) 1 - Finsupp.single (g, h) 1 :=
      d₃₂_single (A := M) (g, h, k) (1 : ℤ)
    rw [he, map_sub, map_add, map_sub] at hz
    change c h k - c (g * h) k + c g (h * k) - c g h = 0 at hz
    have : c h k + c g (h * k) - (c g h + c (g * h) k) = 0 := by rw [← hz]; abel
    exact (sub_eq_zero.mp this).symm
  obtain ⟨b, hb⟩ := cocycle_splits hs c hc
  let β : (U →₀ ℤ) →ₗ[ℤ] (U × U →₀ ℤ) ⧸ boundaries₂ M := Finsupp.linearCombination ℤ b
  have key : π = -(β ∘ₗ (d₂₁ M).hom) := by
    apply Finsupp.lhom_ext'
    rintro ⟨g, h⟩
    apply LinearMap.ext_ring
    have he : (d₂₁ M).hom (Finsupp.single (g, h) (1 : ℤ)) =
        Finsupp.single h (1 : ℤ) - Finsupp.single (g * h) 1 + Finsupp.single g 1 :=
      d₂₁_single (A := M) (g, h) (1 : ℤ)
    change c g h = -(β ((d₂₁ M).hom (Finsupp.single (g, h) (1 : ℤ))))
    rw [he, map_add, map_sub]
    simp only [β, Finsupp.linearCombination_single, one_smul]
    rw [hb]
    abel
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using H2_induction_on with
  | h z =>
    apply (H2π_eq_zero_iff z).mpr
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change π z.1 = 0
    rw [key]
    have hz : (d₂₁ M).hom z.1 = 0 := z.2
    rw [LinearMap.neg_apply, LinearMap.comp_apply, hz, map_zero, neg_zero]

theorem universal_multiplier_trivial (p : U →* P) (hp : universalCentralExtension p)
    (hd : commutator U = ⊤) : trivialSchurMultiplier U :=
  multiplier_trivial_of_splits fun _ _ q hq => universal_splits p hp hd q hq

end Multiplier

/- The perfect image of the evaluation map. -/
section Moves
open SemidirectProduct

theorem S_finite : S.Finite := by
  exact (((Set.finite_singleton _).insert _).insert _).insert _

theorem S_inv (s : TreePerm) (hs : s ∈ S) : s⁻¹ ∈ S := by
  have h : s⁻¹ = s := by
    rcases hs with rfl | rfl | rfl | rfl <;> rfl
  rwa [h]

theorem move_inv (i j : Fin 5) (s : TreePerm) : (move i j s)⁻¹ = move i j s⁻¹ := by
  change (inl (φ := permAction) (move i j s).left)⁻¹ = inl (move i j s⁻¹).left
  rw [← map_inv]
  apply congrArg
  funext k
  simp only [Pi.inv_apply, move]
  split_ifs <;> simp

theorem T_finite : T.Finite := by
  have : Finite ↥S := S_finite
  have h₁ := Set.finite_range (inr : A5 → W)
  have h₂ := Set.finite_range (fun z : Fin 5 × Fin 5 × ↥S => move z.1 z.2.1 z.2.2.val)
  apply (h₁.union h₂).subset
  rintro _ (⟨σ, _, rfl⟩ | ⟨i, j, _, s, hs, rfl⟩)
  · exact Or.inl ⟨σ, rfl⟩
  · exact Or.inr ⟨⟨i, j, s, hs⟩, rfl⟩

theorem T_inv (w : W) (hw : w ∈ T) : w⁻¹ ∈ T := by
  rcases hw with ⟨σ, h, rfl⟩ | ⟨i, j, h, s, hs, rfl⟩
  · exact Or.inl ⟨σ⁻¹, inv_ne_one.mpr h, (map_inv (inr : A5 →* W) σ).symm⟩
  · exact Or.inr ⟨i, j, h, s⁻¹, S_inv s hs, move_inv i j s⟩

theorem conj_move (σ : A5) (i j : Fin 5) (s : TreePerm) :
    inr σ * move i j s * (inr σ)⁻¹ = move (σ.val i) (σ.val j) s := by
  change inr σ * inl (move i j s).left * (inr σ)⁻¹ =
    inl (φ := permAction) (move (σ.val i) (σ.val j) s).left
  rw [← map_inv, ← inl_aut]
  apply congrArg
  funext k
  change (move i j s).left (σ.val.symm k) = _
  simp only [move, Equiv.symm_apply_eq]

theorem move_mul {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : TreePerm) : move i j s * move j k s = move i k s := by
  change inl (move i j s).left * inl (move j k s).left =
    inl (φ := permAction) (move i k s).left
  rw [← map_mul]
  apply congrArg
  funext l
  by_cases hi : l = i
  · simp [move, hi, hij, hik]
  by_cases hj : l = j
  · simp [move, hj, hij.symm, hjk]
  · simp [move, hi, hj]

theorem A5_pairs {a₁ a₂ b₁ b₂ : Fin 5} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : A5, σ.val a₁ = b₁ ∧ σ.val a₂ = b₂ := by
  have := alternatingGroup.isMultiplyPretransitive (Fin 5)
  have h : MulAction.IsMultiplyPretransitive A5 (Fin 5) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card (Fin 5) - 2)
      (by simp) (Nat.sub_le _ _)
  exact MulAction.is_two_pretransitive_iff.mp h ha hb

abbrev Q := evaluation.range

theorem range_eval : Q = Subgroup.closure T := (FreeGroup.closure_eq_range T).symm

theorem T_le_Q : T ⊆ Q := by
  rw [range_eval]
  exact Subgroup.subset_closure

theorem perm_in_Q (σ : A5) : (inr σ : W) ∈ Q := by
  by_cases h : σ = 1
  · rw [h, map_one]
    exact Q.one_mem
  exact T_le_Q (Or.inl ⟨σ, h, rfl⟩)

-- Each move is itself a commutator: send (j,k) to (i,k) and cancel at k.
theorem move_derived {i j : Fin 5} (hij : i ≠ j) {s : TreePerm} (hs : s ∈ S) :
    move i j s ∈ ⁅Q, Q⁆ := by
  obtain ⟨k, hik, hjk⟩ := (show ∀ u v : Fin 5, ∃ l, u ≠ l ∧ v ≠ l by decide) i j
  obtain ⟨σ, hσ, hk⟩ := A5_pairs hjk hik
  have e : ⁅(inr σ : W), move j k s⁆ = move i j s := by
    rw [commutatorElement_def, conj_move, hσ, hk, ← move_mul hij hik hjk, mul_inv_cancel_right]
  rw [← e]
  exact Subgroup.commutator_mem_commutator (perm_in_Q σ)
    (T_le_Q (Or.inr ⟨j, k, hjk, s, hs, rfl⟩))

theorem Q_perfect : commutator ↥Q = ⊤ := by
  have ha : commutator A5 = ⊤ := commutator_alternatingGroup_eq_top (by simp)
  have hr : (inr : A5 →* W).range ≤ Q := by
    rintro _ ⟨σ, rfl⟩
    exact perm_in_Q σ
  have he : (inr : A5 →* W).range ≤ ⁅Q, Q⁆ := by
    have hm := map_commutator_eq (inr : A5 →* W)
    rw [ha, Subgroup.map_top] at hm
    exact hm.le.trans (Subgroup.commutator_mono hr hr)
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.map_subtype_commutator, Subgroup.map_top, Subgroup.subtype_range]
  refine le_antisymm (Subgroup.commutator_le_self _) ?_
  apply range_eval.le.trans
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨σ, _, rfl⟩ | ⟨i, j, hij, s, hs, rfl⟩)
  · exact he ⟨σ, rfl⟩
  · exact move_derived hij hs

end Moves

/- Counting word balls; the identity among the letters allows padding. -/
section Balls

variable {H K : Type} [Group H] [Group K] {X : Set H}

theorem ball_finite (hx : X.Finite) (n : ℕ) : ((insert (1 : H) X) ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ n ih => rw [pow_succ]; exact ih.mul (hx.insert _)

theorem volume_pos (hx : X.Finite) (n : ℕ) : 0 < volume X n :=
  (Set.ncard_pos (ball_finite hx n)).mpr ⟨1, Set.one_mem_pow (Set.mem_insert _ _)⟩

theorem image_ball (p : H →* K) (X : Set H) (n : ℕ) :
    p '' ((insert (1 : H) X) ^ n) = (insert (1 : K) (p '' X)) ^ n := by
  rw [Set.image_pow, Set.image_insert_eq, map_one]

theorem volume_image_le (p : H →* K) (hx : X.Finite) (n : ℕ) :
    volume (p '' X) n ≤ volume X n := by
  unfold volume
  rw [← image_ball]
  exact Set.ncard_image_le (ball_finite hx n)

theorem volume_image_eq (p : H →* K) (hp : Function.Injective p) (X : Set H) :
    volume (p '' X) = volume X := by
  funext n
  unfold volume
  rw [← image_ball, Set.ncard_image_of_injective _ hp]

-- Work in the ambient group for the counts, then restrict T to the subgroup.
def letters : Set ↥Q := Q.subtype ⁻¹' T

theorem image_letters : Q.subtype '' letters = T := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro w hw
    exact ⟨⟨w, T_le_Q hw⟩, hw, rfl⟩

theorem letters_generate : generates letters := by
  refine ⟨T_finite.preimage Q.subtype_injective.injOn, fun x hx => T_inv x.val hx, ?_⟩
  apply Subgroup.map_subtype_inj.mp
  rw [MonoidHom.map_closure, image_letters, Subgroup.map_top, Subgroup.subtype_range]
  exact range_eval.symm

theorem volume_letters : volume letters = volume T :=
  (volume_image_eq Q.subtype Q.subtype_injective letters).symm.trans (congrArg volume image_letters)

-- Lifting words letter by letter suffices; no homomorphism from the tree group is needed.
theorem first_coord (n : ℕ) : (insert (1 : TreePerm) S) ^ n ⊆
    (fun w : W => w.left 0) '' ((insert (1 : W) T) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    intro s hs
    rw [Set.mem_one] at hs
    exact ⟨1, Set.mem_one.mpr rfl, hs.symm⟩
  | succ n ih =>
    rw [pow_succ', pow_succ']
    intro x hx
    obtain ⟨s, hs, y, hy, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨w, hw, rfl⟩ := ih hy
    rcases hs with rfl | hs
    · exact ⟨1 * w, Set.mul_mem_mul (Set.mem_insert _ _) hw, rfl⟩
    · have ht : move 0 1 s ∈ T := Or.inr ⟨0, 1, by decide, s, hs, rfl⟩
      exact ⟨move 0 1 s * w, Set.mul_mem_mul (Set.mem_insert_of_mem _ ht) hw, rfl⟩

theorem volume_lower (n : ℕ) : volume S n ≤ volume T n := by
  have h := ball_finite T_finite n
  exact (Set.ncard_le_ncard (first_coord n) (h.image _)).trans (Set.ncard_image_le h)

theorem coord_letter {w : W} (h : w ∈ insert (1 : W) T) (k : Fin 5) :
    w.left k ∈ insert (1 : TreePerm) S := by
  rcases h with rfl | ⟨σ, _, rfl⟩ | ⟨i, j, _, s, hs, rfl⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert _ _
  · simp only [move]
    split_ifs
    · exact Set.mem_insert_of_mem _ hs
    · exact Set.mem_insert_of_mem _ (S_inv _ hs)
    · exact Set.mem_insert _ _

theorem coord_ball (n : ℕ) {w : W} (h : w ∈ (insert (1 : W) T) ^ n) (k : Fin 5) :
    w.left k ∈ (insert (1 : TreePerm) S) ^ n := by
  induction n generalizing w with
  | zero =>
    rw [pow_zero, Set.mem_one] at h
    rw [h, pow_zero, Set.mem_one]
    rfl
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp h
    exact Set.mul_mem_mul (ih hu) (coord_letter hv (u.right.val.symm k))

theorem volume_upper (n : ℕ) : volume T n ≤ Nat.card A5 * (volume S n) ^ 5 := by
  let B := (insert (1 : TreePerm) S) ^ n
  let D := (insert (1 : W) T) ^ n
  have : Finite ↥B := ball_finite S_finite n
  let f : ↥D → A5 × (Fin 5 → ↥B) := fun w =>
    (w.val.right, fun k => ⟨w.val.left k, coord_ball n w.property k⟩)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext k
      exact congrArg (fun z : A5 × (Fin 5 → ↥B) => (z.2 k).val) h
    · exact congrArg Prod.fst h
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fun, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := Fin 5), Fintype.card_fin] at h
  exact h

end Balls

/- Subexponential growth passes to central extensions: no finiteness of the kernel is needed.
   Cut a word of length j * k into k blocks of length j. A block is a chosen lift of its image
   times a central element from a finite set depending on j alone. The lifts give at most
   v(j) ^ k products; the central elements commute, so their product depends only on how often
   each occurs, which gives at most (k + 1) ^ N products. -/
section CentralGrowth

variable {D P : Type} [Group D] [Group P]

theorem comm_pow_form {Z : Type} [CommGroup Z] (A : Finset Z) (k : ℕ) :
    ∀ z ∈ (A : Set Z) ^ k, ∃ e : ↥A → ℕ, (∀ a, e a ≤ k) ∧ ∏ a : ↥A, (a : Z) ^ e a = z := by
  classical
  induction k with
  | zero =>
    intro z hz
    rw [pow_zero, Set.mem_one] at hz
    exact ⟨fun _ => 0, fun _ => le_rfl, by simp [hz]⟩
  | succ k ih =>
    intro z hz
    rw [pow_succ] at hz
    obtain ⟨y, hy, a, ha, rfl⟩ := Set.mem_mul.mp hz
    obtain ⟨e, he, rfl⟩ := ih y hy
    refine ⟨fun b => e b + if b = ⟨a, ha⟩ then 1 else 0, fun b => ?_, ?_⟩
    · have := he b
      dsimp only
      split_ifs <;> omega
    · simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem comm_pow_card {Z : Type} [Group Z] (hZ : ∀ x y : Z, x * y = y * x) (A : Set Z)
    (hA : A.Finite) (k : ℕ) : Nat.card ↥(A ^ k) ≤ (k + 1) ^ hA.toFinset.card := by
  classical
  let : CommGroup Z := { ‹Group Z› with mul_comm := hZ }
  let f : (↥hA.toFinset → Fin (k + 1)) → Z := fun e => ∏ a : ↥hA.toFinset, (a : Z) ^ (e a : ℕ)
  have h : A ^ k ⊆ Set.range f := by
    intro z hz
    obtain ⟨e, he, h⟩ := comm_pow_form hA.toFinset k z (by rwa [hA.coe_toFinset])
    exact ⟨fun a => ⟨e a, Nat.lt_succ_of_le (he a)⟩, h⟩
  calc
    Nat.card ↥(A ^ k) ≤ Nat.card ↥(Set.range f) := Nat.card_mono (Set.finite_range f) h
    _ ≤ Nat.card (↥hA.toFinset → Fin (k + 1)) := Finite.card_range_le f
    _ = (k + 1) ^ hA.toFinset.card := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
        Fintype.card_coe]

theorem finite_pow {H : Type} [Group H] {B : Set H} (hB : B.Finite) (k : ℕ) :
    (B ^ k).Finite := by
  induction k with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ k ih => rw [pow_succ]; exact ih.mul hB

theorem pow_card_le {H : Type} [Group H] (B : Set H) (k : ℕ) :
    Nat.card ↥(B ^ k) ≤ Nat.card ↥B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Set.natCard_mul_le.trans (Nat.mul_le_mul_right _ ih)

theorem volume_mono {H : Type} [Group H] {X : Set H} (hx : X.Finite) {m n : ℕ} (h : m ≤ n) :
    volume X m ≤ volume X n :=
  Set.ncard_le_ncard (Set.pow_subset_pow_right (Set.mem_insert _ _) h) (ball_finite hx n)

-- Central factors can be collected at the end of a product.
theorem collect_central (B R : Set D) (A : Set ↥(Subgroup.center D))
    (h : ∀ u ∈ B, ∃ r ∈ R, ∃ z ∈ A, r * (z : D) = u) (k : ℕ) :
    B ^ k ⊆ R ^ k * Subtype.val '' (A ^ k) := by
  induction k with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    refine Set.mem_mul.mpr ⟨1, ?_, 1, ⟨1, ?_, rfl⟩, ?_⟩
    · rw [pow_zero]; exact Set.mem_one.mpr rfl
    · rw [pow_zero]; exact Set.mem_one.mpr rfl
    · rw [hx, one_mul]
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨y, hy, u, hu, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩ := Set.mem_mul.mp (ih hy)
    obtain ⟨r', hr', w, hw, rfl⟩ := h u hu
    refine Set.mem_mul.mpr ⟨r * r', ?_, ((z * w : ↥(Subgroup.center D)) : D), ⟨z * w, ?_, rfl⟩, ?_⟩
    · rw [pow_succ]
      exact Set.mul_mem_mul hr hr'
    · rw [pow_succ]
      exact Set.mul_mem_mul hz hw
    · have e : r' * (z : D) = z * r' := Subgroup.mem_center_iff.mp z.2 r'
      rw [Subgroup.coe_mul]
      calc
        r * r' * ((z : D) * w) = r * (r' * z) * w := by group
        _ = r * z * (r' * w) := by rw [e]; group

theorem central_volume (p : D →* P) (hp : centralSurjection p) {L : Set D} (hL : L.Finite)
    (j : ℕ) : ∃ N : ℕ, ∀ k : ℕ,
      volume L (j * k) ≤ volume (p '' L) j ^ k * (k + 1) ^ N := by
  obtain ⟨s, hs⟩ := hp.1.hasRightInverse
  have hB : ((insert (1 : D) L) ^ j).Finite := ball_finite hL j
  have hV : volume L = fun n => Nat.card ↥((insert (1 : D) L) ^ n) := by
    funext n
    exact (Nat.card_coe_set_eq _).symm
  have hI : volume (p '' L) j = Nat.card ↥(p '' ((insert (1 : D) L) ^ j)) := by
    rw [Nat.card_coe_set_eq, image_ball]
    rfl
  rw [hV, hI]
  simp only [pow_mul]
  generalize (insert (1 : D) L) ^ j = B at hB
  let A : Set ↥(Subgroup.center D) := Subtype.val ⁻¹' ((fun u => (s (p u))⁻¹ * u) '' B)
  have hA : A.Finite := (hB.image _).preimage Subtype.val_injective.injOn
  have hR : (s '' (p '' B)).Finite := (hB.image p).image s
  have hsub : ∀ u ∈ B, ∃ r ∈ s '' (p '' B), ∃ z ∈ A, r * (z : D) = u := by
    intro u hu
    have hc : (s (p u))⁻¹ * u ∈ Subgroup.center D :=
      hp.2 (by rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel])
    exact ⟨s (p u), ⟨p u, ⟨u, hu, rfl⟩, rfl⟩, ⟨_, hc⟩, ⟨u, hu, rfl⟩, mul_inv_cancel_left _ _⟩
  have hZ : ∀ x y : ↥(Subgroup.center D), x * y = y * x := fun x y =>
    Subtype.ext (Subgroup.mem_center_iff.mp y.2 x)
  refine ⟨hA.toFinset.card, fun k => ?_⟩
  have h₁ := (pow_card_le (s '' (p '' B)) k).trans
    (Nat.pow_le_pow_left (Nat.card_image_le (hB.image p)) k)
  have h₂ := (Nat.card_image_le (f := Subtype.val) (finite_pow hA k)).trans
    (comm_pow_card hZ A hA k)
  calc
    Nat.card ↥(B ^ k) ≤ Nat.card ↥((s '' (p '' B)) ^ k * Subtype.val '' (A ^ k)) :=
      Nat.card_mono ((finite_pow hR k).mul ((finite_pow hA k).image _))
        (collect_central B _ A hsub k)
    _ ≤ Nat.card ↥((s '' (p '' B)) ^ k) *
        Nat.card ↥((Subtype.val : ↥(Subgroup.center D) → D) '' (A ^ k)) := Set.natCard_mul_le
    _ ≤ Nat.card ↥(p '' B) ^ k * (k + 1) ^ hA.toFinset.card :=
      Nat.mul_le_mul h₁ h₂

theorem central_subexponential (p : D →* P) (hp : centralSurjection p) {L : Set D}
    (hL : L.Finite) (h : subexponential (p '' L)) : subexponential L := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · exact Eventually.of_forall fun n => lt_of_lt_of_le ha (div_nonneg (Real.log_nonneg
      (by exact_mod_cast (volume_pos hL n : 1 ≤ volume L n))) (Nat.cast_nonneg _))
  obtain ⟨j, hj, hj0⟩ := (((tendsto_order.mp h).2 (ε / 2) (half_pos hε)).and
    (eventually_gt_atTop (0 : ℕ))).exists
  obtain ⟨N, hN⟩ := central_volume p hp hL j
  let q := Real.log (volume (p '' L) j : ℝ)
  have hq0 : 0 ≤ q := Real.log_nonneg
    (by exact_mod_cast (volume_pos (hL.image p) j : 1 ≤ volume (p '' L) j))
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / n) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) hcast)
    simpa [Function.comp_def] using ht
  have hrest : Tendsto (fun n : ℕ => q / n + N * (Real.log ((n : ℝ) + 2) / n)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := q)).div_atTop hcast |>.add (hlog.const_mul (N : ℝ))
    simpa using this
  filter_upwards [(tendsto_order.mp hrest).2 (ε / 2) (half_pos hε), eventually_gt_atTop (0 : ℕ)]
    with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  let k := n / j + 1
  have hk : n ≤ j * k := (Nat.lt_mul_div_succ n hj0).le
  have hkn : (k : ℝ) ≤ n / j + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.cast_div_le) 1
  have hkn' : (k : ℝ) + 1 ≤ n + 2 := by
    have : n / j ≤ n := Nat.div_le_self n j
    have : k + 1 ≤ n + 2 := by omega
    exact_mod_cast this
  have hv : (volume L n : ℝ) ≤ (volume (p '' L) j : ℝ) ^ k * ((k : ℝ) + 1) ^ N := by
    exact_mod_cast (volume_mono hL hk).trans (hN k)
  have hvp : (0 : ℝ) < volume (p '' L) j := by exact_mod_cast volume_pos (hL.image p) j
  have hvn : (0 : ℝ) < volume L n := by exact_mod_cast volume_pos hL n
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbound : Real.log (volume L n : ℝ) ≤ (n / j + 1) * q + N * Real.log ((n : ℝ) + 2) := by
    calc
      Real.log (volume L n : ℝ) ≤
          Real.log ((volume (p '' L) j : ℝ) ^ k * ((k : ℝ) + 1) ^ N) := Real.log_le_log hvn hv
      _ = k * q + N * Real.log ((k : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hkn hq0)
        (mul_le_mul_of_nonneg_left (Real.log_le_log hk1 hkn') (Nat.cast_nonneg _))
  calc
    Real.log (volume L n : ℝ) / n ≤ ((n / j + 1) * q + N * Real.log ((n : ℝ) + 2)) / n :=
      div_le_div_of_nonneg_right hbound hn'.le
    _ = q / j + (q / n + N * (Real.log ((n : ℝ) + 2) / n)) := by field_simp; ring
    _ < ε / 2 + ε / 2 := add_lt_add hj hn
    _ = ε := add_halves ε

end CentralGrowth

/- The first Grigorchuk group has intermediate growth. This is all that the proof needs from
   its growth theory; Bartholdi's exact exponents are not used.
   Upper bound: Bartholdi's weights (here a, b, c, d weigh 3, 3, 2, 1) shrink by the factor 5/6
   when an element is replaced by its two halves.
   Lower bound: the substitution a ↦ aca, b ↦ d, c ↦ b, d ↦ c acts as the given element on one
   half and inside a group of order 8 on the other, so γ(n)² ≤ 64 γ(6n + 2). -/
section TreeGrowth

theorem branch_mul (w : List Bool) : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    branch i (branch j w) = branch k w := by
  induction w with
  | nil => intros; rfl
  | cons x w ih =>
    intro i j k hij hjk hik
    cases x
    · by_cases hk : k = 2
      · have hi : i ≠ 2 := fun h => hik (h.trans hk.symm)
        have hj : j ≠ 2 := fun h => hjk (h.trans hk.symm)
        simp [branch, hi, hj, hk, flipHead_twice w]
      · by_cases hi : i = 2
        · have hj : j ≠ 2 := fun h => hij (hi.trans h.symm)
          simp [branch, hi, hj, hk]
        · have hj : j = 2 := by omega
          simp [branch, hi, hj, hk]
    · simp only [branch]
      rw [ih (i + 1) (j + 1) (k + 1) (by simpa using hij) (by simpa using hjk) (by simpa using hik)]

theorem bcd_sq (k : Fin 3) : bcd k * bcd k = 1 := Equiv.ext (branch_twice k)

theorem a_sq : a * a = 1 := Equiv.ext flipHead_twice

def letter : Option (Fin 3) → TreePerm
  | none => 1
  | some k => bcd k

def letterWeight : Option (Fin 3) → ℕ
  | none => 0
  | some k => 3 - k.val

theorem letters_merge : Grig.Merging letter letterWeight none where
  one := rfl
  weight := rfl
  mul := by
    rintro (_ | i) (_ | j)
    · exact ⟨none, (one_mul _).symm, by simp [letterWeight]⟩
    · exact ⟨some j, (one_mul _).symm, by simp [letterWeight]⟩
    · exact ⟨some i, (mul_one _).symm, by simp [letterWeight]⟩
    · by_cases h : i = j
      · subst h
        exact ⟨none, (bcd_sq i).symm, by simp [letterWeight]⟩
      · obtain ⟨k, hjk, hik, hw⟩ : ∃ k : Fin 3, j ≠ k ∧ i ≠ k ∧
            3 - k.val ≤ (3 - i.val) + (3 - j.val) := by
          revert i j; decide
        exact ⟨some k, Equiv.ext fun w => (branch_mul w i j k h hjk hik).symm, hw⟩

theorem reach_a {n : ℕ} (h : 3 ≤ n) : Grig.Reach a letter letterWeight n a := by
  have := (Grig.Reach.one (a := a) (κ := letter) (ω := letterWeight) 0).swap
  rw [mul_one] at this
  exact this.mono (by omega)

theorem reach_letter (i : Option (Fin 3)) :
    Grig.Reach a letter letterWeight (letterWeight i) (letter i) := by
  have := (Grig.Reach.one (a := a) (κ := letter) (ω := letterWeight) 0).letter i
  rwa [mul_one, zero_add] at this

def halves : Grig.SelfSimilar a letter letterWeight where
  Dec g σ u v := g [] = [] ∧ (∀ w, g (false :: w) = σ :: u w) ∧ (∀ w, g (true :: w) = (!σ) :: v w)
  s₀ i := i.elim 1 fun k => if k = 2 then 1 else a
  s₁ i := i.elim 1 fun k => bcd (k + 1)
  m₀ i := i.elim 0 fun k => if k = 2 then 0 else 3
  m₁ i := i.elim 0 fun k => letterWeight (some (k + 1))
  one := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  swap := by
    rintro g σ u v ⟨h, h₀, h₁⟩
    refine ⟨?_, fun w => ?_, fun w => ?_⟩
    · rw [Equiv.Perm.mul_apply, h]; rfl
    · rw [Equiv.Perm.mul_apply, h₀]; rfl
    · rw [Equiv.Perm.mul_apply, h₁]; rfl
  letter := by
    rintro (_ | k) g σ u v ⟨h, h₀, h₁⟩
    · refine ⟨?_, fun w => ?_, fun w => ?_⟩
      · rw [Equiv.Perm.mul_apply, h]; rfl
      · rw [Equiv.Perm.mul_apply, h₀]; cases σ <;> rfl
      · rw [Equiv.Perm.mul_apply, h₁]; cases σ <;> rfl
    · have key₀ : ∀ w, bcd k (false :: w) = false :: (if k = 2 then 1 else a : TreePerm) w := by
        intro w
        change false :: (if k = 2 then w else flipHead w) = _
        split_ifs <;> rfl
      have key₁ : ∀ w, bcd k (true :: w) = true :: bcd (k + 1) w := fun _ => rfl
      refine ⟨?_, fun w => ?_, fun w => ?_⟩
      · rw [Equiv.Perm.mul_apply, h]; rfl
      · rw [Equiv.Perm.mul_apply, h₀]
        cases σ
        · exact key₀ _
        · exact key₁ _
      · rw [Equiv.Perm.mul_apply, h₁]
        cases σ
        · exact key₁ _
        · exact key₀ _
  inj := by
    rintro g h σ u v ⟨hg, hg₀, hg₁⟩ ⟨hh, hh₀, hh₁⟩
    refine Equiv.ext fun w => ?_
    rcases w with _ | ⟨_ | _, w⟩
    · rw [hg, hh]
    · rw [hg₀, hh₀]
    · rw [hg₁, hh₁]
  reach₀ := by
    rintro (_ | k)
    · exact .one _
    · change Grig.Reach a letter letterWeight (if k = 2 then 0 else 3) (if k = 2 then 1 else a)
      split_ifs
      · exact .one _
      · exact reach_a le_rfl
  reach₁ := by
    rintro (_ | k)
    · exact .one _
    · exact reach_letter (some (k + 1))
  weight := by
    rintro (_ | k)
    · decide
    · revert k; decide

theorem ball_reached (n : ℕ) :
    (insert (1 : TreePerm) S) ^ n ⊆ Grig.reached a letter letterWeight (3 * n) := by
  have hs : ∀ s ∈ insert (1 : TreePerm) S, Grig.Reach a letter letterWeight 3 s := by
    rintro s (rfl | rfl | rfl | rfl | rfl)
    · exact .one _
    · exact reach_a le_rfl
    · exact (reach_letter (some 0)).mono (by decide)
    · exact (reach_letter (some 1)).mono (by decide)
    · exact (reach_letter (some 2)).mono (by decide)
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    rw [hg]
    exact .one _
  | succ n ih =>
    rw [pow_succ]
    rintro _ ⟨g, hg, s, h, rfl⟩
    exact (ih hg).mul (hs s h)

theorem volume_S_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (volume S n : ℝ) ≤ C * Real.exp (ε * n) := by
  obtain ⟨C, hC, h⟩ := halves.subexponential letters_merge (show 0 < ε / 3 by positivity)
  refine ⟨C, hC, fun n => ?_⟩
  have h1 : volume S n ≤ (Grig.reached a letter letterWeight (3 * n)).ncard :=
    Set.ncard_le_ncard (ball_reached n) (Grig.reached_finite letters_merge _)
  refine (Nat.cast_le.mpr h1).trans ((h (3 * n)).trans (le_of_eq ?_))
  congr 2
  push_cast
  ring

/- The lower bound. -/

def spin : TreePerm := a * bcd 2

theorem spin_pow : spin ^ 4 = 1 := by
  have h₀ : ∀ w, spin (false :: w) = true :: w := fun _ => rfl
  have h₁ : ∀ w, spin (true :: w) = false :: branch 0 w := fun _ => rfl
  refine Equiv.ext fun w => ?_
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rcases w with _ | ⟨_ | _, w⟩
  · rfl
  · rw [h₀, h₁, h₀, h₁, branch_twice 0 w]
  · rw [h₁, h₀, h₁, h₀, branch_twice 0 w]

/-- The dihedral group of order 8 generated by a and d. -/
def small : Set TreePerm := Set.range fun x : Fin 4 × Fin 2 => spin ^ x.1.val * a ^ x.2.val

theorem small_finite : small.Finite := Set.finite_range _

theorem small_card : small.ncard ≤ 8 := by
  rw [← Nat.card_coe_set_eq]
  refine (Finite.card_range_le _).trans ?_
  simp

theorem small_one : (1 : TreePerm) ∈ small := ⟨(0, 0), by simp⟩

theorem spin_mem (m : ℕ) : spin ^ m ∈ small ∧ spin ^ m * a ∈ small := by
  have h : spin ^ m = spin ^ (m % 4) := pow_eq_pow_mod m spin_pow
  rw [h]
  exact ⟨⟨(⟨m % 4, Nat.mod_lt _ (by decide)⟩, 0), by simp⟩,
    ⟨(⟨m % 4, Nat.mod_lt _ (by decide)⟩, 1), by simp⟩⟩

theorem small_mul_a {p : TreePerm} (hp : p ∈ small) : p * a ∈ small := by
  obtain ⟨⟨i, j⟩, rfl⟩ := hp
  dsimp only
  fin_cases j
  · simpa using (spin_mem i.val).2
  · simpa [mul_assoc, a_sq] using (spin_mem i.val).1

theorem small_mul_d {p : TreePerm} (hp : p ∈ small) : p * bcd 2 ∈ small := by
  have hd : bcd 2 = spin ^ 3 * a := by
    have h : spin * (spin ^ 3 * a) = a := by
      rw [← mul_assoc, ← pow_succ', spin_pow, one_mul]
    have h' : spin * bcd 2 = a := by rw [spin, mul_assoc, bcd_sq, mul_one]
    exact mul_left_cancel (h'.trans h.symm)
  obtain ⟨⟨i, j⟩, rfl⟩ := hp
  dsimp only
  fin_cases j
  · have := (spin_mem (i.val + 3)).2
    rw [pow_add, mul_assoc, ← hd] at this
    simpa using this
  · have := (spin_mem (i.val + 1)).1
    rw [pow_succ] at this
    simpa [mul_assoc, spin] using this

theorem lift_letter {s : TreePerm} (hs : s ∈ insert (1 : TreePerm) S) :
    ∃ t ∈ (insert (1 : TreePerm) S) ^ 3, ∃ q : TreePerm, (∀ p ∈ small, p * q ∈ small) ∧
      (∀ w, t (true :: w) = true :: s w) ∧ ∀ w, t (false :: w) = false :: q w := by
  have h1 : (1 : TreePerm) ∈ insert (1 : TreePerm) S := Set.mem_insert _ _
  have ha : a ∈ insert (1 : TreePerm) S := by simp [S]
  have hb (k : Fin 3) : bcd k ∈ insert (1 : TreePerm) S := by fin_cases k <;> simp [S]
  have h3 : ∀ x ∈ insert (1 : TreePerm) S, x ∈ (insert (1 : TreePerm) S) ^ 3 := by
    intro x hx
    have := Set.pow_subset_pow_right h1 (show 1 ≤ 3 by decide) (show x ∈ _ ^ 1 by rwa [pow_one])
    exact this
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, h3 1 h1, 1, fun p hp => by rwa [mul_one], fun _ => rfl, fun _ => rfl⟩
  · refine ⟨a * bcd 1 * a, ?_, bcd 2, fun p hp => small_mul_d hp, fun _ => rfl, fun _ => rfl⟩
    rw [pow_succ, pow_succ, pow_one]
    exact Set.mul_mem_mul (Set.mul_mem_mul ha (hb 1)) ha
  · exact ⟨bcd 2, h3 _ (hb 2), 1, fun p hp => by rwa [mul_one], fun _ => rfl, fun _ => rfl⟩
  · exact ⟨bcd 0, h3 _ (hb 0), a, fun p hp => small_mul_a hp, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨bcd 1, h3 _ (hb 1), a, fun p hp => small_mul_a hp, fun _ => rfl, fun _ => rfl⟩

theorem lift_ball (n : ℕ) : ∀ g ∈ (insert (1 : TreePerm) S) ^ n,
    ∃ t ∈ (insert (1 : TreePerm) S) ^ (3 * n), ∃ p ∈ small,
      (∀ w, t (true :: w) = true :: g w) ∧ ∀ w, t (false :: w) = false :: p w := by
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    exact ⟨1, by simp, 1, small_one, fun _ => by rw [hg]; rfl, fun _ => rfl⟩
  | succ n ih =>
    rw [pow_succ]
    rintro _ ⟨g, hg, s, hs, rfl⟩
    obtain ⟨t, ht, p, hp, h₁, h₀⟩ := ih g hg
    obtain ⟨t', ht', q, hq, h₁', h₀'⟩ := lift_letter hs
    refine ⟨t * t', ?_, p * q, hq p hp, fun w => ?_, fun w => ?_⟩
    · rw [show 3 * (n + 1) = 3 * n + 3 by ring, pow_add]
      exact Set.mul_mem_mul ht ht'
    · rw [Equiv.Perm.mul_apply, h₁', h₁]; rfl
    · rw [Equiv.Perm.mul_apply, h₀', h₀]; rfl

theorem volume_square (n : ℕ) : volume S n ^ 2 ≤ 64 * volume S (6 * n + 2) := by
  let B := (insert (1 : TreePerm) S) ^ n
  let B' := (insert (1 : TreePerm) S) ^ (6 * n + 2)
  have : Finite ↥B := ball_finite S_finite n
  have : Finite ↥B' := ball_finite S_finite _
  have : Finite ↥small := small_finite
  choose t ht p hp h₁ h₀ using lift_ball n
  have ha : a ∈ insert (1 : TreePerm) S := by simp [S]
  have hmem : ∀ x y : ↥B, t x x.2 * a * t y y.2 * a ∈ B' := by
    intro x y
    change _ ∈ (insert (1 : TreePerm) S) ^ (6 * n + 2)
    rw [show 6 * n + 2 = 3 * n + 1 + 3 * n + 1 by ring, pow_succ, pow_add, pow_succ]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (ht _ _) ha) (ht _ _)) ha
  let f : ↥B × ↥B → ↥B' × ↥small × ↥small := fun z =>
    (⟨_, hmem z.1 z.2⟩, ⟨p z.1 z.1.2, hp _ _⟩, ⟨p z.2 z.2.2, hp _ _⟩)
  have e₁ : ∀ (x y : ↥B) w, (t x x.2 * a * t y y.2 * a) (true :: w) =
      true :: (x.1 * p y y.2) w := by
    intro x y w
    simp only [Equiv.Perm.mul_apply]
    rw [show a (true :: w) = false :: w from rfl, h₀,
      show a (false :: p y y.2 w) = true :: p y y.2 w from rfl, h₁]
  have e₀ : ∀ (x y : ↥B) w, (t x x.2 * a * t y y.2 * a) (false :: w) =
      false :: (p x x.2 * y.1) w := by
    intro x y w
    simp only [Equiv.Perm.mul_apply]
    rw [show a (false :: w) = true :: w from rfl, h₁,
      show a (true :: y.1 w) = false :: y.1 w from rfl, h₀]
  have hf : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h1 : t x x.2 * a * t y y.2 * a = t x' x'.2 * a * t y' y'.2 * a :=
      congrArg (fun z : ↥B' × ↥small × ↥small => z.1.1) h
    have h2 : p x x.2 = p x' x'.2 := congrArg (fun z : ↥B' × ↥small × ↥small => z.2.1.1) h
    have h3 : p y y.2 = p y' y'.2 := congrArg (fun z : ↥B' × ↥small × ↥small => z.2.2.1) h
    have hx : x.1 * p y y.2 = x'.1 * p y' y'.2 := Equiv.ext fun w =>
      (List.cons.inj ((e₁ x y w).symm.trans ((DFunLike.congr_fun h1 _).trans (e₁ x' y' w)))).2
    have hy : p x x.2 * y.1 = p x' x'.2 * y'.1 := Equiv.ext fun w =>
      (List.cons.inj ((e₀ x y w).symm.trans ((DFunLike.congr_fun h1 _).trans (e₀ x' y' w)))).2
    rw [h3] at hx
    rw [h2] at hy
    exact Prod.ext (Subtype.ext (mul_right_cancel hx)) (Subtype.ext (mul_left_cancel hy))
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq] at h
  have h8 := small_card
  calc volume S n ^ 2 = B.ncard * B.ncard := sq _
    _ ≤ B'.ncard * (small.ncard * small.ncard) := h
    _ ≤ B'.ncard * (8 * 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h8 h8)
    _ = 64 * volume S (6 * n + 2) := mul_comm _ _

/-- The group is infinite: the stabilizer of a half maps onto it, but does not contain a. -/
theorem closure_infinite : Infinite ↥(Subgroup.closure S) := by
  let Γ := Subgroup.closure S
  let K : Subgroup TreePerm :=
    { carrier := {h | ∃ g ∈ Γ, ∀ w, g (true :: w) = true :: h w}
      one_mem' := ⟨1, Γ.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro h h' ⟨g, hg, e⟩ ⟨g', hg', e'⟩
        exact ⟨g * g', Γ.mul_mem hg hg', fun w => by
          rw [Equiv.Perm.mul_apply, e', e]; rfl⟩
      inv_mem' := by
        rintro h ⟨g, hg, e⟩
        refine ⟨g⁻¹, Γ.inv_mem hg, fun w => ?_⟩
        rw [Equiv.Perm.inv_eq_iff_eq, e]
        exact congrArg (true :: ·) (h.apply_symm_apply w).symm }
  have hSΓ : ∀ s ∈ S, s ∈ Γ := fun s hs => Subgroup.subset_closure hs
  have ha : a ∈ Γ := hSΓ _ (by simp [S])
  have hb (k : Fin 3) : bcd k ∈ Γ := hSΓ _ (by fin_cases k <;> simp [S])
  have hK : Γ ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro s (rfl | rfl | rfl | rfl)
    · exact ⟨a * bcd 1 * a, Γ.mul_mem (Γ.mul_mem ha (hb 1)) ha, fun _ => rfl⟩
    · exact ⟨bcd 2, hb 2, fun _ => rfl⟩
    · exact ⟨bcd 0, hb 0, fun _ => rfl⟩
    · exact ⟨bcd 1, hb 1, fun _ => rfl⟩
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hK' : ∀ h : ↥Γ, ∃ g : ↥Γ, ∀ w, g.1 (true :: w) = true :: h.1 w := by
    intro h
    obtain ⟨g, hg, e⟩ := hK h.2
    exact ⟨⟨g, hg⟩, e⟩
  choose f hf using hK'
  have hinj : Function.Injective f := by
    intro x y e
    refine Subtype.ext (Equiv.ext fun w => ?_)
    have h := hf x w
    rw [e, hf y w] at h
    exact (List.cons.inj h).2.symm
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj ⟨a, ha⟩
  have h := hf x []
  rw [hx] at h
  exact Bool.false_ne_true (List.cons.inj h).1

theorem volume_linear (n : ℕ) : n + 1 ≤ volume S n := by
  classical
  let X : Finset TreePerm := (S_finite.insert 1).toFinset
  have hX : (X : Set TreePerm) = insert 1 S := Set.Finite.coe_toFinset _
  have h1 : (1 : TreePerm) ∈ X := by
    rw [← Finset.mem_coe, hX]; exact Set.mem_insert _ _
  have hi : (Subgroup.closure (X : Set TreePerm) : Set TreePerm).Infinite := by
    rw [hX, Subgroup.closure_insert_one]
    exact Set.infinite_coe_iff.mp closure_infinite
  have h := Finset.add_one_le_card_pow h1 hi n
  rwa [← Set.ncard_coe_finset, Finset.coe_pow, hX] at h

theorem volume_S_mono : Monotone (volume S) := fun _ _ h =>
  Set.ncard_le_ncard (Set.pow_subset_pow_right (Set.mem_insert _ _) h) (ball_finite S_finite _)

/-- Squaring the volume at bounded cost in the radius beats every power. -/
theorem super_of_square {u : ℕ → ℕ} (hm : Monotone u) (h1 : ∀ n, n + 1 ≤ u n)
    (h : ∀ n, u n ^ 2 ≤ 64 * u (6 * n + 2)) (d : ℕ) :
    Tendsto (fun n : ℕ => (u n : ℝ) / (n : ℝ) ^ d) atTop atTop := by
  have key : ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ^ (2 ^ j) ≤ u n := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, one_pos, fun n => ?_⟩
      rw [pow_zero, pow_one, one_mul]
      exact_mod_cast (Nat.le_succ n).trans (h1 n)
    | succ j ih =>
      obtain ⟨c, hc, hn⟩ := ih
      let e := 2 ^ (j + 1)
      have he : e = 2 ^ j * 2 := pow_succ 2 j
      refine ⟨min (c ^ 2 / 64 / 48 ^ e) (1 / 8 ^ e), by positivity, fun n => ?_⟩
      by_cases h8 : n < 8
      · have hn8 : (n : ℝ) ^ e ≤ 8 ^ e :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast h8.le) e
        calc min (c ^ 2 / 64 / 48 ^ e) (1 / 8 ^ e) * (n : ℝ) ^ e ≤ 1 / 8 ^ e * 8 ^ e :=
              mul_le_mul (min_le_right _ _) hn8 (by positivity) (by positivity)
          _ = 1 := by field_simp
          _ ≤ u n := by exact_mod_cast (Nat.le_add_left 1 n).trans (h1 n)
      · obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, 6 * m + 2 ≤ n ∧ n ≤ 48 * m := ⟨(n - 2) / 6, by omega, by omega⟩
        have e1 : (n : ℝ) / 48 ≤ m := by
          rw [div_le_iff₀ (by norm_num), mul_comm]
          exact_mod_cast hm2
        have e2 : (u m : ℝ) ^ 2 ≤ 64 * u n := by
          exact_mod_cast (h m).trans (Nat.mul_le_mul_left 64 (hm hm1))
        have e3 : (c * (m : ℝ) ^ 2 ^ j) ^ 2 ≤ (u m : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hn m) 2
        have e4 : ((n : ℝ) / 48) ^ e ≤ (m : ℝ) ^ e := pow_le_pow_left₀ (by positivity) e1 e
        calc min (c ^ 2 / 64 / 48 ^ e) (1 / 8 ^ e) * (n : ℝ) ^ e ≤
              c ^ 2 / 64 / 48 ^ e * (n : ℝ) ^ e :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = c ^ 2 / 64 * ((n : ℝ) / 48) ^ e := by rw [div_pow]; ring
          _ ≤ c ^ 2 / 64 * (m : ℝ) ^ e := mul_le_mul_of_nonneg_left e4 (by positivity)
          _ = (c * (m : ℝ) ^ 2 ^ j) ^ 2 / 64 := by rw [he, pow_mul]; ring
          _ ≤ u n := by linarith
  obtain ⟨c, hc, hn⟩ := key d
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop 1] with n h1n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hn n)
  rw [mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 Nat.lt_two_pow_self) hc.le

end TreeGrowth

/- The two limits for the generators of the perfect group Q. -/
section Estimates

variable {H K : Type} [Group H] [Group K] {X : Set H} {Y : Set K}

theorem super_of_volume_le (h : ∀ n, volume X n ≤ volume Y n)
    (hx : superpolynomial X) : superpolynomial Y := by
  intro d
  refine tendsto_atTop_mono' atTop ?_ (hx d)
  exact Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (h n)) (by positivity)

theorem sub_T : subexponential T := by
  unfold subexponential
  rw [tendsto_order]
  constructor
  · intro e he
    exact Eventually.of_forall fun n => he.trans_le (div_nonneg (Real.log_nonneg
      (by exact_mod_cast (volume_pos T_finite n : 1 ≤ volume T n))) (Nat.cast_nonneg _))
  · intro e he
    obtain ⟨C, hC, h⟩ := volume_S_exp (show 0 < e / 10 by positivity)
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h₁ : Tendsto (fun n : ℕ => (Real.log (Nat.card A5) + 5 * Real.log C) / (n : ℝ)) atTop
        (𝓝 0) := tendsto_const_nhds.div_atTop ht
    filter_upwards [h₁.eventually_lt_const (half_pos he), eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hpos : 0 < (volume T n : ℝ) := by exact_mod_cast volume_pos T_finite n
    have ha5 : 0 < (Nat.card A5 : ℝ) := by exact_mod_cast (Nat.card_pos (α := A5))
    have hvol : (volume T n : ℝ) ≤ (Nat.card A5 : ℝ) * (C * Real.exp (e / 10 * n)) ^ 5 := by
      apply le_trans (b := (Nat.card A5 : ℝ) * (volume S n : ℝ) ^ 5)
      · exact_mod_cast volume_upper n
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h n) _) ha5.le
    have hlog := Real.log_le_log hpos hvol
    rw [Real.log_mul ha5.ne' (by positivity), Real.log_pow, Real.log_mul hC.ne' (by positivity),
      Real.log_exp] at hlog
    push_cast at hlog
    rw [div_lt_iff₀ hn'] at hn ⊢
    nlinarith

theorem growth_Q : superpolynomial letters ∧ subexponential letters := by
  have hsup : superpolynomial T :=
    super_of_volume_le volume_lower (super_of_square volume_S_mono volume_linear volume_square)
  have hsub := sub_T
  unfold superpolynomial subexponential at *
  rw [volume_letters]
  exact ⟨hsup, hsub⟩

end Estimates

theorem solution :
    Group.FG E ∧ commutator E = ⊤ ∧
    intermediateGrowth E ∧ trivialSchurMultiplier E := by
  obtain ⟨hlo, hup⟩ := growth_Q
  have cover : commutator E = ⊤ ∧ ∃ p : E →* ↥Q, universalCentralExtension p :=
    free_cover evaluation.rangeRestrict evaluation.rangeRestrict_surjective Q_perfect
      evaluation.ker evaluation.ker_rangeRestrict.symm
  obtain ⟨hd, p, hp⟩ := cover
  obtain ⟨L, hL, hi⟩ := lift_generators p hp.1 hd letters_generate
  refine ⟨Group.fg_iff.mpr ⟨L, hL.2.2, hL.1⟩, hd, ⟨L, hL, ?_, ?_⟩,
    universal_multiplier_trivial p hp hd⟩
  · apply super_of_volume_le (volume_image_le p hL.1)
    rwa [hi]
  · apply central_subexponential p hp.1 hL.1
    rwa [hi]

end Kourovka1787
