module
public import Mathlib

/-
Kourovka Notebook 7.49: for every prime p a finitely generated group G of subexponential growth
with an infinite minimal normal subgroup N that is an elementary abelian p-group. The growth of N
inside G has root limit 1, so it is not exponential. The main theorem has no hypotheses;
everything is proved here from Mathlib.

G is the permutational wreath product of a finite group over the orbit of the ray 1111… under the
first Grigorchuk group. That this product has subexponential growth is a theorem of Bartholdi and
Erschler; the section Lamps proves the case of a finite lamp group. The proof is Grigorchuk's
contraction argument for the action on pairs (ray, lamp value).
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

end

namespace Kourovka749

-- Identity letters pad words of length at most n to length n.
def wordBall {G : Type*} [Group G] (T : Finset G) (n : ℕ) : Set G :=
  (insert 1 ((T : Set G) ∪ (T : Set G)⁻¹)) ^ n

def rootLimitOne (v : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (v n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (1 : ℝ))

def subexponential (G : Type*) [Group G] : Prop :=
  ∀ T : Finset G, Subgroup.closure (T : Set G) = ⊤ →
    rootLimitOne (fun n => (wordBall T n).ncard)

-- The restricted base, with pointwise multiplication.
def lamps (X H : Type*) [Group H] : Subgroup (X → H) where
  carrier := {f | {x | f x ≠ 1}.Finite}
  one_mem' := by
    change {_x : X | (1 : H) ≠ 1}.Finite
    simp
  mul_mem' := by
    intro f g hf hg
    change {x | f x ≠ 1}.Finite at hf
    change {x | g x ≠ 1}.Finite at hg
    change {x | f x * g x ≠ 1}.Finite
    refine (hf.union hg).subset ?_
    intro x hx
    change f x * g x ≠ 1 at hx
    change f x ≠ 1 ∨ g x ≠ 1
    by_cases e : f x = 1
    · right
      simpa only [e, one_mul] using hx
    · exact Or.inl e
  inv_mem' := by
    intro f hf
    change {x | f x ≠ 1}.Finite at hf
    change {x | (f x)⁻¹ ≠ 1}.Finite
    simpa using hf

-- With g • y denoting y g⁻¹, this sends f to the function y ↦ f (y g).
def shift {Γ X H : Type*} [Group Γ] [MulAction Γ X] [Group H]
    (g : Γ) (f : lamps X H) : lamps X H :=
  ⟨fun x => f.val (g⁻¹ • x), by
    have hf : {x | f.val x ≠ 1}.Finite := f.property
    change {x | f.val (g⁻¹ • x) ≠ 1}.Finite
    refine (hf.image (fun y => g • y)).subset ?_
    intro x hx
    exact ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩⟩

def permute (Γ X H : Type*) [Group Γ] [MulAction Γ X] [Group H] :
    Γ →* MulAut (lamps X H) where
  toFun g :=
    { toFun := shift g
      invFun := shift g⁻¹
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        change f.val (g⁻¹ • ((g⁻¹)⁻¹ • x)) = f.val x
        rw [inv_inv, inv_smul_smul]
      right_inv := by
        intro f
        apply Subtype.ext
        funext x
        change f.val ((g⁻¹)⁻¹ • (g⁻¹ • x)) = f.val x
        rw [inv_inv, smul_inv_smul]
      map_mul' := by intros; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val ((1 : Γ)⁻¹ • x) = f.val x
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val ((g * h)⁻¹ • x) = f.val (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

abbrev wreath (Γ X H : Type*) [Group Γ] [MulAction Γ X] [Group H] :=
  SemidirectProduct (lamps X H) Γ (permute Γ X H)

-- The boundary action of the first Grigorchuk group.
abbrev Ray := ℕ → Bool

def rest (x : Ray) : Ray := fun n => x (n + 1)

def rootSwap (x : Ray) : ℕ → Bool
  | 0 => !(x 0)
  | n + 1 => x (n + 1)

-- States 0, 1, 2 are b = (a,c), c = (a,d), d = (1,b).
def stateMap (i : ℕ) (x : Ray) : ℕ → Bool
  | 0 => x 0
  | n + 1 =>
    if x 0 = true then stateMap ((i + 1) % 3) (rest x) n
    else if i = 2 then rest x n else rootSwap (rest x) n

theorem rootSwap_sq (x : Ray) : rootSwap (rootSwap x) = x := by
  funext n
  cases n <;> simp [rootSwap]

theorem rest_stateMap (i : ℕ) (x : Ray) :
    rest (stateMap i x) =
      if x 0 = true then stateMap ((i + 1) % 3) (rest x)
      else if i = 2 then rest x else rootSwap (rest x) := by
  funext n
  change stateMap i x (n + 1) = _
  by_cases h : x 0 = true
  · simp only [stateMap, ite_eq_left h]
  · by_cases e : i = 2
    · simp only [stateMap, ite_eq_right h, ite_eq_left e]
    · simp only [stateMap, ite_eq_right h, ite_eq_right e]

theorem stateMap_sq (i : ℕ) (x : Ray) : stateMap i (stateMap i x) = x := by
  funext n
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    change rest (stateMap i (stateMap i x)) n = rest x n
    rw [rest_stateMap, show stateMap i x 0 = x 0 from rfl, rest_stateMap]
    by_cases h : x 0 = true
    · simp only [ite_eq_left h, ih]
    · by_cases e : i = 2
      · simp only [ite_eq_right h, ite_eq_left e]
      · simp only [ite_eq_right h, ite_eq_right e, rootSwap_sq]

def genA : Equiv.Perm Ray :=
  ⟨rootSwap, rootSwap, rootSwap_sq, rootSwap_sq⟩

def genBCD (i : ℕ) : Equiv.Perm Ray :=
  ⟨stateMap i, stateMap i, stateMap_sq i, stateMap_sq i⟩

abbrev Grig : Type :=
  ↥(Subgroup.closure ({genA, genBCD 0, genBCD 1, genBCD 2} : Set (Equiv.Perm Ray)))

abbrev orbitX : Set Ray := MulAction.orbit Grig (fun _ : ℕ => true)

-- Growth comparisons. The ambient hypothesis already applies to each generating set.
section Growth

variable {G : Type*} [Group G]

theorem finite_ball (T : Finset G) (n : ℕ) : (wordBall T n).Finite := by
  unfold wordBall
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul ((T.finite_toSet.union T.finite_toSet.inv).insert 1)

theorem one_in_ball (T : Finset G) (n : ℕ) : (1 : G) ∈ wordBall T n :=
  Set.one_mem_pow (Set.mem_insert _ _)

theorem fixed_roots {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ (n : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
  simpa only [Real.rpow_zero] using
    (tendsto_const_nhds (x := c)).rpow (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Or.inl hc.ne')

theorem root_comparison {v w : ℕ → ℕ} (pos : ∀ n, 0 < v n)
    (le : ∀ n, v n ≤ w n) (hw : rootLimitOne w) : rootLimitOne v := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw ?_ ?_
  · intro n
    apply Real.one_le_rpow _ (by positivity)
    exact_mod_cast Nat.succ_le_of_lt (pos n)
  · intro n
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast le n

theorem finite_subexp (G : Type*) [Group G] [Finite G] : subexponential G := by
  intro T _
  apply root_comparison (w := fun _ => Nat.card G)
  · intro n
    exact (Set.ncard_pos (finite_ball T n)).mpr ⟨1, one_in_ball T n⟩
  · exact fun n => Set.ncard_le_card (wordBall T n)
  · exact fixed_roots (by exact_mod_cast (Nat.card_pos (α := G)))

theorem no_exp_bound {v : ℕ → ℕ} (hv : rootLimitOne v) :
    ¬ ∃ c a : ℝ, 0 < c ∧ 1 < a ∧ ∀ᶠ n : ℕ in atTop, c * a ^ n ≤ (v n : ℝ) := by
  rintro ⟨c, a, hc, ha, h⟩
  have ha' : 0 < a := lt_trans zero_lt_one ha
  have lim : Tendsto (fun n : ℕ => c ^ (n : ℝ)⁻¹ * a) atTop (𝓝 a) := by
    simpa only [one_mul] using (fixed_roots hc).mul_const a
  apply ha.not_ge
  apply le_of_tendsto_of_tendsto lim hv
  filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
  have ne : (n : ℝ) ≠ 0 := by positivity
  have hle := Real.rpow_le_rpow (by positivity) hn (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast_mul ha'.le,
    mul_inv_cancel₀ ne, Real.rpow_one] at hle
  exact hle

theorem relative_growth (N : Subgroup G) (hg : subexponential G)
    (T : Finset G) (hT : Subgroup.closure (T : Set G) = ⊤) :
    let v := fun n => ((N : Set G) ∩ wordBall T n).ncard
    rootLimitOne v ∧
      ¬ ∃ c a : ℝ, 0 < c ∧ 1 < a ∧ ∀ᶠ n : ℕ in atTop, c * a ^ n ≤ (v n : ℝ) := by
  intro v
  have h : rootLimitOne v := by
    refine root_comparison ?_ ?_ (hg T hT)
    · intro n
      exact (Set.ncard_pos ((finite_ball T n).inter_of_right _)).mpr
        ⟨1, N.one_mem, one_in_ball T n⟩
    · exact fun n => Set.ncard_le_ncard Set.inter_subset_right (finite_ball T n)
  exact ⟨h, no_exp_bound h⟩

end Growth

open SemidirectProduct

-- Properties needed of the translation subgroup of a lamp group.
structure LampConditions {H : Type} [Group H] (p : ℕ) (V : Subgroup H) : Prop where
  normal : V.Normal
  comm : ∀ v ∈ V, ∀ w ∈ V, v * w = w * v
  power : ∀ v ∈ V, v ^ p = 1
  nonzero : ∃ v ∈ V, v ≠ 1
  moves : ∀ v ∈ V, v ≠ 1 → ∃ h : H, h * v * h⁻¹ ≠ v
  trans : ∀ v ∈ V, v ≠ 1 → ∀ w ∈ V, w ≠ 1 → ∃ h : H, h * v * h⁻¹ = w

section Affine

variable (K : Type) [Field K]

def scales : Kˣ →* MulAut (Multiplicative K) where
  toFun u := AddEquiv.toMultiplicative (AddAut.mulLeft u).toAdd
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact congrArg Multiplicative.ofAdd (one_mul x.toAdd)
  map_mul' u v := by
    apply MulEquiv.ext
    intro x
    exact congrArg Multiplicative.ofAdd (mul_assoc (u : K) (v : K) x.toAdd)

abbrev Aff := SemidirectProduct (Multiplicative K) Kˣ (scales K)

def translations : Subgroup (Aff K) := inl.range

theorem scale_conj (u : Kˣ) (x : Multiplicative K) :
    (inr u : Aff K) * inl x * (inr u)⁻¹ = inl (Multiplicative.ofAdd (u.val * x.toAdd)) := by
  rw [← map_inv, ← inl_aut]
  rfl

theorem affine_conditions [Nontrivial Kˣ] (p : ℕ) [CharP K p] :
    LampConditions p (translations K) where
  normal := by
    rw [translations, range_inl_eq_ker_rightHom]
    infer_instance
  comm := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm x y]
  power := by
    rintro _ ⟨x, rfl⟩
    have he : x ^ p = 1 := toAdd_eq_zero.mp (by
      rw [toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul])
    rw [← map_pow, he, map_one]
  nonzero := by
    refine ⟨inl (Multiplicative.ofAdd (1 : K)), ⟨_, rfl⟩, fun h => (one_ne_zero : (1 : K) ≠ 0) ?_⟩
    exact congrArg (fun z : Aff K => z.left.toAdd) h
  moves := by
    rintro _ ⟨x, rfl⟩ hx
    have hx' : x.toAdd ≠ 0 := fun e => hx (by rw [toAdd_eq_zero.mp e, map_one])
    obtain ⟨u, hu⟩ := exists_ne (1 : Kˣ)
    refine ⟨inr u, fun e => hu ?_⟩
    rw [scale_conj] at e
    have hux : u.val * x.toAdd = x.toAdd := congrArg (fun z : Aff K => z.left.toAdd) e
    apply Units.ext
    apply mul_right_cancel₀ hx'
    exact hux.trans (one_mul _).symm
  trans := by
    rintro _ ⟨x, rfl⟩ hx _ ⟨y, rfl⟩ hy
    have hx' : x.toAdd ≠ 0 := fun e => hx (by rw [toAdd_eq_zero.mp e, map_one])
    have hy' : y.toAdd ≠ 0 := fun e => hy (by rw [toAdd_eq_zero.mp e, map_one])
    refine ⟨inr (Units.mk0 (y.toAdd / x.toAdd) (div_ne_zero hy' hx')), ?_⟩
    rw [scale_conj, Units.val_mk0, div_mul_cancel₀ _ hx']
    rfl

theorem finite_aff [Finite K] : Finite (Aff K) :=
  Finite.of_equiv (Multiplicative K × Kˣ) equivProd.symm

theorem enough_scalars (p : ℕ) [hp : Fact p.Prime] : Nontrivial (GaloisField p 2)ˣ := by
  apply Finite.one_lt_card_iff_nontrivial.mp
  rw [Nat.card_units, GaloisField.card p 2 (by decide)]
  have h := hp.out.two_le
  have hsq : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h 2
  omega

end Affine

section Coordinates

variable {X H : Type} [Group H]

-- Inclusion of one coordinate in the finite-support group.
noncomputable def spot (x : X) : H →* lamps X H := by
  classical
  exact {
    toFun := fun v => ⟨fun y => if y = x then v else 1, by
      apply (Set.finite_singleton x).subset
      intro y hy
      change (if y = x then v else 1) ≠ 1 at hy
      exact of_not_not (fun h => hy (ite_eq_right h))⟩
    map_one' := by
      apply Subtype.ext
      funext y
      change (if y = x then (1 : H) else 1) = 1
      simp
    map_mul' := by
      intro u v
      apply Subtype.ext
      funext y
      change (if y = x then u * v else 1) =
        (if y = x then u else 1) * (if y = x then v else 1)
      split <;> simp }

theorem spot_here (x : X) (v : H) : (spot x v).val x = v := by
  classical
  exact ite_eq_left rfl

theorem spot_away {x y : X} (h : y ≠ x) (v : H) : (spot x v).val y = 1 := by
  classical
  exact ite_eq_right h

theorem spot_mem (V : Subgroup H) (x : X) {v : H} (hv : v ∈ V) (y : X) :
    (spot x v).val y ∈ V := by
  by_cases h : y = x
  · rw [h, spot_here]; exact hv
  · rw [spot_away h]; exact V.one_mem

-- Peel off one coordinate at a time; no commutativity is needed.
theorem from_spots (U : Subgroup (lamps X H)) (V : Subgroup H)
    (hu : ∀ x : X, ∀ v ∈ V, spot x v ∈ U) (f : lamps X H)
    (hf : ∀ x, f.val x ∈ V) : f ∈ U := by
  suffices aux : ∀ s : Set X, s.Finite → ∀ a : lamps X H,
      (∀ x, a.val x ∈ V) → (∀ x, x ∉ s → a.val x = 1) → a ∈ U by
    exact aux {x | f.val x ≠ 1} f.property f hf (fun _ h => of_not_not h)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro a _ ha
    have e : a = 1 := Subtype.ext (funext fun x => ha x (Set.notMem_empty x))
    rw [e]; exact U.one_mem
  | @insert x s _ _ ih =>
    intro a hav ha
    let b := spot x (a.val x)
    have hr : b⁻¹ * a ∈ U := by
      apply ih
      · intro y
        exact V.mul_mem (V.inv_mem (spot_mem V x (hav x) y)) (hav y)
      · intro y hy
        change ((spot x (a.val x)).val y)⁻¹ * a.val y = 1
        by_cases e : y = x
        · rw [e, spot_here, inv_mul_cancel]
        · rw [spot_away e, ha y (by simp [e, hy]), inv_one, one_mul]
    simpa only [b, mul_inv_cancel_left] using U.mul_mem (hu x _ (hav x)) hr

variable {Γ : Type} [Group Γ] [MulAction Γ X]

theorem move_spot (g : Γ) (x : X) (v : H) :
    (inr g : wreath Γ X H) * inl (spot x v) * (inr g)⁻¹ = inl (spot (g • x) v) := by
  rw [← map_inv, ← inl_aut]
  apply congrArg inl
  apply Subtype.ext
  funext y
  change (spot x v).val (g⁻¹ • y) = (spot (g • x) v).val y
  by_cases e : y = g • x
  · rw [e, inv_smul_smul, spot_here, spot_here]
  · rw [spot_away e, spot_away]
    intro h
    exact e ((smul_inv_smul g y).symm.trans (congrArg (g • ·) h))

theorem wreath_fg (Γ X H : Type) [Group Γ] [MulAction Γ X] [Group H]
    [Group.FG Γ] [MulAction.IsPretransitive Γ X] [Finite H] (x : X) :
    Group.FG (wreath Γ X H) := by
  obtain ⟨s, hs, fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG Γ)
  let A : Set (wreath Γ X H) := inr '' s ∪ Set.range (fun v : H => inl (spot x v))
  refine Group.fg_iff.mpr ⟨A, ?_, (fin.image _).union (Set.finite_range _)⟩
  let U := Subgroup.closure A
  have right : ∀ g : Γ, inr g ∈ U := by
    have sub : Subgroup.closure s ≤ U.comap inr := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      exact Subgroup.subset_closure (k := A) (Or.inl ⟨g, hg, rfl⟩)
    rw [hs] at sub
    exact fun g => sub (Subgroup.mem_top g)
  have left : ∀ f : lamps X H, inl f ∈ U := by
    intro f
    refine from_spots (U.comap inl) ⊤ ?_ f (fun _ => Subgroup.mem_top _)
    intro y v _
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ x y
    have hx : inl (spot x v) ∈ U := Subgroup.subset_closure (k := A) (Or.inr ⟨v, rfl⟩)
    rw [Subgroup.mem_comap, ← move_spot]
    exact U.mul_mem (U.mul_mem (right g) hx) (U.inv_mem (right g))
  apply top_unique
  intro w _
  rw [← inl_left_mul_inr_right w]
  exact U.mul_mem (left _) (right _)

end Coordinates

section Base

variable {H : Type} [Group H] {p : ℕ}

def valued (X : Type) (V : Subgroup H) : Subgroup (lamps X H) where
  carrier := {f | ∀ x, f.val x ∈ V}
  one_mem' := fun _ => V.one_mem
  mul_mem' ha hb := fun x => V.mul_mem (ha x) (hb x)
  inv_mem' ha := fun x => V.inv_mem (ha x)

def base (Γ X : Type) [Group Γ] [MulAction Γ X] (V : Subgroup H) :
    Subgroup (wreath Γ X H) := (valued X V).map inl

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {V : Subgroup H}

theorem base_normal (hv : LampConditions p V) : (base Γ X V).Normal := by
  constructor
  rintro _ ⟨f, hf, rfl⟩ a
  change ∀ y, f.val y ∈ V at hf
  refine ⟨a.left * permute Γ X H a.right f * a.left⁻¹, ?_, ?_⟩
  · intro x
    exact hv.normal.conj_mem _ (hf (a.right⁻¹ • x)) (a.left.val x)
  · rw [map_mul, map_mul, inl_aut, map_inv, map_inv]
    rw [← mul_assoc, ← mul_assoc, inl_left_mul_inr_right]
    rw [mul_assoc, ← mul_inv_rev, inl_left_mul_inr_right]

theorem base_comm (hv : LampConditions p V) :
    ∀ x y : base Γ X V, x * y = y * x := by
  rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
  apply Subtype.ext
  change (inl f : wreath Γ X H) * inl g = inl g * inl f
  rw [← map_mul, ← map_mul]
  apply congrArg inl
  exact Subtype.ext (funext fun x => hv.comm _ (hf x) _ (hg x))

theorem base_power (hv : LampConditions p V) :
    ∀ x : base Γ X V, x ^ p = 1 := by
  rintro ⟨_, f, hf, rfl⟩
  apply Subtype.ext
  change (inl f : wreath Γ X H) ^ p = 1
  have e : f ^ p = 1 := by
    apply Subtype.ext
    funext x
    rw [Subgroup.coe_pow, Pi.pow_apply]
    exact hv.power _ (hf x)
  rw [← map_pow, e, map_one]

theorem base_infinite [Infinite X] (hv : LampConditions p V) : Infinite (base Γ X V) := by
  obtain ⟨v, hvV, hne⟩ := hv.nonzero
  let place : X → base Γ X V := fun x => ⟨inl (spot x v), spot x v, spot_mem V x hvV, rfl⟩
  apply Infinite.of_injective place
  intro x y h
  have he : (spot x v).val x = (spot y v).val x :=
    congrArg (fun z : base Γ X V => z.val.left.val x) h
  by_contra ne
  rw [spot_here, spot_away ne] at he
  exact hne he

-- A commutator with one lamp removes all other coordinates. Conjugation
-- inside that lamp then recovers every value in the translation subgroup.
theorem isolate (hv : LampConditions p V) (U : Subgroup (lamps X H)) (hn : U.Normal)
    (f : lamps X H) (hf : f ∈ U) (x : X) (hfx : f.val x ∈ V) (hne : f.val x ≠ 1) :
    ∀ v ∈ V, spot x v ∈ U := by
  obtain ⟨h, hh⟩ := hv.moves _ hfx hne
  let w := h * f.val x * h⁻¹ * (f.val x)⁻¹
  have hw : w ∈ V := V.mul_mem (hv.normal.conj_mem _ hfx h) (V.inv_mem hfx)
  have hw' : w ≠ 1 := fun e => hh (mul_inv_eq_one.mp e)
  have hu : spot x w ∈ U := by
    have he : spot x w = spot x h * f * (spot x h)⁻¹ * f⁻¹ := by
      apply Subtype.ext
      funext y
      change (spot x w).val y = (spot x h).val y * f.val y *
        ((spot x h).val y)⁻¹ * (f.val y)⁻¹
      by_cases e : y = x
      · rw [e, spot_here, spot_here]
      · rw [spot_away e, spot_away e, one_mul, inv_one, mul_one, mul_inv_cancel]
    rw [he]
    exact U.mul_mem (hn.conj_mem _ hf _) (U.inv_mem hf)
  intro v hV
  by_cases he : v = 1
  · rw [he, map_one]; exact U.one_mem
  obtain ⟨k, hk⟩ := hv.trans _ hw hw' _ hV he
  rw [← hk, map_mul, map_mul, map_inv]
  exact hn.conj_mem _ hu _

theorem base_minimal [MulAction.IsPretransitive Γ X] (hv : LampConditions p V)
    (M : Subgroup (wreath Γ X H)) (hm : M.Normal) (hle : M ≤ base Γ X V)
    (hne : M ≠ ⊥) : M = base Γ X V := by
  obtain ⟨m, hmne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨f, hf, he⟩ := hle m.property
  have hnz : ∃ x, f.val x ≠ 1 := by
    by_contra! h
    have hf1 : f = 1 := Subtype.ext (funext h)
    apply hmne
    apply Subtype.ext
    rw [← he, hf1, map_one]
    rfl
  obtain ⟨x, hx⟩ := hnz
  let U := M.comap inl
  have hfu : f ∈ U := Subgroup.mem_comap.mpr (he.symm ▸ m.property)
  have all_at_x := isolate hv U (by infer_instance) f hfu x (hf x) hx
  have all_spots : ∀ y : X, ∀ v ∈ V, spot y v ∈ U := by
    intro y v hV
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ x y
    change inl (spot (g • x) v) ∈ M
    rw [← move_spot]
    exact hm.conj_mem _ (all_at_x v hV) _
  refine le_antisymm hle ?_
  rintro _ ⟨a, ha, rfl⟩
  exact from_spots U V all_spots a ha

end Base

theorem infinite_orbit
    (hRays : ∀ i : ℕ, 1 ≤ i → (fun j : ℕ => decide (i ≤ j)) ∈ orbitX) :
    Infinite orbitX := by
  let rays : ℕ → orbitX := fun i => ⟨_, hRays (i + 1) (Nat.succ_pos _)⟩
  apply Infinite.of_injective rays
  intro i j e
  have h (n : ℕ) : i + 1 ≤ n ↔ j + 1 ≤ n :=
    decide_eq_decide.mp (congrArg (fun x : orbitX => x.val n) e)
  exact Nat.succ.inj (le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl))

/- The two facts about the boundary action of the Grigorchuk group. -/
section Boundary

def glue (b : Bool) (x : Ray) : Ray
  | 0 => b
  | n + 1 => x n

theorem glue_rest (x : Ray) : glue (x 0) (rest x) = x := by
  funext n
  cases n <;> rfl

theorem glue_inj {b c : Bool} {x y : Ray} (h : glue b x = glue c y) : b = c ∧ x = y :=
  ⟨congrFun h 0, funext fun n => congrFun h (n + 1)⟩

theorem genA_glue (b : Bool) (x : Ray) : genA (glue b x) = glue (!b) x := by
  funext n
  cases n <;> rfl

theorem genBCD_true (i : ℕ) (x : Ray) :
    genBCD i (glue true x) = glue true (genBCD ((i + 1) % 3) x) := by
  funext n
  cases n
  · rfl
  · change stateMap i (glue true x) (_ + 1) = _
    simp only [stateMap, glue, ite_true]
    rfl

theorem genBCD_false (i : ℕ) (x : Ray) :
    genBCD i (glue false x) = glue false (if i = 2 then x else genA x) := by
  funext n
  cases n
  · rfl
  · change stateMap i (glue false x) (_ + 1) = _
    simp only [stateMap, glue, Bool.false_eq_true, ite_false]
    split_ifs <;> rfl

theorem genA_sq : genA * genA = 1 := Equiv.ext rootSwap_sq

theorem genBCD_sq (i : ℕ) : genBCD i * genBCD i = 1 := Equiv.ext (stateMap_sq i)

theorem genBCD_mul (n : ℕ) : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ x : Ray,
    genBCD i.val (genBCD j.val x) n = genBCD k.val x n := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i j k hij hjk hik x
    have hv : ∀ l : Fin 3, (l + 1).val = (l.val + 1) % 3 := by decide
    have h2 : ∀ l : Fin 3, l.val = 2 ↔ l = 2 := by decide
    rw [← glue_rest x]
    cases x 0
    · rw [genBCD_false, genBCD_false, genBCD_false]
      simp only [h2]
      change (if i = 2 then (if j = 2 then rest x else genA (rest x))
        else genA (if j = 2 then rest x else genA (rest x))) n =
        (if k = 2 then rest x else genA (rest x)) n
      by_cases hk : k = 2
      · have hi : i ≠ 2 := fun h => hik (h.trans hk.symm)
        have hj : j ≠ 2 := fun h => hjk (h.trans hk.symm)
        rw [ite_eq_right hi, ite_eq_right hj, ite_eq_left hk]
        exact congrFun (rootSwap_sq (rest x)) n
      · by_cases hi : i = 2
        · have hj : j ≠ 2 := fun h => hij (hi.trans h.symm)
          rw [ite_eq_left hi, ite_eq_right hj, ite_eq_right hk]
        · have hj : j = 2 := by omega
          rw [ite_eq_right hi, ite_eq_left hj, ite_eq_right hk]
    · rw [genBCD_true, genBCD_true, genBCD_true, ← hv, ← hv, ← hv]
      exact ih (i + 1) (j + 1) (k + 1) (by simpa using hij) (by simpa using hjk)
        (by simpa using hik) (rest x)

abbrev GrigSub : Subgroup (Equiv.Perm Ray) :=
  Subgroup.closure ({genA, genBCD 0, genBCD 1, genBCD 2} : Set (Equiv.Perm Ray))

theorem genA_mem : genA ∈ GrigSub := Subgroup.subset_closure (by simp)

theorem genBCD_mem (k : Fin 3) : genBCD k.val ∈ GrigSub :=
  Subgroup.subset_closure (by fin_cases k <;> simp)

/-- Every element occurs as the action on the half `true :: _` of another element. -/
theorem lift_true {g : Equiv.Perm Ray} (hg : g ∈ GrigSub) :
    ∃ t ∈ GrigSub, ∀ x, t (glue true x) = glue true (g x) := by
  let K : Subgroup (Equiv.Perm Ray) :=
    { carrier := {h | ∃ t ∈ GrigSub, ∀ x, t (glue true x) = glue true (h x)}
      one_mem' := ⟨1, GrigSub.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro h h' ⟨t, ht, e⟩ ⟨t', ht', e'⟩
        exact ⟨t * t', GrigSub.mul_mem ht ht', fun x => by
          rw [Equiv.Perm.mul_apply, e', e]; rfl⟩
      inv_mem' := by
        rintro h ⟨t, ht, e⟩
        refine ⟨t⁻¹, GrigSub.inv_mem ht, fun x => ?_⟩
        rw [Equiv.Perm.inv_eq_iff_eq, e]
        exact congrArg (glue true) (h.apply_symm_apply x).symm }
  have hK : GrigSub ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro s (rfl | rfl | rfl | rfl)
    · refine ⟨genA * genBCD 1 * genA, GrigSub.mul_mem (GrigSub.mul_mem genA_mem
        (genBCD_mem 1)) genA_mem, fun x => ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, genA_glue, Bool.not_true, genBCD_false,
        genA_glue]
      rfl
    · exact ⟨genBCD 2, genBCD_mem 2, fun x => genBCD_true 2 x⟩
    · exact ⟨genBCD 0, genBCD_mem 0, fun x => genBCD_true 0 x⟩
    · exact ⟨genBCD 1, genBCD_mem 1, fun x => genBCD_true 1 x⟩
  exact hK hg

/-- The orbit of 1^∞ contains every ray 0^i 1^∞. -/
theorem rays_in_orbit (i : ℕ) : (fun j : ℕ => decide (i ≤ j)) ∈ orbitX := by
  suffices h : ∃ g ∈ GrigSub, g (fun _ : ℕ => true) = fun j : ℕ => decide (i ≤ j) by
    obtain ⟨g, hg, e⟩ := h
    exact ⟨⟨g, hg⟩, e⟩
  induction i with
  | zero => exact ⟨1, GrigSub.one_mem, by funext j; simp⟩
  | succ i ih =>
    obtain ⟨g, hg, e⟩ := ih
    obtain ⟨t, ht, e'⟩ := lift_true hg
    refine ⟨genA * t, GrigSub.mul_mem genA_mem ht, ?_⟩
    have h1 : (fun _ : ℕ => true) = glue true (fun _ : ℕ => true) := by
      funext n; cases n <;> rfl
    rw [Equiv.Perm.mul_apply, h1, e', genA_glue, e]
    funext n
    cases n with
    | zero => simp [glue]
    | succ n => simp [glue]

end Boundary

/- The wreath product with a finite lamp group acts faithfully on pairs of a ray and a lamp
   state. In this action the four generators and the lamps at 1^∞ form a self-similar system,
   so the contraction argument applies to the wreath product itself. -/
section Lamps

open SemidirectProduct

variable {H : Type} [Group H]

theorem smul_ray_mem (g : Grig) {x : Ray} (hx : x ∈ orbitX) : g.val x ∈ orbitX := by
  obtain ⟨h, rfl⟩ := hx
  exact ⟨g * h, rfl⟩

open Classical in
/-- The lamp value that w writes when it moves the ray x. -/
noncomputable def written (w : wreath Grig orbitX H) (x : Ray) : H :=
  if hx : x ∈ orbitX then w.left.val ⟨w.right.val x, smul_ray_mem w.right hx⟩ else 1

theorem written_mul (w w' : wreath Grig orbitX H) (x : Ray) :
    written (w * w') x = written w (w'.right.val x) * written w' x := by
  by_cases hx : x ∈ orbitX
  · have hx' := smul_ray_mem w'.right hx
    simp only [written, dite_eq_left hx, dite_eq_left hx']
    change w.left.val _ * w'.left.val (w.right⁻¹ • _) = _
    exact congrArg₂ (· * ·) rfl (congrArg w'.left.val
      (Subtype.ext (w.right.val.symm_apply_apply (w'.right.val x))))
  · have hx' : w'.right.val x ∉ orbitX := by
      intro h
      apply hx
      have := smul_ray_mem w'.right⁻¹ h
      change w'.right.val⁻¹ (w'.right.val x) ∈ orbitX at this
      rwa [show w'.right.val⁻¹ (w'.right.val x) = x from w'.right.val.symm_apply_apply x] at this
    simp only [written, dite_eq_right hx, dite_eq_right hx', one_mul]

theorem written_one (x : Ray) : written (1 : wreath Grig orbitX H) x = 1 := by
  unfold written
  split_ifs <;> rfl

noncomputable abbrev pairAction : MulAction (wreath Grig orbitX H) (Ray × H) where
  smul w z := (w.right.val z.1, written w z.1 * z.2)
  one_smul z := Prod.ext rfl (by
    change written 1 z.1 * z.2 = z.2
    rw [written_one, one_mul])
  mul_smul w w' z := Prod.ext rfl (by
    change written (w * w') z.1 * z.2 = written w (w'.right.val z.1) * (written w' z.1 * z.2)
    rw [written_mul, mul_assoc])

variable (H) in
noncomputable def realize : wreath Grig orbitX H →* Equiv.Perm (Ray × H) :=
  @MulAction.toPermHom _ _ _ pairAction

theorem realize_apply (w : wreath Grig orbitX H) (x : Ray) (h : H) :
    realize H w (x, h) = (w.right.val x, written w x * h) := rfl

theorem realize_injective : Function.Injective (realize H) := by
  intro w w' e
  have h : ∀ x, w.right.val x = w'.right.val x ∧ written w x = written w' x := by
    intro x
    have := DFunLike.congr_fun e (x, (1 : H))
    rw [realize_apply, realize_apply, mul_one, mul_one] at this
    exact Prod.ext_iff.mp this
  have hr : w.right = w'.right := Subtype.ext (Equiv.ext fun x => (h x).1)
  refine SemidirectProduct.ext (Subtype.ext (funext fun y => ?_)) hr
  have hx : w.right.val⁻¹ y.val ∈ orbitX := smul_ray_mem w.right⁻¹ y.property
  have h2 := (h (w.right.val⁻¹ y.val)).2
  simp only [written, dite_eq_left hx] at h2
  have e1 : (⟨w.right.val (w.right.val⁻¹ y.val), smul_ray_mem w.right hx⟩ : orbitX) = y :=
    Subtype.ext (w.right.val.apply_symm_apply y.val)
  have e2 : (⟨w'.right.val (w.right.val⁻¹ y.val), smul_ray_mem w'.right hx⟩ : orbitX) = y :=
    Subtype.ext (by rw [← hr]; exact w.right.val.apply_symm_apply y.val)
  rwa [e1, e2] at h2

abbrev base1 : orbitX := ⟨fun _ => true, MulAction.mem_orbit_self _⟩

def treeLetter : Option (Fin 3) → Grig
  | none => 1
  | some k => ⟨genBCD k.val, genBCD_mem k⟩

theorem treeLetter_base (k : Option (Fin 3)) : (treeLetter k).val (fun _ => true) = fun _ => true := by
  have h1 : (fun _ : ℕ => true) = glue true (fun _ : ℕ => true) := by
    funext n; cases n <;> rfl
  have h : ∀ n, ∀ i, genBCD i (fun _ : ℕ => true) n = true := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      rw [h1, genBCD_true]
      exact ih _
  cases k with
  | none => rfl
  | some k => exact funext fun n => h n _

theorem treeLetter_base_iff (k : Option (Fin 3)) (x : Ray) :
    (treeLetter k).val x = (fun _ => true) ↔ x = fun _ => true := by
  constructor
  · intro h
    exact (treeLetter k).val.injective (h.trans (treeLetter_base k).symm)
  · rintro rfl
    exact treeLetter_base k

noncomputable def lampLetter (i : Option (Fin 3) × H) : Equiv.Perm (Ray × H) :=
  realize H (inr (treeLetter i.1) * inl (spot base1 i.2))

variable (H) in
noncomputable def swapLetter : Equiv.Perm (Ray × H) := realize H (inr ⟨genA, genA_mem⟩)

theorem written_inr (g : Grig) (x : Ray) : written (inr g : wreath Grig orbitX H) x = 1 := by
  unfold written
  split_ifs <;> rfl

open Classical in
theorem written_spot (t : H) (x : Ray) :
    written (inl (spot base1 t) : wreath Grig orbitX H) x = if x = fun _ => true then t else 1 := by
  unfold written
  by_cases h : x = fun _ => true
  · subst h
    rw [dite_eq_left (MulAction.mem_orbit_self _), ite_eq_left rfl]
    exact spot_here base1 t
  · rw [ite_eq_right h]
    split_ifs with hx
    · exact spot_away (fun e => h (congrArg Subtype.val e)) t
    · rfl

open Classical in
theorem lampLetter_apply (i : Option (Fin 3) × H) (x : Ray) (h : H) :
    lampLetter i (x, h) = ((treeLetter i.1).val x, (if x = fun _ => true then i.2 else 1) * h) := by
  rw [lampLetter, realize_apply, written_mul, written_inr, written_spot, one_mul]
  rfl

theorem swapLetter_apply (x : Ray) (h : H) : swapLetter H (x, h) = (genA x, h) := by
  rw [swapLetter, realize_apply, written_inr, one_mul]
  rfl

open Classical in
noncomputable def lampWeight : Option (Fin 3) × H → ℕ
  | (none, t) => if t = 1 then 0 else 1
  | (some k, _) => 3 - k.val

theorem treeLetter_mul (i j : Option (Fin 3)) (s t : H) :
    ∃ k, treeLetter k = treeLetter i * treeLetter j ∧
      lampWeight (k, s * t) ≤ lampWeight (i, s) + lampWeight (j, t) := by
  classical
  rcases i with _ | i <;> rcases j with _ | j
  · refine ⟨none, (one_mul _).symm, ?_⟩
    simp only [lampWeight]
    split_ifs with h h₁ h₂ <;> simp_all
  · exact ⟨some j, (one_mul _).symm, by simp [lampWeight]⟩
  · exact ⟨some i, (mul_one _).symm, by simp [lampWeight]⟩
  · by_cases h : i = j
    · subst h
      refine ⟨none, Subtype.ext (genBCD_sq _).symm, ?_⟩
      simp only [lampWeight]
      split_ifs <;> omega
    · obtain ⟨k, hjk, hik, hw⟩ : ∃ k : Fin 3, j ≠ k ∧ i ≠ k ∧
          3 - k.val ≤ (3 - i.val) + (3 - j.val) := by
        revert i j; decide
      exact ⟨some k, Subtype.ext (Equiv.ext fun x => (funext fun n =>
        genBCD_mul n i j k h hjk hik x).symm), hw⟩

theorem lamps_merge : Grig.Merging (lampLetter (H := H)) lampWeight (none, 1) where
  one := by
    rw [lampLetter, map_one, map_one, mul_one]
    change realize H (inr 1) = 1
    rw [map_one, map_one]
  weight := by simp [lampWeight]
  mul := by
    classical
    rintro ⟨i, s⟩ ⟨j, t⟩
    obtain ⟨k, hk, hw⟩ := treeLetter_mul i j s t
    refine ⟨(k, s * t), Equiv.ext fun ⟨x, h⟩ => ?_, hw⟩
    rw [Equiv.Perm.mul_apply, lampLetter_apply, lampLetter_apply, lampLetter_apply]
    dsimp only
    simp only [treeLetter_base_iff, hk]
    refine Prod.ext rfl ?_
    dsimp only
    split_ifs
    · rw [mul_assoc]
    · rw [one_mul, one_mul]

theorem reach_swap : Grig.Reach (swapLetter H) lampLetter lampWeight 3 (swapLetter H) := by
  have := (Grig.Reach.one (a := swapLetter H) (κ := lampLetter) (ω := lampWeight) 0).swap
  rwa [mul_one] at this

theorem reach_lamp (i : Option (Fin 3) × H) :
    Grig.Reach (swapLetter H) lampLetter lampWeight (lampWeight i) (lampLetter i) := by
  have := (Grig.Reach.one (a := swapLetter H) (κ := lampLetter) (ω := lampWeight) 0).letter i
  rwa [mul_one, zero_add] at this

theorem glue_true_base (x : Ray) : (glue true x = fun _ => true) ↔ x = fun _ => true := by
  constructor
  · exact fun h => funext fun n => congrFun h (n + 1)
  · rintro rfl
    funext n; cases n <;> rfl

theorem glue_false_base (x : Ray) : ¬ (glue false x = fun _ => true) :=
  fun h => Bool.false_ne_true (congrFun h 0)

variable (H) in
noncomputable def lampHalves : Grig.SelfSimilar (swapLetter H) lampLetter lampWeight where
  Dec P σ U V := (∀ x h, P (glue false x, h) = (glue σ (U (x, h)).1, (U (x, h)).2)) ∧
    ∀ x h, P (glue true x, h) = (glue (!σ) (V (x, h)).1, (V (x, h)).2)
  s₀ i := i.1.elim 1 fun k => if k = 2 then 1 else swapLetter H
  s₁ i := lampLetter (i.1.map (· + 1), i.2)
  m₀ i := i.1.elim 0 fun k => if k = 2 then 0 else 3
  m₁ i := lampWeight (i.1.map (· + 1), i.2)
  one := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  swap := by
    rintro P σ U V ⟨h₀, h₁⟩
    refine ⟨fun x h => ?_, fun x h => ?_⟩
    · rw [Equiv.Perm.mul_apply, h₀, swapLetter_apply, genA_glue]
    · rw [Equiv.Perm.mul_apply, h₁, swapLetter_apply, genA_glue]
  letter := by
    classical
    rintro ⟨k, t⟩ P σ U V ⟨h₀, h₁⟩
    have key₀ : ∀ x h, lampLetter (k, t) (glue false x, h) =
        (glue false ((k.elim 1 fun k => if k = 2 then 1 else swapLetter H : Equiv.Perm (Ray × H))
          (x, h)).1, ((k.elim 1 fun k => if k = 2 then 1 else swapLetter H :
          Equiv.Perm (Ray × H)) (x, h)).2) := by
      intro x h
      rw [lampLetter_apply]
      dsimp only
      rw [ite_eq_right (glue_false_base x), one_mul]
      rcases k with _ | k
      · rfl
      · change (genBCD k.val (glue false x), h) = _
        rw [genBCD_false]
        have h2 : k.val = 2 ↔ k = 2 := by revert k; decide
        simp only [h2, Option.elim_some]
        split_ifs
        · rfl
        · rw [swapLetter_apply]
    have key₁ : ∀ x h, lampLetter (k, t) (glue true x, h) =
        (glue true (lampLetter (k.map (· + 1), t) (x, h)).1,
          (lampLetter (k.map (· + 1), t) (x, h)).2) := by
      intro x h
      rw [lampLetter_apply, lampLetter_apply]
      dsimp only
      simp only [glue_true_base]
      rcases k with _ | k
      · rfl
      · change (genBCD k.val (glue true x), _) = _
        have hv : (k + 1).val = (k.val + 1) % 3 := by clear * -; revert k; decide
        rw [genBCD_true, ← hv]
        rfl
    refine ⟨fun x h => ?_, fun x h => ?_⟩
    · rw [Equiv.Perm.mul_apply, h₀]
      cases σ
      · exact key₀ _ _
      · exact key₁ _ _
    · rw [Equiv.Perm.mul_apply, h₁]
      cases σ
      · exact key₁ _ _
      · exact key₀ _ _
  inj := by
    rintro P Q σ U V ⟨h₀, h₁⟩ ⟨h₀', h₁'⟩
    refine Equiv.ext fun ⟨x, h⟩ => ?_
    rw [← glue_rest x]
    cases x 0
    · rw [h₀, h₀']
    · rw [h₁, h₁']
  reach₀ := by
    rintro ⟨_ | k, t⟩
    · exact .one _
    · change Grig.Reach _ _ _ (if k = 2 then 0 else 3) (if k = 2 then 1 else swapLetter H)
      split_ifs
      · exact .one _
      · exact reach_swap
  reach₁ i := reach_lamp _
  weight := by
    classical
    rintro ⟨_ | k, t⟩
    · simp only [Option.elim_none, Option.map_none, lampWeight]
      split_ifs <;> omega
    · simp only [Option.elim_some, Option.map_some, lampWeight]
      revert k; decide

/-- Every element of the wreath product is a product of the letters. -/
theorem realize_reach (w : wreath Grig orbitX H) :
    ∃ n, Grig.Reach (swapLetter H) lampLetter lampWeight n (realize H w) := by
  classical
  let U : Subgroup (wreath Grig orbitX H) :=
    { carrier := {w | (∃ n, Grig.Reach (swapLetter H) lampLetter lampWeight n (realize H w)) ∧
        ∃ n, Grig.Reach (swapLetter H) lampLetter lampWeight n (realize H w⁻¹)}
      one_mem' := ⟨⟨0, by rw [map_one]; exact .one _⟩, 0, by rw [inv_one, map_one]; exact .one _⟩
      mul_mem' := by
        rintro v w ⟨⟨m, h⟩, m', h'⟩ ⟨⟨n, k⟩, n', k'⟩
        exact ⟨⟨m + n, by rw [map_mul]; exact h.mul k⟩, n' + m', by
          rw [mul_inv_rev, map_mul]; exact k'.mul h'⟩
      inv_mem' := by
        rintro w ⟨h, h'⟩
        exact ⟨h', by rwa [inv_inv]⟩ }
  have right : ∀ g : Grig, inr g ∈ U := by
    have hs : ∀ s ∈ ({genA, genBCD 0, genBCD 1, genBCD 2} : Set (Equiv.Perm Ray)),
        ∃ hs : s ∈ GrigSub, (inr ⟨s, hs⟩ : wreath Grig orbitX H) ∈ U := by
      have hletter : ∀ k : Fin 3, (inr ⟨genBCD k.val, genBCD_mem k⟩ : wreath Grig orbitX H) ∈ U := by
        intro k
        have e : realize H (inr ⟨genBCD k.val, genBCD_mem k⟩) = lampLetter (some k, 1) := by
          rw [lampLetter, map_one, map_one, mul_one]; rfl
        have e' : (inr ⟨genBCD k.val, genBCD_mem k⟩ : wreath Grig orbitX H)⁻¹ =
            inr ⟨genBCD k.val, genBCD_mem k⟩ := by
          rw [← map_inv]
          exact congrArg inr (Subtype.ext (inv_eq_of_mul_eq_one_left (genBCD_sq k.val)))
        refine ⟨⟨_, e ▸ reach_lamp _⟩, ⟨lampWeight ((some k, 1) : Option (Fin 3) × H), ?_⟩⟩
        rw [e', e]
        exact reach_lamp _
      rintro s (rfl | rfl | rfl | rfl)
      · refine ⟨genA_mem, ⟨3, reach_swap⟩, 3, ?_⟩
        have e' : (inr ⟨genA, genA_mem⟩ : wreath Grig orbitX H)⁻¹ = inr ⟨genA, genA_mem⟩ := by
          rw [← map_inv]
          exact congrArg inr (Subtype.ext (inv_eq_of_mul_eq_one_left genA_sq))
        rw [e']
        exact reach_swap
      · exact ⟨genBCD_mem 0, hletter 0⟩
      · exact ⟨genBCD_mem 1, hletter 1⟩
      · exact ⟨genBCD_mem 2, hletter 2⟩
    have hle : GrigSub ≤ (U.comap inr).map GrigSub.subtype := by
      apply (Subgroup.closure_le _).mpr
      intro s h
      obtain ⟨hs', hU⟩ := hs s h
      exact ⟨⟨s, hs'⟩, hU, rfl⟩
    intro g
    obtain ⟨g', hg', e⟩ := hle g.property
    have : g' = g := Subtype.ext e
    rwa [← this]
  have base : ∀ t : H, inl (spot base1 t) ∈ U := by
    have hb : ∀ t : H, ∃ n, Grig.Reach (swapLetter H) lampLetter lampWeight n
        (realize H (inl (spot base1 t))) := by
      intro t
      have := reach_lamp ((none, t) : Option (Fin 3) × H)
      rw [lampLetter] at this
      change Grig.Reach _ _ _ _ (realize H (inr 1 * inl (spot base1 t))) at this
      rw [map_one, one_mul] at this
      exact ⟨_, this⟩
    intro t
    refine ⟨hb t, ?_⟩
    rw [← map_inv, ← map_inv]
    exact hb t⁻¹
  have left : ∀ f : lamps orbitX H, inl f ∈ U := by
    intro f
    refine from_spots (U.comap inl) ⊤ ?_ f (fun _ => Subgroup.mem_top _)
    intro y v _
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Grig base1 y
    rw [Subgroup.mem_comap, ← move_spot]
    exact U.mul_mem (U.mul_mem (right g) (base v)) (U.inv_mem (right g))
  have h : w ∈ U := by
    rw [← inl_left_mul_inr_right w]
    exact U.mul_mem (left _) (right _)
  exact h.1

theorem root_of_rates {v : ℕ → ℕ} (pos : ∀ n, 0 < v n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (v n : ℝ) ≤ C * Real.exp (ε * n)) :
    rootLimitOne v := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun b hb => ?_⟩
  · refine Eventually.of_forall fun n => hl.trans_le (Real.one_le_rpow ?_ (by positivity))
    exact_mod_cast pos n
  · have hlog : 0 < Real.log b := Real.log_pos hb
    obtain ⟨C, hC, hn⟩ := h (Real.log b / 2) (half_pos hlog)
    have hlim : Tendsto (fun n : ℕ => C ^ (n : ℝ)⁻¹ * Real.exp (Real.log b / 2)) atTop
        (𝓝 (1 * Real.exp (Real.log b / 2))) := (fixed_roots hC).mul_const _
    have hlt : 1 * Real.exp (Real.log b / 2) < b := by
      rw [one_mul]
      calc Real.exp (Real.log b / 2) < Real.exp (Real.log b) :=
            Real.exp_lt_exp.mpr (half_lt_self hlog)
        _ = b := Real.exp_log (one_pos.trans hb)
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with n hn1 hn0
    refine lt_of_le_of_lt ?_ hn1
    have ne : (n : ℝ) ≠ 0 := by positivity
    calc (v n : ℝ) ^ (n : ℝ)⁻¹ ≤ (C * Real.exp (Real.log b / 2 * n)) ^ (n : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (hn n) (by positivity)
      _ = C ^ (n : ℝ)⁻¹ * Real.exp (Real.log b / 2) := by
        rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
          mul_inv_cancel₀ ne, mul_one]

/-- The wreath product of a finite group with the Grigorchuk group over the orbit of 1^∞ has
subexponential growth. -/
theorem wreath_subexponential (H : Type) [Group H] [Finite H] :
    subexponential (wreath Grig orbitX H) := by
  intro T _
  refine root_of_rates (fun n => (Set.ncard_pos (finite_ball T n)).mpr ⟨1, one_in_ball T n⟩) ?_
  let Y : Set (wreath Grig orbitX H) := insert 1 ((T : Set _) ∪ (T : Set _)⁻¹)
  have hY : Y.Finite := (T.finite_toSet.union T.finite_toSet.inv).insert 1
  choose N hN using realize_reach (H := H)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ y ∈ Y, N y ≤ L := by
    obtain ⟨L, hL⟩ := (hY.image N).bddAbove
    exact ⟨L, fun y hy => hL ⟨y, hy, rfl⟩⟩
  have hball : ∀ n, ∀ w ∈ Y ^ n,
      Grig.Reach (swapLetter H) lampLetter lampWeight (L * n) (realize H w) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      rw [pow_zero, Set.mem_one] at hw
      rw [hw, map_one]
      exact .one _
    | succ n ih =>
      rw [pow_succ]
      rintro _ ⟨u, hu, y, hy, rfl⟩
      change Grig.Reach _ _ _ _ (realize H (u * y))
      rw [map_mul]
      exact (ih u hu).mul ((hN y).mono (hL y hy))
  intro ε hε
  obtain ⟨C, hC, hn⟩ := (lampHalves H).subexponential lamps_merge
    (show 0 < ε / (L + 1) by positivity)
  refine ⟨C, hC, fun n => ?_⟩
  have h1 : (wordBall T n).ncard ≤
      (Grig.reached (swapLetter H) lampLetter lampWeight (L * n)).ncard := by
    rw [← Set.ncard_image_of_injective (wordBall T n) (realize_injective (H := H))]
    refine Set.ncard_le_ncard ?_ (Grig.reached_finite lamps_merge _)
    rintro _ ⟨w, hw, rfl⟩
    exact hball n w hw
  refine (Nat.cast_le.mpr h1).trans ((hn (L * n)).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  push_cast
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ ε * n := by positivity
  linarith

end Lamps

theorem counterexamples :
    ∀ p : ℕ, Nat.Prime p →
      ∃ (G : Type) (_ : Group G) (N : Subgroup G),
        Group.FG G ∧ subexponential G ∧
        Infinite N ∧ (∀ x y : N, x * y = y * x) ∧ (∀ x : N, x ^ p = 1) ∧
        N.Normal ∧ N ≠ ⊥ ∧
        (∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → M = N) ∧
        ∀ T : Finset G, Subgroup.closure (T : Set G) = ⊤ →
          let v := fun n => ((N : Set G) ∩ wordBall T n).ncard
          rootLimitOne v ∧
            ¬ ∃ c a : ℝ, 0 < c ∧ 1 < a ∧
              ∀ᶠ n : ℕ in atTop, c * a ^ n ≤ (v n : ℝ) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 2
  have : Nontrivial Kˣ := enough_scalars p
  let H := Aff K
  have : Finite H := finite_aff K
  have hv := affine_conditions K p
  have : Infinite orbitX := infinite_orbit fun i _ => rays_in_orbit i
  let N := base Grig orbitX (translations K)
  have hinf : Infinite N := base_infinite hv
  have hg := wreath_subexponential H
  exact ⟨wreath Grig orbitX H, inferInstance, N,
    wreath_fg Grig orbitX H ⟨_, rays_in_orbit 1⟩, hg, hinf, base_comm hv, base_power hv,
    base_normal hv, N.nontrivial_iff_ne_bot.mp inferInstance, base_minimal hv,
    relative_growth N hg⟩

end Kourovka749
