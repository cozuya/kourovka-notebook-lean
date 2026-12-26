module
public import Mathlib

/-! # Finite strings in a group action

For the orbit `v, x • v, x² • v, ...`, consider the possible images of the
next point under the pointwise stabilizer of an initial segment. At a length
where the number of choices is minimal, fixing additional *earlier* points
no longer reduces the choices. This allows us to extend agreement with a
given group element one point at a time.
-/

namespace Kourovka

/-- Images of `w` under the stabilizer of `v`. -/
@[expose] public def suborbit (G : Type*) {V : Type*} [SMul G V] (v w : V) : Set V :=
  {z | ∃ g : G, g • v = v ∧ g • w = z}

section Action

variable {G V : Type*} [Group G] [MulAction G V]

def point (x : G) (v : V) (i : ℕ) : V := x ^ i • v

lemma point_zero (x : G) (v : V) : point x v 0 = v := by
  rw [point, pow_zero, one_smul]

lemma point_add (x : G) (v : V) (a i : ℕ) : point x v (a + i) = x ^ a • point x v i := by
  unfold point
  rw [pow_add, mul_smul]

/-- The possible next points after fixing the string at indices `0, ..., n`. -/
def choices (x : G) (v : V) (n : ℕ) : Set V :=
  {z | ∃ g : G, (∀ i ≤ n, g • point x v i = point x v i) ∧ g • point x v (n + 1) = z}

variable {x : G} {v : V} {n : ℕ}

lemma finite_choices (hfin : ∀ w, (suborbit G v w).Finite) (x : G) (n : ℕ) :
    (choices x v n).Finite := by
  apply (hfin (point x v (n + 1))).subset
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, by simpa only [point_zero] using hg 0 (Nat.zero_le _), rfl⟩

/-- Translate the string starting at `a` back to the one starting at zero. -/
lemma mem_shifted_choices {a : ℕ} {g : G}
    (hg : ∀ i ≤ n, g • point x v (a + i) = point x v (a + i)) :
    g • point x v (a + n + 1) ∈ (fun z => x ^ a • z) '' choices x v n := by
  refine ⟨(x ^ a)⁻¹ • (g • point x v (a + n + 1)), ?_, smul_inv_smul _ _⟩
  refine ⟨(x ^ a)⁻¹ * g * x ^ a, ?_, ?_⟩
  · intro i hi
    rw [mul_smul, mul_smul, ← point_add, hg i hi, point_add, inv_smul_smul]
  · rw [mul_smul, mul_smul, ← point_add, ← Nat.add_assoc]

/-- Once the number of choices is minimal, any next point after the string
`a, ..., a+n` can also be attained while fixing all points from `0` to `a+n`. -/
lemma extend_stabilizer (hfin : ∀ w, (suborbit G v w).Finite)
    (hmin : ∀ k, (choices x v n).ncard ≤ (choices x v k).ncard)
    {a : ℕ} {g : G} (hg : ∀ i ≤ n, g • point x v (a + i) = point x v (a + i)) :
    g • point x v (a + n + 1) ∈ choices x v (a + n) := by
  have hsub : choices x v (a + n) ⊆ (fun z => x ^ a • z) '' choices x v n := by
    rintro _ ⟨f, hf, rfl⟩
    exact mem_shifted_choices (fun i hi => hf (a + i) (Nat.add_le_add_left hi a))
  have hsmall := finite_choices hfin x n
  have heq := Set.eq_of_subset_of_ncard_le hsub
    ((Set.ncard_image_le hsmall).trans (hmin (a + n))) (hsmall.image _)
  rw [heq]
  exact mem_shifted_choices hg

/-- If a map fixing `v` agrees with `g` on a window starting at `a`, we can
choose such a map agreeing on an arbitrarily long continuation of the window. -/
lemma extend_agreement (hfin : ∀ w, (suborbit G v w).Finite)
    (hmin : ∀ k, (choices x v n).ncard ≤ (choices x v k).ncard)
    (a : ℕ) (g : G)
    (h : ∃ f : G, f • v = v ∧
      ∀ i ≤ n, f • point x v (a + i) = g • point x v (a + i)) (b : ℕ) :
    ∃ f : G, f • v = v ∧
      ∀ i ≤ b + n, f • point x v (a + i) = g • point x v (a + i) := by
  induction b with
  | zero => simpa only [Nat.zero_add] using h
  | succ b ih =>
    obtain ⟨f, hf, hagree⟩ := ih
    have hlast : ∀ i ≤ n, (f⁻¹ * g) • point x v (a + b + i) = point x v (a + b + i) := by
      intro i hi
      rw [Nat.add_assoc, mul_smul, ← hagree (b + i) (by omega), inv_smul_smul]
    obtain ⟨k, hk, hnext⟩ := extend_stabilizer hfin hmin hlast
    have hk0 : k • v = v := by simpa only [point_zero] using hk 0 (Nat.zero_le _)
    refine ⟨f * k, by rw [mul_smul, hk0, hf], ?_⟩
    intro i hi
    by_cases hi2 : i ≤ b + n
    · rw [mul_smul, hk (a + i) (by omega), hagree i hi2]
    · rw [show a + i = a + b + n + 1 by omega, mul_smul, hnext, mul_smul, smul_inv_smul]

/-- If `y` shifts the initial window by `d`, then a map fixing `v` takes
the window at `m*d` to the image of the initial window under `y^m`. -/
lemma iterate_shift (hfin : ∀ w, (suborbit G v w).Finite)
    (hmin : ∀ k, (choices x v n).ncard ≤ (choices x v k).ncard)
    {y : G} {d : ℕ} (hy : ∀ i ≤ n, y • point x v i = point x v (d + i)) (m : ℕ) :
    ∃ f : G, f • v = v ∧ ∀ i ≤ n, f • point x v (m * d + i) = y ^ m • point x v i := by
  induction m with
  | zero => exact ⟨1, one_smul _ _, by simp⟩
  | succ m ih =>
    let g := y ^ m * (x ^ (m * d))⁻¹
    have hg (i : ℕ) : g • point x v (m * d + i) = y ^ m • point x v i := by
      unfold g
      rw [mul_smul, point_add, inv_smul_smul]
    obtain ⟨f, hf, hmap⟩ := ih
    obtain ⟨k, hk, hak⟩ := extend_agreement hfin hmin (m * d) g
      ⟨f, hf, fun i hi => (hmap i hi).trans (hg i).symm⟩ d
    refine ⟨k, hk, ?_⟩
    intro i hi
    rw [Nat.succ_mul, Nat.add_assoc, hak (d + i) (by omega), hg, pow_succ, mul_smul, hy i hi]

variable {P : Type*} [Group P]

/-- Move each window back to `v` using `P`. Each coordinate then belongs to
one fixed finite suborbit. Two windows agree after this move, so a conjugate
of an element from `P` shifts the initial window by a positive distance. -/
lemma exists_finite_shift (x : G) (v : V) (hfin : ∀ w, (suborbit G v w).Finite)
    (ρ : P →* G) (hperiodic : ∀ p : P, IsOfFinOrder p)
    (htrans : ∀ w : V, ∃ p : P, ρ p • v = w) (n : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : G, IsOfFinOrder y ∧
      ∀ t ≤ n, y • point x v t = point x v (d + t) := by
  choose p hp using fun i : ℕ => htrans (point x v i)
  let window (i : ℕ) (t : Fin (n + 1)) : suborbit G v (point x v t) :=
    ⟨(ρ (p i))⁻¹ • point x v (i + t), (ρ (p i))⁻¹ * x ^ i,
      by rw [mul_smul, inv_smul_eq_iff]; exact (hp i).symm,
      by rw [mul_smul, point_add]⟩
  have (t : Fin (n + 1)) : Finite (suborbit G v (point x v t)) := (hfin _).to_subtype
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ window i = window j := by
    obtain ⟨a, b, hab, habw⟩ := Finite.exists_ne_map_eq_of_infinite window
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, habw⟩
    · exact ⟨b, a, h, habw.symm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  let u := p (i + d) * (p i)⁻¹
  refine ⟨d, by omega, (x ^ i)⁻¹ * ρ u * x ^ i, ?_, ?_⟩
  · have hc : IsConj (ρ u) ((x ^ i)⁻¹ * ρ u * x ^ i) :=
      isConj_iff.mpr ⟨(x ^ i)⁻¹, by rw [inv_inv]⟩
    exact hc.isOfFinOrder (ρ.isOfFinOrder (hperiodic u))
  · intro t ht
    have he : (ρ (p i))⁻¹ • point x v (i + t) =
        (ρ (p (i + d)))⁻¹ • point x v (i + d + t) :=
      congrArg Subtype.val (congrFun heq ⟨t, Nat.lt_succ_of_le ht⟩)
    unfold u
    rw [map_mul, map_inv, mul_smul, mul_smul, mul_smul, ← point_add, he,
      smul_inv_smul, Nat.add_assoc, point_add x v i, inv_smul_smul]

/-- Finite suborbits at `v` and a transitive periodic group imply that
every element of the ambient group has a positive power fixing `v`. -/
public theorem exists_return (x : G) (v : V) (hfin : ∀ w, (suborbit G v w).Finite)
    (ρ : P →* G) (hperiodic : ∀ p : P, IsOfFinOrder p)
    (htrans : ∀ w : V, ∃ p : P, ρ p • v = w) :
    ∃ k : ℕ, 0 < k ∧ x ^ k • v = v := by
  let size := fun i => (choices x v i).ncard
  let n := Function.argmin size
  have hmin : ∀ k, (choices x v n).ncard ≤ (choices x v k).ncard :=
    fun k => Function.argmin_le size k
  obtain ⟨d, hd, y, hy, hshift⟩ := exists_finite_shift x v hfin ρ hperiodic htrans n
  obtain ⟨m, hm, hpow⟩ := hy.exists_pow_eq_one
  obtain ⟨f, hf, hmap⟩ := iterate_shift hfin hmin hshift m
  refine ⟨m * d, Nat.mul_pos hm hd, smul_left_cancel f ?_⟩
  rw [hf]
  change f • point x v (m * d) = v
  simpa only [Nat.add_zero, point_zero, hpow, one_smul] using hmap 0 (Nat.zero_le n)

end Action

/-- Along a walk from `v`, each new suborbit is covered by the union of
the neighbor sets of points in the preceding suborbit. -/
public theorem finite_suborbit {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (hfin : ∀ x : V, (Γ.neighborSet x).Finite) (v w : V) :
    (suborbit (SimpleGraph.Iso Γ Γ) v w).Finite := by
  have h := (SimpleGraph.reachable_iff_reflTransGen v w).mp (hconn v w)
  induction h with
  | refl =>
    apply (Set.finite_singleton v).subset
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  | @tail a b _ hab ih =>
    apply (ih.biUnion (t := Γ.neighborSet) fun x _ => hfin x).subset
    rintro _ ⟨g, hg, rfl⟩
    exact Set.mem_biUnion (x := g • a) ⟨g, hg, rfl⟩ (g.map_adj_iff.mpr hab)

end Kourovka

@[expose] public section

universe u v w

/-- Kourovka Notebook 12.88, in the action form of the finite-string stabilizer
argument. The periodic group need only act transitively, and the second group
need only have trivial stabilizer at one vertex.

For a common Cayley graph, transport both left translation actions to its
vertices. They preserve adjacency since `(a * g)⁻¹ * (a * h) = g⁻¹ * h`, and
exactly one translation takes any given vertex to any other. The generating
sets give connectedness and their finiteness gives local finiteness. Thus
the second group cannot be nonperiodic. -/
theorem kourovka_12_88 {V : Type u} {P : Type v} {Q : Type w} [Group P] [Group Q]
    (Γ : SimpleGraph V) (hconn : Γ.Connected)
    (hfin : ∀ x : V, (Γ.neighborSet x).Finite)
    (x₀ : V) (ρ : P →* SimpleGraph.Iso Γ Γ) (σ : Q →* SimpleGraph.Iso Γ Γ)
    (hperiodic : ∀ p : P, IsOfFinOrder p)
    (htrans : ∀ x : V, ∃ p : P, ρ p x₀ = x)
    (hfree : ∀ q : Q, σ q x₀ = x₀ → q = 1) :
    ∀ q : Q, IsOfFinOrder q := by
  intro q
  obtain ⟨k, hk, hfix⟩ := Kourovka.exists_return (σ q) x₀
    (Kourovka.finite_suborbit hconn hfin x₀) ρ hperiodic htrans
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hfree (q ^ k) ?_⟩
  rw [map_pow]
  exact hfix
