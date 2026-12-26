module
public import Mathlib

@[expose] public section

namespace Kourovka21107

open Filter (hyperfilter)

/- Use the additive group of the generalized Boolean algebra of finite sets.
   Addition reduces to symmetric difference and negation to the identity. -/
local instance xorGroup : AddCommGroup (Finset ℕ) :=
  letI : NonUnitalCommRing (Finset ℕ) := GeneralizedBooleanAlgebra.toNonUnitalCommRing
  inferInstance

def supportGroup (A : Set ℕ) : AddSubgroup (Finset ℕ) where
  carrier := {x | (x : Set ℕ) ⊆ A}
  zero_mem' := by
    change ((∅ : Finset ℕ) : Set ℕ) ⊆ A
    simp
  add_mem' := by
    intro x y hx hy i hi
    change i ∈ symmDiff x y at hi
    rcases Finset.mem_symmDiff.mp hi with h | h
    · exact hx h.1
    · exact hy h.1
  neg_mem' := fun hx => hx

theorem mem_supportGroup {A : Set ℕ} {x : Finset ℕ} :
    x ∈ supportGroup A ↔ (x : Set ℕ) ⊆ A := Iff.rfl

theorem infinite_mem (A : Set ℕ) (hA : A ∈ hyperfilter ℕ) : A.Infinite :=
  fun hf => hf.notMem_hyperfilter hA

/- The topology is defined directly by the coset criterion for openness. -/
local instance cosetSpace : TopologicalSpace (Finset ℕ) where
  IsOpen V := ∀ x ∈ V, ∃ A ∈ hyperfilter ℕ, ∀ y ∈ supportGroup A, x + y ∈ V
  isOpen_univ := by
    intro x _
    exact ⟨Set.univ, Filter.univ_mem, fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro V W hV hW x hx
    obtain ⟨A, hA, hVA⟩ := hV x hx.1
    obtain ⟨B, hB, hWB⟩ := hW x hx.2
    refine ⟨A ∩ B, Filter.inter_mem hA hB, ?_⟩
    intro y hy
    have h := mem_supportGroup.mp hy
    exact ⟨hVA y (mem_supportGroup.mpr fun _ hi => (h hi).1),
      hWB y (mem_supportGroup.mpr fun _ hi => (h hi).2)⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp hx
    obtain ⟨A, hA, hVA⟩ := hS V hV x hxV
    exact ⟨A, hA, fun y hy => Set.mem_sUnion.mpr ⟨V, hV, hVA y hy⟩⟩

theorem open_iff (V : Set (Finset ℕ)) : IsOpen V ↔
    ∀ x ∈ V, ∃ A ∈ hyperfilter ℕ, ∀ y ∈ supportGroup A, x + y ∈ V := Iff.rfl

theorem open_supportGroup {A : Set ℕ} (hA : A ∈ hyperfilter ℕ) :
    IsOpen (supportGroup A : Set (Finset ℕ)) :=
  (open_iff _).mpr fun _ hx => ⟨A, hA, fun _ hy => (supportGroup A).add_mem hx hy⟩

def coset (A : Set ℕ) (x : Finset ℕ) : Set (Finset ℕ) :=
  {z | ∃ y ∈ supportGroup A, x + y = z}

theorem mem_coset (A : Set ℕ) (x : Finset ℕ) : x ∈ coset A x :=
  ⟨0, (supportGroup A).zero_mem, add_zero x⟩

theorem open_coset {A : Set ℕ} (hA : A ∈ hyperfilter ℕ) (x : Finset ℕ) :
    IsOpen (coset A x) := by
  apply (open_iff _).mpr
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨A, hA, fun z hz => ⟨y + z, (supportGroup A).add_mem hy hz, (add_assoc x y z).symm⟩⟩

theorem topGroup : IsTopologicalAddGroup (Finset ℕ) where
  continuous_add := by
    apply continuous_def.mpr
    intro V hV
    apply isOpen_prod_iff.mpr
    intro x y hxy
    obtain ⟨A, hA, h⟩ := (open_iff V).mp hV (x + y) hxy
    refine ⟨coset A x, coset A y, open_coset hA x, open_coset hA y,
      mem_coset A x, mem_coset A y, ?_⟩
    rintro ⟨u, v⟩ huv
    change u ∈ coset A x ∧ v ∈ coset A y at huv
    rcases huv with ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    change (x + a) + (y + b) ∈ V
    rw [add_add_add_comm]
    exact h _ ((supportGroup A).add_mem ha hb)
  continuous_neg := continuous_id

/- A coordinate of a nonzero point stays present under translations
   supported on the complement of that coordinate. -/
theorem hausdorff : T2Space (Finset ℕ) := by
  have := topGroup
  apply IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
  constructor
  apply (open_iff _).mpr
  intro x hx
  change x ≠ ∅ at hx
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hx
  refine ⟨{i}ᶜ, (Set.finite_singleton i).compl_mem_hyperfilter, ?_⟩
  intro y hy
  have hiy : i ∉ y := fun h => mem_supportGroup.mp hy h rfl
  change symmDiff x y ≠ ∅
  exact Finset.nonempty_iff_ne_empty.mp ⟨i, Finset.mem_symmDiff.mpr (.inl ⟨hi, hiy⟩)⟩

/- Enlarge x using only fresh coordinates from A, so that the symmetric
   difference is a disjoint union of the prescribed size. -/
theorem dense_sizes (P : ℕ → Prop) (hP : ∀ m : ℕ, ∃ n ≥ m, P n) :
    Dense {x : Finset ℕ | P x.card} := by
  apply dense_iff_inter_open.mpr
  rintro V hV ⟨x, hx⟩
  obtain ⟨A, hA, h⟩ := (open_iff V).mp hV x hx
  obtain ⟨n, hxn, hn⟩ := hP x.card
  obtain ⟨y, hy, hc⟩ := ((infinite_mem A hA).sdiff x.finite_toSet).exists_subset_card_eq
    (n - x.card)
  have hd : Disjoint x y := Finset.disjoint_left.mpr fun _ hi hj => (hy hj).2 hi
  refine ⟨x + y, h y (mem_supportGroup.mpr fun _ hi => (hy hi).1), ?_⟩
  change P (symmDiff x y).card
  rw [Finset.symmDiff_eq_union hd, Finset.card_union_of_disjoint hd, hc, Nat.add_sub_of_le hxn]
  exact hn

/- The indices containing any subset of the first b coordinates form a
   finite set: each such subset can occur at most once. We can therefore
   choose a later term and a fresh interval meeting every support in it. -/
theorem block_step (F : ℕ → Finset (Finset ℕ))
    (hF : Pairwise (fun i j => Disjoint (F i) (F j))) (b : ℕ) :
    ∃ c > b, ∃ n > b, ∀ x ∈ F n, ∃ i ∈ x, i ∈ Set.Ico b c := by
  have hf (x : Finset ℕ) : {n : ℕ | x ∈ F n}.Finite := by
    apply Set.Subsingleton.finite
    intro i hi j hj
    by_contra hne
    exact Finset.disjoint_left.mp (hF hne) hi hj
  have bad := (Finset.range b).powerset.finite_toSet.biUnion (fun x _ => hf x)
  obtain ⟨n, hn, hbn⟩ := bad.infinite_compl.exists_gt b
  obtain ⟨c, hc⟩ := ((F n).biUnion id).bddAbove
  refine ⟨max b c + 1, by omega, n, hbn, ?_⟩
  intro x hx
  have hsub : ¬ x ⊆ Finset.range b := by
    intro hs
    exact hn (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_powerset.mpr hs, hx⟩)
  obtain ⟨i, hi, hbi⟩ := Finset.not_subset.mp hsub
  have hic : i ≤ c := hc (Finset.mem_biUnion.mpr ⟨x, hx, hi⟩)
  exact ⟨i, hi, not_lt.mp (mt Finset.mem_range.mpr hbi), by omega⟩

/- Iterate the step and split the disjoint intervals by parity. Whichever
   side of the split the ultrafilter contains, the other side supplies
   arbitrarily late terms in which every support escapes that member. -/
theorem misses (D : Ultrafilter ℕ) (F : ℕ → Finset (Finset ℕ))
    (hF : Pairwise (fun i j => Disjoint (F i) (F j))) :
    ∃ A ∈ D, ∀ m : ℕ, ∃ n > m, ∀ x ∈ F n, ¬ (x : Set ℕ) ⊆ A := by
  choose f hf using block_step F hF
  let u : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => f a)
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun j => (hf (u j)).1
  let S (j : ℕ) := Set.Ico (u j) (u (j + 1))
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    hu.monotone.pairwise_disjoint_on_Ico_succ
  have hits (j : ℕ) : ∃ n > j, ∀ x ∈ F n, ∃ i ∈ x, i ∈ S j := by
    obtain ⟨n, hn, hh⟩ := (hf (u j)).2
    exact ⟨n, lt_of_le_of_lt (hu.id_le j) hn, hh⟩
  let B := ⋃ k : ℕ, S (2 * k)
  rcases D.mem_or_compl_mem B with hB | hB
  · refine ⟨B, hB, ?_⟩
    intro m
    obtain ⟨n, hn, hh⟩ := hits (2 * m + 1)
    refine ⟨n, by omega, ?_⟩
    intro x hx hsub
    obtain ⟨i, hi, hiS⟩ := hh x hx
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp (hsub hi)
    exact Set.disjoint_left.mp (hd (show 2 * m + 1 ≠ 2 * k by omega)) hiS hik
  · refine ⟨Bᶜ, hB, ?_⟩
    intro m
    obtain ⟨n, hn, hh⟩ := hits (2 * m)
    refine ⟨n, by omega, ?_⟩
    intro x hx hsub
    obtain ⟨i, hi, hiS⟩ := hh x hx
    exact hsub hi (Set.mem_iUnion.mpr ⟨m, hiS⟩)

end Kourovka21107

open Kourovka21107

/-- A counterexample to Kourovka 21.107, indexing the coordinates from zero.
The classes C form a dense partition, but every sequence of pairwise disjoint
finite sets misses a fixed open subgroup at arbitrarily large indices. -/
theorem kourovka_21_107 :
    let C (k : ℕ) : Set (Finset ℕ) := {x | padicValNat 2 (x.card + 1) = k}
    ∃ (D : Ultrafilter ℕ) (g : AddCommGroup (Finset ℕ))
      (t : TopologicalSpace (Finset ℕ)) (U : Set ℕ → AddSubgroup (Finset ℕ)),
      (∀ A : Set ℕ, A ∈ D → A.Infinite) ∧
      Countable (Finset ℕ) ∧ Infinite (Finset ℕ) ∧
      (0 : Finset ℕ) = ∅ ∧ (∀ x : Finset ℕ, -x = x) ∧
      (∀ x y : Finset ℕ, x + y = (x \ y) ∪ (y \ x)) ∧
      IsTopologicalAddGroup (Finset ℕ) ∧ T2Space (Finset ℕ) ∧
      (∀ A ∈ D, ∀ x : Finset ℕ, x ∈ U A ↔ (x : Set ℕ) ⊆ A) ∧
      (∀ V : Set (Finset ℕ), IsOpen V ↔
        ∀ x ∈ V, ∃ A ∈ D, ∀ y ∈ U A, x + y ∈ V) ∧
      (Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        (⋃ k, C k) = Set.univ ∧ ∀ k, (C k).Nonempty ∧ Dense (C k)) ∧
      ∀ F : ℕ → Finset (Finset ℕ), Pairwise (fun i j => Disjoint (F i) (F j)) →
        ∃ A ∈ D, IsOpen (U A : Set (Finset ℕ)) ∧ (0 : Finset ℕ) ∈ U A ∧
          ∀ m : ℕ, ∃ n > m, ∀ x ∈ F n, x ∉ U A := by
  intro C
  let g := xorGroup
  let t := cosetSpace
  refine ⟨Filter.hyperfilter ℕ, g, t, supportGroup, infinite_mem,
    inferInstance, inferInstance, rfl, fun _ => rfl, fun _ _ => rfl, topGroup, hausdorff,
    fun _ _ _ => Iff.rfl, open_iff, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij (Eq.trans (Eq.symm hi) hj)
  · exact Set.iUnion_eq_univ_iff.mpr fun x => ⟨padicValNat 2 (x.card + 1), rfl⟩
  · intro k
    have hd : Dense (C k) := dense_sizes (fun n => padicValNat 2 (n + 1) = k)
      (fun m => size_for_class m k)
    exact ⟨hd.nonempty, hd⟩
  · intro F hF
    obtain ⟨A, hA, h⟩ := misses (Filter.hyperfilter ℕ) F hF
    exact ⟨A, hA, open_supportGroup hA, (supportGroup A).zero_mem, h⟩
where
  /- Starting with an even size, replace n by 2n + 1 at each step.
     This doubles n + 1 and raises its valuation by exactly one. -/
  size_for_class (m k : ℕ) : ∃ n ≥ m, padicValNat 2 (n + 1) = k := by
    cases k with
    | zero => exact ⟨2 * m, by omega, padicValNat.eq_zero_of_not_dvd (by omega)⟩
    | succ k =>
      obtain ⟨n, hn, h⟩ := size_for_class m k
      refine ⟨2 * n + 1, by omega, ?_⟩
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
        padicValNat.mul (by decide) (by omega), padicValNat_self, h, add_comm]
  termination_by k
