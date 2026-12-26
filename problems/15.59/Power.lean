module
public import Mathlib

/-!
A natural operation on elements of compact groups. We use a single
idempotent ultrafilter on the positive integers to take limits of
iterated cubing. This allows a separate constraint on each of the
uncountably many generators rather than a joint pro-2 constraint.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace Kourovka1559

theorem powerFilter_exists : ∃ U : Ultrafilter ℕ+, ∀ p : ℕ+ → Prop,
    (∀ᶠ k in U, p k) ↔ ∀ᶠ i in U, ∀ᶠ j in U, p (i+j) := by
  let : AddSemigroup (Ultrafilter ℕ+) := Ultrafilter.addSemigroup
  obtain ⟨U, hu⟩ := exists_idempotent_of_compact_t2_of_continuous_add_left
    (M := Ultrafilter ℕ+) Ultrafilter.continuous_add_left
  exact ⟨U, fun p => by rw [← Ultrafilter.eventually_add, hu]⟩

def powerFilter := powerFilter_exists.choose

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [CompactSpace G] [CompactSpace H]

def part (x : G) : G := (Ultrafilter.map (fun k : ℕ+ => x ^ (3 ^ (k : ℕ) : ℕ)) powerFilter).lim

theorem part_limit (x : G) :
    Tendsto (fun k : ℕ+ => x ^ (3 ^ (k : ℕ) : ℕ)) powerFilter (𝓝 (part x)) := by
  rw [Tendsto, ← Ultrafilter.coe_map]
  apply Ultrafilter.le_nhds_lim

theorem map_part [T2Space H] (f : G →ₜ* H) (x : G) : f (part x) = part (f x) := by
  apply tendsto_nhds_unique _ (part_limit (f x))
  have hf : Continuous f := f.continuous_toFun
  simpa only [Function.comp_def, map_pow] using (hf.tendsto (part x)).comp (part_limit x)

theorem part_idem [T2Space G] [ContinuousMul G] (x : G) : part (part x) = part x := by
  refine (tendsto_nhds_unique (part_limit x) ?_).symm
  refine tendsto_nhds.mpr fun s hs hx => ?_
  apply (powerFilter_exists.choose_spec (fun k => x ^ (3 ^ (k : ℕ) : ℕ) ∈ s)).mpr
  have h : ∀ᶠ i : ℕ+ in powerFilter, part x ^ (3 ^ (i : ℕ) : ℕ) ∈ s :=
    (part_limit (part x)).eventually (hs.eventually_mem hx)
  refine h.mono fun i hi => ?_
  have hh := ((part_limit x).pow (3 ^ (i : ℕ))).eventually (hs.eventually_mem hi)
  refine hh.mono fun j hj => ?_
  change (x ^ (3 ^ (j : ℕ) : ℕ)) ^ (3 ^ (i : ℕ) : ℕ) ∈ s at hj
  rw [← pow_mul, mul_comm, ← pow_add] at hj
  exact hj

theorem part_fixed [T2Space G] (x : G) (hx : x ^ 3 = x) : part x = x := by
  have he (k : ℕ) : x ^ (3 ^ k : ℕ) = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, hx]
  apply tendsto_nhds_unique (part_limit x)
  simp_rw [he]
  exact tendsto_const_nhds

theorem part_one [T2Space G] : part (1 : G) = 1 := part_fixed _ (one_pow _)

theorem part_trivial [T2Space G] (x : G) (hx : x ^ 3 = 1) : part x = 1 := by
  have he (k : ℕ+) : x ^ (3 ^ (k : ℕ) : ℕ) = 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt k.pos)
    rw [hm, pow_succ', pow_mul, hx, one_pow]
  apply tendsto_nhds_unique (part_limit x)
  simp_rw [he]
  exact tendsto_const_nhds

end Kourovka1559
