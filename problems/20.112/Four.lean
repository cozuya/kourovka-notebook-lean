module
public import Tower

@[expose] public section
namespace Kourovka20112
open Subgroup Group
open scoped commutatorElement

abbrev S := Equiv.Perm (Fin 4)

lemma orderS : Nat.card S = 24 := by
  rw [Nat.card_perm, Nat.card_fin]
  rfl

lemma S_third : third (⊤ : Subgroup S) 1 = ⊥ := by
  let A := alternatingGroup (Fin 4)
  have ha : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ ≤ A := by
    refine Subgroup.commutator_le.mpr ?_
    intro a _ b _
    rw [Equiv.Perm.mem_alternatingGroup, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have h4 := Nat.card_fin 4
  have hk := alternatingGroup.kleinFour_isKleinFour h4
  rw [alternatingGroup.kleinFour_eq_commutator h4] at hk
  have hb : ⁅⁅A, A⁆, ⁅A, A⁆⁆ = ⊥ := by
    rw [← map_subtype_commutator A, ← Subgroup.map_commutator, ← map_subtype_commutator,
      (commutator_eq_bot_iff _).mpr hk.isMulCommutative, Subgroup.map_bot, Subgroup.map_bot]
  exact eq_bot_iff.mpr ((commutator_mono (commutator_mono ha ha)
    (commutator_mono ha ha)).trans hb.le)

variable {X : Type*} [Group X]

/-- The normalizer is nilpotent-by-nilpotent: its quotient by the Sylow subgroup
has order dividing the Sylow index, here a prime power. -/
lemma two_normalizer [Finite X] {p q m : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    (P : Sylow p X) (hi : P.index ∣ q ^ m) :
    ∃ n, ((normalizer (P : Set X)).lowerCentralSeries n).lowerCentralSeries n = ⊥ := by
  let H := normalizer (P : Set X)
  have h : (P : Subgroup X) ≤ H := le_normalizer
  let D := (P : Subgroup X).subgroupOf H
  have hd : D.Normal := (normal_subgroupOf_iff_le_normalizer h).mpr le_rfl
  have hc : Nat.card (↥H ⧸ D) ∣ q ^ m := (relIndex_dvd_index_of_le h).trans hi
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq.out).mp hc
  have hn := (IsPGroup.of_card hk).isNilpotent
  obtain ⟨a, ha⟩ := (lower_quot D).mp hn
  have hua : H.lowerCentralSeries a ≤ (P : Subgroup X) := by
    rw [← top_subtype_lowerCentralSeries, map_le_iff_le_comap]
    exact ha
  obtain ⟨b, hb⟩ := (isNilpotent_iff_lowerCentralSeries _).mp P.2.isNilpotent
  exact ⟨max a b, eq_bot_iff.mpr ((lower_le
    ((H.lowerCentralSeries_antitone (le_max_left a b)).trans hua) (le_max_right a b)).trans hb.le)⟩

lemma two_S {p : ℕ} [hp : Fact p.Prime] (P : Sylow p S) (hd : p ∣ Nat.card S) :
    ∃ n, ((normalizer (P : Set S)).lowerCentralSeries n).lowerCentralSeries n = ⊥ := by
  rw [orderS, show 24 = 2 ^ 3 * 3 ^ 1 by rfl] at hd
  have he := P.index_dvd_card
  rw [orderS, show 24 = 2 ^ 3 * 3 ^ 1 by rfl] at he
  rcases hp.out.dvd_mul.mp hd with h|h
  · have e := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h)
    subst p
    exact two_normalizer P (((Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.pow_right
      3).dvd_of_dvd_mul_left he)
  · have e := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (hp.out.dvd_of_dvd_pow h)
    subst p
    exact two_normalizer P (((Nat.prime_three.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.pow_right
      1).dvd_of_dvd_mul_right he)

/-- A periodic commutator lies in every term of the lower central series. -/
lemma cycle_lower (H : Subgroup X) (y : X) (hy : y ∈ H) (n : ℕ) (x : X) (hx : x ∈ H)
    (he : ⁅⁅⁅x,y⁆,y⁆,y⁆ = x) : x ∈ H.lowerCentralSeries n := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    have h : ⁅⁅x,y⁆,y⁆ ∈ H := by
      have h1 : ⁅H,H⁆ ≤ H := lowerCentralSeries_le_self H 1
      exact h1 (commutator_mem_commutator (h1 (commutator_mem_commutator hx hy)) hy)
    have hr : ⁅⁅⁅⁅⁅x,y⁆,y⁆,y⁆,y⁆,y⁆ = ⁅⁅x,y⁆,y⁆ := by rw [he]
    exact he ▸ commutator_mem_commutator (ih _ h hr) hy

def flip4 : S := Equiv.swap 0 1 * Equiv.swap 2 3
def rot3 : S := Equiv.swap 0 1 * Equiv.swap 1 2

/-- A transposition inverts the three-cycle. Commuting with the latter cycles
the three double transpositions. This keeps the flip through two runs. -/
lemma flip_twice (n : ℕ) :
    flip4 ∈ ((⊤ : Subgroup S).lowerCentralSeries n).lowerCentralSeries n := by
  have h : ⁅⁅⁅flip4,rot3⁆,rot3⁆,rot3⁆ = flip4 := by
    have h1 : ⁅flip4,rot3⁆ = Equiv.swap 0 2 * Equiv.swap 1 3 := by ext i; fin_cases i <;> decide
    have h2 : ⁅(Equiv.swap 0 2 * Equiv.swap 1 3 : S),rot3⁆ = Equiv.swap 0 3 * Equiv.swap 1 2 := by
      ext i; fin_cases i <;> decide
    rw [h1, h2]
    ext i; fin_cases i <;> decide
  have ht : rot3 ∈ (⊤ : Subgroup S).lowerCentralSeries n := by
    induction n with
    | zero => exact mem_top _
    | succ n ih =>
      have he : ⁅rot3, Equiv.swap 0 1⁆ = rot3⁻¹ := by ext i; fin_cases i <;> decide
      have hh := commutator_mem_commutator ih (mem_top (Equiv.swap 0 1))
      rw [he] at hh
      exact inv_mem_iff.mp hh
  exact cycle_lower _ _ ht n _ (cycle_lower _ _ (mem_top _) n _ (mem_top _) h) h

lemma inverted_lower (H : Subgroup X) {x y : X} (hx : x ∈ H) (hy : y ∈ H)
    (hi : ⁅x, y⁆ = x ^ 2) (ho : x ^ 11 = 1) (n : ℕ) : x ∈ H.lowerCentralSeries n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have hh := commutator_mem_commutator ih hy
    rw [hi] at hh
    have he : (x ^ 2) ^ 6 = x := by rw [← pow_mul, show 2*6 = 11+1 by rfl, pow_succ, ho, one_mul]
    exact he ▸ (⁅H.lowerCentralSeries n, H⁆ : Subgroup X).pow_mem hh 6

/-- If the flip inverts an element of order eleven, the element survives a third
run: at each step its square is a commutator, and generates the same subgroup. -/
lemma forced_third (H : Subgroup X) (j : S →* X) (hj : ∀ s, j s ∈ H) {x : X}
    (hx : x ∈ H) (hi : ⁅x, j flip4⁆ = x ^ 2) (ho : x ^ 11 = 1) (n : ℕ) : x ∈ third H n := by
  have hm : (⊤ : Subgroup S).map j ≤ H := map_le_iff_le_comap.mpr (fun s _ => hj s)
  have hv : j flip4 ∈ (H.lowerCentralSeries n).lowerCentralSeries n := by
    have hh := mem_map_of_mem j (flip_twice n)
    rw [map_lowerCentralSeries, map_lowerCentralSeries] at hh
    exact lowerCentralSeries_mono n (lowerCentralSeries_mono n hm) hh
  have hu := lowerCentralSeries_le_self _ n hv
  exact inverted_lower _ (inverted_lower _ (inverted_lower _ hx (hj _) hi ho n) hu hi ho n)
    hv hi ho n

end Kourovka20112
