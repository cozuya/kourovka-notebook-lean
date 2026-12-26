module
public import Mathlib

@[expose] public section
noncomputable section
namespace Kourovka1835

abbrev P := Multiplicative (ℤ × ℤ)
abbrev R := MonoidAlgebra ℤ P
def X : P := Multiplicative.ofAdd (1, 0)
def Y : P := Multiplicative.ofAdd (0, 1)
def mP : P →* R := MonoidAlgebra.of ℤ P

theorem mP_inj : Function.Injective mP := MonoidAlgebra.of_injective

theorem mP_ne {p : P} (hp : p ≠ 1) : mP p ≠ 1 :=
  fun h => hp (mP_inj (h.trans (map_one mP).symm))

theorem Y_ne : Y ≠ 1 := by
  intro h
  have := congrArg (fun p : P => p.toAdd.2) h
  exact one_ne_zero (α := ℤ) this

-- The two-unique-products property forces a unit to have singleton support.
theorem unit_single (f : R) (h : IsUnit f) : ∃ p n, f = MonoidAlgebra.single p n := by
  classical
  obtain ⟨g, hfg⟩ := isUnit_iff_dvd_one.mp h
  have hf : 0 < f.coeff.support.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr (MonoidAlgebra.coeff_eq_zero.not.mpr h.ne_zero))
  have hg : 0 < g.coeff.support.card := by
    apply Finset.card_pos.mpr
    rw [Finsupp.support_nonempty_iff, ne_eq, MonoidAlgebra.coeff_eq_zero]
    intro he
    rw [he, mul_zero] at hfg
    exact one_ne_zero hfg
  have aux : ∀ t ∈ f.coeff.support ×ˢ g.coeff.support,
      UniqueMul f.coeff.support g.coeff.support t.1 t.2 → t.1 * t.2 = 1 := by
    intro t ht hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp ht
    have hc := MonoidAlgebra.coeff_mul_mul_of_uniqueMul (f := f) (g := g) hu
    rw [← hfg, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc
    by_contra he
    rw [Finsupp.single_eq_of_ne he] at hc
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb) hc.symm
  have hc : f.coeff.support.card = 1 := by
    by_contra h'
    have hlt : 1 < f.coeff.support.card * g.coeff.support.card :=
      lt_of_lt_of_le (by omega : 1 < f.coeff.support.card) (Nat.le_mul_of_pos_right _ hg)
    obtain ⟨a,ha,b,hb,hab,ua,ub⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hlt
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ha
    obtain ⟨e₁,e₂⟩ := ub h₁ h₂ ((aux a ha ua).trans (aux b hb ub).symm)
    exact hab (Prod.ext e₁ e₂)
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
  exact ⟨p, f.coeff p, MonoidAlgebra.coeff_injective (Finsupp.eq_single_iff.mpr ⟨hp.le, rfl⟩)⟩

-- First-order expansion at the identity, recording both exponents at once.
abbrev Jet := TrivSqZeroExt ℤ (ℤ × ℤ)

def jetMon : P →* Jet where
  toFun p := 1 + TrivSqZeroExt.inr p.toAdd
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, TrivSqZeroExt.inr_add, add_mul, mul_add,
      one_mul, mul_one, TrivSqZeroExt.inr_mul_inr, add_zero]
    abel

def jet : R →ₐ[ℤ] Jet := MonoidAlgebra.lift ℤ Jet P jetMon

theorem jet_mP (p : P) : jet (mP p) = 1 + TrivSqZeroExt.inr p.toAdd :=
  MonoidAlgebra.lift_of jetMon p

theorem unit_of_jet (f : R) (h : IsUnit f) (hj : jet f = 1) : f = 1 := by
  obtain ⟨p,n,rfl⟩ := unit_single f h
  rw [jet, MonoidAlgebra.lift_single] at hj
  have hn := congrArg TrivSqZeroExt.fst hj
  simp [jetMon] at hn
  subst n
  rw [one_smul] at hj
  have hp := congrArg TrivSqZeroExt.snd hj
  simp [jetMon] at hp
  have he : p = 1 := congrArg Multiplicative.ofAdd hp
  rw [he, MonoidAlgebra.one_def]

theorem factor_unit (a : ℕ → P) (n : ℕ) (hn : 2 ≤ n)
    (hu : IsUnit (1 + ∏ i ∈ Finset.range n, (mP (a i) - 1))) : ∃ i, a i = 1 := by
  classical
  have hj : ∀ k : ℕ, 2 ≤ k → (∏ i ∈ Finset.range k, (jet (mP (a i)) - 1)) = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [Finset.prod_range_succ, jet_mP, TrivSqZeroExt.inr_mul_inr]
    | succ k _ ih => rw [Finset.prod_range_succ, ih, zero_mul]
  have he := unit_of_jet _ hu (by simp only [map_add, map_one, map_prod, map_sub, hj n hn, add_zero])
  have hz : (∏ i ∈ Finset.range n, (mP (a i) - 1)) = 0 := add_left_cancel (he.trans (add_zero _).symm)
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨i, mP_inj ((sub_eq_zero.mp hi).trans (map_one mP).symm)⟩

-- A nonzero element cannot be divided successively by nonunits forever.
theorem chain_unit (f h : ℕ → R) (h0 : f 0 ≠ 0)
    (hs : ∀ i, f i = h i * f (i+1)) : ∃ i, 1 ≤ i ∧ IsUnit (h i) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have hn : ∀ i, f i ≠ 0 := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => exact fun e => ih ((hs i).trans (by rw [e, mul_zero]))
  let J : ℕ →o Submodule R R :=
    ⟨fun i => Ideal.span {f i}, monotone_nat_of_le_succ fun i =>
      Ideal.span_singleton_le_span_singleton.mpr ⟨h i, (hs i).trans (mul_comm _ _)⟩⟩
  obtain ⟨n,hn'⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) J
  have he : J (n+1+1) ≤ J (n+1) := ((hn' _ (by omega : n ≤ n+1+1)).symm.trans
    (hn' _ (by omega : n ≤ n+1))).le
  obtain ⟨r,hr⟩ := Ideal.span_singleton_le_span_singleton.mp (show
    Ideal.span {f (n+1+1)} ≤ Ideal.span {f (n+1)} from he)
  refine ⟨n+1, by omega, isUnit_iff_dvd_one.mpr ⟨r, ?_⟩⟩
  apply mul_left_cancel₀ (hn (n+1+1))
  calc
    f (n+1+1) * 1 = f (n+1) * r := (mul_one _).trans hr
    _ = _ := by rw [hs (n+1)]; ac_rfl

end Kourovka1835
