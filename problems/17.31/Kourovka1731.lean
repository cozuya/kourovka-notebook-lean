module
public import Mathlib

/-
Kourovka Notebook 17.31: a nontrivial soluble right-orderable group has infinite abelianization.
The main theorem has no hypotheses; everything is proved here from Mathlib.

Section FiniteConjugates: in a soluble group with finite abelianization every finite set lies in
a finitely generated subgroup with finite abelianization. So it is enough to treat finitely
generated groups.

The other sections: a finitely generated soluble group that acts on a linearly ordered set by
order-preserving maps without a bounded orbit has infinite abelianization. This gives what is
needed of the theorem of Chiswell and Kropholler (soluble right-orderable groups are locally
indicable). The proof is an induction on the derived length. Let N be the last nontrivial term of
the derived series. If N has a bounded orbit, H/N acts on the cuts fixed by N. If an element of N
moves every point beyond every other one, translation numbers relative to it are a nonzero
homomorphism to ℝ, first on N and then, after passing to cuts fixed by the kernel, on H. If N has
unbounded orbits but no such element, H/N acts on an orbit in an ultrapower of the cuts.
-/

@[expose] public section

open Filter
open scoped Topology commutatorElement

universe u

noncomputable section

namespace Kourovka1731

section FiniteConjugates

open scoped commutatorElement

variable {G : Type u} [Group G]

/-- A single finite set of parameters suffices for any finite family of words,
provided that each letter belongs to the subgroup for some finite set of parameters. -/
private theorem finite_capture (P : Set G → Subgroup G) (hP : Monotone P)
    {S X : Set G} (hs : ∀ x ∈ S, ∃ U : Set G, U.Finite ∧ x ∈ P U)
    (hX : X.Finite) (hXS : X ⊆ Subgroup.closure S) :
    ∃ U : Set G, U.Finite ∧ X ⊆ P U := by
  have hmem : ∀ x ∈ Subgroup.closure S, ∃ U : Set G, U.Finite ∧ x ∈ P U := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem a ha => exact hs a ha
    | one => exact ⟨∅, Set.finite_empty, (P ∅).one_mem⟩
    | mul a b _ _ ha hb =>
      obtain ⟨U, hU, hu⟩ := ha
      obtain ⟨V, hV, hv⟩ := hb
      exact ⟨U ∪ V, hU.union hV, (P (U ∪ V)).mul_mem
        (hP Set.subset_union_left hu) (hP Set.subset_union_right hv)⟩
    | inv a _ ha =>
      obtain ⟨U, hU, hu⟩ := ha
      exact ⟨U, hU, (P U).inv_mem hu⟩
  induction X, hX using Set.Finite.induction_on with
  | empty => exact ⟨∅, Set.finite_empty, Set.empty_subset _⟩
  | @insert x X _ _ ih =>
    obtain ⟨U, hU, hu⟩ := hmem x (hXS (Set.mem_insert x X))
    obtain ⟨V, hV, hv⟩ := ih ((Set.subset_insert _ _).trans hXS)
    refine ⟨U ∪ V, hU.union hV, ?_⟩
    rintro z (rfl | hz)
    · exact hP Set.subset_union_left hu
    · exact hP Set.subset_union_right (hv hz)

/-- After killing representatives for the abelianization the quotient is perfect,
so solvability forces it to be trivial. -/
private theorem normal_generators [Group.IsSolvable G] {F : Set G}
    (hF : ∀ x : G, ∃ f ∈ F, Abelianization.of x = Abelianization.of f) :
    Subgroup.normalClosure F = ⊤ := by
  by_contra hN
  let N := Subgroup.normalClosure F
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN
  apply (Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ N)).not_ge
  rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
  intro y _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨f, hf, he⟩ := hF x
  refine ⟨x * f⁻¹, ?_, ?_⟩
  · change x * f⁻¹ ∈ commutator G
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  · have h : QuotientGroup.mk' N f = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact Subgroup.subset_normalClosure hf
    rw [map_mul, map_inv, h, inv_one, mul_one]

private def conjugates (Y X : Set G) : Set G := Set.image2 (fun y x => MulAut.conj y x) Y X

private theorem finite_conjugators_for_words {F X : Set G} (hF : Subgroup.normalClosure F = ⊤)
    (hX : X.Finite) : ∃ U : Set G, U.Finite ∧ X ⊆ Subgroup.closure (conjugates U F) := by
  refine finite_capture (fun U => Subgroup.closure (conjugates U F)) ?_
    (S := Group.conjugatesOfSet F) ?_ hX ?_
  · intro U V huv
    exact Subgroup.closure_mono (Set.image2_subset huv (Set.Subset.refl F))
  · intro x hx
    obtain ⟨f, hf, hfx⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨u, rfl⟩ := isConj_iff.mp hfx
    exact ⟨{u}, Set.finite_singleton _,
      Subgroup.subset_closure ⟨u, Set.mem_singleton _, f, hf, rfl⟩⟩
  · change X ⊆ Subgroup.normalClosure F
    rw [hF]
    exact fun x _ => Subgroup.mem_top x

/-- Keep only the finitely many errors needed for a given set of factorizations. -/
private theorem finite_errors {Z : Set G} {A L : Subgroup G} [A.Normal]
    (hZ : Z.Finite) (h : Z ⊆ (↑(A ⊔ L) : Set G)) :
    ∃ B : Set G, B.Finite ∧ 1 ∈ B ∧ B ⊆ A ∧
      ∀ z ∈ Z, ∃ b ∈ B, ∃ l ∈ L, b * l = z := by
  have h' : ∀ z : Z, ∃ b ∈ A, ∃ l ∈ L, b * l = z.val :=
    fun z => Subgroup.mem_sup_of_normal_left.mp (h z.property)
  choose b hb hl using h'
  have : Finite Z := hZ
  refine ⟨insert 1 (Set.range b), (Set.finite_range b).insert _, Set.mem_insert _ _, ?_, ?_⟩
  · rintro _ (rfl | ⟨z, rfl⟩)
    · exact A.one_mem
    · exact hb z
  · intro z hz
    exact ⟨b ⟨z, hz⟩, Or.inr ⟨⟨z, hz⟩, rfl⟩, hl ⟨z, hz⟩⟩

private theorem conj_product (a b x : G) :
    MulAut.conj (a * b) x = MulAut.conj a (MulAut.conj b x) := by
  rw [map_mul, MulAut.mul_apply]

private theorem conj_conjugate (a b x : G) :
    MulAut.conj a (MulAut.conj b x) = MulAut.conj (MulAut.conj a b) (MulAut.conj a x) := by
  rw [MulAut.conj_apply b, map_mul, map_mul, map_inv]
  rfl

private theorem conj_from_generators {K : Subgroup G} {S : Set G} {y x : G}
    (h : ∀ s ∈ S, MulAut.conj y s ∈ K) (hx : x ∈ Subgroup.closure S) : MulAut.conj y x ∈ K := by
  have hle : Subgroup.closure S ≤ K.comap (MulAut.conj y).toMonoidHom := by
    rw [Subgroup.closure_le]
    exact fun s hs => h s hs
  exact hle hx

/-- Modulo the next derived subgroup of `A`, the element `[b,l]` commutes with `c`.
Thus conjugating twice does not require adding further generators. -/
private theorem conj_twice {A L K : Subgroup G} [A.Normal] {B : Set G}
    (hBA : B ⊆ A) (h1 : 1 ∈ B) (hK : ∀ b ∈ B, ∀ l ∈ L, MulAut.conj b l ∈ K)
    {c b l : G} (hc : c ∈ B) (hb : b ∈ B) (hl : l ∈ L) :
    MulAut.conj c (MulAut.conj b l) ∈ ⁅A, A⁆ ⊔ K := by
  have hlK : l ∈ K := by simpa using hK 1 h1 l hl
  have hdA : ⁅b, l⁆ ∈ A := Subgroup.commutator_le_left A ⊤
    (Subgroup.commutator_mem_commutator (hBA hb) (Subgroup.mem_top l))
  have hdK : ⁅b, l⁆ ∈ K := K.mul_mem (hK b hb l hl) (K.inv_mem hlK)
  rw [conj_eq_commutatorElement_mul (g₁ := b), map_mul,
    conj_eq_commutatorElement_mul (g₁ := c) (g₂ := ⁅b, l⁆), mul_assoc]
  exact Subgroup.mul_mem_sup (Subgroup.commutator_mem_commutator (hBA hc) hdA)
    (K.mul_mem hdK (hK c hc l hl))

/-- Work in the same ambient group throughout. Membership in the join here
represents generation modulo the `n`th derived subgroup. -/
private theorem capture_mod_derived {F : Set G} (hF : Subgroup.normalClosure F = ⊤)
    (n : ℕ) {X : Set G} (hX : X.Finite) :
    ∃ Y : Set G, Y.Finite ∧ 1 ∈ Y ∧
      conjugates Y X ⊆ (↑(derivedSeries G n ⊔ Subgroup.closure (conjugates Y F)) : Set G) := by
  induction n generalizing X with
  | zero =>
    refine ⟨{1}, Set.finite_singleton _, Set.mem_singleton _, ?_⟩
    rw [derivedSeries_zero, top_sup_eq]
    exact fun x _ => Subgroup.mem_top x
  | succ n ih =>
    -- Record the conjugators in the words for X before using induction.
    obtain ⟨U, hU, hXU⟩ := finite_conjugators_for_words hF hX
    obtain ⟨T, hT, h1T, hTU⟩ := ih hU
    let L := Subgroup.closure (conjugates T F)
    have hfin : (conjugates T U).Finite := hT.image2 _ hU
    obtain ⟨B, hB, h1B, hBA, hdecomp⟩ := finite_errors hfin hTU
    let Y := Set.image2 (· * ·) B T
    let K := Subgroup.closure (conjugates Y F)
    have hK : ∀ b ∈ B, ∀ l ∈ L, MulAut.conj b l ∈ K := by
      intro b hb l hl
      refine conj_from_generators ?_ hl
      rintro _ ⟨t, ht, f, hf, rfl⟩
      rw [← conj_product]
      exact Subgroup.subset_closure ⟨b * t, ⟨b, hb, t, ht, rfl⟩, f, hf, rfl⟩
    refine ⟨Y, hB.image2 _ hT, ⟨1, h1B, 1, h1T, one_mul _⟩, ?_⟩
    rintro _ ⟨_, ⟨c, hc, t, ht, rfl⟩, x, hx, rfl⟩
    refine conj_from_generators ?_ (hXU hx)
    rintro _ ⟨u, hu, f, hf, rfl⟩
    have htf : MulAut.conj t f ∈ L := Subgroup.subset_closure ⟨t, ht, f, hf, rfl⟩
    obtain ⟨b, hb, l, hl, heq⟩ := hdecomp (MulAut.conj t u) ⟨t, ht, u, hu, rfl⟩
    rw [conj_product, conj_conjugate t, ← heq, conj_product b]
    exact conj_twice hBA h1B hK hc hb (L.mul_mem (L.mul_mem hl htf) (L.inv_mem hl))

/-- Simultaneous containment, now with exact generation. -/
private theorem capture_conjugates [Group.IsSolvable G] {F X : Set G}
    (hF : Subgroup.normalClosure F = ⊤) (hX : X.Finite) :
    ∃ Y : Set G, Y.Finite ∧ 1 ∈ Y ∧
      ∀ y ∈ Y, ∀ x ∈ X, MulAut.conj y x ∈ Subgroup.closure (conjugates Y F) := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  obtain ⟨Y, hY, h1, h⟩ := capture_mod_derived hF n hX
  rw [hn, bot_sup_eq] at h
  exact ⟨Y, hY, h1, fun y hy x hx => h ⟨y, hy, x, hx, rfl⟩⟩

/-- Record the finitely many entries of the commutators used for elements of `Z`. -/
private theorem finite_commutator_support {Z : Set G} (hZ : Z.Finite) (h : Z ⊆ commutator G) :
    ∃ X : Set G, X.Finite ∧ Z ⊆ (↑⁅Subgroup.closure X, Subgroup.closure X⁆ : Set G) := by
  refine finite_capture (fun X => ⁅Subgroup.closure X, Subgroup.closure X⁆) ?_
    (S := commutatorSet G) ?_ hZ ?_
  · intro U V huv
    exact Subgroup.commutator_mono (Subgroup.closure_mono huv) (Subgroup.closure_mono huv)
  · rintro _ ⟨a, b, rfl⟩
    refine ⟨{a, b}, (Set.finite_singleton b).insert a, Subgroup.commutator_mem_commutator ?_ ?_⟩
    · exact Subgroup.subset_closure (Set.mem_insert a _)
    · exact Subgroup.subset_closure (Or.inr (Set.mem_singleton b))
  · rwa [← commutator_eq_closure]

private theorem ab_surjective (H : Type u) [Group H] :
    Function.Surjective (Abelianization.of : H →* Abelianization H) :=
  QuotientGroup.mk'_surjective (commutator H)

/-- If the same positive power of each generator lies in the derived subgroup,
the finitely generated abelianization is torsion, hence finite. -/
private theorem finite_of_generator_powers {S : Set G} (hS : S.Finite) {m : ℕ} (hm : 0 < m)
    (hp : ∀ x ∈ S, x ^ m ∈ ⁅Subgroup.closure S, Subgroup.closure S⁆) :
    Finite (Abelianization (Subgroup.closure S)) := by
  let K := Subgroup.closure S
  let q : K →* Abelianization K := Abelianization.of
  have hle : K ≤ (q ^ m).ker.map K.subtype := by
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    let k : K := ⟨x, Subgroup.subset_closure hx⟩
    have hk : k ^ m ∈ commutator K := by
      rw [← Subgroup.mem_map_iff_mem K.subtype_injective, K.map_subtype_commutator]
      exact hp x hx
    refine ⟨k, ?_, rfl⟩
    change (q ^ m) k = 1
    rw [MonoidHom.pow_apply, ← map_pow]
    exact Abelianization.commutator_subset_ker q hk
  have : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr ((Subgroup.fg_iff K).mpr ⟨S, rfl, hS⟩)
  have : Group.FG (Abelianization K) := Group.fg_of_surjective (ab_surjective K)
  apply CommGroup.finite_of_fg_isMulTorsion
  intro a
  obtain ⟨k, rfl⟩ := ab_surjective K a
  have hk : k ∈ (q ^ m).ker := (Subgroup.mem_map_iff_mem K.subtype_injective).mp (hle k.property)
  rw [MonoidHom.mem_ker, MonoidHom.pow_apply] at hk
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hk⟩

/-- In a solvable group with finite abelianization, every finite set lies in a
finitely generated subgroup which also has finite abelianization. -/
theorem fg_with_finite_abelianization [Group.IsSolvable G] [Finite (Abelianization G)]
    {S : Set G} (hS : S.Finite) :
    ∃ K : Subgroup G, S ⊆ K ∧ K.FG ∧ Finite (Abelianization K) := by
  choose r hr using ab_surjective G
  let F := Set.range r
  have hF : F.Finite := Set.finite_range r
  have hgen : Subgroup.normalClosure F = ⊤ :=
    normal_generators fun x => ⟨r (Abelianization.of x), Set.mem_range_self _, (hr _).symm⟩
  let m := Nat.card (Abelianization G)
  have hm : 0 < m := Nat.card_pos
  have hp : (fun x : G => x ^ m) '' F ⊆ commutator G := by
    rintro _ ⟨f, _, rfl⟩
    change f ^ m ∈ commutator G
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_pow]
    exact pow_card_eq_one'
  obtain ⟨X, hX, hpow⟩ := finite_commutator_support (hF.image _) hp
  obtain ⟨Y, hY, h1, hcap⟩ := capture_conjugates hgen (hX.union hS)
  let K := Subgroup.closure (conjugates Y F)
  have hfin : (conjugates Y F).Finite := hY.image2 _ hF
  refine ⟨K, ?_, (Subgroup.fg_iff K).mpr ⟨_, rfl, hfin⟩, finite_of_generator_powers hfin hm ?_⟩
  · intro s hs
    simpa using hcap 1 h1 s (Or.inr hs)
  · rintro _ ⟨y, hy, f, hf, rfl⟩
    have hle : (Subgroup.closure X).map (MulAut.conj y).toMonoidHom ≤ K := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      exact fun x hx => hcap y hy x (Or.inl hx)
    have hcomm := Subgroup.commutator_mono hle hle
    rw [← Subgroup.map_commutator] at hcomm
    rw [← map_pow]
    exact hcomm ⟨f ^ m, hpow (Set.mem_image_of_mem _ hf), rfl⟩

end FiniteConjugates

/- A finitely generated soluble group that acts on a linearly ordered set without a bounded
   orbit has infinite abelianization. This replaces the theorem of Chiswell and Kropholler
   (soluble right-orderable groups are locally indicable); the proof is an induction on the
   derived length and uses neither amenability nor measures. -/

section Quasimorphisms

variable {M : Type u} [Group M] {τ : M → ℝ} {D : ℝ}

theorem eq_of_mul_bounded {a b C : ℝ} (h : ∀ n : ℕ, |(n : ℝ) * a - n * b| ≤ C) : a = b := by
  by_contra hne
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |a - b|)
  have h1 := h n
  rw [← mul_sub, abs_mul, Nat.abs_cast] at h1
  exact absurd h1 (not_le.mpr ((div_lt_iff₀ hpos).mp hn))

/-- A function that is additive up to a bounded error and exactly additive on powers. -/
structure Homogeneous (τ : M → ℝ) (D : ℝ) : Prop where
  pow : ∀ (x : M) (n : ℕ), τ (x ^ n) = n * τ x
  mul : ∀ x y, |τ (x * y) - τ x - τ y| ≤ D

theorem Homogeneous.one (h : Homogeneous τ D) : τ 1 = 0 := by
  simpa using h.pow 1 0

theorem Homogeneous.inv (h : Homogeneous τ D) (x : M) : τ x⁻¹ = -τ x := by
  apply eq_of_mul_bounded (C := D)
  intro n
  have h1 := h.mul (x⁻¹ ^ n) (x ^ n)
  rw [inv_pow, inv_mul_cancel, h.one, ← inv_pow, h.pow, h.pow] at h1
  rwa [show (n : ℝ) * τ x⁻¹ - n * -τ x = -(0 - n * τ x⁻¹ - n * τ x) by ring, abs_neg]

theorem Homogeneous.conj (h : Homogeneous τ D) (g x : M) : τ (g * x * g⁻¹) = τ x := by
  apply eq_of_mul_bounded (C := 2 * D)
  intro n
  rw [← h.pow, ← h.pow, conj_pow]
  have h1 := abs_le.mp (h.mul (g * x ^ n) g⁻¹)
  have h2 := abs_le.mp (h.mul g (x ^ n))
  rw [h.inv] at h1
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- If τ vanishes on a normal subgroup N, then it is constant on the cosets of N. -/
theorem Homogeneous.mul_of_zero (h : Homogeneous τ D) {N : Subgroup M} [N.Normal]
    (hN : ∀ x ∈ N, τ x = 0) (x : M) {c : M} (hc : c ∈ N) : τ (x * c) = τ x := by
  apply eq_of_mul_bounded (C := D)
  intro n
  have hq : (x ^ n)⁻¹ * (x * c) ^ n ∈ N := by
    apply (QuotientGroup.eq (s := N)).mp
    change QuotientGroup.mk' N (x ^ n) = QuotientGroup.mk' N ((x * c) ^ n)
    have h1 : QuotientGroup.mk' N c = 1 := (QuotientGroup.eq_one_iff c).mpr hc
    rw [map_pow, map_pow, map_mul, h1, mul_one]
  have h2 := h.mul (x ^ n) ((x ^ n)⁻¹ * (x * c) ^ n)
  rw [mul_inv_cancel_left, hN _ hq, sub_zero, h.pow, h.pow] at h2
  exact h2

/-- Additivity on a subgroup whose commutators lie in a normal subgroup where τ vanishes. -/
theorem Homogeneous.add_of_zero (h : Homogeneous τ D) {N K : Subgroup M} [N.Normal]
    (hN : ∀ x ∈ N, τ x = 0) (hK : ⁅K, K⁆ ≤ N) {x y : M} (hx : x ∈ K) (hy : y ∈ K) :
    τ (x * y) = τ x + τ y := by
  apply eq_of_mul_bounded (C := D)
  intro n
  have hq : (x ^ n * y ^ n)⁻¹ * (x * y) ^ n ∈ N := by
    apply (QuotientGroup.eq (s := N)).mp
    change QuotientGroup.mk' N (x ^ n * y ^ n) = QuotientGroup.mk' N ((x * y) ^ n)
    have h1 : Commute (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (hK (Subgroup.commutator_mem_commutator hx hy))
    rw [map_mul, map_pow, map_pow, map_pow, map_mul, h1.mul_pow]
  have h2 := h.mul_of_zero hN (x ^ n * y ^ n) hq
  rw [mul_inv_cancel_left] at h2
  have h3 := h.mul (x ^ n) (y ^ n)
  rw [← h2, h.pow, h.pow, h.pow] at h3
  rwa [show (n : ℝ) * τ (x * y) - n * (τ x + τ y) = n * τ (x * y) - n * τ x - n * τ y by ring]

/-- One step down the derived series. -/
theorem Homogeneous.zero_step (h : Homogeneous τ D) (n : ℕ)
    (hN : ∀ x ∈ derivedSeries M (n + 2), τ x = 0) :
    ∀ x ∈ derivedSeries M (n + 1), τ x = 0 := by
  have hadd : ∀ {x y : M}, x ∈ derivedSeries M (n + 1) → y ∈ derivedSeries M (n + 1) →
      τ (x * y) = τ x + τ y := fun hx hy => h.add_of_zero hN le_rfl hx hy
  have hcomm : ∀ x ∈ derivedSeries M n, ∀ y ∈ derivedSeries M n, τ ⁅x, y⁆ = 0 := by
    intro x hx y hy
    have hmem : ∀ k : ℕ, ⁅x ^ k, y⁆ ∈ derivedSeries M (n + 1) := fun k =>
      Subgroup.commutator_mem_commutator (Subgroup.pow_mem _ hx k) hy
    have hk : ∀ k : ℕ, τ ⁅x ^ k, y⁆ = k * τ ⁅x, y⁆ := by
      intro k
      induction k with
      | zero => rw [pow_zero, commutatorElement_one_left, h.one]; simp
      | succ k ih =>
        have e : ⁅x ^ (k + 1), y⁆ = x * ⁅x ^ k, y⁆ * x⁻¹ * ⁅x, y⁆ := by
          simp only [commutatorElement_def, pow_succ']
          group
        have hm : x * ⁅x ^ k, y⁆ * x⁻¹ ∈ derivedSeries M (n + 1) :=
          (derivedSeries_normal M (n + 1)).conj_mem _ (hmem k) x
        have h1 := hmem 1
        rw [pow_one] at h1
        rw [e, hadd hm h1, h.conj, ih]
        push_cast
        ring
    apply eq_of_mul_bounded (C := D)
    intro k
    rw [mul_zero, sub_zero, ← hk]
    have h1 := h.mul (x ^ k) (y * (x ^ k)⁻¹ * y⁻¹)
    rw [h.conj, h.inv, sub_neg_eq_add, sub_add_cancel] at h1
    rwa [commutatorElement_def, show x ^ k * y * (x ^ k)⁻¹ * y⁻¹ = x ^ k * (y * (x ^ k)⁻¹ * y⁻¹) by group]
  intro x hx
  rw [derivedSeries_succ, Subgroup.commutator_def] at hx
  have hle : ∀ z, z ∈ Subgroup.closure {g | ∃ g₁ ∈ derivedSeries M n, ∃ g₂ ∈ derivedSeries M n,
      ⁅g₁, g₂⁆ = g} → z ∈ derivedSeries M (n + 1) := by
    intro z hz
    rwa [derivedSeries_succ, Subgroup.commutator_def]
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := hz
    exact hcomm _ h₁ _ h₂
  | one => exact h.one
  | mul a b ha hb iha ihb => rw [hadd (hle a ha) (hle b hb), iha, ihb, add_zero]
  | inv a _ iha => rw [h.inv, iha, neg_zero]

/-- On a soluble group a homogeneous quasimorphism is a homomorphism. -/
theorem Homogeneous.additive (h : Homogeneous τ D) {d : ℕ} (hd : derivedSeries M d = ⊥)
    (x y : M) : τ (x * y) = τ x + τ y := by
  have hz : ∀ j ≤ d, ∀ z ∈ derivedSeries M (d - j + 1), τ z = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ z hz
      have : z ∈ derivedSeries M d := derivedSeries_antitone M (Nat.le_succ d) hz
      rw [hd, Subgroup.mem_bot] at this
      rw [this, h.one]
    | succ j ih =>
      intro hj
      apply h.zero_step (d - (j + 1))
      rw [show d - (j + 1) + 2 = d - j + 1 by omega]
      exact ih (by omega)
  have h1 := hz d le_rfl
  rw [Nat.sub_self, zero_add] at h1
  exact h.add_of_zero (K := ⊤) h1 (by rw [derivedSeries_succ, derivedSeries_zero])
    (Subgroup.mem_top x) (Subgroup.mem_top y)

end Quasimorphisms

/-- An action of H on a linearly ordered set by order-preserving maps. -/
structure OrderAction (H Ω : Type u) [Group H] [LinearOrder Ω] where
  act : H → Ω → Ω
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g * h) x = act g (act h x)
  mono : ∀ g {x y}, x ≤ y → act g x ≤ act g y

namespace OrderAction

variable {H Ω : Type u} [Group H] [LinearOrder Ω] (A : OrderAction H Ω)

theorem inv_act (g : H) (x : Ω) : A.act g⁻¹ (A.act g x) = x := by
  rw [← A.mul, inv_mul_cancel, A.one]

theorem act_inv (g : H) (x : Ω) : A.act g (A.act g⁻¹ x) = x := by
  rw [← A.mul, mul_inv_cancel, A.one]

theorem le_iff (g : H) {x y : Ω} : A.act g x ≤ A.act g y ↔ x ≤ y := by
  refine ⟨fun h => ?_, A.mono g⟩
  have := A.mono g⁻¹ h
  rwa [A.inv_act, A.inv_act] at this

theorem lt_iff (g : H) {x y : Ω} : A.act g x < A.act g y ↔ x < y := by
  rw [← not_le, ← not_le, A.le_iff]

/-- No orbit is bounded above. -/
def Unbounded : Prop := ∀ x y, ∃ g, y < A.act g x

/-- The powers of z move every point beyond every other one. -/
def Pushes (z : H) : Prop := ∀ x y, ∃ k : ℕ, y < A.act (z ^ k) x

/-- The induced action on lower sets. -/
def lower : OrderAction H (LowerSet Ω) where
  act g L := ⟨{y | A.act g⁻¹ y ∈ L}, fun _ _ hba hb => L.lower (A.mono _ hba) hb⟩
  one L := by
    ext y
    change A.act 1⁻¹ y ∈ L ↔ y ∈ L
    rw [inv_one, A.one]
  mul g h L := by
    ext y
    change A.act (g * h)⁻¹ y ∈ L ↔ A.act h⁻¹ (A.act g⁻¹ y) ∈ L
    rw [mul_inv_rev, A.mul]
  mono g _ _ h _ hy := h hy

theorem mem_lower {g : H} {L : LowerSet Ω} {y : Ω} :
    y ∈ A.lower.act g L ↔ A.act g⁻¹ y ∈ L := Iff.rfl

theorem act_mem_lower {g : H} {L : LowerSet Ω} {y : Ω} (h : y ∈ L) :
    A.act g y ∈ A.lower.act g L := by
  rwa [mem_lower, A.inv_act]

theorem lower_lt {g : H} {L L' : LowerSet Ω} {x y : Ω} (hx : x ∈ L) (hy : y ∉ L')
    (h : y < A.act g x) : L' < A.lower.act g L := by
  apply lt_of_not_ge
  intro hle
  exact hy (hle ((A.lower.act g L).lower h.le (A.act_mem_lower hx)))

/-- Restriction to a subset that is mapped into itself. -/
def restrict (P : Ω → Prop) (hP : ∀ g x, P x → P (A.act g x)) : OrderAction H {x // P x} where
  act g x := ⟨A.act g x.1, hP g x.1 x.2⟩
  one x := Subtype.ext (A.one x.1)
  mul g h x := Subtype.ext (A.mul g h x.1)
  mono g _ _ h := A.mono g h

/-- If a normal subgroup has a bounded orbit, then the cuts that it fixes carry an unbounded
action in which it acts trivially. -/
theorem fixed_cuts (hA : A.Unbounded) (K : Subgroup H) [hK : K.Normal] {x₀ y₀ : Ω}
    (hb : ∀ k ∈ K, A.act k x₀ ≤ y₀) :
    ∃ (Ω' : Type u) (_ : LinearOrder Ω') (_ : Nonempty Ω') (A' : OrderAction H Ω'),
      A'.Unbounded ∧ (∀ k ∈ K, ∀ x, A'.act k x = x) ∧ ∀ z, A.Pushes z → A'.Pushes z := by
  let P : LowerSet Ω → Prop := fun L =>
    (∃ x, x ∈ L) ∧ (∃ x, x ∉ L) ∧ ∀ k ∈ K, A.lower.act k L = L
  have hP : ∀ g L, P L → P (A.lower.act g L) := by
    rintro g L ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
    refine ⟨⟨_, A.act_mem_lower (g := g) hx⟩, ⟨A.act g y, ?_⟩, fun k hk => ?_⟩
    · rwa [mem_lower, A.inv_act]
    · have h1 := h (g⁻¹ * k * g) (by simpa using hK.conj_mem k hk g⁻¹)
      calc A.lower.act k (A.lower.act g L) = A.lower.act g (A.lower.act (g⁻¹ * k * g) L) := by
            rw [← A.lower.mul, ← A.lower.mul]; congr 1; group
        _ = _ := by rw [h1]
  have hlt : ∀ g (L L' : {L // P L}) , (∀ x ∈ L.1, ∀ y, y ∉ L'.1 → y < A.act g x) →
      L' < (A.lower.restrict P hP).act g L := by
    rintro g ⟨L, ⟨x, hx⟩, _⟩ ⟨L', _, ⟨y, hy⟩, _⟩ h
    exact A.lower_lt hx hy (h x hx y hy)
  have key : ∀ g (L L' : {L // P L}) (x y : Ω), x ∈ L.1 → y ∉ L'.1 → y < A.act g x →
      L' < (A.lower.restrict P hP).act g L :=
    fun g L L' x y hx hy h => A.lower_lt hx hy h
  refine ⟨{L // P L}, inferInstance, ?_, A.lower.restrict P hP, ?_, ?_, ?_⟩
  · let L : LowerSet Ω := ⟨{y | ∃ k ∈ K, y ≤ A.act k x₀}, by
      rintro a b hba ⟨k, hk, h⟩
      exact ⟨k, hk, hba.trans h⟩⟩
    refine ⟨L, ⟨x₀, 1, K.one_mem, (A.one x₀).ge⟩, ?_, ?_⟩
    · obtain ⟨g, hg⟩ := hA x₀ y₀
      refine ⟨A.act g x₀, ?_⟩
      rintro ⟨k, hk, h⟩
      exact (h.trans (hb k hk)).not_gt hg
    · intro k hk
      ext y
      change A.act k⁻¹ y ∈ L ↔ y ∈ L
      constructor
      · rintro ⟨l, hl, h⟩
        refine ⟨k * l, K.mul_mem hk hl, ?_⟩
        have := A.mono k h
        rwa [A.act_inv, ← A.mul] at this
      · rintro ⟨l, hl, h⟩
        refine ⟨k⁻¹ * l, K.mul_mem (K.inv_mem hk) hl, ?_⟩
        rw [A.mul]
        exact A.mono k⁻¹ h
  · intro L L'
    obtain ⟨x, hx⟩ := L.2.1
    obtain ⟨y, hy⟩ := L'.2.2.1
    obtain ⟨g, hg⟩ := hA x y
    exact ⟨g, key g L L' x y hx hy hg⟩
  · intro k hk L
    exact Subtype.ext (L.2.2.2 k hk)
  · intro z hz L L'
    obtain ⟨x, hx⟩ := L.2.1
    obtain ⟨y, hy⟩ := L'.2.2.1
    obtain ⟨k, hk⟩ := hz x y
    exact ⟨k, key _ L L' x y hx hy hk⟩

/-- The action of a quotient by a normal subgroup that acts trivially. -/
def descend (N : Subgroup H) [N.Normal] (hN : ∀ n ∈ N, ∀ x, A.act n x = x) :
    OrderAction (H ⧸ N) Ω where
  act q := A.act q.out
  one x := by
    apply hN
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']
  mul p q x := by
    have h : (p.out * q.out)⁻¹ * (p * q).out ∈ N := by
      rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq',
        QuotientGroup.out_eq']
    have h1 := hN _ h x
    rw [A.mul] at h1
    rw [← A.mul]
    calc A.act (p * q).out x = A.act (p.out * q.out) (A.act (p.out * q.out)⁻¹ (A.act (p * q).out x)) :=
          (A.act_inv _ _).symm
      _ = _ := by rw [h1]
  mono q _ _ h := A.mono _ h

theorem descend_mk (N : Subgroup H) [N.Normal] (hN : ∀ n ∈ N, ∀ x, A.act n x = x) (g : H) (x : Ω) :
    (A.descend N hN).act (g : H ⧸ N) x = A.act g x := by
  change A.act (g : H ⧸ N).out x = _
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hn, A.mul, hN _ n.2]

/- Translation numbers. -/
section Translation

variable {A} {z : H}

theorem Pushes.lt (hz : A.Pushes z) (x : Ω) : x < A.act z x := by
  by_contra h
  have h1 : ∀ k : ℕ, A.act (z ^ k) x ≤ x := by
    intro k
    induction k with
    | zero => rw [pow_zero, A.one]
    | succ k ih =>
      rw [pow_succ, A.mul]
      exact (A.mono _ (not_lt.mp h)).trans ih
  obtain ⟨k, hk⟩ := hz x x
  exact (h1 k).not_gt hk

theorem Pushes.strictMono (hz : A.Pushes z) (x : Ω) : StrictMono fun k : ℤ => A.act (z ^ k) x := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [zpow_add_one, A.mul]
  exact (A.lt_iff _).mpr (hz.lt x)

theorem Pushes.floor (hz : A.Pushes z) (x₀ y : Ω) :
    ∃ k : ℤ, A.act (z ^ k) x₀ ≤ y ∧ y < A.act (z ^ (k + 1)) x₀ := by
  obtain ⟨K, hK⟩ := hz x₀ y
  obtain ⟨J, hJ⟩ := hz y x₀
  have hbdd : ∃ b : ℤ, ∀ k : ℤ, A.act (z ^ k) x₀ ≤ y → k ≤ b := by
    refine ⟨K, fun k hk => ?_⟩
    by_contra h
    have h1 := hz.strictMono x₀ (not_le.mp h)
    simp only [zpow_natCast] at h1
    exact (hk.trans_lt hK).not_gt h1
  have hne : ∃ k : ℤ, A.act (z ^ k) x₀ ≤ y := by
    refine ⟨-(J : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← A.le_iff (z ^ J), A.act_inv]
    exact hJ.le
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  refine ⟨k, hk, not_le.mp fun h => ?_⟩
  have := hmax _ h
  omega

theorem commute_zpow (hc : ∀ m x, A.act (m * z) x = A.act (z * m) x) (m : H) (k : ℤ) (x : Ω) :
    A.act m (A.act (z ^ k) x) = A.act (z ^ k) (A.act m x) := by
  have h1 : ∀ x, A.act m (A.act z x) = A.act z (A.act m x) := fun x => by
    rw [← A.mul, ← A.mul, hc]
  have h2 : ∀ x, A.act m (A.act z⁻¹ x) = A.act z⁻¹ (A.act m x) := fun x => by
    have h := h1 (A.act z⁻¹ x)
    rw [A.act_inv] at h
    rw [h, A.inv_act]
  induction k using Int.induction_on generalizing x with
  | zero => rw [zpow_zero, A.one, A.one]
  | succ k ih => rw [zpow_add_one, A.mul, A.mul, ih, h1]
  | pred k ih => rw [zpow_sub_one, A.mul, A.mul, ih, h2]

/-- The translation number relative to an element that acts centrally and pushes everything. -/
theorem translation (hz : A.Pushes z) (hc : ∀ m x, A.act (m * z) x = A.act (z * m) x) (x₀ : Ω) :
    ∃ τ : H → ℝ, Homogeneous τ 4 ∧ τ z = 1 ∧ (∀ m, τ m = 0 → A.act m x₀ ≤ A.act z x₀) ∧
      ∀ m, 0 < τ m ↔ A.Pushes m := by
  choose q hq hq' using fun m => hz.floor x₀ (A.act m x₀)
  have huniq : ∀ m (k : ℤ), A.act (z ^ k) x₀ ≤ A.act m x₀ → k ≤ q m := by
    intro m k h
    by_contra hlt
    have h1 : q m + 1 ≤ k := by omega
    have h2 := (hz.strictMono x₀).monotone h1
    exact ((h2.trans h).trans_lt (hq' m)).false
  have huniq' : ∀ m (k : ℤ), A.act m x₀ < A.act (z ^ k) x₀ → q m < k := by
    intro m k h
    by_contra hlt
    have h2 := (hz.strictMono x₀).monotone (not_lt.mp hlt)
    exact ((h.trans_le h2).trans_le (hq m)).false
  have hlo : ∀ m m', q m + q m' ≤ q (m * m') := by
    intro m m'
    apply huniq
    rw [A.mul, add_comm, zpow_add, A.mul]
    calc _ ≤ A.act (z ^ q m') (A.act m x₀) := A.mono _ (hq m)
      _ = A.act m (A.act (z ^ q m') x₀) := (commute_zpow hc _ _ _).symm
      _ ≤ _ := A.mono _ (hq m')
  have hhi : ∀ m m', q (m * m') ≤ q m + q m' + 1 := by
    intro m m'
    apply Int.lt_add_one_iff.mp
    apply huniq'
    rw [A.mul, show q m + q m' + 1 + 1 = (q m' + 1) + (q m + 1) by ring, zpow_add, A.mul]
    calc A.act m (A.act m' x₀) < A.act m (A.act (z ^ (q m' + 1)) x₀) := (A.lt_iff _).mpr (hq' m')
      _ = A.act (z ^ (q m' + 1)) (A.act m x₀) := commute_zpow hc _ _ _
      _ < _ := (A.lt_iff _).mpr (hq' m)
  have hq1 : q 1 = 0 := by
    have h1 := huniq 1 0 (by rw [zpow_zero])
    have h2 := huniq' 1 1 (by rw [A.one, zpow_one]; exact hz.lt x₀)
    omega
  have hpowlo : ∀ m (k : ℕ), (k : ℤ) * q m ≤ q (m ^ k) := by
    intro m k
    induction k with
    | zero => rw [pow_zero, hq1]; simp
    | succ k ih =>
      have := hlo (m ^ k) m
      rw [← pow_succ] at this
      push_cast
      linarith
  have hpowhi : ∀ m (k : ℕ), q (m ^ k) ≤ (k : ℤ) * (q m + 1) := by
    intro m k
    induction k with
    | zero => rw [pow_zero, hq1]; simp
    | succ k ih =>
      have := hhi (m ^ k) m
      rw [← pow_succ] at this
      push_cast
      linarith
  have hsub : ∀ m, Subadditive fun k : ℕ => -(q (m ^ k) : ℝ) := by
    intro m j k
    have h := hlo (m ^ j) (m ^ k)
    rw [← pow_add] at h
    have h' : ((q (m ^ j) + q (m ^ k) : ℤ) : ℝ) ≤ q (m ^ (j + k)) := Int.cast_le.mpr h
    push_cast at h'
    change -(q (m ^ (j + k)) : ℝ) ≤ -(q (m ^ j) : ℝ) + -(q (m ^ k) : ℝ)
    linarith
  have hlim : ∀ m, ∃ l : ℝ, Tendsto (fun k : ℕ => (q (m ^ k) : ℝ) / k) atTop (𝓝 l) := by
    intro m
    have hb : BddBelow (Set.range fun k : ℕ => -(q (m ^ k) : ℝ) / k) := by
      refine ⟨min 0 (-((q m : ℝ) + 1)), ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        refine (min_le_right _ _).trans ?_
        rw [le_div_iff₀ hk']
        have h : ((q (m ^ k) : ℤ) : ℝ) ≤ ((k * (q m + 1) : ℤ) : ℝ) := Int.cast_le.mpr (hpowhi m k)
        push_cast at h
        linarith
    refine ⟨-(hsub m).lim, ?_⟩
    have h := ((hsub m).tendsto_lim hb).neg
    refine h.congr fun k => ?_
    rw [neg_div, neg_neg]
  choose τ hτ using hlim
  have hτlo : ∀ m, (q m : ℝ) ≤ τ m := by
    intro m
    refine ge_of_tendsto (hτ m) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ hk', mul_comm]
    have h : ((k * q m : ℤ) : ℝ) ≤ (q (m ^ k) : ℝ) := Int.cast_le.mpr (hpowlo m k)
    push_cast at h
    exact h
  have hτhi : ∀ m, τ m ≤ q m + 1 := by
    intro m
    refine le_of_tendsto (hτ m) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ hk', mul_comm]
    have h : ((q (m ^ k) : ℤ) : ℝ) ≤ ((k * (q m + 1) : ℤ) : ℝ) := Int.cast_le.mpr (hpowhi m k)
    push_cast at h
    exact h
  have hτpow : ∀ m (n : ℕ), τ (m ^ n) = n * τ m := by
    intro m n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h : Tendsto (fun k : ℕ => (q ((m ^ 0) ^ k) : ℝ) / k) atTop (𝓝 0) := by
        simp [hq1]
      rw [tendsto_nhds_unique (hτ _) h]; simp
    · have h1 : Tendsto (fun k : ℕ => (n : ℝ) * ((q (m ^ (n * k)) : ℝ) / ((n * k : ℕ) : ℝ))) atTop
          (𝓝 (n * τ m)) :=
        ((hτ m).comp (tendsto_id.const_mul_atTop' hn)).const_mul _
      refine tendsto_nhds_unique (hτ (m ^ n)) (h1.congr fun k => ?_)
      have hn' : (n : ℝ) ≠ 0 := by positivity
      rw [pow_mul]
      push_cast
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk' : (k : ℝ) ≠ 0 := by positivity
        field_simp
  have hqz : ∀ k : ℕ, q (z ^ k) = k := by
    intro k
    have h1 := huniq (z ^ k) k (by rw [zpow_natCast])
    have h2 := huniq' (z ^ k) (k + 1) (by
      have := hz.strictMono x₀ (show (k : ℤ) < k + 1 by omega)
      simpa only [zpow_natCast] using this)
    omega
  refine ⟨τ, ⟨hτpow, fun m m' => ?_⟩, ?_, fun m hm => ?_, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · have h1 : ((q m + q m' : ℤ) : ℝ) ≤ q (m * m') := Int.cast_le.mpr (hlo m m')
    have h2 : (q (m * m') : ℝ) ≤ ((q m + q m' + 1 : ℤ) : ℝ) := Int.cast_le.mpr (hhi m m')
    push_cast at h1 h2
    have := hτlo m; have := hτhi m; have := hτlo m'; have := hτhi m'
    have := hτlo (m * m'); have := hτhi (m * m')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine tendsto_nhds_unique (hτ z) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [hqz, Int.cast_natCast, div_self hk']
  · have h1 : (q m : ℝ) ≤ 0 := hm ▸ hτlo m
    have h2 : q m + 1 ≤ 1 := by
      have : q m ≤ 0 := by exact_mod_cast h1
      omega
    have h3 := (hz.strictMono x₀).monotone h2
    simp only [zpow_one] at h3
    exact ((hq' m).trans_le h3).le
  · intro x y
    obtain ⟨b, hb, _⟩ := hz.floor x₀ x
    obtain ⟨c, _, hc'⟩ := hz.floor x₀ y
    obtain ⟨j, hj⟩ := exists_nat_gt (((c + 1 - b : ℤ) : ℝ) + 1) |>.imp fun j hj => hj
    obtain ⟨i, hi⟩ := exists_nat_gt ((j : ℝ) / τ m)
    refine ⟨i, ?_⟩
    have h1 : (j : ℝ) < τ (m ^ i) := by rw [hτpow]; exact (div_lt_iff₀ hm).mp hi
    have h2 : ((c + 1 - b : ℤ) : ℝ) < q (m ^ i) := by linarith [hτhi (m ^ i)]
    have h3 : c + 1 ≤ b + q (m ^ i) := by
      have : c + 1 - b < q (m ^ i) := by exact_mod_cast h2
      omega
    calc y < A.act (z ^ (c + 1)) x₀ := hc'
      _ ≤ A.act (z ^ (b + q (m ^ i))) x₀ := (hz.strictMono x₀).monotone h3
      _ = A.act (z ^ b) (A.act (z ^ q (m ^ i)) x₀) := by rw [zpow_add, A.mul]
      _ ≤ A.act (z ^ b) (A.act (m ^ i) x₀) := A.mono _ (hq _)
      _ = A.act (m ^ i) (A.act (z ^ b) x₀) := (commute_zpow hc _ _ _).symm
      _ ≤ A.act (m ^ i) x := A.mono _ hb
  · obtain ⟨k, hk⟩ := hm x₀ (A.act z x₀)
    have h1 : 1 ≤ q (m ^ k) := huniq _ 1 (by rw [zpow_one]; exact hk.le)
    have h2 : (1 : ℝ) ≤ τ (m ^ k) := (by exact_mod_cast h1 : (1 : ℝ) ≤ q (m ^ k)).trans (hτlo _)
    rw [hτpow] at h2
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) (not_lt.mp h)
    linarith

end Translation

end OrderAction

section Abelian

variable {H : Type u} [Group H]

theorem exists_pow_commutator [Finite (Abelianization H)] :
    ∃ k : ℕ, 0 < k ∧ ∀ h : H, h ^ k ∈ commutator H := by
  refine ⟨Nat.card (Abelianization H), Nat.card_pos, fun h => ?_⟩
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_pow]
  exact pow_card_eq_one'

/-- A homomorphism to ℝ vanishes if the abelianization is finite. -/
theorem Homogeneous.eq_zero [Finite (Abelianization H)] {τ : H → ℝ} {D : ℝ}
    (hτ : Homogeneous τ D) (hadd : ∀ x y, τ (x * y) = τ x + τ y) (h : H) : τ h = 0 := by
  let f : H →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (τ x)
      map_one' := by rw [hτ.one]; rfl
      map_mul' := fun x y => by rw [hadd]; rfl }
  obtain ⟨k, hk, hmem⟩ := exists_pow_commutator (H := H)
  have h1 : f (h ^ k) = 1 := Abelianization.commutator_subset_ker f (hmem h)
  have h2 : τ (h ^ k) = 0 := congrArg Multiplicative.toAdd h1
  rw [hτ.pow] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hk.ne')

theorem Homogeneous.zpow {τ : H → ℝ} {D : ℝ} (hτ : Homogeneous τ D) (x : H) (k : ℤ) :
    τ (x ^ k) = k * τ x := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, hτ.pow, Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast, hτ.inv, hτ.pow, Int.cast_neg, Int.cast_natCast, neg_mul]

/-- Two homomorphisms to ℝ with the same positive elements are proportional. -/
theorem proportional {σ τ : H → ℝ} {D D' : ℝ} (hσ : Homogeneous σ D) (hτ : Homogeneous τ D')
    (hσa : ∀ x y, σ (x * y) = σ x + σ y) (hτa : ∀ x y, τ (x * y) = τ x + τ y) {n : H}
    (hn : τ n = 1) (hpos : ∀ m, 0 < τ m → 0 < σ m) (m : H) : σ m = σ n * τ m := by
  have hs : 0 < σ n := hpos n (by rw [hn]; exact one_pos)
  have key : ∀ m, σ n * τ m ≤ σ m := by
    intro m
    by_contra hlt
    have h1 : σ m / σ n < τ m := by
      rw [div_lt_iff₀ hs, mul_comm]
      exact not_le.mp hlt
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn h1
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hr : (r : ℝ) = r.num / r.den := Rat.cast_def r
    have h2 : 0 < τ (m ^ r.den * n ^ (-r.num)) := by
      rw [hτa, hτ.pow, hτ.zpow, hn]
      rw [hr, div_lt_iff₀ hd] at hr₂
      push_cast
      linarith
    have h3 := hpos _ h2
    rw [hσa, hσ.pow, hσ.zpow] at h3
    rw [hr, div_lt_div_iff₀ hs hd] at hr₁
    push_cast at h3
    linarith
  refine le_antisymm ?_ (key m)
  have h := key m⁻¹
  rw [hσ.inv, hτ.inv] at h
  linarith

end Abelian

namespace OrderAction

variable {H Ω : Type u} [Group H] [LinearOrder Ω] (A : OrderAction H Ω)

/-- The abelian normal subgroup N contains an element that pushes everything. -/
theorem not_pushes [Nonempty Ω] [Finite (Abelianization H)] (hA : A.Unbounded) (N : Subgroup H)
    [hNn : N.Normal] (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) {d : ℕ}
    (hd : derivedSeries H d = ⊥) {n : H} (hn : n ∈ N) : ¬ A.Pushes n := by
  intro hz
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let B : OrderAction ↥N Ω :=
    { act := fun g => A.act g.1
      one := A.one
      mul := fun g h => A.mul g.1 h.1
      mono := fun g => A.mono g.1 }
  have hc : ∀ a b : ↥N, a * b = b * a := fun a b => Subtype.ext (hcomm a.1 a.2 b.1 b.2)
  let n' : ↥N := ⟨n, hn⟩
  have hzB : B.Pushes n' := fun x y => by
    obtain ⟨k, hk⟩ := hz x y
    exact ⟨k, hk⟩
  obtain ⟨τ, hτ, hτn, hτ0, hτpos⟩ := translation hzB (fun m x => by rw [hc]) x₀
  have hadd : ∀ x y, τ (x * y) = τ x + τ y := fun x y =>
    hτ.add_of_zero (N := ⊥) (K := ⊤)
      (fun x hx => by rw [Subgroup.mem_bot.mp hx, hτ.one])
      (Subgroup.commutator_le.mpr fun a _ b _ => Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr (hc a b)))
      (Subgroup.mem_top x) (Subgroup.mem_top y)
  let c : H →* MulAut ↥N := MulAut.conjNormal
  have hcc : ∀ (h : H) (m : ↥N), (c h m).1 = h * m.1 * h⁻¹ := fun h m =>
    MulAut.conjNormal_apply h m
  have hσ : ∀ h : H, Homogeneous (fun m => τ (c h m)) 4 := fun h =>
    ⟨fun x k => by rw [map_pow, hτ.pow], fun x y => by rw [map_mul]; exact hτ.mul _ _⟩
  have hpos : ∀ (h : H) m, 0 < τ m → 0 < τ (c h m) := by
    intro h m hm
    rw [hτpos] at hm ⊢
    intro x y
    obtain ⟨k, hk⟩ := hm (A.act h⁻¹ x) (A.act h⁻¹ y)
    refine ⟨k, ?_⟩
    change A.act h⁻¹ y < A.act (m ^ k).1 (A.act h⁻¹ x) at hk
    change y < A.act (c h m ^ k).1 x
    rw [← map_pow, hcc, A.mul, A.mul, ← A.lt_iff h⁻¹, A.inv_act]
    exact hk
  have hscale : ∀ h m, τ (c h m) = τ (c h n') * τ m := fun h m =>
    proportional (hσ h) hτ (fun x y => by rw [map_mul, hadd]) hadd hτn (hpos h) m
  let lam : H →* ℝ :=
    { toFun := fun h => τ (c h n')
      map_one' := by rw [map_one, MulAut.one_apply, hτn]
      map_mul' := fun h h' => by rw [map_mul, MulAut.mul_apply, hscale] }
  have hlam : ∀ h, lam h = 1 := by
    intro h
    obtain ⟨k, hk, hmem⟩ := exists_pow_commutator (H := H)
    have h1 : lam.toHomUnits (h ^ k) = 1 :=
      Abelianization.commutator_subset_ker lam.toHomUnits (hmem h)
    have h2 : lam h ^ k = 1 := by
      rw [← map_pow]
      exact congrArg Units.val h1
    have h3 : 0 < lam h := hpos h n' (by rw [hτn]; exact one_pos)
    exact (pow_eq_one_iff_of_nonneg h3.le hk.ne').mp h2
  have hinv : ∀ h m, τ (c h m) = τ m := fun h m => by
    rw [hscale, show τ (c h n') = 1 from hlam h, one_mul]
  let K : Subgroup H :=
    { carrier := {m | ∃ hm : m ∈ N, τ ⟨m, hm⟩ = 0}
      one_mem' := ⟨N.one_mem, hτ.one⟩
      mul_mem' := by
        rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
        refine ⟨N.mul_mem ha hb, ?_⟩
        have := hadd ⟨a, ha⟩ ⟨b, hb⟩
        rw [ha0, hb0, add_zero] at this
        exact this
      inv_mem' := by
        rintro a ⟨ha, ha0⟩
        refine ⟨N.inv_mem ha, ?_⟩
        have := hτ.inv ⟨a, ha⟩
        rw [ha0, neg_zero] at this
        exact this }
  have hKn : K.Normal := by
    constructor
    rintro m ⟨hm, hm0⟩ h
    refine ⟨hNn.conj_mem m hm h, ?_⟩
    have := hinv h ⟨m, hm⟩
    rw [hm0] at this
    rw [← this]
    exact congrArg τ (Subtype.ext (hcc h ⟨m, hm⟩).symm)
  have hb : ∀ k ∈ K, A.act k x₀ ≤ A.act n x₀ := by
    rintro k ⟨hk, hk0⟩
    exact hτ0 ⟨k, hk⟩ hk0
  obtain ⟨Ω', _, ⟨x₁⟩, A', _, hK', hpush⟩ := A.fixed_cuts hA K hb
  have hcent : ∀ m x, A'.act (m * n) x = A'.act (n * m) x := by
    intro m x
    have hmem : m * n * m⁻¹ * n⁻¹ ∈ K := by
      refine ⟨N.mul_mem (hNn.conj_mem n hn m) (N.inv_mem hn), ?_⟩
      have h1 := hadd (c m n') n'⁻¹
      rw [hτ.inv, hinv, add_neg_cancel] at h1
      rw [← h1]
      apply congrArg τ
      apply Subtype.ext
      change m * n * m⁻¹ * n⁻¹ = (c m n').1 * n⁻¹
      rw [hcc]
    have h2 := hK' _ hmem (A'.act (n * m) x)
    rw [← A'.mul] at h2
    rw [← h2]
    congr 1
    group
  obtain ⟨τ', hτ', hτn', _, _⟩ := translation (hpush n hz) hcent x₁
  have := hτ'.eq_zero (hτ'.additive hd) n
  rw [hτn'] at this
  exact one_ne_zero this

/-- If N moves everything but no single element of N does, then H acts without bounded orbits on a
linear order where N acts trivially. The order is found inside an ultrapower of the cuts. -/
theorem kill_elliptic [Nonempty Ω] (hA : A.Unbounded) (hfg : Group.FG H) (N : Subgroup H)
    [hNn : N.Normal] (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    (hN : ∀ x y, ∃ k ∈ N, y < A.act k x) (hell : ∀ n ∈ N, ¬ A.Pushes n) :
    ∃ (Ω' : Type u) (_ : LinearOrder Ω') (_ : Nonempty Ω') (A' : OrderAction H Ω'),
      A'.Unbounded ∧ ∀ k ∈ N, ∀ x, A'.act k x = x := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have hc : ∀ a b : ↥N, a * b = b * a := fun a b => Subtype.ext (hcomm a.1 a.2 b.1 b.2)
  -- The powers of one element of N have bounded orbits.
  have h1 : ∀ n ∈ N, ∀ x, ∃ y, ∀ k : ℕ, A.act (n ^ k) x ≤ y := by
    intro n hn x
    have h := hell n hn
    unfold Pushes at h
    push Not at h
    obtain ⟨x₁, y₁, hy⟩ := h
    obtain ⟨m, hm, hlt⟩ := hN x₁ x
    refine ⟨A.act m y₁, fun k => ?_⟩
    calc A.act (n ^ k) x ≤ A.act (n ^ k) (A.act m x₁) := A.mono _ hlt.le
      _ = A.act m (A.act (n ^ k) x₁) := by
        rw [← A.mul, ← A.mul, hcomm _ (N.pow_mem hn k) _ hm]
      _ ≤ _ := A.mono _ (hy k)
  -- So do the finitely generated subgroups of N.
  have h2 : ∀ E : Finset ↥N, ∀ x, ∃ y, ∀ g ∈ Subgroup.closure (E : Set ↥N), A.act g.1 x ≤ y := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro x
      refine ⟨x, fun g hg => ?_⟩
      rw [Finset.coe_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hg
      rw [hg]
      exact (A.one x).le
    | insert n E _ ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨y₁, hy₁⟩ := h1 n.1 n.2 y
      obtain ⟨y₂, hy₂⟩ := h1 n.1⁻¹ (N.inv_mem n.2) y
      let P : Subgroup ↥N :=
        { carrier := {g | ∃ k : ℤ, ∃ e ∈ Subgroup.closure (E : Set ↥N), g = n ^ k * e}
          one_mem' := ⟨0, 1, Subgroup.one_mem _, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨k, e, he, rfl⟩ ⟨l, f, hf, rfl⟩
            refine ⟨k + l, e * f, Subgroup.mul_mem _ he hf, ?_⟩
            rw [zpow_add, mul_assoc, ← mul_assoc e, hc e, mul_assoc, mul_assoc]
          inv_mem' := by
            rintro _ ⟨k, e, he, rfl⟩
            refine ⟨-k, e⁻¹, Subgroup.inv_mem _ he, ?_⟩
            rw [mul_inv_rev, zpow_neg, hc] }
      have hP : Subgroup.closure ((insert n E : Finset ↥N) : Set ↥N) ≤ P := by
        apply (Subgroup.closure_le _).mpr
        intro g hg
        rw [Finset.coe_insert] at hg
        rcases hg with rfl | hg
        · exact ⟨1, 1, Subgroup.one_mem _, by simp⟩
        · exact ⟨0, g, Subgroup.subset_closure hg, by simp⟩
      refine ⟨max y₁ y₂, fun g hg => ?_⟩
      obtain ⟨k, e, he, rfl⟩ := hP hg
      change A.act ((n ^ k).1 * e.1) x ≤ _
      rw [A.mul]
      refine (A.mono _ (hy e he)).trans ?_
      obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
      · rw [zpow_natCast]
        exact (hy₁ j).trans (le_max_left _ _)
      · rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact (hy₂ j).trans (le_max_right _ _)
  let L : Finset ↥N → LowerSet Ω := fun E =>
    ⟨{y | ∃ g ∈ Subgroup.closure (E : Set ↥N), y ≤ A.act g.1 x₀}, by
      rintro a b hba ⟨g, hg, h⟩
      exact ⟨g, hg, hba.trans h⟩⟩
  have hx₀ : ∀ E, x₀ ∈ L E := fun E => ⟨1, Subgroup.one_mem _, (A.one x₀).ge⟩
  have hL : ∀ E, ∃ y, y ∉ L E := by
    intro E
    obtain ⟨y, hy⟩ := h2 E x₀
    obtain ⟨g, hg⟩ := hA x₀ y
    refine ⟨A.act g x₀, ?_⟩
    rintro ⟨k, hk, h⟩
    exact (h.trans (hy k hk)).not_gt hg
  have hfix : ∀ (E : Finset ↥N) (k : ↥N), k ∈ E → A.lower.act k.1 (L E) = L E := by
    intro E k hk
    have hk' : k ∈ Subgroup.closure (E : Set ↥N) := Subgroup.subset_closure hk
    ext y
    change A.act k.1⁻¹ y ∈ L E ↔ y ∈ L E
    constructor
    · rintro ⟨g, hg, h⟩
      refine ⟨k * g, Subgroup.mul_mem _ hk' hg, ?_⟩
      have := A.mono k.1 h
      rw [A.act_inv, ← A.mul] at this
      exact this
    · rintro ⟨g, hg, h⟩
      refine ⟨k⁻¹ * g, Subgroup.mul_mem _ (Subgroup.inv_mem _ hk') hg, ?_⟩
      have := A.mono k.1⁻¹ h
      rw [← A.mul] at this
      exact this
  -- Some generator of H moves these cuts along an ultrafilter.
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hfg
  have hmove : ∀ E, ∃ s ∈ S, A.lower.act s (L E) ≠ L E := by
    intro E
    by_contra h
    push Not at h
    let P : Subgroup H :=
      { carrier := {g | A.lower.act g (L E) = L E}
        one_mem' := A.lower.one _
        mul_mem' := by
          intro a b ha hb
          change A.lower.act (a * b) (L E) = L E
          rw [A.lower.mul, show A.lower.act b (L E) = L E from hb]
          exact ha
        inv_mem' := by
          intro a ha
          change A.lower.act a⁻¹ (L E) = L E
          nth_rw 1 [← show A.lower.act a (L E) = L E from ha]
          exact A.lower.inv_act _ _ }
    have hP : Subgroup.closure S ≤ P := (Subgroup.closure_le _).mpr h
    rw [hS] at hP
    obtain ⟨y, hy⟩ := hL E
    obtain ⟨g, hg⟩ := hA x₀ y
    have hlt := A.lower_lt (hx₀ E) hy hg
    exact hlt.ne' (hP (Subgroup.mem_top g))
  let U : Ultrafilter (Finset ↥N) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset ↥N)) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨s, _, hs⟩ : ∃ s ∈ S, ∀ᶠ E in (U : Filter (Finset ↥N)), A.lower.act s (L E) ≠ L E :=
    (Ultrafilter.eventually_exists_mem_iff hSfin).mp (Eventually.of_forall hmove)
  let G : OrderAction H (Germ (U : Filter (Finset ↥N)) (LowerSet Ω)) :=
    { act := fun g => Germ.map (A.lower.act g)
      one := fun x => Germ.inductionOn x fun f =>
        Germ.coe_eq.mpr (Eventually.of_forall fun E => A.lower.one (f E))
      mul := fun g h x => Germ.inductionOn x fun f =>
        Germ.coe_eq.mpr (Eventually.of_forall fun E => A.lower.mul g h (f E))
      mono := fun g x y => Germ.inductionOn₂ x y fun f f' h =>
        Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun E hE => A.lower.mono g hE) }
  let l : Germ (U : Filter (Finset ↥N)) (LowerSet Ω) := (L : Germ _ _)
  have hls : G.act s l ≠ l := by
    intro h
    have h3 : ∀ᶠ E in (U : Filter (Finset ↥N)), A.lower.act s (L E) = L E := Germ.coe_eq.mp h
    obtain ⟨E, hE, hE'⟩ := (hs.and h3).exists
    exact hE hE'
  have hlN : ∀ k ∈ N, G.act k l = l := by
    intro k hk
    apply Germ.coe_eq.mpr
    have h3 : ∀ᶠ E in (atTop : Filter (Finset ↥N)), {(⟨k, hk⟩ : ↥N)} ≤ E := eventually_ge_atTop _
    filter_upwards [hU h3] with E hE
    exact hfix E ⟨k, hk⟩ (Finset.singleton_subset_iff.mp hE)
  obtain ⟨p, hp⟩ : ∃ p, l < G.act p l := by
    rcases lt_or_gt_of_ne hls with h | h
    · refine ⟨s⁻¹, ?_⟩
      rwa [← G.lt_iff s, G.act_inv]
    · exact ⟨s, h⟩
  let Q : Germ (U : Filter (Finset ↥N)) (LowerSet Ω) → Prop := fun x => ∃ g, x = G.act g l
  have hQ : ∀ g x, Q x → Q (G.act g x) := by
    rintro g _ ⟨h, rfl⟩
    exact ⟨g * h, (G.mul g h l).symm⟩
  refine ⟨{x // Q x}, inferInstance, ⟨⟨l, 1, (G.one l).symm⟩⟩, G.restrict Q hQ, ?_, ?_⟩
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    refine ⟨b * p * a⁻¹, ?_⟩
    change G.act b l < G.act (b * p * a⁻¹) (G.act a l)
    rw [G.mul, G.inv_act, G.mul]
    exact (G.lt_iff b).mpr hp
  · rintro k hk ⟨_, a, rfl⟩
    apply Subtype.ext
    change G.act k (G.act a l) = G.act a l
    have h3 := hlN (a⁻¹ * k * a) (by simpa using hNn.conj_mem k hk a⁻¹)
    calc G.act k (G.act a l) = G.act a (G.act (a⁻¹ * k * a) l) := by
          rw [← G.mul, ← G.mul]; congr 1; group
      _ = _ := by rw [h3]

end OrderAction

/-- A finitely generated soluble group acting on a linear order without bounded orbits has infinite
abelianization. -/
theorem infinite_abelianization (d : ℕ) : ∀ (H Ω : Type u) [Group H] [LinearOrder Ω] [Nonempty Ω]
    (A : OrderAction H Ω), A.Unbounded → Group.FG H → derivedSeries H d = ⊥ →
    ¬ Finite (Abelianization H) := by
  induction d with
  | zero =>
    intro H Ω _ _ hΩ A hA _ hd _
    obtain ⟨x⟩ := hΩ
    obtain ⟨g, hg⟩ := hA x x
    have h1 : g ∈ derivedSeries H 0 := by rw [derivedSeries_zero]; trivial
    rw [hd, Subgroup.mem_bot] at h1
    rw [h1, A.one] at hg
    exact hg.false
  | succ d ih =>
    intro H Ω _ _ _ A hA hfg hd hfin
    let N := derivedSeries H d
    have hNn : N.Normal := derivedSeries_normal H d
    have hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
      intro a ha b hb
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rw [← Subgroup.mem_bot, ← hd, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator ha hb
    -- It is enough to have an unbounded action in which N acts trivially.
    have reduce : ∀ (Ω' : Type u) (_ : LinearOrder Ω') (_ : Nonempty Ω') (A' : OrderAction H Ω'),
        A'.Unbounded → (∀ k ∈ N, ∀ x, A'.act k x = x) → False := by
      intro Ω' _ _ A' hA' htriv
      have hfg' : Group.FG (H ⧸ N) :=
        Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
      have hd' : derivedSeries (H ⧸ N) d = ⊥ := by
        rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N) d]
        exact QuotientGroup.map_mk'_self N
      have hfin' : Finite (Abelianization (H ⧸ N)) := by
        refine Finite.of_surjective (Abelianization.map (QuotientGroup.mk' N)) ?_
        intro y
        obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective _ y
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N q
        exact ⟨Abelianization.of h, rfl⟩
      refine ih (H ⧸ N) Ω' (A'.descend N htriv) ?_ hfg' hd' hfin'
      intro x y
      obtain ⟨g, hg⟩ := hA' x y
      exact ⟨(g : H ⧸ N), by rwa [A'.descend_mk N htriv]⟩
    by_cases hb : ∃ x₀ y₀, ∀ k ∈ N, A.act k x₀ ≤ y₀
    · obtain ⟨x₀, y₀, hb⟩ := hb
      obtain ⟨Ω', o, ne, A', hA', htriv, _⟩ := A.fixed_cuts hA N hb
      exact reduce Ω' o ne A' hA' htriv
    · push Not at hb
      have hell : ∀ n ∈ N, ¬ A.Pushes n := fun n hn => A.not_pushes hA N hcomm hd hn
      obtain ⟨Ω', o, ne, A', hA', htriv⟩ := A.kill_elliptic hA hfg N hcomm hb hell
      exact reduce Ω' o ne A' hA' htriv

def RightOrderable (G : Type u) [Group G] : Prop :=
  ∃ r : G → G → Prop, IsStrictTotalOrder G r ∧
    ∀ a b c : G, r a b → r (a * c) (b * c)

/-- A nontrivial finitely generated soluble right-orderable group has infinite abelianization. -/
theorem infinite_of_fg (H : Type u) [Group H] [Nontrivial H] (hfg : Group.FG H)
    (hsol : Group.IsSolvable H) (hord : RightOrderable H) : ¬ Finite (Abelianization H) := by
  classical
  obtain ⟨r, hr, hmul⟩ := hord
  let _ : LinearOrder H := linearOrderOfSTO r
  have hlt : ∀ {a b : H} (c : H), a < b → a * c < b * c := fun c h => hmul _ _ c h
  let A : OrderAction H H :=
    { act := fun g x => x * g⁻¹
      one := fun x => by rw [inv_one, mul_one]
      mul := fun g h x => by rw [mul_inv_rev, mul_assoc]
      mono := fun g x y h => by
        rcases h.eq_or_lt with rfl | h
        · exact le_rfl
        · exact (hlt g⁻¹ h).le }
  obtain ⟨p, hp⟩ : ∃ p : H, 1 < p := by
    obtain ⟨g, hg⟩ := exists_ne (1 : H)
    rcases lt_or_gt_of_ne hg with h | h
    · refine ⟨g⁻¹, ?_⟩
      have := hlt g⁻¹ h
      rwa [mul_inv_cancel, one_mul] at this
    · exact ⟨g, h⟩
  have hA : A.Unbounded := by
    intro x y
    refine ⟨(x⁻¹ * (p * y))⁻¹, ?_⟩
    change y < x * ((x⁻¹ * (p * y))⁻¹)⁻¹
    rw [inv_inv, mul_inv_cancel_left]
    have := hlt y hp
    rwa [one_mul] at this
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := H)
  exact infinite_abelianization d H H A hA hfg hd

theorem finiteAbelianization (G : Type u) [Group G] :
    (Nontrivial G → Group.IsSolvable G → RightOrderable G → Infinite (Abelianization G)) ∧
    (Subsingleton G → Group.IsSolvable G ∧ RightOrderable G ∧ Nat.card (Abelianization G) = 1) := by
  constructor
  · intro hG hsol hord
    refine ⟨fun hfin => ?_⟩
    obtain ⟨s, hs⟩ := exists_ne (1 : G)
    obtain ⟨K, hsub, hfg, hfab⟩ := fg_with_finite_abelianization (Set.finite_singleton s)
    have hK : Nontrivial K := K.nontrivial_iff_exists_ne_one.mpr
      ⟨s, hsub (Set.mem_singleton s), hs⟩
    obtain ⟨r, hr, hmul⟩ := hord
    have hordK : RightOrderable K := by
      refine ⟨fun a b => r a.1 b.1, ?_, fun a b c h => hmul _ _ _ h⟩
      exact (Subrel.relEmbedding r (· ∈ K)).isStrictTotalOrder
    exact infinite_of_fg K ((Group.fg_iff_subgroup_fg K).mpr hfg) inferInstance hordK hfab
  · intro hG
    let _ : Unique G := uniqueOfSubsingleton (1 : G)
    exact ⟨inferInstance, ⟨emptyRelation, inferInstance, fun _ _ _ h => h⟩,
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩⟩

end Kourovka1731
