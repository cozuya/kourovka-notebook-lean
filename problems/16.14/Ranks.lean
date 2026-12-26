module
public import Count

/-! Elementary abelian groups and ranks of central subgroups. -/
public section
namespace Kourovka1614
open Module

section
variable {G : Type*} [CommGroup G] [Module (ZMod 2) (Additive G)]

theorem generates_iff_spans (S : Set G) : Subgroup.closure S = ⊤ ↔
    Submodule.span (ZMod 2) (Additive.ofMul '' S) = (⊤ : Submodule (ZMod 2) (Additive G)) := by
  rw [Equiv.image_eq_preimage_symm]
  change _ ↔ Submodule.span (ZMod 2) (Additive.toMul ⁻¹' S) = ⊤
  have h : (AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup (Subgroup.closure S))) =
      Submodule.span (ZMod 2) (Additive.toMul ⁻¹' S) := by
    rw [Subgroup.toAddSubgroup_closure]
    refine le_antisymm ?_ (Submodule.span_le.mpr (fun x hx ↦ AddSubgroup.subset_closure hx))
    exact (AddSubgroup.closure_le (Submodule.span (ZMod 2)
      (Additive.toMul ⁻¹' S)).toAddSubgroup).mpr (fun x hx ↦ Submodule.subset_span hx)
  rw [← h]
  constructor
  · intro hs
    rw [hs, OrderIso.map_top, OrderIso.map_top]
  · intro hs
    apply Subgroup.toAddSubgroup.injective
    apply (AddSubgroup.toZModSubmodule 2).injective
    rw [hs, OrderIso.map_top, OrderIso.map_top]

theorem rank_finrank (G : Type*) [CommGroup G] [Finite G] [Module (ZMod 2) (Additive G)] :
    Group.rank G = finrank (ZMod 2) (Additive G) := by
  classical
  apply le_antisymm
  · let b := finBasis (ZMod 2) (Additive G)
    let S := Finset.univ.image fun i ↦ (b i).toMul
    have hs : Additive.ofMul '' (S : Set G) = Set.range b := by
      unfold S
      rw [Finset.coe_image, Set.image_image, Finset.coe_univ, Set.image_univ]
      rfl
    have h : Subgroup.closure (S : Set G) = ⊤ := by
      rw [generates_iff_spans, hs]
      exact b.span_eq
    exact (Group.rank_le h).trans (Finset.card_image_le.trans (by simp))
  · obtain ⟨S, hc, hs⟩ := Group.rank_spec G
    have h := finrank_span_finset_le_card (R := ZMod 2) (S.image Additive.ofMul)
    change finrank (ZMod 2) (Submodule.span (ZMod 2) (S.image Additive.ofMul : Set (Additive G))) ≤ _ at h
    rw [Finset.coe_image, (generates_iff_spans _).mp hs, finrank_top] at h
    exact h.trans (Finset.card_image_le.trans_eq hc)
end

theorem card_two {G : Type*} [Group G] [Finite G] (h : ∀ x : G, x ^ 2 = 1) :
    Nat.card G = 2 ^ Group.rank G := by
  let _ := commTwo h
  have h2 (x : Additive G) : (2 : ℕ) • x = 0 := by
    apply Additive.toMul.injective
    rw [toMul_nsmul, h]
    rfl
  let _ := AddCommGroup.zmodModule h2
  rw [Nat.card_congr (Additive.ofMul : G ≃ Additive G),
    Module.natCard_eq_pow_finrank (K := ZMod 2), rank_finrank G]
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- In a finite abelian group the size of the kernel of squaring is
its image's index. The quotient has exponent at most two. -/
theorem torsion_le_rank (B : Type*) [CommGroup B] [Finite B] :
    Nat.card {x : B // x ^ 2 = 1} ≤ 2 ^ Group.rank B := by
  let f : B →* B := powMonoidHom 2
  have h : Nat.card f.ker = f.range.index := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card f.range from Nat.card_pos)
    rw [← Subgroup.index_ker, Subgroup.card_mul_index, Subgroup.index_ker, Subgroup.index_mul_card]
  change Nat.card f.ker ≤ _
  rw [h, Subgroup.index_eq_card, card_two (quotient_two f.range (fun g ↦ ⟨g, rfl⟩))]
  apply Nat.pow_le_pow_right (by decide)
  exact Group.rank_le_of_surjective _ (QuotientGroup.mk'_surjective f.range)

theorem central_bound {G : Type*} [Group G] [Finite G]
    (h : ∀ x : G, x ^ 2 = 1 → x ∈ Subgroup.center G)
    {d : ℕ} (hd : 2 ^ ((d + 1) / 2) ∣ Nat.card {x : G // x ^ 2 = 1}) :
    d ≤ 2 * Group.rank (Subgroup.center G) := by
  let _ := Group.commGroupOfCenterEqTop (Subgroup.center_eq_top (G := Subgroup.center G))
  let f : {x : G // x ^ 2 = 1} → {x : Subgroup.center G // x ^ 2 = 1} :=
    fun x ↦ ⟨⟨x.val, h _ x.property⟩, Subtype.ext x.property⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z ↦ z.val.val) he)
  have hp : Nonempty {x : G // x ^ 2 = 1} := ⟨⟨1, one_pow _⟩⟩
  have hle := (Nat.le_of_dvd Nat.card_pos hd).trans
    ((Nat.card_le_card_of_injective f hf).trans (torsion_le_rank (Subgroup.center G)))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  omega

end Kourovka1614
