module
public import Kourovka1430

@[expose] public section

universe u

namespace Verification

section
open Kourovka1430

/- The class consisting of the trivial groups witnesses all the hypotheses together. -/

def trivialGroups (G : Type u) [Group G] [Finite G] : Prop := Subsingleton G

lemma trivialFitting : IsFittingClass trivialGroups.{u} := by
  constructor
  · intro A B _ _ _ _ e ha
    have : Subsingleton A := ha
    exact e.surjective.subsingleton
  constructor
  · intro A _ _ N _ ha
    have : Subsingleton A := ha
    exact N.subtype_injective.subsingleton
  · intro A _ _ H K _ _ hh hk
    have : Subsingleton H := hh
    have : Subsingleton K := hk
    have e : H ⊔ K = ⊥ := by rw [H.eq_bot_of_subsingleton, K.eq_bot_of_subsingleton, sup_bot_eq]
    exact (MulEquiv.subgroupCongr e).toEquiv.subsingleton

lemma trivialLocal : LocallyDefinedBy trivialGroups.{u} ∅ (fun _ => trivialGroups) := by
  refine ⟨by simp, ?_⟩
  intro A _ _
  constructor
  · intro h
    have : Subsingleton A := h
    refine ⟨fun p hp => ?_, by simp⟩
    exact False.elim (hp.1.not_dvd_one (Nat.card_unique (α := A) ▸ hp.2 : p ∣ 1))
  · rintro ⟨h,_⟩
    suffices he : Nat.card A = 1 from (Nat.card_eq_one_iff_unique.mp he).1
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp he
    exact h (a := p) ⟨hp,hd⟩

lemma intersectBound {G : Type u} [Group G] [Finite G] {M N : Subgroup G}
    (hm : Admissible M) (hn : Admissible N) : Admissible (M ⊓ N) := by
  constructor
  · exact ⟨fun x hx y => ⟨hm.1.conj_mem x hx.1 y,hn.1.conj_mem x hx.2 y⟩⟩
  intro S hs
  have ht : IsSubnormal (S ⊓ M) := by
    refine Relation.ReflTransGen.head ⟨inf_le_left,?_⟩ hs
    have e : (S ⊓ M).subgroupOf S = M.subgroupOf S := by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨x.property,h⟩⟩
    rw [e]
    exact hm.1.subgroupOf _
  exact (congrArg (fun T : Subgroup G => lFit (isoClass T)) (inf_assoc S M N).symm).trans
    ((hn.2 _ ht).trans (hm.2 S hs))

lemma leastBound (G : Type u) [Group G] [Finite G] : Admissible (psi G) := by
  let s := {N : Subgroup G | Admissible N}
  have ht : (⊤ : Subgroup G) ∈ s := by
    exact ⟨Subgroup.normal_top,fun S _ => congrArg (fun T : Subgroup G => lFit (isoClass T))
      (inf_top_eq S)⟩
  obtain ⟨M,hm⟩ := (Set.toFinite s).exists_minimal ⟨_,ht⟩
  have e : psi G = M := by
    apply le_antisymm (sInf_le hm.prop)
    apply le_sInf
    intro N hn
    exact (hm.le_of_le (intersectBound hm.prop hn) inf_le_left).trans inf_le_right
  exact e.symm ▸ hm.prop

lemma trivialSaturated (G : Type u) [Group G] [Finite G] (h : trivialGroups (psi G)) :
    trivialGroups G := by
  have ht := (leastBound G).2 ⊤ .refl
  have hm : lFit (isoClass (⊤ : Subgroup G)) (⊤ : Subgroup G) :=
    fun _ _ _ hL => hL _ ⟨MulEquiv.refl _⟩
  rw [← ht] at hm
  apply trivialFitting.top
  exact hm _ trivialFitting ⟨_,_,trivialLocal⟩ fun X _ _ hX =>
    trivialFitting.iso (Classical.choice hX)
      (trivialFitting.iso (MulEquiv.subgroupCongr (top_inf_eq (psi G)).symm) h)

end

/-- The assertion expressed entirely in terms of Mathlib groups, subgroups,
orders, quotients and predicates on finite groups. -/
theorem mathlib_restatement
    (F : ∀ (X : Type u) [Group X] [Finite X], Prop)
    (hne : ∃ (X : Type u) (g : Group X) (t : Finite X), @F X g t)
    (hfit : (∀ (X Y : Type u) [Group X] [Group Y] [Finite X] [Finite Y],
        (X ≃* Y) → F X → F Y) ∧
      (∀ (X : Type u) [Group X] [Finite X] (N : Subgroup X), N.Normal → F X → F ↥N) ∧
      (∀ (X : Type u) [Group X] [Finite X] (H K : Subgroup X),
        H.Normal → K.Normal → F ↥H → F ↥K → F ↥(H ⊔ K)))
    (hsol : ∀ (X : Type u) [Group X] [Finite X], F X → Group.IsSolvable X)
    (hsat : ∀ (G : Type u) [Group G] [Finite G],
        let families := ∀ (X : Type u) [Group X] [Finite X], Prop
        let inhabitedBy (A : families) := ∃ (X : Type u) (g : Group X) (t : Finite X), @A X g t
        let closed (A : families) :=
          (∀ (X Y : Type u) [Group X] [Group Y] [Finite X] [Finite Y],
            (X ≃* Y) → A X → A Y) ∧
          (∀ (X : Type u) [Group X] [Finite X] (N : Subgroup X), N.Normal → A X → A ↥N) ∧
          (∀ (X : Type u) [Group X] [Finite X] (H K : Subgroup X),
            H.Normal → K.Normal → A ↥H → A ↥K → A ↥(H ⊔ K))
        let productTest (A B : families) (X : Type u) [Group X] [Finite X] :=
          ∃ (R : Subgroup X) (_hr : R.Normal), A ↥R ∧
            (∀ N : Subgroup X, N.Normal → A ↥N → N ≤ R) ∧ B (X ⧸ R)
        let recipe (L : families) (σ : Set ℕ) (d : ℕ → families) :=
          (∀ r ∈ σ, Nat.Prime r ∧ inhabitedBy (d r) ∧ closed (d r)) ∧
          ∀ (X : Type u) [Group X] [Finite X], L X ↔
            {r : ℕ | Nat.Prime r ∧ r ∣ Nat.card X} ⊆ σ ∧
            ∀ r ∈ σ, productTest (productTest (d r) (fun Y _ _ => IsPGroup r Y))
              (fun Y _ _ => Nat.Coprime (Nat.card Y) r) X
        let envelope (A : families) (X : Type u) [Group X] [Finite X] :=
          ∀ L : families, closed L → (∃ (σ : Set ℕ) (d : ℕ → families), recipe L σ d) →
            (∀ (Y : Type u) [Group Y] [Finite Y], A Y → L Y) → L X
        let generated (S : Subgroup G) := envelope (fun X _ _ => Nonempty (↥S ≃* X))
        F ↥(sInf {N : Subgroup G | N.Normal ∧ ∀ S : Subgroup G,
          Relation.ReflTransGen
            (fun H K : Subgroup G => H ≤ K ∧ (H.subgroupOf K).Normal) S ⊤ →
            generated (S ⊓ N) = generated S}) → F G) :
    let families := ∀ (X : Type u) [Group X] [Finite X], Prop
    let inhabitedBy (A : families) := ∃ (X : Type u) (g : Group X) (t : Finite X), @A X g t
    let closed (A : families) :=
      (∀ (X Y : Type u) [Group X] [Group Y] [Finite X] [Finite Y],
        (X ≃* Y) → A X → A Y) ∧
      (∀ (X : Type u) [Group X] [Finite X] (N : Subgroup X), N.Normal → A X → A ↥N) ∧
      (∀ (X : Type u) [Group X] [Finite X] (H K : Subgroup X),
        H.Normal → K.Normal → A ↥H → A ↥K → A ↥(H ⊔ K))
    let productTest (A B : families) (X : Type u) [Group X] [Finite X] :=
      ∃ (R : Subgroup X) (_hr : R.Normal), A ↥R ∧
        (∀ N : Subgroup X, N.Normal → A ↥N → N ≤ R) ∧ B (X ⧸ R)
    let recipe (L : families) (σ : Set ℕ) (d : ℕ → families) :=
      (∀ r ∈ σ, Nat.Prime r ∧ inhabitedBy (d r) ∧ closed (d r)) ∧
      ∀ (X : Type u) [Group X] [Finite X], L X ↔
        {r : ℕ | Nat.Prime r ∧ r ∣ Nat.card X} ⊆ σ ∧
        ∀ r ∈ σ, productTest (productTest (d r) (fun Y _ _ => IsPGroup r Y))
          (fun Y _ _ => Nat.Coprime (Nat.card Y) r) X
    let envelope (A : families) (X : Type u) [Group X] [Finite X] :=
      ∀ L : families, closed L → (∃ (σ : Set ℕ) (d : ℕ → families), recipe L σ d) →
        (∀ (Y : Type u) [Group Y] [Finite Y], A Y → L Y) → L X
    let support := {r : ℕ | ∃ (X : Type u) (g : Group X) (t : Finite X),
      @F X g t ∧ r ∈ {p : ℕ | Nat.Prime p ∧ p ∣ Nat.card X}}
    let part (r : ℕ) (X : Type u) [Group X] :=
      let P := Subgroup.closure {x : X | ∃ n : ℕ, orderOf x = r ^ n}
      (Subgroup.closure {y : ↥P | Nat.Coprime (orderOf y) r}).map P.subtype
    let values (r : ℕ) (X : Type u) [Group X] [Finite X] :=
      ∀ D : families, closed D →
        (∀ (Y : Type u) [Group Y] [Finite Y], F Y → D ↥(part r Y)) → D X
    F = envelope F ∧ recipe F support values := by
  exact Kourovka1430.saturated_is_local F hne hfit hsol hsat

/-- A simultaneous witness for all five leading binders. -/
theorem joint_witness :
    ∃ F : ∀ (X : Type u) [Group X] [Finite X], Prop,
    ∃ _hne : ∃ (X : Type u) (g : Group X) (t : Finite X), @F X g t,
    ∃ _hfit : (∀ (X Y : Type u) [Group X] [Group Y] [Finite X] [Finite Y],
        (X ≃* Y) → F X → F Y) ∧
      (∀ (X : Type u) [Group X] [Finite X] (N : Subgroup X), N.Normal → F X → F ↥N) ∧
      (∀ (X : Type u) [Group X] [Finite X] (H K : Subgroup X),
        H.Normal → K.Normal → F ↥H → F ↥K → F ↥(H ⊔ K)),
    ∃ _hsol : ∀ (X : Type u) [Group X] [Finite X], F X → Group.IsSolvable X,
    ∃ _hsat : ∀ (G : Type u) [Group G] [Finite G],
        let families := ∀ (X : Type u) [Group X] [Finite X], Prop
        let inhabitedBy (A : families) := ∃ (X : Type u) (g : Group X) (t : Finite X), @A X g t
        let closed (A : families) :=
          (∀ (X Y : Type u) [Group X] [Group Y] [Finite X] [Finite Y],
            (X ≃* Y) → A X → A Y) ∧
          (∀ (X : Type u) [Group X] [Finite X] (N : Subgroup X), N.Normal → A X → A ↥N) ∧
          (∀ (X : Type u) [Group X] [Finite X] (H K : Subgroup X),
            H.Normal → K.Normal → A ↥H → A ↥K → A ↥(H ⊔ K))
        let productTest (A B : families) (X : Type u) [Group X] [Finite X] :=
          ∃ (R : Subgroup X) (_hr : R.Normal), A ↥R ∧
            (∀ N : Subgroup X, N.Normal → A ↥N → N ≤ R) ∧ B (X ⧸ R)
        let recipe (L : families) (σ : Set ℕ) (d : ℕ → families) :=
          (∀ r ∈ σ, Nat.Prime r ∧ inhabitedBy (d r) ∧ closed (d r)) ∧
          ∀ (X : Type u) [Group X] [Finite X], L X ↔
            {r : ℕ | Nat.Prime r ∧ r ∣ Nat.card X} ⊆ σ ∧
            ∀ r ∈ σ, productTest (productTest (d r) (fun Y _ _ => IsPGroup r Y))
              (fun Y _ _ => Nat.Coprime (Nat.card Y) r) X
        let envelope (A : families) (X : Type u) [Group X] [Finite X] :=
          ∀ L : families, closed L → (∃ (σ : Set ℕ) (d : ℕ → families), recipe L σ d) →
            (∀ (Y : Type u) [Group Y] [Finite Y], A Y → L Y) → L X
        let generated (S : Subgroup G) := envelope (fun X _ _ => Nonempty (↥S ≃* X))
        F ↥(sInf {N : Subgroup G | N.Normal ∧ ∀ S : Subgroup G,
          Relation.ReflTransGen
            (fun H K : Subgroup G => H ≤ K ∧ (H.subgroupOf K).Normal) S ⊤ →
            generated (S ⊓ N) = generated S}) → F G,
    True := by
  refine ⟨trivialGroups, ⟨PUnit, inferInstance, inferInstance, inferInstanceAs (Subsingleton PUnit)⟩,
    trivialFitting, ?_, trivialSaturated, trivial⟩
  intro X _ _ h
  have : Subsingleton X := h
  infer_instance

end Verification
