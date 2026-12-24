module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Kourovka1917
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Kourovka Notebook 19.17: solution

Proofs of the declarations stated in `Challenge/P19_17.lean`. The construction and its proof are in
`Kourovka1917.lean`, whose last theorem gives, for every $n$, a finite index subgroup that maps onto
$\mathbb{Z}^n$. The lemmas here translate that into the first Betti numbers of the statement.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.17, posed by J. O. Button
- M. R. Bridson and D. H. Kochloukova, *The virtual first Betti number of soluble groups*, Pacific
  J. Math. 274 (2015), 497–510, [arXiv:1409.6029](https://arxiv.org/abs/1409.6029)
-/

@[expose] public section

namespace KourovkaNotebook.P19_17

/-- The first Betti number of a group $G$, as the Notebook defines it: the maximum $n$ for which
there is a surjective homomorphism $G\to\mathbb{Z}^n$. For a finitely generated group these $n$
are bounded, so `sSup` is a true maximum. -/
noncomputable def firstBetti (G : Type*) [Group G] : ℕ :=
  sSup {n : ℕ | ∃ f : G →* Multiplicative (Fin n → ℤ), Function.Surjective f}

/-- The set of first Betti numbers over all the finite index subgroups of $G$ is unbounded
above. -/
def UnboundedVirtualBetti (G : Type*) [Group G] : Prop :=
  ¬ BddAbove {n : ℕ | ∃ H : Subgroup G, H.FiniteIndex ∧ firstBetti H = n}

/-- If a finitely generated group maps onto $\mathbb{Z}^n$, then $n$ is at most the rank of its
abelianization. -/
theorem le_rank {G : Type*} [Group G] [Group.FG G] {n : ℕ} (f : G →* Multiplicative (Fin n → ℤ))
    (hf : Function.Surjective f) : n ≤ Module.finrank ℤ (Additive (Abelianization G)) := by
  have : Group.FG (Abelianization G) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
  have : AddGroup.FG (Additive (Abelianization G)) := GroupFG.iff_add_fg.mp this
  have : Module.Finite ℤ (Additive (Abelianization G)) := Module.Finite.iff_addGroup_fg.mpr this
  let L : Additive (Abelianization G) →ₗ[ℤ] (Fin n → ℤ) :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift f)).toIntLinearMap
  have hL : Function.Surjective L := by
    intro v
    obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd v)
    refine ⟨Additive.ofMul (Abelianization.of g), ?_⟩
    change Multiplicative.toAdd (Abelianization.lift f (Abelianization.of g)) = v
    rw [Abelianization.lift_apply_of, hg]
    rfl
  simpa using LinearMap.finrank_le_finrank_of_surjective hL

/-- A finitely generated group that maps onto $\mathbb{Z}^n$ has first Betti number at least
$n$. -/
theorem le_firstBetti {G : Type*} [Group G] [Group.FG G] {n : ℕ}
    (f : G →* Multiplicative (Fin n → ℤ)) (hf : Function.Surjective f) : n ≤ firstBetti G :=
  le_csSup ⟨_, fun _ ⟨g, hg⟩ => le_rank g hg⟩ ⟨f, hf⟩

theorem main :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ derivedSeries G 5 = ⊥ ∧
      UnboundedVirtualBetti G ∧
      ∀ (H : Subgroup G) (α : Type), Nontrivial α →
        ∀ f : H →* FreeGroup α, ¬ Function.Surjective f := by
  obtain ⟨R, _, _, hfp, _, hd, _, hn, hf⟩ := Kourovka1917.counterexample.{0}
  refine ⟨PresentedGroup R, inferInstance, hfp, hd, ?_, hf⟩
  have hfg : Group.FG (PresentedGroup R) := by
    obtain ⟨n, φ, hφ, _⟩ := hfp
    exact Group.fg_of_surjective hφ
  rintro ⟨B, hB⟩
  obtain ⟨H, hH, f, hs⟩ := hn (B + 1)
  let g : H →* Multiplicative (Fin (B + 1) → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd fun i => Multiplicative.toAdd (f x i)
      map_one' := by simp; rfl
      map_mul' := fun x y => by simp; rfl }
  have hg : Function.Surjective g := fun v => by
    obtain ⟨x, hx⟩ := hs fun i => Multiplicative.ofAdd (Multiplicative.toAdd v i)
    refine ⟨x, ?_⟩
    change Multiplicative.ofAdd (fun i => Multiplicative.toAdd (f x i)) = v
    rw [hx]
    rfl
  have h₁ := le_firstBetti g hg
  have h₂ := hB ⟨H, hH, rfl⟩
  omega

/-- **Problem 19.17(a).** Suppose that $G$ is a finitely presented group such that the set of first
Betti numbers over all the finite index subgroups of $G$ is unbounded above. Must $G$ have a finite
index subgroup with a surjective homomorphism to a non-abelian free group?

The answer is no. The free group on `α` is non-abelian exactly when `α` has two different
elements. -/
theorem kourovka_19_17a :
    ¬ ∀ (G : Type) (_ : Group G), Group.IsFinitelyPresented G → UnboundedVirtualBetti G →
      ∃ H : Subgroup G, H.FiniteIndex ∧
        ∃ (α : Type) (f : H →* FreeGroup α), Nontrivial α ∧ Function.Surjective f :=  by
  intro h
  obtain ⟨G, _, hG, _, hu, hf⟩ := main
  obtain ⟨H, _, α, f, hα, hs⟩ := h G _ hG hu
  exact hf H α hα f hs

/-- **Problem 19.17(b).** Can such a group $G$ even be soluble?

The answer is yes. This disproves the conjecture of Bridson and Kochloukova that the virtual first
Betti number of a finitely presented soluble group is always finite. -/
theorem kourovka_19_17b :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Group.IsSolvable G ∧
      UnboundedVirtualBetti G :=  by
  obtain ⟨G, _, hG, hd, hu, _⟩ := main
  exact ⟨G, _, hG, ⟨⟨5, hd⟩⟩, hu⟩

/-- One group answers both parts: it is finitely presented and soluble of derived length at most
five, the first Betti numbers of its finite index subgroups are unbounded, and none of its
subgroups, of finite or infinite index, maps onto a non-abelian free group. -/
theorem kourovka_19_17_both :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ derivedSeries G 5 = ⊥ ∧
      UnboundedVirtualBetti G ∧
      ∀ (H : Subgroup G) (α : Type), Nontrivial α →
        ∀ f : H →* FreeGroup α, ¬ Function.Surjective f :=
  main

end KourovkaNotebook.P19_17
