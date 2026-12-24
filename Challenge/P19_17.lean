module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Kourovka Notebook 19.17: challenge statements

J. O. Button asks: suppose that $G$ is a finitely presented group such that the set of first Betti
numbers over all the finite index subgroups of $G$ is unbounded above. (Here, the first Betti number
is the maximum $n$ for which there is a surjective homomorphism onto $\mathbb{Z}^n$.)
(a) Must $G$ have a finite index subgroup with a surjective homomorphism to a non-abelian free
group? (b) Can $G$ even be soluble?

The answers are no and yes. The statements below are proved in `Solution/P19_17.lean`. This file
imports Mathlib only, and every proof here is left as `sorry`.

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

/-- **Problem 19.17(a).** Suppose that $G$ is a finitely presented group such that the set of first
Betti numbers over all the finite index subgroups of $G$ is unbounded above. Must $G$ have a finite
index subgroup with a surjective homomorphism to a non-abelian free group?

The answer is no. The free group on `α` is non-abelian exactly when `α` has two different
elements. -/
theorem kourovka_19_17a :
    ¬ ∀ (G : Type) (_ : Group G), Group.IsFinitelyPresented G → UnboundedVirtualBetti G →
      ∃ H : Subgroup G, H.FiniteIndex ∧
        ∃ (α : Type) (f : H →* FreeGroup α), Nontrivial α ∧ Function.Surjective f := by
  sorry

/-- **Problem 19.17(b).** Can such a group $G$ even be soluble?

The answer is yes. This disproves the conjecture of Bridson and Kochloukova that the virtual first
Betti number of a finitely presented soluble group is always finite. -/
theorem kourovka_19_17b :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Group.IsSolvable G ∧
      UnboundedVirtualBetti G := by
  sorry

/-- One group answers both parts: it is finitely presented and soluble of derived length at most
five, the first Betti numbers of its finite index subgroups are unbounded, and none of its
subgroups, of finite or infinite index, maps onto a non-abelian free group. -/
theorem kourovka_19_17_both :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ derivedSeries G 5 = ⊥ ∧
      UnboundedVirtualBetti G ∧
      ∀ (H : Subgroup G) (α : Type), Nontrivial α →
        ∀ f : H →* FreeGroup α, ¬ Function.Surjective f := by
  sorry

end KourovkaNotebook.P19_17
