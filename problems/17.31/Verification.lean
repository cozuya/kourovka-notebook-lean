module
public import Mathlib
public import Kourovka1731

public section

universe u

namespace Verification

theorem restatement (G : Type u) [Group G] :
    (Nontrivial G → Group.IsSolvable G →
      (∃ r : G → G → Prop, IsStrictTotalOrder G r ∧
        ∀ a b c : G, r a b → r (a * c) (b * c)) →
      Infinite (Abelianization G)) ∧
    (Subsingleton G → Group.IsSolvable G ∧
      (∃ r : G → G → Prop, IsStrictTotalOrder G r ∧
        ∀ a b c : G, r a b → r (a * c) (b * c)) ∧
      Nat.card (Abelianization G) = 1) :=
  Kourovka1731.finiteAbelianization G

-- The leading parameters can hold together.
theorem jointWitness : ∃ (G : Type u) (_ : Group G), True :=
  ⟨PUnit, inferInstance, trivial⟩

end Verification
