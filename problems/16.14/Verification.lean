module
public import Flip
public import Blocks
public import Fibers
public import GroupTrace
public import Count
public import Ranks
public import Sharp
public import Kourovka1614

public section
universe u

namespace Verification

/-- Restatement with the square and involution subgroups expanded. -/
theorem rank_bound_and_sharpness :
    (∀ (G : Type u) [Group G] [Finite G],
      let d := Group.rank (G ⧸ Subgroup.normalClosure (Set.range fun g : G => g ^ 2))
      (Subgroup.normalClosure (Set.range fun g : G => g ^ 2)).index = 2 ^ d ∧
      2 ^ ((d + 1) / 2) ∣ Nat.card {x : G // x ^ 2 = 1} ∧
      (IsPGroup 2 G → Subgroup.closure {x : G | x ^ 2 = 1} ≤ Subgroup.center G →
        d ≤ 2 * Group.rank (Subgroup.center G))) ∧
    (∀ n : ℕ,
      let Q := Fin n → QuaternionGroup 2
      IsPGroup 2 Q ∧ Subgroup.closure {x : Q | x ^ 2 = 1} ≤ Subgroup.center Q ∧
      Group.rank (Q ⧸ Subgroup.normalClosure (Set.range fun g : Q => g ^ 2)) = 2 * n ∧
      Group.rank (Subgroup.center Q) = n) :=
  Kourovka1614.rank_bound_and_sharpness

end Verification
