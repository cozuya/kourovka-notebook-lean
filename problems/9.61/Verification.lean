module
public import Mathlib
public import Kourovka961

@[expose] public section

-- Only the group-construction premises and Mathlib objects appear
-- in this statement. Term recursion evaluates each symbol as a word.
theorem mathlib_restatement.{u}
    (h₁ :
      ∃ (W : {L : Set (FreeGroup ℕ) // ∀ w : FreeGroup ℕ,
            w ∈ L ↔ ∀ (G : Type u) [Group G],
              (∀ z ∈ L, ∀ a : ℕ → G, FreeGroup.lift a z = 1) →
              ∀ a : ℕ → G, FreeGroup.lift a w = 1})
        (S : ℕ → GrpCat.{u}),
        (∀ (G : Type u) [Group G], (∀ w ∈ W.val, ∀ a : ℕ → G, FreeGroup.lift a w = 1) →
          Group.FG G → Finite G) ∧
        (∀ i : ℕ, Finite (S i) ∧ ∀ w ∈ W.val, ∀ a : ℕ → S i, FreeGroup.lift a w = 1) ∧
        (∀ i n : ℕ, i < n → ¬ (∀ w : FreeGroup ℕ,
          (∀ j < n, j ≠ i → ∀ a : ℕ → S j, FreeGroup.lift a w = 1) →
          ∀ a : ℕ → S i, FreeGroup.lift a w = 1)))
    (h₂ :
      ∀ (m n : ℕ), 1 < m → Odd n → 665 ≤ n →
        ∀ (D : Type u) [CommGroup D], Countable D →
          ∃ (H : GrpCat.{u}) (a : Fin m → H) (ι : D →* H)
            (q : H →* (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
              (Set.range fun x : FreeGroup (Fin m) => x ^ n))),
            Subgroup.closure (Set.range a) = ⊤ ∧
            Function.Injective ι ∧ ι.range ≤ Subgroup.center H ∧
            Function.Surjective q ∧ q.ker = ι.range) :
    let varieties := {L : Set (FreeGroup ℕ) // ∀ w : FreeGroup ℕ,
      w ∈ L ↔ ∀ (G : Type u) [Group G],
        (∀ z ∈ L, ∀ a : ℕ → G, FreeGroup.lift a z = 1) →
        ∀ a : ℕ → G, FreeGroup.lift a w = 1}
    let lang : ℕ → ℕ → FirstOrder.Language := fun k s =>
      { Functions := fun n => {_i : Fin s // k = n}, Relations := fun _ => Empty }
    let term := fun k s => (lang k s).Term (Fin k)
    let conditions := Σ j : ℕ, Σ s : ℕ, List (term (j + 1) s × term (j + 1) s)
    let substWord := fun {k s : ℕ} (w : Fin s → FreeGroup (Fin k)) (t : term k s) =>
      FirstOrder.Language.Term.brecOn (motive := fun _ => FreeGroup ℕ) t
        (fun x => FirstOrder.Language.Term.casesOn
          (motive := fun y => FirstOrder.Language.Term.below (motive := fun _ => FreeGroup ℕ) y →
            FreeGroup ℕ) x
          (fun i _ => FreeGroup.of i.val)
          (fun {_l} f args => Subtype.casesOn f
            (motive := fun g => FirstOrder.Language.Term.below (motive := fun _ => FreeGroup ℕ)
              (.func g args) → FreeGroup ℕ)
            (fun j h b => FreeGroup.lift (fun i => (b (Fin.cast h i)).1) (w j))))
    let theory := fun V : varieties =>
      {c : conditions | ∃ w : Fin c.2.1 → FreeGroup (Fin (c.1 + 1)),
        ∀ e ∈ c.2.2, substWord w e.1 * (substWord w e.2)⁻¹ ∈ V.val}
    Cardinal.mk ↥(Set.range theory) = Cardinal.mk (Set ℕ) ∧
    IsGreatest (Set.range fun V : varieties =>
      Cardinal.mk {W : varieties // theory W = theory V}) (Cardinal.mk (Set ℕ)) ∧
    (∃ d : ℕ, 0 < d ∧ Cardinal.mk ↥{T : Set conditions |
      Cardinal.mk {V : varieties // theory V = T ∧ FreeGroup.of (0 : ℕ) ^ d ∈ V.val} =
        Cardinal.mk (Set ℕ)} = Cardinal.mk (Set ℕ)) ∧
    (∃ V : varieties,
      (∀ (G : Type u) [Group G],
        (∀ w ∈ V.val, ∀ a : ℕ → G, FreeGroup.lift a w = 1) ↔ ∀ x : G, x ^ 2 = 1) ∧
      (∃ G : GrpCat.{u}, Nontrivial G ∧ (∀ w ∈ V.val, ∀ a : ℕ → G, FreeGroup.lift a w = 1)) ∧
      ∀ W : varieties, theory W = theory V → W = V) := by
  convert Kourovka961.group_variety_layers.{u} h₁ h₂ using 0
  rfl'

-- The two cited premises are independent binders of the same universe.
theorem joint_witness.{u} :
    (∃ _h₁ : (
      ∃ (W : {L : Set (FreeGroup ℕ) // ∀ w : FreeGroup ℕ,
            w ∈ L ↔ ∀ (G : Type u) [Group G],
              (∀ z ∈ L, ∀ a : ℕ → G, FreeGroup.lift a z = 1) →
              ∀ a : ℕ → G, FreeGroup.lift a w = 1})
        (S : ℕ → GrpCat.{u}),
        (∀ (G : Type u) [Group G], (∀ w ∈ W.val, ∀ a : ℕ → G, FreeGroup.lift a w = 1) →
          Group.FG G → Finite G) ∧
        (∀ i : ℕ, Finite (S i) ∧ ∀ w ∈ W.val, ∀ a : ℕ → S i, FreeGroup.lift a w = 1) ∧
        (∀ i n : ℕ, i < n → ¬ (∀ w : FreeGroup ℕ,
          (∀ j < n, j ≠ i → ∀ a : ℕ → S j, FreeGroup.lift a w = 1) →
          ∀ a : ℕ → S i, FreeGroup.lift a w = 1))), True) →
    (∃ _h₂ : (
      ∀ (m n : ℕ), 1 < m → Odd n → 665 ≤ n →
        ∀ (D : Type u) [CommGroup D], Countable D →
          ∃ (H : GrpCat.{u}) (a : Fin m → H) (ι : D →* H)
            (q : H →* (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
              (Set.range fun x : FreeGroup (Fin m) => x ^ n))),
            Subgroup.closure (Set.range a) = ⊤ ∧
            Function.Injective ι ∧ ι.range ≤ Subgroup.center H ∧
            Function.Surjective q ∧ q.ker = ι.range), True) →
    ∃ _h₁ : (
      ∃ (W : {L : Set (FreeGroup ℕ) // ∀ w : FreeGroup ℕ,
            w ∈ L ↔ ∀ (G : Type u) [Group G],
              (∀ z ∈ L, ∀ a : ℕ → G, FreeGroup.lift a z = 1) →
              ∀ a : ℕ → G, FreeGroup.lift a w = 1})
        (S : ℕ → GrpCat.{u}),
        (∀ (G : Type u) [Group G], (∀ w ∈ W.val, ∀ a : ℕ → G, FreeGroup.lift a w = 1) →
          Group.FG G → Finite G) ∧
        (∀ i : ℕ, Finite (S i) ∧ ∀ w ∈ W.val, ∀ a : ℕ → S i, FreeGroup.lift a w = 1) ∧
        (∀ i n : ℕ, i < n → ¬ (∀ w : FreeGroup ℕ,
          (∀ j < n, j ≠ i → ∀ a : ℕ → S j, FreeGroup.lift a w = 1) →
          ∀ a : ℕ → S i, FreeGroup.lift a w = 1))), ∃ _h₂ : (
      ∀ (m n : ℕ), 1 < m → Odd n → 665 ≤ n →
        ∀ (D : Type u) [CommGroup D], Countable D →
          ∃ (H : GrpCat.{u}) (a : Fin m → H) (ι : D →* H)
            (q : H →* (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
              (Set.range fun x : FreeGroup (Fin m) => x ^ n))),
            Subgroup.closure (Set.range a) = ⊤ ∧
            Function.Injective ι ∧ ι.range ≤ Subgroup.center H ∧
            Function.Surjective q ∧ q.ker = ι.range), True := by
  rintro ⟨h₁, _⟩ ⟨h₂, _⟩
  exact ⟨h₁, h₂, trivial⟩
