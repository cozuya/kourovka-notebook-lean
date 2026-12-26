module
public import Tower
public import Four
public import Coordinates
public import Layers
public import Maximal
public import Flat
public import Five
public import Kourovka20112

@[expose] public section

universe u

/-- The formation properties and the failure of Frattini lifting, with the
class, normalizer condition and finite group specified in the proposition. -/
theorem kourovka20112_restatement :
    let F (X : Type u) [Group X] : Prop :=
      Finite X ∧
      ∃ (A B : Subgroup X) (_a : A.Normal) (_b : B.Normal),
        A ≤ B ∧ Group.IsNilpotent A ∧ Group.IsNilpotent (↥B ⧸ A.subgroupOf B) ∧
        Group.IsNilpotent (X ⧸ B)
    let chain {X : Type u} [Group X] (H : Subgroup X) : Prop :=
      Relation.ReflTransGen (fun Y Z : Subgroup X => Y ⋖ Z ∧
        sInf {D : Subgroup Z | ∃ _d : D.Normal, F (↥Z ⧸ D)} ≤ Y.subgroupOf Z) H ⊤
    let U (X : Type u) [Group X] : Prop :=
      Finite X ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card X →
        ∃ (Y : Type u) (_g : Group Y), Finite Y ∧ F Y ∧ p ∣ Nat.card Y) ∧
      (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p X), chain (Subgroup.normalizer (P : Set X)))
    ((∃ (X : Type u) (_g : Group X), F X) ∧
      (∀ (X : Type u) [Group X], F X → Finite X) ∧
      (∀ (X Y : Type u) [Group X] [Group Y] (f : X →* Y),
        Function.Surjective f → F X → F Y) ∧
      (∀ (X : Type u) [Group X] [Finite X] (D E : Subgroup X) [D.Normal] [E.Normal],
        F (X ⧸ D) → F (X ⧸ E) → F (X ⧸ (D ⊓ E)))) ∧
    (∀ (X : Type u) [Group X] (Y : Subgroup X), F X → F Y) ∧
    (∀ (X : Type u) [Group X] [Finite X], F (X ⧸ frattini X) → F X) ∧
    ¬ (∀ (X : Type u) [Group X] [Finite X], U (X ⧸ frattini X) → U X) ∧
    ∃ (G : Type u) (_g : Group G)
      (e : G ≃ ((ZMod 11 × {v : Fin 4 → ZMod 11 // (∑ i, v i) = 0} ×
        {v : Fin 4 → ZMod 11 // (∑ i, v i) = 0}) × ZMod 5 × Equiv.Perm (Fin 4)))
      (R : Subgroup G) (C : Sylow 5 G),
      Finite G ∧ Nat.card G = 11 ^ 7 * 120 ∧
      (∀ x y : G,
        let a := (e x).2.1
        let s := (e x).2.2
        let t := (e x).1.1
        let q := (3 : ZMod 11) ^ a.val
        let z := e (x * y)
        z.1.1 = t + q * (e y).1.1 ∧
        (∀ i, z.1.2.1.val i = (e x).1.2.1.val i + (e y).1.2.1.val (s⁻¹ i)) ∧
        (∀ i, z.1.2.2.val i = (e x).1.2.2.val i + q * (e y).1.2.2.val (s⁻¹ i) +
          t * (e y).1.2.1.val (s⁻¹ i)) ∧
        z.2.1 = a + (e y).2.1 ∧ z.2.2 = s * (e y).2.2) ∧
      (∀ x : G, x ∈ R ↔ (e x).2 = (0, 1)) ∧
      (∀ x : G, x ∈ (C : Subgroup G) ↔
        (e x).1.1 = 0 ∧ (e x).1.2.1.val = 0 ∧ (e x).1.2.2.val = 0 ∧ (e x).2.2 = 1) ∧
      frattini G = ⁅R, R⁆ ∧
      U (G ⧸ frattini G) ∧
      ¬ chain (Subgroup.normalizer (C : Set G)) ∧ ¬ U G := by
  exact Kourovka20112.counterexample.{u}
