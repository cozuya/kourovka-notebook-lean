module
public import Kourovka1288

@[expose] public section

universe u v w

/-- Restatement in terms of graph automorphisms and element orders. -/
theorem kourovka_12_88_restatement {V : Type u} {P : Type v} {Q : Type w} [Group P] [Group Q]
    (Γ : SimpleGraph V) (hconn : Γ.Connected)
    (hfin : ∀ x : V, (Γ.neighborSet x).Finite)
    (x₀ : V) (ρ : P →* SimpleGraph.Iso Γ Γ) (σ : Q →* SimpleGraph.Iso Γ Γ)
    (hperiodic : ∀ p : P, IsOfFinOrder p)
    (htrans : ∀ x : V, ∃ p : P, ρ p x₀ = x)
    (hfree : ∀ q : Q, σ q x₀ = x₀ → q = 1) :
    ∀ q : Q, IsOfFinOrder q :=
  kourovka_12_88 Γ hconn hfin x₀ ρ σ hperiodic htrans hfree

/-- The one-vertex graph and two trivial groups realize all the hypotheses together. -/
theorem kourovka_12_88_joint_witness :
    ∃ V : Type u, ∃ P : Type v, ∃ Q : Type w, ∃ _gp : Group P, ∃ _gq : Group Q,
    ∃ Γ : SimpleGraph V, ∃ _hconn : Γ.Connected,
    ∃ _hfin : (∀ x : V, (Γ.neighborSet x).Finite),
    ∃ x₀ : V, ∃ ρ : P →* SimpleGraph.Iso Γ Γ, ∃ σ : Q →* SimpleGraph.Iso Γ Γ,
    ∃ _hperiodic : (∀ p : P, IsOfFinOrder p),
    ∃ _htrans : (∀ x : V, ∃ p : P, ρ p x₀ = x),
    ∃ _hfree : (∀ q : Q, σ q x₀ = x₀ → q = 1), ∃ _q : Q, True := by
  refine ⟨PUnit.{u + 1}, PUnit.{v + 1}, PUnit.{w + 1}, inferInstance, inferInstance,
    ⊥, SimpleGraph.Connected.of_subsingleton, ?_, PUnit.unit, 1, 1, ?_, ?_, ?_, 1, trivial⟩
  · exact fun _ => Set.toFinite _
  · intro p
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩
  · exact fun _ => ⟨1, Subsingleton.elim _ _⟩
  · exact fun _ _ => Subsingleton.elim _ _
