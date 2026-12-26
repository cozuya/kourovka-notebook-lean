module
public import Parts
public import Rates
public import Loop
public import Search
public import Chart
public import Colors
public import Lamps
public import Center
public import Simulate
public import Oracles
public import Raw
public import Semi
public import Recognize
public import Normalize
public import Rank
public import Batch
public import Score
public import Compare
public import Encode
public import TailEstimate
public import Tree
public import Turns
public import Mass
public import Shuffle
public import Cuts
public import Cyclic
public import Shade
public import Variation
public import Passage
public import Edges
public import Stars
public import Swing
public import CosetTest
public import Marked
public import Rigidity
public import CountGood
public import Lower
public import Regular
public import BasicLower
public import Budget
public import Repair
public import Chernoff
public import PowerLower
public import Kourovka1256

@[expose] public section

open Classical in
/-- The count, numerical estimates, limits and computability assertions,
with the presentation space and both reductions given explicitly. -/
theorem verification :
    let P := fun n : ℕ =>
      {p : (Σ r : ℕ, Finset (List (Fin r × Bool))) //
        p.1 + (∑ w ∈ p.2, w.length) ≤ n ∧
        ∀ w ∈ p.2, FreeGroup.IsCyclicallyReduced w}
    let G := fun (n : ℕ) (p : P n) =>
      PresentedGroup (FreeGroup.mk '' (p.val.2 : Set (List (Fin p.val.1 × Bool))))
    let rel := fun n : ℕ => ({
      r := fun p q => Nonempty (G n p ≃* G n q)
      iseqv := ⟨fun p => ⟨MulEquiv.refl (G n p)⟩,
        fun {_ _} => Nonempty.map MulEquiv.symm,
        fun {_ _ _} => Nonempty.map2 MulEquiv.trans⟩ } : Setoid (P n))
    let count := fun n : ℕ => Nat.card (Quotient (rel n))
    let mainTerm := fun x : ℝ => x * Real.log x - x * Real.log (Real.log x)
    let correction := fun x : ℝ => x * Real.log (Real.log x) / Real.log x
    let degreeZeroJump := fun m : ℕ =>
      if ∃ (c : Nat.Partrec.Code) (x : ℕ),
        Encodable.encode (c, x) = m ∧ (Nat.Partrec.Code.eval c x).Dom then (1 : ℕ) else 0
    let reduces := fun (f g : ℕ → ℕ) =>
      ∃ run : ℕ × List ℕ → Option ℕ, Computable run ∧
        ∀ x : ℕ, (∃ k : ℕ, run (x, (List.range k).map g) = some (f x)) ∧
          ∀ k y : ℕ, run (x, (List.range k).map g) = some y → y = f x
    (∀ n : ℕ, Finite (Quotient (rel n)) ∧ 0 < count n) ∧
    (∀ n : ℕ, 3 ≤ n → Real.log (count n) ≤ mainTerm n + 2 * (n : ℝ)) ∧
    (∀ n : ℕ, Real.exp 10 ≤ (n : ℝ) →
      mainTerm n - 6 * (n : ℝ) ≤ Real.log (count n)) ∧
    (∀ n : ℕ, Real.exp 201 ≤ (n : ℝ) →
      mainTerm n - (n : ℝ) + (1 / 2 : ℝ) * correction n ≤ Real.log (count n) ∧
      Real.log (count n) ≤ mainTerm n - (n : ℝ) + 2 * correction n) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => Real.log (count n) - (mainTerm n - (n : ℝ)))
      (fun n : ℕ => correction n) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (count n : ℝ) ^ (1 / (n : ℝ)))
      (fun n : ℕ => (n : ℝ) / (Real.exp 1 * Real.log n)) ∧
    (∀ n : ℕ, Real.exp 2000 ≤ (n : ℝ) →
      (∃ w : ℝ, 1 < w ∧ w + Real.log w = Real.log n + (1 / 2 : ℝ) ∧
        (∀ v : ℝ, 1 < v → v + Real.log v = Real.log n + (1 / 2 : ℝ) → v = w) ∧
        w * Real.exp w = (n : ℝ) * Real.sqrt (Real.exp 1) ∧
        n * (w + 1 / w - 3 / 2) - (n : ℝ) ^ (79 / 80 : ℝ) ≤ Real.log (count n) ∧
        Real.log (count n) ≤ n * (w + 1 / w - 3 / 2) + 4 * Real.sqrt n) ∧
      (∃ M : ℝ, IsGreatest ((fun r : ℕ => Real.log
          ((2 * (r : ℝ)) ^ (n - r) / ((2 : ℝ) ^ r * (Nat.factorial r : ℝ)))) '' Set.Icc 1 n) M ∧
        |Real.log (count n) - M| ≤ (n : ℝ) ^ (79 / 80 : ℝ))) ∧
    (¬ Computable count) ∧
    (∃ a : ℕ × ℕ → ℕ, Computable a ∧
      ∀ n : ℕ, Antitone (fun t : ℕ => a (t, n)) ∧
        ∃ t₀ : ℕ, ∀ t ≥ t₀, a (t, n) = count n) ∧
    reduces count degreeZeroJump ∧ reduces degreeZeroJump count :=
  Kourovka1256.growth_and_computability
