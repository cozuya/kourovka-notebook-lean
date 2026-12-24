module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Group.Commute.Hom
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A finitely presented soluble group with unbounded virtual first Betti number

Kourovka Notebook 19.17, both parts. The last theorem is
`Kourovka1917.counterexample`.

The eight generators are four shifts, two signs, one rotation and
one translation. The construction of the group and its derived length
bound precede, and are independent of, the construction of the
finite-index subgroups.

* `SignRules.products` recovers all quadratic signs in the group by
  using the quadratic algebra of the commuting shift operators.
* `Lamps.global` propagates the two slice equations of a nearby pair
  diagram. `Full.central` uses successive refinements of the two slices
  to prove centrality for the differences.
* `Uniform.length` bounds the derived series of the presented group.
  `universal_words` chooses all words before any size is specified.
* `Sample.realization` checks the action on finite samples. For each
  point, three permuted integral coordinates replace the plane picture
  with cube roots of unity. The two nonzero positions give two free
  integer coordinates after restricting to the translation subgroup.
* `Uniform.all_ranks` and `free_not_soluble` give the two conclusions.
-/

@[expose] public section

namespace Kourovka1917

/-- The presentation on the four shifts, two signs, rotation and translation.
The table equations select word representatives in the first quotient.
Only the finite set R, not the equations used to choose the words, is
imposed on the eight generators. -/
def NotebookPresentation (R : Set (FreeGroup (Fin 8))) : Prop :=
  let J := ℤ × ℤ × ℤ × ℤ
  let W := FreeGroup (Fin 8)
  let x : Fin 8 → W := FreeGroup.of
  let A : J := ⟨1,0,0,0⟩
  let B : J := ⟨0,1,0,0⟩
  let C : J := ⟨0,0,1,0⟩
  let D : J := ⟨0,0,0,1⟩
  let nearby := {i : J // i.1.natAbs ≤ 9 ∧ i.2.1.natAbs ≤ 9 ∧
      i.2.2.1.natAbs ≤ 9 ∧ i.2.2.2.natAbs ≤ 9}
  let abc : List J :=
    [⟨0,0,0,0⟩,⟨0,1,0,0⟩,⟨1,0,0,0⟩,⟨0,0,1,0⟩,⟨0,2,0,0⟩,
     ⟨1,1,0,0⟩,⟨2,0,0,0⟩]
  let abd : List J :=
    [⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨0,2,0,0⟩,⟨1,1,0,0⟩,⟨0,0,0,1⟩,
     ⟨0,3,0,0⟩,⟨2,1,0,0⟩,⟨3,0,0,0⟩]
  let acd : List J :=
    [⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨0,0,0,1⟩,⟨0,0,2,0⟩,
     ⟨4,0,0,0⟩,⟨0,0,1,1⟩,⟨3,0,1,0⟩,⟨0,0,0,2⟩,⟨0,0,3,0⟩,
     ⟨1,0,1,1⟩,⟨2,0,2,0⟩,⟨3,0,0,1⟩,⟨6,0,0,0⟩]
  let bcd : List J :=
    [⟨0,0,0,0⟩,⟨0,2,0,0⟩,⟨0,0,0,1⟩,⟨0,1,1,0⟩,⟨0,0,2,0⟩,
     ⟨0,4,0,0⟩,⟨0,0,1,1⟩,⟨0,5,0,0⟩,⟨0,0,0,2⟩,⟨0,0,3,0⟩,
     ⟨0,1,1,1⟩,⟨0,2,2,0⟩,⟨0,3,0,1⟩,⟨0,6,0,0⟩]
  let supports := {r : List J // r ∈ [abc,abd,acd,bcd]}
  let u (e : Bool) := if e then x 5 else x 4
  let s (i : J) := x 0 ^ i.1 * x 1 ^ i.2.1 * x 2 ^ i.2.2.1 * x 3 ^ i.2.2.2
  let act (g v : W) := (MulAut.conj g⁻¹) v
  let t (e : Bool) (i : J) := act (s i) (u e)
  let equation (v y : W) := v * y⁻¹
  let central (v y : W) := equation (v*y) (y*v)
  let frame : Set W :=
    {central (x 0) (x 1)} ∪ {central (x 0) (x 2)} ∪ {central (x 0) (x 3)} ∪
      {central (x 1) (x 2)} ∪ {central (x 1) (x 3)} ∪ {central (x 2) (x 3)}
  let Q : Set W :=
    frame ∪
      Set.range (fun e => (u e)^2) ∪
      Set.range (fun p : Bool × Bool × nearby => central (u p.1) (t p.2.1 p.2.2.val)) ∪
      Set.range (fun p : Bool × supports => (p.2.val.map (t p.1)).prod) ∪
      {u false * t false A * t false B}
  let π := PresentedGroup.mk Q
  let g (n : Fin 8) := π (x n)
  let shift (i : J) := g 0 ^ i.1 * g 1 ^ i.2.1 * g 2 ^ i.2.2.1 * g 3 ^ i.2.2.2
  let fixed (v : W) : Set W :=
    {central v (x 0)} ∪ {central v (x 1)} ∪ {central v (x 2)} ∪ {central v (x 3)}
  let b := x 6
  let z := x 7
  let diff (v y : W) := v⁻¹ * (y⁻¹ * v * y)
  ∃ w : J → J → W,
    let k (i j : J) := π (w i j)
    let row (i : J) (p : Bool × Bool) :=
      (if p.1 then w 0 0 else 1) * (if p.2 then w i i else 1)
    let l := (b * act (w 0 0) b)⁻¹
    let r := (b * (act (w 0 0) b)⁻¹)⁻¹
    k 0 0 = g 4 ∧ k A 0 = g 5 ∧ (∀ i j, k i j = k j i) ∧
    (∀ i j n : J, k (i+n) (j+n) = (MulAut.conj (shift n)⁻¹) (k i j)) ∧
    (∀ i j, k (i+B) j = k (i+A) j * k i j) ∧
    (∀ i j, k (i+C) j = k (i+A+A) j * k (i+A) j * k i j) ∧
    (∀ i j, k (i+D) j = k (i+A+A+A) j * k (i+A) j * k i j) ∧
    R = Q ∪ (
      {b^3} ∪ fixed b ∪ {central b (act (w 0 0) b)} ∪
          Set.range (fun p : nearby × (Bool × Bool) × (Bool × Bool) =>
            central (act (row p.1.val p.2.1) b) (act (row p.1.val p.2.2) b)) ∪
          Set.range (fun p : nearby × (Bool × Bool) =>
            equation (act (w 0 p.1.val * row p.1.val p.2) b)
              (act (row p.1.val p.2) (l * act (w p.1.val p.1.val) r))) ∪
          fixed z ∪ Set.range (fun i : Bool => central z (u i)) ∪
          {central z (act b z)} ∪ {central (diff z l) r} ∪ {central (diff z r) l})

end Kourovka1917

/-!
# Kourovka 19.17 — the distance lemma in the shift lattice

The linear penalty above nine makes a one-unit improvement on a distant
coordinate outweigh all bounded increases on the other two. This is an
integer measure for the same cutoff as the eight-generator construction.
-/

namespace Kourovka1917.Lattice

abbrev Site := ℤ × ℤ × ℤ × ℤ

@[simp] def Site.a (i : Site) := i.1
@[simp] def Site.b (i : Site) := i.2.1
@[simp] def Site.c (i : Site) := i.2.2.1
@[simp] def Site.d (i : Site) := i.2.2.2

def delta (x y : Site) : Site := ⟨x.a-y.a, x.b-y.b, x.c-y.c, x.d-y.d⟩
def rev (x : Site) : Site := ⟨-x.a,-x.b,-x.c,-x.d⟩
def penalty (i : ℤ) : ℕ := i.natAbs + 20 * (i.natAbs - 9)
def weight (w : Site) : ℕ := penalty w.a + penalty w.b + penalty w.c + penalty w.d

def Near (w : Site) : Prop :=
  w.a.natAbs ≤ 9 ∧ w.b.natAbs ≤ 9 ∧ w.c.natAbs ≤ 9 ∧ w.d.natAbs ≤ 9
instance (w : Site) : Decidable (Near w) := by unfold Near; infer_instance

def abc : List Site :=
  [⟨0,0,0,0⟩,⟨0,1,0,0⟩,⟨1,0,0,0⟩,⟨0,0,1,0⟩,⟨0,2,0,0⟩,
   ⟨1,1,0,0⟩,⟨2,0,0,0⟩]

def abd : List Site :=
  [⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨0,2,0,0⟩,⟨1,1,0,0⟩,⟨0,0,0,1⟩,
   ⟨0,3,0,0⟩,⟨2,1,0,0⟩,⟨3,0,0,0⟩]

def acd : List Site :=
  [⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨0,0,0,1⟩,⟨0,0,2,0⟩,
   ⟨4,0,0,0⟩,⟨0,0,1,1⟩,⟨3,0,1,0⟩,⟨0,0,0,2⟩,⟨0,0,3,0⟩,
   ⟨1,0,1,1⟩,⟨2,0,2,0⟩,⟨3,0,0,1⟩,⟨6,0,0,0⟩]

def bcd : List Site :=
  [⟨0,0,0,0⟩,⟨0,2,0,0⟩,⟨0,0,0,1⟩,⟨0,1,1,0⟩,⟨0,0,2,0⟩,
   ⟨0,4,0,0⟩,⟨0,0,1,1⟩,⟨0,5,0,0⟩,⟨0,0,0,2⟩,⟨0,0,3,0⟩,
   ⟨0,1,1,1⟩,⟨0,2,2,0⟩,⟨0,3,0,1⟩,⟨0,6,0,0⟩]

def relations : List (List Site) := [abc,abd,acd,bcd]

def improves (w : Site) : Prop :=
  ∃ r ∈ relations, ∃ p ∈ r, ∀ q ∈ r, q ≠ p →
    weight (delta w (delta q p)) < weight w

theorem mutual_bound : ∀ r ∈ relations, ∀ q ∈ r, ∀ p ∈ r, Near (delta q p) := by
  decide +kernel

theorem distinct : ∀ r ∈ relations, r.Nodup := by
  decide +kernel

private theorem pos {x : ℤ} (h : 4 ≤ x) (j : ℤ) (hj : 1 ≤ j) (hk : j ≤ 6) :
    penalty (x-j) < penalty x := by unfold penalty; omega

private theorem small {x : ℤ} (h : -3 ≤ x) (j : ℤ) (hj : 0 ≤ j) (hk : j ≤ 6) :
    penalty (x-j) ≤ penalty x + 6 := by unfold penalty; omega

private theorem big {x : ℤ} (h : x ≤ -10) (j : ℤ) (hj : 1 ≤ j) (hk : j ≤ 6) :
    penalty (x+j) + 21 ≤ penalty x := by unfold penalty; omega

private theorem abc_pos (w : Site)
    (h0 : 4 ≤ w.a) (h1 : 4 ≤ w.b) (h2 : 4 ≤ w.c) : improves w := by
  refine ⟨abc, by decide, ⟨0,0,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [abc, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (hne rfl)
  · have pb := pos h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 1 (by decide) (by decide)
    have pb := pos h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem abc_a (w : Site)
    (h0 : w.a ≤ -10) (h1 : -3 ≤ w.b) (h2 : -3 ≤ w.c) : improves w := by
  refine ⟨abc, by decide, ⟨2,0,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [abc, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pa := big h0 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 2 (by decide) (by decide)
    have pb := small h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 2 (by decide) (by decide)
    have pc := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 2 (by decide) (by decide)
    have pb := small h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 1 (by decide) (by decide)
    have pb := small h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)

private theorem abc_b (w : Site)
    (h0 : -3 ≤ w.a) (h1 : w.b ≤ -10) (h2 : -3 ≤ w.c) : improves w := by
  refine ⟨abc, by decide, ⟨0,2,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [abc, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pb := big h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pb := big h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h1 2 (by decide) (by decide)
    have pc := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)
  · have pa := small h0 1 (by decide) (by decide)
    have pb := big h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 2 (by decide) (by decide)
    have pb := big h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem abc_c (w : Site)
    (h0 : -3 ≤ w.a) (h1 : -3 ≤ w.b) (h2 : w.c ≤ -10) : improves w := by
  refine ⟨abc, by decide, ⟨0,0,1,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [abc, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pc := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h1 1 (by decide) (by decide)
    have pc := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pc := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)
  · have pb := small h1 2 (by decide) (by decide)
    have pc := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pb := small h1 1 (by decide) (by decide)
    have pc := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 2 (by decide) (by decide)
    have pc := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem abd_pos (w : Site)
    (h0 : 4 ≤ w.a) (h1 : 4 ≤ w.b) (h2 : 4 ≤ w.d) : improves w := by
  refine ⟨abd, by decide, ⟨0,0,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [abd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (hne rfl)
  · have pa := pos h0 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 1 (by decide) (by decide)
    have pb := pos h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 2 (by decide) (by decide)
    have pb := pos h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem abd_a (w : Site)
    (h0 : w.a ≤ -10) (h1 : -3 ≤ w.b) (h2 : -3 ≤ w.d) : improves w := by
  refine ⟨abd, by decide, ⟨3,0,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [abd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pa := big h0 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 3 (by decide) (by decide)
    have pb := small h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 2 (by decide) (by decide)
    have pb := small h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 3 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 3 (by decide) (by decide)
    have pb := small h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 1 (by decide) (by decide)
    have pb := small h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)

private theorem abd_b (w : Site)
    (h0 : -3 ≤ w.a) (h1 : w.b ≤ -10) (h2 : -3 ≤ w.d) : improves w := by
  refine ⟨abd, by decide, ⟨0,3,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [abd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pb := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pb := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pb := big h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h1 3 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)
  · have pa := small h0 2 (by decide) (by decide)
    have pb := big h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 3 (by decide) (by decide)
    have pb := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem abd_d (w : Site)
    (h0 : -3 ≤ w.a) (h1 : -3 ≤ w.b) (h2 : w.d ≤ -10) : improves w := by
  refine ⟨abd, by decide, ⟨0,0,0,1⟩, by decide, ?_⟩
  intro q hq hne
  simp only [abd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h1 2 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pb := small h1 1 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)
  · have pb := small h1 3 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 2 (by decide) (by decide)
    have pb := small h1 1 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 3 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem acd_pos (w : Site)
    (h0 : 4 ≤ w.a) (h1 : 4 ≤ w.c) (h2 : 4 ≤ w.d) : improves w := by
  refine ⟨acd, by decide, ⟨0,0,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [acd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (hne rfl)
  · have pa := pos h0 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := pos h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 4 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := pos h1 1 (by decide) (by decide)
    have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 3 (by decide) (by decide)
    have pc := pos h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pd := pos h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := pos h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 1 (by decide) (by decide)
    have pc := pos h1 1 (by decide) (by decide)
    have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 2 (by decide) (by decide)
    have pc := pos h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 3 (by decide) (by decide)
    have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := pos h0 6 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem acd_a (w : Site)
    (h0 : w.a ≤ -10) (h1 : -3 ≤ w.c) (h2 : -3 ≤ w.d) : improves w := by
  refine ⟨acd, by decide, ⟨6,0,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [acd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pa := big h0 6 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 5 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 4 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 6 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 6 (by decide) (by decide)
    have pc := small h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 6 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 3 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 6 (by decide) (by decide)
    have pd := small h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 6 (by decide) (by decide)
    have pc := small h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 5 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 4 (by decide) (by decide)
    have pc := small h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := big h0 3 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)

private theorem acd_c (w : Site)
    (h0 : -3 ≤ w.a) (h1 : w.c ≤ -10) (h2 : -3 ≤ w.d) : improves w := by
  refine ⟨acd, by decide, ⟨0,0,3,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [acd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 2 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := big h1 3 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := big h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 4 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := big h1 2 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 3 (by decide) (by decide)
    have pc := big h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := big h1 3 (by decide) (by decide)
    have pd := small h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)
  · have pa := small h0 1 (by decide) (by decide)
    have pc := big h1 2 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 2 (by decide) (by decide)
    have pc := big h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 3 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 6 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem acd_d (w : Site)
    (h0 : -3 ≤ w.a) (h1 : -3 ≤ w.c) (h2 : w.d ≤ -10) : improves w := by
  refine ⟨acd, by decide, ⟨0,0,0,2⟩, by decide, ?_⟩
  intro q hq hne
  simp only [acd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 2 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := small h1 2 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 4 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := small h1 1 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 3 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)
  · have pc := small h1 3 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 1 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 2 (by decide) (by decide)
    have pc := small h1 2 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 3 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pa := small h0 6 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem bcd_pos (w : Site)
    (h0 : 4 ≤ w.b) (h1 : 4 ≤ w.c) (h2 : 4 ≤ w.d) : improves w := by
  refine ⟨bcd, by decide, ⟨0,0,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [bcd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (hne rfl)
  · have pb := pos h0 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h0 1 (by decide) (by decide)
    have pc := pos h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := pos h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h0 4 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := pos h1 1 (by decide) (by decide)
    have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h0 5 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pd := pos h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := pos h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h0 1 (by decide) (by decide)
    have pc := pos h1 1 (by decide) (by decide)
    have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h0 2 (by decide) (by decide)
    have pc := pos h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h0 3 (by decide) (by decide)
    have pd := pos h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := pos h0 6 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem bcd_b (w : Site)
    (h0 : w.b ≤ -10) (h1 : -3 ≤ w.c) (h2 : -3 ≤ w.d) : improves w := by
  refine ⟨bcd, by decide, ⟨0,6,0,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [bcd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pb := big h0 6 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 4 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 6 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 5 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 6 (by decide) (by decide)
    have pc := small h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 6 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 6 (by decide) (by decide)
    have pd := small h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 6 (by decide) (by decide)
    have pc := small h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 5 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 4 (by decide) (by decide)
    have pc := small h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := big h0 3 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)

private theorem bcd_c (w : Site)
    (h0 : -3 ≤ w.b) (h1 : w.c ≤ -10) (h2 : -3 ≤ w.d) : improves w := by
  refine ⟨bcd, by decide, ⟨0,0,3,0⟩, by decide, ?_⟩
  intro q hq hne
  simp only [bcd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 2 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := big h1 3 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 1 (by decide) (by decide)
    have pc := big h1 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := big h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 4 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := big h1 2 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 5 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := big h1 3 (by decide) (by decide)
    have pd := small h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)
  · have pb := small h0 1 (by decide) (by decide)
    have pc := big h1 2 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 2 (by decide) (by decide)
    have pc := big h1 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 3 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    have pd := small h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 6 (by decide) (by decide)
    have pc := big h1 3 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem bcd_d (w : Site)
    (h0 : -3 ≤ w.b) (h1 : -3 ≤ w.c) (h2 : w.d ≤ -10) : improves w := by
  refine ⟨bcd, by decide, ⟨0,0,0,2⟩, by decide, ?_⟩
  intro q hq hne
  simp only [bcd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 2 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 1 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := small h1 2 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 4 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pc := small h1 1 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 5 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · exact False.elim (hne rfl)
  · have pc := small h1 3 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 1 (by decide) (by decide)
    have pc := small h1 1 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 2 (by decide) (by decide)
    have pc := small h1 2 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 3 (by decide) (by decide)
    have pd := big h2 1 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega
  · have pb := small h0 6 (by decide) (by decide)
    have pd := big h2 2 (by decide) (by decide)
    norm_num [weight, delta, Site.a, Site.b, Site.c, Site.d] at *
    omega

private theorem orient (w : Site)
    (h : w.a ≤ -10 ∨ w.b ≤ -10 ∨ w.c ≤ -10 ∨ w.d ≤ -10) :
    improves w ∨ improves (rev w) := by
  rcases h with ha|hb|hc|hd
  · by_cases hb : -3 ≤ w.b
    · by_cases hc : -3 ≤ w.c
      · exact Or.inl (abc_a w ha hb hc)
      · by_cases hd : -3 ≤ w.d
        · exact Or.inl (abd_a w ha hb hd)
        · exact Or.inr (acd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
    · by_cases hc : -3 ≤ w.c
      · by_cases hd : -3 ≤ w.d
        · exact Or.inl (acd_a w ha hc hd)
        · exact Or.inr (abd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
      · exact Or.inr (abc_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
  · by_cases ha : -3 ≤ w.a
    · by_cases hc : -3 ≤ w.c
      · exact Or.inl (abc_b w ha hb hc)
      · by_cases hd : -3 ≤ w.d
        · exact Or.inl (abd_b w ha hb hd)
        · exact Or.inr (bcd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
    · by_cases hc : -3 ≤ w.c
      · by_cases hd : -3 ≤ w.d
        · exact Or.inl (bcd_b w hb hc hd)
        · exact Or.inr (abd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
      · exact Or.inr (abc_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
  · by_cases ha : -3 ≤ w.a
    · by_cases hb : -3 ≤ w.b
      · exact Or.inl (abc_c w ha hb hc)
      · by_cases hd : -3 ≤ w.d
        · exact Or.inl (acd_c w ha hc hd)
        · exact Or.inr (bcd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
    · by_cases hb : -3 ≤ w.b
      · by_cases hd : -3 ≤ w.d
        · exact Or.inl (bcd_c w hb hc hd)
        · exact Or.inr (acd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
      · exact Or.inr (abc_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
  · by_cases ha : -3 ≤ w.a
    · by_cases hb : -3 ≤ w.b
      · exact Or.inl (abd_d w ha hb hd)
      · by_cases hc : -3 ≤ w.c
        · exact Or.inl (acd_d w ha hc hd)
        · exact Or.inr (bcd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
    · by_cases hb : -3 ≤ w.b
      · by_cases hc : -3 ≤ w.c
        · exact Or.inl (bcd_d w hb hc hd)
        · exact Or.inr (acd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))
      · exact Or.inr (abd_pos (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega))

theorem distance_lemma (w : Site) (h : ¬Near w) :
    improves w ∨ improves (rev w) := by
  unfold Near at h
  by_cases hn : w.a ≤ -10 ∨ w.b ≤ -10 ∨ w.c ≤ -10 ∨ w.d ≤ -10
  · exact orient w hn
  · have he : rev (rev w) = w := by simp [rev]
    have hh := orient (rev w) (by dsimp [rev,Site.a,Site.b,Site.c,Site.d] at *; omega)
    rw [he] at hh
    exact hh.symm

end Kourovka1917.Lattice

/-!
# Kourovka 19.17 — polynomial relations for four simultaneous shifts

The statements hold in every commutative ring of characteristic two.
The four half-polynomials are explicit calculation certificates over the integers.
Lean checks each identity by ring normalization before reducing the factor two.
-/

namespace Kourovka1917

variable {R : Type*} [CommRing R] [CharP R 2]

private theorem two_vanishes : (2 : R) = 0 := by
  simpa using (CharP.cast_eq_zero R 2)

theorem diagonal_abc (x y : R) :
    let a := x * y
    let b := (x + 1) * (y + 1)
    let c := (x^2 + x + 1) * (y^2 + y + 1)
    1 + b + a + c + b^2 + a * b + a^2 = 0 := by
  dsimp only
  calc
    _ = (2 : R) * (
        2 + 2 * y + y^2 +
        2 * x + 4 * x * y + 2 * x * y^2 +
        x^2 + 2 * x^2 * y + 2 * x^2 * y^2) := by ring
    _ = 0 := by rw [two_vanishes, zero_mul]

theorem diagonal_abd (x y : R) :
    let a := x * y
    let b := (x + 1) * (y + 1)
    let d := (x^3 + x + 1) * (y^3 + y + 1)
    1 + a + b^2 + a * b + d + b^3 + a^2 * b + a^3 = 0 := by
  dsimp only
  calc
    _ = (2 : R) * (
        2 + 3 * y + 2 * y^2 + y^3 +
        3 * x + 8 * x * y + 6 * x * y^2 + 2 * x * y^3 +
        2 * x^2 + 6 * x^2 * y + 6 * x^2 * y^2 + 2 * x^2 * y^3 +
        x^3 + 2 * x^3 * y + 2 * x^3 * y^2 + 2 * x^3 * y^3) := by ring
    _ = 0 := by rw [two_vanishes, zero_mul]

theorem diagonal_acd (x y : R) :
    let a := x * y
    let c := (x^2 + x + 1) * (y^2 + y + 1)
    let d := (x^3 + x + 1) * (y^3 + y + 1)
    1 + a + a^2 + d + c^2 + a^4 + c * d + a^3 * c + d^2 + c^3 + a * c * d + a^2 * c^2 + a^3 * d + a^6 = 0 := by
  dsimp only
  calc
    _ = (2 : R) * (
        3 + 5 * y + 6 * y^2 + 7 * y^3 + 5 * y^4 + 2 * y^5 + y^6 +
        5 * x + 12 * x * y + 16 * x * y^2 + 18 * x * y^3 + 14 * x * y^4 + 6 * x * y^5 + 3 * x * y^6 +
        6 * x^2 + 16 * x^2 * y + 28 * x^2 * y^2 + 30 * x^2 * y^3 + 25 * x^2 * y^4 + 12 * x^2 * y^5 + 5 * x^2 * y^6 +
        7 * x^3 + 18 * x^3 * y + 30 * x^3 * y^2 + 36 * x^3 * y^3 + 31 * x^3 * y^4 + 15 * x^3 * y^5 + 7 * x^3 * y^6 +
        5 * x^4 + 14 * x^4 * y + 25 * x^4 * y^2 + 31 * x^4 * y^3 + 29 * x^4 * y^4 + 14 * x^4 * y^5 + 7 * x^4 * y^6 +
        2 * x^5 + 6 * x^5 * y + 12 * x^5 * y^2 + 15 * x^5 * y^3 + 14 * x^5 * y^4 + 8 * x^5 * y^5 + 3 * x^5 * y^6 +
        x^6 + 3 * x^6 * y + 5 * x^6 * y^2 + 7 * x^6 * y^3 + 7 * x^6 * y^4 + 3 * x^6 * y^5 + 3 * x^6 * y^6) := by ring
    _ = 0 := by rw [two_vanishes, zero_mul]

theorem diagonal_bcd (x y : R) :
    let b := (x + 1) * (y + 1)
    let c := (x^2 + x + 1) * (y^2 + y + 1)
    let d := (x^3 + x + 1) * (y^3 + y + 1)
    1 + b^2 + d + b * c + c^2 + b^4 + c * d + b^5 + d^2 + c^3 + b * c * d + b^2 * c^2 + b^3 * d + b^6 = 0 := by
  dsimp only
  calc
    _ = (2 : R) * (
        7 + 20 * y + 32 * y^2 + 34 * y^3 + 23 * y^4 + 10 * y^5 + 3 * y^6 +
        20 * x + 74 * x * y + 134 * x * y^2 + 147 * x * y^3 + 101 * x * y^4 + 43 * x * y^5 + 11 * x * y^6 +
        32 * x^2 + 134 * x^2 * y + 266 * x^2 * y^2 + 303 * x^2 * y^3 + 212 * x^2 * y^4 + 89 * x^2 * y^5 + 20 * x^2 * y^6 +
        34 * x^3 + 147 * x^3 * y + 303 * x^3 * y^2 + 360 * x^3 * y^3 + 258 * x^3 * y^4 + 108 * x^3 * y^5 + 24 * x^3 * y^6 +
        23 * x^4 + 101 * x^4 * y + 212 * x^4 * y^2 + 258 * x^4 * y^3 + 191 * x^4 * y^4 + 82 * x^4 * y^5 + 19 * x^4 * y^6 +
        10 * x^5 + 43 * x^5 * y + 89 * x^5 * y^2 + 108 * x^5 * y^3 + 82 * x^5 * y^4 + 38 * x^5 * y^5 + 9 * x^5 * y^6 +
        3 * x^6 + 11 * x^6 * y + 20 * x^6 * y^2 + 24 * x^6 * y^3 + 19 * x^6 * y^4 + 9 * x^6 * y^5 + 3 * x^6 * y^6) := by ring
    _ = 0 := by rw [two_vanishes, zero_mul]

end Kourovka1917

/-!
# Kourovka 19.17 — the same relations control the induction

The exponents used to shorten a displacement are evaluated in characteristic
two. The final theorem is the induction principle on displacement vectors,
with the two hypotheses about close pairs and replacement left explicit.
-/

namespace Kourovka1917.Lattice

variable {R : Type*} [CommRing R] [CharP R 2]

def monomial (a b c d : R) (p : Site) : R :=
  a^p.a.toNat * b^p.b.toNat * c^p.c.toNat * d^p.d.toNat

theorem exponents_nonnegative : ∀ r ∈ relations, ∀ q ∈ r,
    0 ≤ q.a ∧ 0 ≤ q.b ∧ 0 ≤ q.c ∧ 0 ≤ q.d := by
  decide +kernel

theorem relations_vanish (x y : R) :
    let a := x * y
    let b := (x + 1) * (y + 1)
    let c := (x^2 + x + 1) * (y^2 + y + 1)
    let d := (x^3 + x + 1) * (y^3 + y + 1)
    ∀ r ∈ relations, (r.map (monomial a b c d)).sum = 0 := by
  intro a b c d r hr
  simp only [relations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · simpa [abc, monomial, a, b, c, d, ← add_assoc] using diagonal_abc x y
  · simpa [abd, monomial, a, b, c, d, ← add_assoc] using diagonal_abd x y
  · simpa [acd, monomial, a, b, c, d, ← add_assoc] using diagonal_acd x y
  · simpa [bcd, monomial, a, b, c, d, ← add_assoc] using diagonal_bcd x y

theorem displacement_induction (P : Site → Prop)
    (close : ∀ w, Near w → P w)
    (swap : ∀ w, P (rev w) → P w)
    (step : ∀ w, ∀ r ∈ relations, ∀ p ∈ r,
      (∀ q ∈ r, q ≠ p → P (delta w (delta q p))) → P w)
    (w : Site) : P w := by
  suffices ∀ n : ℕ, ∀ t, weight t = n → P t from this _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    by_cases near : Near t
    · exact close t near
    have aux (s : Site) (hs : weight s = weight t) (hi : improves s) : P s := by
      obtain ⟨r,hr,p,hp,better⟩ := hi
      apply step s r hr p hp
      intro q hq hn
      have hh := better q hq hn
      exact ih _ (show weight (delta s (delta q p)) < n by omega) _ rfl
    rcases distance_lemma t near with a|b
    · exact aux t rfl a
    · exact swap t (aux (rev t) (by simp [weight, penalty, rev]) b)

end Kourovka1917.Lattice

/-!
# The lattice, its shift words and the two uses of descent
-/

namespace Kourovka1917
open Kourovka1917.Lattice

namespace Lattice

def coords : Site ≃ ℤ × ℤ × ℤ × ℤ := Equiv.refl _

def A : Site := ⟨1,0,0,0⟩
def B : Site := ⟨0,1,0,0⟩
def C : Site := ⟨0,0,1,0⟩
def D : Site := ⟨0,0,0,1⟩

theorem near_finite : Set.Finite {w | Near w} := by
  let I := Set.Icc (-9 : ℤ) 9
  have hI : I.Finite := Set.finite_Icc _ _
  apply ((hI.prod (hI.prod (hI.prod hI))).image coords.symm).subset
  intro w hw
  refine ⟨coords w, ?_, rfl⟩
  change (w.a ∈ I ∧ w.b ∈ I ∧ w.c ∈ I ∧ w.d ∈ I)
  change Near w at hw
  simp only [I, Set.mem_Icc]
  unfold Near at hw
  omega

theorem pairs (P : Site → Site → Prop)
    (close : ∀ i j, Near (j - i) → P i j)
    (swap : ∀ i j, P j i → P i j)
    (step : ∀ j k, ∀ r ∈ relations, ∀ p ∈ r, (∀ q ∈ r, q ≠ p → P (k+q) j) → P (k+p) j)
    (i j : Site) : P i j := by
  suffices ∀ w : Site, ∀ i j, j-i = w → P i j from this _ i j rfl
  apply displacement_induction
  · rintro w hw i j rfl
    exact close _ _ hw
  · rintro w ih i j rfl
    exact swap _ _ (ih _ _ (show i-j = -(j-i) by abel))
  · rintro w r hr p hp ih i j rfl
    rw [← sub_add_cancel i p]
    apply step j _ r hr p hp
    intro q hq hn
    apply ih q hq hn
    change j - (i-p+q) = (j-i)-(q-p)
    abel

end Lattice

variable {G : Type*} [Group G]

/-- Right conjugation, used consistently for all three layers. -/
def twist (g : G) : G ≃* G := MulAut.conj g⁻¹

theorem tw (g x : G) : twist g x = g⁻¹*x*g := by simp [twist]

@[simp] theorem tw_one (x : G) : twist 1 x = x := by simp [tw]

theorem tw_mul (g h x : G) : twist (g*h) x = twist h (twist g x) := by
  simp only [tw]; group

theorem tw_swap {g h : G} (hc : Commute g h) (x : G) :
    twist g (twist h x) = twist h (twist g x) := by rw [← tw_mul, ← tw_mul, hc.eq]

theorem tw_fix {g x : G} : twist g x = x ↔ Commute x g := by
  rw [tw, mul_assoc, inv_mul_eq_iff_eq_mul]; rfl

theorem tw_map {H : Type*} [Group H] (f : G →* H) (g x : G) :
    f (twist g x) = twist (f g) (f x) := by simp [tw]

theorem tw_tw (g x y : G) :
    twist g (twist x y) = twist (twist g x) (twist g y) := by
  exact tw_map (twist g).toMonoidHom x y

theorem tw_comm {x y : G} (g : G) (h : Commute x y) :
    Commute (twist g x) (twist g y) := h.map (twist g)

theorem prod_mem {ι : Type*} (L : Subgroup G) (w : ι → G) (r : List ι)
    (h : ∀ x ∈ r, w x ∈ L) : (r.map w).prod ∈ L := by
  induction r with
  | nil => exact L.one_mem
  | cons x r ih =>
    rw [List.map_cons,List.prod_cons]
    exact L.mul_mem (h _ (by simp)) (ih fun t ht => h t (by simp [ht]))

theorem isolate {ι : Type*} (L : Subgroup G) (w : ι → G) (r : List ι) (hr : r.Nodup)
    (p : ι) (hp : p ∈ r) (he : (r.map w).prod = 1)
    (h : ∀ q ∈ r, q ≠ p → w q ∈ L) : w p ∈ L := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hp
  have hs := prod_mem L w s (by
    intro q hq
    apply h q (by simp [hq])
    rintro rfl
    exact (List.nodup_append.mp hr).2.2 q hq q (by simp) rfl)
  have ht := prod_mem L w t (by
    intro q hq
    apply h q (by simp [hq])
    rintro rfl
    exact (List.nodup_cons.mp (List.nodup_append.mp hr).2.1).1 hq)
  rw [List.map_append,List.prod_append,List.map_cons,List.prod_cons,
    mul_eq_one_iff_inv_eq] at he
  rw [show w p = (s.map w).prod⁻¹ * (t.map w).prod⁻¹ by rw [he]; group]
  exact L.mul_mem (L.inv_mem hs) (L.inv_mem ht)

theorem isolate_comm {ι : Type*} (w : ι → G) (r : List ι) (hr : r.Nodup)
    (p : ι) (hp : p ∈ r) (he : (r.map w).prod = 1)
    (g : G) (h : ∀ q ∈ r, q ≠ p → Commute g (w q)) : Commute g (w p) := by
  have ht := isolate (Subgroup.centralizer {g}) w r hr p hp he (by
    intro q hq hn
    rw [Subgroup.mem_centralizer_iff]
    rintro y rfl'
    rw [Set.mem_singleton_iff.mp rfl']
    exact (h q hq hn).eq)
  exact Subgroup.mem_centralizer_iff.mp ht g rfl

def shifts (a b c d : G) (i : Site) := a^i.a * b^i.b * c^i.c * d^i.d

structure Frame (a b c d : G) : Prop where
  ab : Commute a b
  ac : Commute a c
  ad : Commute a d
  bc : Commute b c
  bd : Commute b d
  cd : Commute c d

variable {a b c d : G}

theorem shifts_zero (a b c d : G) : shifts a b c d 0 = 1 := by
  change a^(0:ℤ) * b^(0:ℤ) * c^(0:ℤ) * d^(0:ℤ) = 1
  simp

theorem Frame.add (f : Frame a b c d) (i j : Site) :
    shifts a b c d (i+j) = shifts a b c d i * shifts a b c d j := by
  change a^(i.a+j.a) * b^(i.b+j.b) * c^(i.c+j.c) * d^(i.d+j.d) = _
  rw [zpow_add, zpow_add, zpow_add, zpow_add, (f.ab.zpow_zpow j.a i.b).mul_mul_mul_comm,
    ((f.ac.zpow_zpow j.a i.c).mul_left (f.bc.zpow_zpow j.b i.c)).mul_mul_mul_comm,
    (((f.ad.zpow_zpow j.a i.d).mul_left (f.bd.zpow_zpow j.b i.d)).mul_left
      (f.cd.zpow_zpow j.c i.d)).mul_mul_mul_comm]
  rfl

theorem Frame.comm (f : Frame a b c d) (i j : Site) :
    Commute (shifts a b c d i) (shifts a b c d j) := by
  show shifts a b c d i * shifts a b c d j = _
  rw [← f.add, ← f.add, add_comm]

theorem shifts_frame (a b c d : G) :
    shifts a b c d A = a ∧ shifts a b c d B = b ∧
      shifts a b c d C = c ∧ shifts a b c d D = d := by
  simp [shifts, A,B,C,D]

theorem shifts_map {H : Type*} [Group H] (f : G →* H) (a b c d : G) (i : Site) :
    f (shifts a b c d i) = shifts (f a) (f b) (f c) (f d) i := by simp [shifts]

end Kourovka1917

/-! # The sign subgroup is elementary abelian -/

namespace Kourovka1917
open Kourovka1917.Lattice

variable {G : Type*} [Group G]

/-- The shift rule is stated separately so it transports to all quotients. -/
structure Shifts (s : Site → G) : Prop where
  zero : s 0 = 1
  add : ∀ i j, s (i+j) = s i * s j

variable {s : Site → G} {u : Bool → G}

theorem Shifts.neg (h : Shifts s) (i : Site) : s (-i) = (s i)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← h.add, neg_add_cancel, h.zero]

theorem Shifts.comm (h : Shifts s) (i j : Site) : Commute (s i) (s j) := by
  change s i * s j = s j * s i
  rw [← h.add, ← h.add, add_comm]

def signAt (s : Site → G) (u : Bool → G) (e : Bool) (i : Site) := twist (s i) (u e)

def signs (s : Site → G) (u : Bool → G) : Subgroup G :=
  Subgroup.closure {g | ∃ e i, g = signAt s u e i}

structure SignRules (s : Site → G) (u : Bool → G) : Prop extends Shifts s where
  order : ∀ e, (u e)^2 = 1
  near : ∀ e f i, Near i → Commute (u e) (signAt s u f i)
  rel : ∀ e, ∀ r ∈ relations, (r.map (signAt s u e)).prod = 1
  linear : u false * signAt s u false A * signAt s u false B = 1

namespace SignRules

variable (h : SignRules s u)

theorem slide (hs : Shifts s) (e : Bool) (i j : Site) :
    twist (s j) (signAt s u e i) = signAt s u e (i+j) := by
  rw [signAt, ← tw_mul, ← hs.add]; rfl

theorem at_mem (e : Bool) (i : Site) : signAt s u e i ∈ signs s u :=
  Subgroup.subset_closure ⟨e,i,rfl⟩

include h

theorem gen_mem (e : Bool) : u e ∈ signs s u := by
  simpa only [signAt, h.zero, tw_one] using (at_mem (s:=s) (u:=u) e 0)

theorem translated (e : Bool) (k : Site) (r : List Site) (hr : r ∈ relations) :
    (r.map (fun q => signAt s u e (k+q))).prod = 1 := by
  have hh := congrArg (twist (s k)) (h.rel e r hr)
  simpa only [map_list_prod, List.map_map, Function.comp_def, slide h.toShifts,
    add_comm, map_one] using hh

theorem pair (e f : Bool) (i j : Site) : Commute (signAt s u e i) (signAt s u f j) := by
  suffices ∀ i j, ∀ e f, Commute (signAt s u e i) (signAt s u f j) from this _ _ e f
  apply pairs
  · intro i j hn e f
    have hh := tw_comm (s i) (h.near e f (j-i) hn)
    rw [slide h.toShifts, sub_add_cancel] at hh
    exact hh
  · intro i j ih e f
    exact (ih f e).symm
  · intro j k r hr p hp ih e f
    exact (isolate_comm (fun q => signAt s u e (k+q)) r (distinct r hr) p hp
      (h.translated e k r hr) (signAt s u f j) (fun q hq hn => (ih q hq hn e f).symm)).symm

theorem abelian : IsMulCommutative (signs s u) := by
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨e,i,rfl⟩ _ ⟨f,j,rfl⟩ _
  exact h.pair _ _ _ _

theorem commute {x y : G} (hx : x ∈ signs s u) (hy : y ∈ signs s u) : Commute x y := by
  let _ := h.abelian
  exact setLike_mul_comm hx hy

theorem square (x : G) (hx : x ∈ signs s u) : x ^ 2 = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨e,i,rfl⟩ := hx
    rw [signAt, ← map_pow, h.order, map_one]
  | one => exact one_pow _
  | mul x y hx hy ix iy => rw [(h.commute hx hy).mul_pow, ix, iy, one_mul]
  | inv x hx ix => rw [inv_pow, ix, inv_one]

theorem stable (i : Site) (x : G) (hx : x ∈ signs s u) : twist (s i) x ∈ signs s u := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨e,j,rfl⟩ := hx
    rw [slide h.toShifts]
    exact at_mem _ _
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
  | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix

end SignRules

end Kourovka1917

/-! # Evaluating the lattice relations on one or two coordinates -/

namespace Kourovka1917
open Kourovka1917.Lattice

/-- A shift action is determined by its four values. -/
theorem Shifts.unique {G : Type*} [Group G] {s : Site → G} (h : Shifts s) (n : Site) :
    s n = shifts (s A) (s B) (s C) (s D) n := by
  let f : Multiplicative Site →* G :=
    { toFun := fun x => s x.toAdd
      map_one' := h.zero
      map_mul' := fun i j => h.add i.toAdd j.toAdd }
  have hm (i : Site) (k : ℤ) : s (k • i) = (s i)^k :=
    map_zpow f (Multiplicative.ofAdd i) k
  have he : n.a • A + n.b • B + n.c • C + n.d • D = n := by
    apply coords.injective
    change n.a • ((1,0,0,0) : ℤ × ℤ × ℤ × ℤ) + n.b • (0,1,0,0) +
      n.c • (0,0,1,0) + n.d • (0,0,0,1) = (n.a,n.b,n.c,n.d)
    simp [Prod.smul_mk]
  calc
    _ = s (n.a • A + n.b • B + n.c • C + n.d • D) := congrArg s he.symm
    _ = _ := by simp only [h.add, hm, shifts]

theorem Frame.shifts {G : Type*} [Group G] {a b c d : G} (h : Frame a b c d) :
    Shifts (Kourovka1917.shifts a b c d) := ⟨shifts_zero _ _ _ _,h.add⟩

variable {R : Type*} [CommRing R]

structure Orbit (v : Site → R) : Prop where
  zero : v 0 = 1
  add : ∀ i j, v (i+j) = v i * v j
  b : v B = v A + 1
  c : v C = v A ^ 2 + v A + 1
  d : v D = v A ^ 3 + v A + 1

theorem orbit_exists (t : R) (a : IsUnit t) (b : IsUnit (t + 1))
    (c : IsUnit (t ^ 2 + t + 1)) (d : IsUnit (t ^ 3 + t + 1)) :
    ∃ v : Site → R, Orbit v ∧ v A = t := by
  let s := shifts a.unit b.unit c.unit d.unit
  have hf : Shifts s :=
    Frame.shifts ⟨Commute.all _ _,Commute.all _ _,Commute.all _ _,Commute.all _ _,
      Commute.all _ _,Commute.all _ _⟩
  obtain ⟨ha,hb,hc,hd⟩ := shifts_frame a.unit b.unit c.unit d.unit
  have hA : (s A : R) = t := by rw [show s A = a.unit from ha, a.unit_spec]
  refine ⟨fun i => s i, ⟨?_,?_,?_,?_,?_⟩, hA⟩
  · simp only [hf.zero, Units.val_one]
  · intro i j; rw [hf.add, Units.val_mul]
  · rw [hA, show s B = b.unit from hb, b.unit_spec]
  · rw [hA, show s C = c.unit from hc, c.unit_spec]
  · rw [hA, show s D = d.unit from hd, d.unit_spec]

theorem nonnegative_monomial {v : Site → R} (ho : v 0 = 1)
    (ha : ∀ i j, v (i+j) = v i * v j)
    (r : List Site) (hr : r ∈ relations) (p : Site) (hp : p ∈ r) :
    v p = monomial (v A) (v B) (v C) (v D) p := by
  have hm (i : Site) (n : ℕ) : v (n • i) = v i ^ n := by
    induction n with
    | zero => rw [zero_nsmul, ho, pow_zero]
    | succ n ih => rw [succ_nsmul, ha, ih, pow_succ]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := exponents_nonnegative r hr p hp
  simp only [Site.a,Site.b,Site.c,Site.d] at h₁ h₂ h₃ h₄
  have he : p.a.toNat • A + p.b.toNat • B + p.c.toNat • C + p.d.toNat • D = p := by
    apply coords.injective
    change p.a.toNat • ((1,0,0,0) : ℤ × ℤ × ℤ × ℤ) + p.b.toNat • (0,1,0,0) +
      p.c.toNat • (0,0,1,0) + p.d.toNat • (0,0,0,1) = (p.a,p.b,p.c,p.d)
    simp [Prod.smul_mk, h₁,h₂,h₃,h₄]
  calc
    _ = v (p.a.toNat • A + p.b.toNat • B + p.c.toNat • C + p.d.toNat • D) :=
      congrArg v he.symm
    _ = _ := by simp only [ha, hm, monomial]

theorem Orbit.diagonal {v w : Site → R} (hv : Orbit v) (hw : Orbit w) [CharP R 2]
    (r : List Site) (hr : r ∈ relations) : (r.map fun i => v i * w i).sum = 0 := by
  have h := nonnegative_monomial (v:=fun i => v i*w i)
    (by rw [hv.zero,hw.zero,one_mul]) (by intro i j; rw [hv.add, hw.add]; ring) r hr
  rw [List.map_congr_left h, hv.b, hv.c, hv.d, hw.b, hw.c, hw.d]
  exact relations_vanish (v A) (w A) r hr

theorem Orbit.relation {v : Site → R} (hv : Orbit v) (h2 : (2:R) = 0)
    (r : List Site) (hr : r ∈ relations) : (r.map v).sum = 0 := by
  rw [List.map_congr_left (nonnegative_monomial hv.zero hv.add r hr), hv.b, hv.c, hv.d]
  simp only [relations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · simp [abc, monomial]
    calc
      _ = (2:R) * (2 + 3 * v A ^ 1 + 2 * v A ^ 2) := by ring
      _ = 0 := by rw [h2,zero_mul]
  · simp [abd, monomial]
    calc
      _ = (2:R) * (2 + 4 * v A ^ 1 + 3 * v A ^ 2 + 2 * v A ^ 3) := by ring
      _ = 0 := by rw [h2,zero_mul]
  · simp [acd, monomial]
    calc
      _ = (2:R) * (3 + 6 * v A ^ 1 + 8 * v A ^ 2 + 10 * v A ^ 3 + 9 * v A ^ 4 + 4 * v A ^ 5 + 3 * v A ^ 6) := by ring
      _ = 0 := by rw [h2,zero_mul]
  · simp [bcd, monomial]
    calc
      _ = (2:R) * (7 + 20 * v A ^ 1 + 32 * v A ^ 2 + 34 * v A ^ 3 + 23 * v A ^ 4 + 10 * v A ^ 5 + 3 * v A ^ 6) := by ring
      _ = 0 := by rw [h2,zero_mul]

end Kourovka1917

/-!
# Finite systems of binary observations

Two observations are multiplied in the two-element field. Their
simultaneous translates satisfy precisely the four polynomial identities
used to prove commutation in the presented group.
-/

namespace Kourovka1917
open Kourovka1917.Lattice

abbrev Bit := ZMod 2
abbrev Trit := ZMod 3

structure Sample (Y : Type*) where
  move : Site → Equiv.Perm Y
  obs : Site → Y → Bit
  shifts : Shifts move
  slide : ∀ i j y, obs i (move j y) = obs (i+j) y
  separate : ∀ y y' : Y, y ≠ y' → ∃ i, obs i y ≠ obs i y'
  b : ∀ i y, obs (i+B) y = obs (i+A) y + obs i y
  c : ∀ i y, obs (i+C) y = obs (i+A+A) y + obs (i+A) y + obs i y
  d : ∀ i y, obs (i+D) y = obs (i+A+A+A) y + obs (i+A) y + obs i y
  quad : ∀ i j y, ∀ r ∈ relations,
    (r.map (fun n => obs (i+n) y * obs (j+n) y)).sum = 0

theorem Orbit.map {R S : Type*} [CommRing R] [CommRing S] {v : Site → R} (h : Orbit v)
    (f : R →+* S) : Orbit (fun i => f (v i)) where
  zero := by rw [h.zero,map_one]
  add i j := by rw [h.add,map_mul]
  b := by rw [h.b,map_add,map_one]
  c := by rw [h.c,map_add,map_add,map_pow,map_one]
  d := by rw [h.d,map_add,map_add,map_pow,map_one]

open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra Bit K]

theorem pair_relations {v : Site → K} (hv : Orbit v) (p q : K →ₗ[Bit] Bit)
    (r : List Site) (hr : r ∈ relations) : (r.map (fun n => p (v n) * q (v n))).sum = 0 := by
  let R := K ⊗[Bit] K
  let a : K →ₐ[Bit] R := Algebra.TensorProduct.includeLeft
  let b : K →ₐ[Bit] R := Algebra.TensorProduct.includeRight
  have he : (r.map (fun n => (v n) ⊗ₜ[Bit] (v n))).sum = 0 := by
    cases subsingleton_or_nontrivial R with
    | inl h => exact h.elim _ _
    | inr h =>
      have : CharP R 2 := by
        apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
        rw [← map_natCast (algebraMap Bit R), CharP.cast_eq_zero, map_zero]
      have hj := (hv.map a.toRingHom).diagonal (hv.map b.toRingHom) r hr
      have ee (x : K) : a.toRingHom x * b.toRingHom x = x ⊗ₜ[Bit] x := by
        change (x ⊗ₜ[Bit] (1:K)) * ((1:K) ⊗ₜ[Bit] x) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      simpa only [ee] using hj
  let m : K ⊗[Bit] K →ₗ[Bit] Bit :=
    (TensorProduct.lid Bit Bit).toLinearMap.comp (TensorProduct.map p q)
  have hd (x : K) : m (x ⊗ₜ[Bit] x) = p x * q x := by
    simp [m,smul_eq_mul]
  simpa only [map_list_sum,List.map_map,Function.comp_def,hd,map_zero] using congrArg m he

def times (v : Site → K) (hv : Orbit v) (i : Site) : Equiv.Perm K where
  toFun y := v i * y
  invFun y := v (-i) * y
  left_inv y := by dsimp only; rw [← mul_assoc,← hv.add,neg_add_cancel,hv.zero,one_mul]
  right_inv y := by dsimp only; rw [← mul_assoc,← hv.add,add_neg_cancel,hv.zero,one_mul]

def fromField (v : Site → K) (hv : Orbit v) (p : K →ₗ[Bit] Bit) (hp : p 1 = 1)
    (cover : ∀ x : K, x ≠ 0 → ∃ i, v i = x) : Sample K where
  move := times v hv
  obs i y := p (v i * y)
  shifts := by
    constructor
    · ext y; change v 0 * y = y; rw [hv.zero,one_mul]
    · intro i j; ext y; change v (i+j) * y = v i * (v j*y); rw [hv.add,mul_assoc]
  slide i j y := by change p (v i * (v j*y)) = _; rw [hv.add,mul_assoc]
  separate x y h := by
    obtain ⟨i,hi⟩ := cover (x-y)⁻¹ (inv_ne_zero (sub_ne_zero.mpr h))
    refine ⟨i,?_⟩
    intro he
    have heq : p (v i * (x-y)) = 0 := by rw [mul_sub,map_sub,he,sub_self]
    rw [hi,inv_mul_cancel₀ (sub_ne_zero.mpr h),hp] at heq
    exact one_ne_zero heq
  b i y := by rw [hv.add,hv.b,mul_add,mul_one,add_mul,map_add,hv.add]
  c i y := by
    rw [hv.add,hv.c,pow_two,mul_add,mul_add,mul_one,add_mul,add_mul,map_add,map_add,hv.add,
      hv.add,mul_assoc (v i) (v A) (v A)]
  d i y := by
    rw [hv.add,hv.d,pow_succ,pow_two,mul_add,mul_add,mul_one,add_mul,add_mul,map_add,map_add,
      hv.add,hv.add,hv.add,mul_assoc (v i) (v A) (v A),mul_assoc (v i) (_ * _) (v A)]
  quad i j y r hr := by
    let q (k : Site) := p.comp (LinearMap.mulLeft Bit (v k*y))
    have h (k n) : q k (v n) = p (v (k+n)*y) := by
      change p (v k*y*v n) = _
      rw [hv.add,mul_right_comm]
    simpa only [h] using pair_relations hv (q i) (q j) r hr

end Kourovka1917

/-!
# Kourovka 19.17 — separating the two slices

The factors a,c represent two components of one linear conjugate of beta.
The factors b,d represent those of another. An operator in the quadratic
group exchanges c and d while it fixes the other two elements.
-/

namespace Kourovka1917

variable {G : Type*} [Group G]

theorem slice_commute {a b c d : G}
    (ha : a ^ 3 = 1)
    (hac : Commute a c) (had : Commute a d)
    (hbc : Commute b c)
    (hp : Commute (a * c) (b * d))
    (σ : G ≃* G) (sa : σ a = a) (sb : σ b = b)
    (sc : σ c = d) (sd : σ d = c) :
    Commute a b ∧ Commute c d := by
  have h : a * b * (c * d) = b * a * (d * c) := by
    calc
      _ = a * c * (b * d) := by simp only [mul_assoc, ← hbc.left_comm]
      _ = b * d * (a * c) := hp.eq
      _ = _ := by simp only [mul_assoc, had.left_comm]
  have hs : a * b * (d * c) = b * a * (c * d) := by
    simpa only [map_mul, sa, sb, sc, sd] using congrArg σ h
  have hsq : Commute (a ^ 2) b := by
    apply (show (a ^ 2) * b = b * (a ^ 2) → Commute (a ^ 2) b from id)
    apply mul_right_cancel (b := c * d)
    calc
      _ = a * (a * b * (c * d)) := by simp only [pow_two, mul_assoc]
      _ = a * (b * a * (d * c)) := by rw [h]
      _ = a * b * (d * c) * a := by simp only [mul_assoc, (had.mul_right hac).eq]
      _ = b * a * (c * d) * a := by rw [hs]
      _ = _ := by rw [mul_assoc (b * a), ← (hac.mul_right had).eq]; simp only [pow_two, mul_assoc]
  have hpow : (a ^ 2)^2 = a := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, ha, one_mul]
  have hab : Commute a b := hpow ▸ hsq.pow_left 2
  rw [hab.eq] at h
  exact ⟨hab, mul_left_cancel h⟩

end Kourovka1917

/-! # Two complementary parts of a rotation -/

namespace Kourovka1917

variable {G : Type*} [Group G]

def left (b x : G) := (b * twist x b)⁻¹
def right (b x : G) := (b * (twist x b)⁻¹)⁻¹

structure Split (b x y q : G) : Prop where
  zero : twist q (left b x) = left b x
  one : twist q (right b x) = twist y (right b x)

variable {b x y q : G}

theorem left_map {H : Type*} [Group H] (f : G →* H) (b x : G) :
    f (left b x) = left (f b) (f x) := by simp only [left,map_inv,map_mul,tw_map]
theorem right_map {H : Type*} [Group H] (f : G →* H) (b x : G) :
    f (right b x) = right (f b) (f x) := by simp only [right,map_inv,map_mul,tw_map]

theorem Split.map (h : Split b x y q) {H : Type*} [Group H] (f : G →* H) :
    Split (f b) (f x) (f y) (f q) := by
  constructor
  · simpa only [tw_map,left_map] using congrArg f h.zero
  · simpa only [tw_map,right_map] using congrArg f h.one

theorem tw_square {x : G} (h : x^2 = 1) (b : G) : twist x (twist x b) = b := by
  rw [← tw_mul,← pow_two,h,tw_one]

theorem cube_inv {a : G} (h : a^3 = 1) : (a⁻¹)^3 = 1 := by rw [inv_pow,h,inv_one]

theorem cube_mul {a b : G} (ha : a^3 = 1) (hb : b^3 = 1) (hc : Commute a b) :
    (a*b)^3 = 1 := by rw [hc.mul_pow,ha,hb,one_mul]

theorem cube_tw (h : b^3 = 1) (x : G) : (twist x b)^3 = 1 := by rw [← map_pow,h,map_one]

theorem cube_pair (h : b^3 = 1) : b*b = b⁻¹ := by
  rw [← pow_two,← mul_eq_one_iff_eq_inv,← pow_succ,h]

structure Simple (b x : G) : Prop where
  cube : b^3 = 1
  square : x^2 = 1
  comm : Commute b (twist x b)

namespace Simple
variable (h : Simple b x)
include h

theorem both : Commute (left b x) (right b x) := by
  unfold left right
  exact ((Commute.refl b).mul_right h.comm.inv_right |>.mul_left
    (h.comm.symm.mul_right (Commute.refl _).inv_right)).inv_left.inv_right

theorem lcube : (left b x)^3 = 1 :=
  cube_inv (cube_mul h.cube (cube_tw h.cube x) h.comm)

theorem rcube : (right b x)^3 = 1 :=
  cube_inv (cube_mul h.cube (cube_inv (cube_tw h.cube x)) h.comm.inv_right)

theorem lr : left b x * right b x = b := by
  unfold left right
  rw [← mul_inv_rev, h.comm.inv_right.symm.mul_mul_mul_comm, inv_mul_cancel, mul_one, cube_pair h.cube,
    inv_inv]

theorem tl : twist x (left b x) = left b x := by
  rw [left,map_inv,map_mul,tw_square h.square,h.comm.eq]

theorem tr : twist x (right b x) = (right b x)⁻¹ := by
  rw [right,map_inv,map_mul,map_inv,tw_square h.square,mul_inv_rev,inv_inv,inv_inv]

theorem lr' : left b x * (right b x)⁻¹ = twist x b := by
  rw [← h.tr,← h.tl,← map_mul,h.lr]

end Simple

namespace Split

theorem prod (h : Split b x y q) (hx : Simple b x) :
    twist q b = left b x * twist y (right b x) := by
  rw [← h.one,← h.zero,← map_mul,hx.lr]

theorem mixed (h : Split b x y q) (hx : Simple b x) (hy : Simple b y)
    (hc : Commute q y) : Commute (twist x b) (twist y b) := by
  let a := left b x
  let c := right b x
  have ac : Commute a c := hx.both
  have ha : twist q a = a := h.zero
  have sc : twist q c = twist y c := h.one
  have sb : twist q (twist y a) = twist y a := by rw [tw_swap hc,ha]
  have sd : twist q (twist y c) = c := by rw [tw_swap hc,sc,tw_square hy.square]
  have ad := tw_comm q ac
  rw [ha,sc] at ad
  have bc := tw_comm q (tw_comm y ac)
  rw [sb,sd] at bc
  have lr : a*c = b := hx.lr
  have hp : Commute (a*c) (twist y a * twist y c) := by
    rw [← map_mul,lr]; exact hy.comm
  obtain ⟨ab,cd⟩ := slice_commute hx.lcube ac ad bc hp (twist q) ha sb sc sd
  have l : a*c⁻¹ = twist x b := hx.lr'
  rw [← l,← show twist y a * twist y c = twist y b by rw [← map_mul,lr]]
  exact (ab.mul_right ad).mul_left (bc.symm.mul_right cd).inv_left

/-- Recover (5) from the character expansion for the product of two forms. -/
theorem of_expansion (hy : Simple b y) (hxy : Commute x y) (hqy : Commute q y)
    (hb : twist q b = left b y * twist x (right b y)) : Split b y x q := by
  have ht : twist q (twist y b) = left b y * (twist x (right b y))⁻¹ := by
    rw [tw_swap hqy,hb,map_mul,hy.tl,tw_swap hxy.symm,hy.tr,map_inv]
  have he : Commute (left b y) (twist x (right b y)) := by
    have he' := tw_comm q hy.comm
    rw [hb,ht] at he'
    exact by
      let a := left b y
      let c := twist x (right b y)
      have hc : c^3 = 1 := cube_tw hy.rcube x
      have h1 := he'.inv_right
      have heq : (a*c) * (a*c⁻¹)⁻¹ = (a*c⁻¹)⁻¹ * (a*c) := h1.eq
      have eq : a*(c*c)*a⁻¹ = c*c := by
        calc
          _ = (a*c) * (a*c⁻¹)⁻¹ := by group
          _ = _ := heq.trans (by group)
      rw [cube_pair hc, mul_inv_eq_iff_eq_mul] at eq
      exact Commute.inv_right_iff.mp eq
  constructor
  · calc
      _ = (twist q b * twist q (twist y b))⁻¹ := by rw [left,map_inv,map_mul]
      _ = left b y := by
        rw [hb,ht,he.symm.mul_mul_mul_comm,mul_inv_cancel,mul_one,cube_pair hy.lcube,inv_inv]
  · calc
      _ = (twist q b * (twist q (twist y b))⁻¹)⁻¹ := by rw [right,map_inv,map_mul,map_inv]
      _ = twist x (right b y) := by
        rw [hb,ht,mul_inv_rev (left b y) (_⁻¹),inv_inv, he.symm.inv_right.eq, he.symm.inv_right.mul_mul_mul_comm,
          mul_inv_cancel,one_mul,cube_pair (cube_tw hy.rcube x),inv_inv]

theorem swap (h : Split b x y q) (hx : Simple b x) (hy : Simple b y)
    (hxy : Commute x y) (hqy : Commute q y) : Split b y x q := by
  have hm := h.mixed hx hy hqy
  have ea : left b x * twist y (right b x) = left b y * twist x (right b y) := by
    rw [left,right,left,right,map_inv,map_mul,map_inv,map_inv,map_mul,map_inv,tw_swap hxy,
      ← mul_inv_rev,← mul_inv_rev]
    have yz := (tw_comm y hx.comm).inv_right
    have xz := (tw_comm x hy.comm).inv_right
    rw [tw_swap hxy] at xz
    rw [yz.eq,xz.eq, mul_assoc, mul_assoc, hy.comm.symm.left_comm,hx.comm.symm.left_comm,hm.eq]
  exact of_expansion hy hxy hqy ((h.prod hx).trans ea)

end Split
end Kourovka1917

/-!
# Kourovka 19.17 — difference elements

Elements of the additive function group are written multiplicatively
inside an arbitrary ambient group. The two disjoint-support commutations
are assumptions in the second lemma. The third lemma gives the global
commutation needed to split over a partition.
-/

namespace Kourovka1917

variable {G : Type*} [Group G]

def diff (z f : G) : G := z⁻¹ * (f⁻¹ * z * f)

theorem difference_product (z f g : G) :
    diff z (f*g) = diff z g * (g⁻¹ * diff z f * g) := by
  unfold diff
  group

theorem disjoint_differences (z f g : G) (hfg : Commute f g)
    (h1 : Commute (diff z f) g) (h2 : Commute (diff z g) f) :
    diff z (f*g) = diff z f * diff z g ∧ Commute (diff z f) (diff z g) := by
  have h (x y : G) (hx : Commute (diff z x) y) : diff z (x*y) = diff z y * diff z x := by
    rw [difference_product, mul_assoc y⁻¹, hx.eq]
    group
  have he : diff z (f*g) = diff z f * diff z g := by rw [hfg.eq]; exact h g f h2
  exact ⟨he, he.symm.trans (h f g h1)⟩

theorem cyclic_differences {z b : G} (hb : b^3 = 1) (h : Commute z (b⁻¹*z*b)) :
    Commute (diff z b) (diff z b⁻¹) := by
  have hb2 : b*b = b⁻¹ := by
    apply mul_right_cancel (b := b)
    rw [inv_mul_cancel, ← hb, pow_succ, pow_two]
  have hbi : b⁻¹*b⁻¹ = b := by
    have he := congrArg (fun u : G => u⁻¹) hb2
    simpa only [mul_inv_rev, inv_inv] using he
  have hr : Commute (b*z*b⁻¹) z := by
    have e : b*(b⁻¹*z*b)*b⁻¹ = z := by group
    simpa only [e] using h.conj b
  have hs : Commute (b⁻¹*z*b) (b*z*b⁻¹) := by
    have e : b⁻¹*(b⁻¹*z*b)*b =
        (b⁻¹*b⁻¹)*z*(b*b) := by group
    have he := h.conj b⁻¹
    rw [inv_inv,e,hbi,hb2] at he
    exact he
  unfold diff
  rw [inv_inv]
  exact ((Commute.refl z⁻¹).mul_right hr.symm.inv_left).mul_left
    (h.symm.inv_right.mul_right hs)

end Kourovka1917

/-! # A permutation action and integral translations -/

namespace Kourovka1917

open SemidirectProduct
open Kourovka1917.Lattice
open Multiplicative

abbrev Zline := Multiplicative ℤ

def reorder (I : Type*) : Equiv.Perm I →* MulAut (I → Zline) where
  toFun σ :=
    { toFun := fun g i => g (σ⁻¹ i)
      invFun := fun g i => g (σ i)
      left_inv := by intro f; funext i; simp
      right_inv := by intro f; funext i; simp
      map_mul' := by intro x y; rfl }
  map_one' := by ext f i; rfl
  map_mul' := by intro σ τ; ext f i; rfl

abbrev Point (Y : Type*) := Y × Trit
abbrev Model (Y : Type*) := (Point Y → Zline) ⋊[reorder (Point Y)] Equiv.Perm (Point Y)

variable {Y : Type*}

def linPart : Equiv.Perm (Point Y) →* Model Y := inr
def trans : (Point Y → Zline) →* Model Y := inl

theorem trans_tw (g : Equiv.Perm (Point Y)) (z : Point Y → Zline) :
    twist (linPart g) (trans z) = trans (z ∘ g) := by
  rw [tw]
  change (inr g : Model Y)⁻¹ * inl z * inr g = inl (z ∘ g)
  rw [← map_inv,← inl_aut_inv]
  rfl

def flipBit (a : Bit) (i : Trit) := if a = 0 then i else -i

theorem flip_twice : ∀ (a : Bit) (i : Trit), flipBit a (flipBit a i) = i := by decide +kernel
theorem flip_sum : ∀ (a b : Bit) (i : Trit), flipBit (a+b) i = flipBit a (flipBit b i) := by
  decide +kernel
theorem flip_add : ∀ (a : Bit) (i j : Trit), flipBit a (i+j) = flipBit a i + flipBit a j := by
  decide +kernel

def reflection (q : Y → Bit) : Equiv.Perm (Point Y) where
  toFun x := (x.1,flipBit (q x.1) x.2)
  invFun x := (x.1,flipBit (q x.1) x.2)
  left_inv := by rintro ⟨y,i⟩; dsimp only; rw [flip_twice]
  right_inv := by rintro ⟨y,i⟩; dsimp only; rw [flip_twice]

def cycle (f : Y → Trit) : Equiv.Perm (Point Y) where
  toFun x := (x.1,x.2 + f x.1)
  invFun x := (x.1,x.2 - f x.1)
  left_inv := by rintro ⟨y,i⟩; simp
  right_inv := by rintro ⟨y,i⟩; simp

def reindex (σ : Equiv.Perm Y) : Equiv.Perm (Point Y) where
  toFun x := (σ x.1,x.2)
  invFun x := (σ⁻¹ x.1,x.2)
  left_inv := by rintro ⟨y,i⟩; simp
  right_inv := by rintro ⟨y,i⟩; simp

def sign (q : Y → Bit) : Model Y := linPart (reflection q)
def turn (f : Y → Trit) : Model Y := linPart (cycle f)
def moveBy (σ : Equiv.Perm Y) : Model Y := linPart (reindex σ)

theorem sign_zero : sign (0 : Y → Bit) = 1 := by
  have h : reflection (0 : Y → Bit) = 1 := by
    apply Equiv.Perm.ext; rintro ⟨y,i⟩; change (y,flipBit 0 i) = (y,i); simp [flipBit]
  rw [sign,h,map_one]

theorem sign_add (f g : Y → Bit) : sign (f+g) = sign f * sign g := by
  unfold sign
  rw [← map_mul]
  apply congrArg linPart
  apply Equiv.Perm.ext; rintro ⟨y,i⟩
  change (y,flipBit (f y + g y) i) = (y,flipBit (f y) (flipBit (g y) i))
  rw [flip_sum]

theorem turn_zero : turn (0 : Y → Trit) = 1 := by
  have h : cycle (0 : Y → Trit) = 1 := by
    apply Equiv.Perm.ext; rintro ⟨y,i⟩; change (y,i+0) = (y,i); rw [add_zero]
  rw [turn,h,map_one]

theorem turn_add (f g : Y → Trit) : turn (f+g) = turn f * turn g := by
  unfold turn
  rw [← map_mul]
  apply congrArg linPart
  apply Equiv.Perm.ext; rintro ⟨y,i⟩
  change (y,i+(f y+g y)) = (y,i+g y+f y)
  rw [add_comm (f y),add_assoc]

theorem turn_neg (f : Y → Trit) : turn (-f) = (turn f)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv,← turn_add,neg_add_cancel,turn_zero]

theorem turn_comm (f g : Y → Trit) : Commute (turn f) (turn g) := by
  change turn f * turn g = turn g * turn f
  rw [← turn_add,← turn_add,add_comm]

theorem sign_comm (f g : Y → Bit) : Commute (sign f) (sign g) := by
  change sign f * sign g = sign g * sign f
  rw [← sign_add,← sign_add,add_comm]

theorem turn_tw (q : Y → Bit) (f : Y → Trit) :
    twist (sign q) (turn f) = turn (fun y => flipBit (q y) (f y)) := by
  unfold sign turn
  rw [← tw_map,tw]
  apply congrArg linPart
  apply Equiv.Perm.ext; rintro ⟨y,i⟩
  change (y,flipBit (q y) (flipBit (q y) i + f y)) = (y,i+flipBit (q y) (f y))
  rw [flip_add,flip_twice]

theorem move_shifts (d : Sample Y) : Shifts (fun i => moveBy (d.move i)) := by
  constructor
  · rw [d.shifts.zero,moveBy,show reindex (1:Equiv.Perm Y) = 1 by rfl,map_one]
  · intro i j; rw [d.shifts.add,moveBy,moveBy,moveBy,← map_mul]; rfl

theorem sign_move (σ : Equiv.Perm Y) (q : Y → Bit) :
    twist (moveBy σ) (sign q) = sign (fun y => q (σ y)) := by
  unfold sign moveBy
  rw [← tw_map,tw]
  apply congrArg linPart
  apply Equiv.Perm.ext; rintro ⟨y,i⟩
  change (σ⁻¹ (σ y),flipBit (q (σ y)) i) = (y,flipBit (q (σ y)) i)
  simp

theorem turn_move (σ : Equiv.Perm Y) (f : Y → Trit) :
    twist (moveBy σ) (turn f) = turn (fun y => f (σ y)) := by
  unfold turn moveBy
  rw [← tw_map,tw]
  apply congrArg linPart
  apply Equiv.Perm.ext; rintro ⟨y,i⟩
  change (σ⁻¹ (σ y),i + f (σ y)) = (y,i + f (σ y))
  simp

def mask (a : Bit) (q : Y → Bit) (f : Y → Trit) (y : Y) := if q y = a then f y else 0

theorem left_turn (f : Y → Trit) (q : Y → Bit) : left (turn f) (sign q) = turn (mask 0 q f) := by
  rw [left,turn_tw,← turn_add,← turn_neg]
  congr 1; funext y
  exact (show ∀ (a : Bit) (i : Trit), -(i+flipBit a i) = if a = 0 then i else 0 by
    decide +kernel) (q y) (f y)

theorem right_turn (f : Y → Trit) (q : Y → Bit) : right (turn f) (sign q) = turn (mask 1 q f) := by
  rw [right,turn_tw,← turn_neg,← turn_add,← turn_neg]
  congr 1; funext y
  exact (show ∀ (a : Bit) (i : Trit), -(i + -flipBit a i) = if a = 1 then i else 0 by
    decide +kernel) (q y) (f y)

end Kourovka1917

/-!
# Quadratic operations in the group given by the finite relators

The two components represent 1 and x, with y the conjugate root. We
only need a map out of this algebra, so no presentation of the full
kernel of the tensor product is needed.
-/

namespace Kourovka1917
open Kourovka1917.Lattice
open QuadraticAlgebra

variable {R : Type*} [CommRing R]

theorem twice (h : (2:R) = 0) (x : R) : x+x = 0 := by rw [← two_mul,h,zero_mul]

theorem minus (h : (2:R) = 0) (x : R) : -x = x := neg_eq_of_add_eq_zero_left (twice h x)

theorem quadOrbit {v : Site → R} (hz : v 0 = 1) (ha : ∀ i j, v (i+j) = v i * v j)
    (h2 : (2:R) = 0) (hc : (abc.map v).sum = 0) (hd : (abd.map v).sum = 0) :
    let Q := QuadraticAlgebra R (v A) (1 + v A + v B)
    ∃ t : Site → Q, Orbit t ∧ t A = omega ∧
      ∀ n, t n * star (t n) = algebraMap R Q (v n) := by
  intro Q
  let x : Q := omega
  let c : R →+* Q := algebraMap R Q
  have hc' : v C = 1 + v B + v A + v B^2 + v A*v B + v A^2 := by
    rw [List.map_congr_left (nonnegative_monomial hz ha abc (by decide))] at hc
    simp [abc, monomial] at hc
    rw [← minus h2 (v C), neg_eq_iff_add_eq_zero]
    linear_combination hc
  have hd' : v D = 1 + v A + v B^2 + v A*v B + v B^3 + v A^2*v B + v A^3 := by
    rw [List.map_congr_left (nonnegative_monomial hz ha abd (by decide))] at hd
    simp [abd, monomial] at hd
    rw [← minus h2 (v D), neg_eq_iff_add_eq_zero]
    linear_combination hd
  have na : x * star x = c (v A) := by
    ext <;> simp [c,x,Q, minus h2, twice h2]
  have nb : (x+1) * star (x+1) = c (v B) := by
    ext <;> simp [c,x,Q, minus h2]
    · linear_combination (1+v A) * h2
    · linear_combination (2+v A+v B) * h2
  have hq : (2:Q) = 0 := by simpa only [map_ofNat,map_zero] using congrArg c h2
  have nc : (x^2+x+1) * star (x^2+x+1) = c (v C) := by
    cases subsingleton_or_nontrivial Q with
    | inl h => exact h.elim _ _
    | inr h =>
      have : CharP Q 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using hq)
      have hh := diagonal_abc x (star x)
      dsimp only at hh
      rw [hc', map_add, map_add, map_add, map_add, map_add, map_one, map_mul, map_pow, map_pow,
        ← na, ← nb, ← minus hq (_ * star _), neg_eq_iff_add_eq_zero]
      rw [star_add,star_add,star_pow,star_one,star_add,star_one]
      linear_combination hh
  have nd : (x^3+x+1) * star (x^3+x+1) = c (v D) := by
    cases subsingleton_or_nontrivial Q with
    | inl h => exact h.elim _ _
    | inr h =>
      have : CharP Q 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using hq)
      have hh := diagonal_abd x (star x)
      dsimp only at hh
      rw [hd']
      simp only [map_add,map_one,map_mul,map_pow,← na,← nb]
      rw [← minus hq (_ * star _), neg_eq_iff_add_eq_zero]
      rw [star_add,star_add,star_pow,star_one,star_add,star_one]
      linear_combination hh
  have hu (i : Site) : IsUnit (c (v i)) :=
    .of_mul_eq_one _ (by rw [← map_mul, ← ha i (-i), add_neg_cancel, hz, map_one])
  have u (i : Site) (w : Q) (hw : w * star w = c (v i)) : IsUnit w :=
    (IsUnit.mul_iff.mp (hw.symm ▸ hu i : IsUnit (w * star w))).1
  obtain ⟨t,ht,htx⟩ := orbit_exists x (u A _ na) (u B _ nb) (u C _ nc) (u D _ nd)
  refine ⟨t,ht,htx,?_⟩
  let v₁ : Site → Q := fun i => t i * star (t i)
  let v₂ : Site → Q := fun i => c (v i)
  have h₁ : v₁ 0 = 1 := by unfold v₁; rw [ht.zero, star_one, one_mul]
  have h₂ : v₂ 0 = 1 := by simp [v₂,hz]
  have m₁ (i j) : v₁ (i+j) = v₁ i * v₁ j := by unfold v₁; rw [ht.add,star_mul]; ring
  have m₂ (i j) : v₂ (i+j) = v₂ i * v₂ j := by simp [v₂,ha]
  have lift (w : Site → Q) (z : w 0 = 1) (m : ∀ i j, w (i+j) = w i*w j) :
      ∃ f : Site → Qˣ, Shifts f ∧ ∀ i, (f i : Q) = w i := by
    let f (i : Site) : Qˣ := ⟨w i,w (-i),by rw [← m,add_neg_cancel,z],by rw [← m,neg_add_cancel,z]⟩
    exact ⟨f,⟨Units.ext z,fun i j => Units.ext (m i j)⟩,fun _ => rfl⟩
  obtain ⟨f,hf,ef⟩ := lift v₁ h₁ m₁
  obtain ⟨g,hg,eg⟩ := lift v₂ h₂ m₂
  have he (i : Site) (h : v₁ i = v₂ i) : f i = g i := Units.ext ((ef i).trans (h.trans (eg i).symm))
  have ea := he A (by simpa only [v₁,v₂,htx] using na)
  have eb := he B (by simpa only [v₁,v₂,ht.b,htx] using nb)
  have ec := he C (by simpa only [v₁,v₂,ht.c,htx] using nc)
  have ed := he D (by simpa only [v₁,v₂,ht.d,htx] using nd)
  intro n
  change v₁ n = v₂ n
  rw [← ef, ← eg, hf.unique n, hg.unique n, ea,eb,ec,ed]

end Kourovka1917

/-! # Recovering the off-diagonal sign changes from two generators -/

namespace Kourovka1917
open Kourovka1917.Lattice
open QuadraticAlgebra

variable {G : Type*} [Group G]

/-- These rules determine all entries of a table, in any group. -/
structure Table (s : Site → G) (u : Bool → G) (k : Site → Site → G) : Prop where
  first : k 0 0 = u false
  second : k A 0 = u true
  sym : ∀ i j, k i j = k j i
  shift : ∀ i j g, k (i+g) (j+g) = twist (s g) (k i j)
  b : ∀ i j, k (i+B) j = k (i+A) j * k i j
  c : ∀ i j, k (i+C) j = k (i+A+A) j * k (i+A) j * k i j
  d : ∀ i j, k (i+D) j = k (i+A+A+A) j * k (i+A) j * k i j

structure ProductRules (s : Site → G) (u : Bool → G) (k : Site → Site → G) : Prop
    extends Table s u k where
  mem : ∀ i j, k i j ∈ signs s u
  column : ∀ j g, ∀ r ∈ relations, (r.map (fun i => k (g+i) j)).prod = 1

theorem Table.diag {s : Site → G} {u : Bool → G} {k : Site → Site → G}
    (ht : Table s u k) (i : Site) : k i i = signAt s u false i := by
  simpa only [zero_add,ht.first,signAt] using ht.shift 0 0 i

theorem Table.map {s : Site → G} {u : Bool → G} {k : Site → Site → G}
    (ht : Table s u k) {H : Type*} [Group H] (f : G →* H) :
    Table (fun i => f (s i)) (fun b => f (u b)) (fun i j => f (k i j)) where
  first := congrArg f ht.first
  second := congrArg f ht.second
  sym i j := congrArg f (ht.sym i j)
  shift i j g := by rw [ht.shift,tw_map]
  b i j := by rw [ht.b,map_mul]
  c i j := by rw [ht.c,map_mul,map_mul]
  d i j := by rw [ht.d,map_mul,map_mul]

theorem product_construction {R M : Type*} [CommRing R] [AddCommGroup M]
    (v : Site → R) (φ : R →+* AddMonoid.End M) (b : Bool → M)
    (hz : v 0 = 1) (ha : ∀ i j, v (i+j) = v i * v j) (h2 : (2:R) = 0)
    (hc : (abc.map v).sum = 0) (hd : (abd.map v).sum = 0)
    (hl : φ (1 + v A + v B) (b false) = 0)
    (s : Site → G) (u : Bool → G) (f : M → G)
    (f0 : f 0 = 1) (fadd : ∀ i j, f (i+j) = f i * f j)
    (fb : ∀ i, f (b i) = u i) (fm : ∀ x, f x ∈ signs s u)
    (fa : ∀ i x, f (φ (v i) x) = twist (s i) (f x)) :
    ∃ k, ProductRules s u k := by
  obtain ⟨t,ht,hx,hts⟩ := quadOrbit hz ha h2 hc hd
  let Q := QuadraticAlgebra R (v A) (1+v A+v B)
  let e : Q →+ M :=
    { toFun := fun z => φ z.re (b false) + φ z.im (b true)
      map_zero' := by simp
      map_add' := by intro x y; simp [Q,add_add_add_comm]; rfl }
  have es (z : Q) : e (star z) = e z := by
    have h : φ ((1+v A+v B)*z.im) (b false) = 0 := by
      rw [mul_comm,map_mul]
      change φ z.im (φ _ _) = _
      rw [hl,map_zero]
    change φ (star z).re (b false) + φ (star z).im (b true) = _
    rw [re_star,im_star,map_add,minus h2]
    change φ z.re (b false) + φ ((1+v A+v B)*z.im) (b false) + φ z.im (b true) = _
    rw [h, add_zero]; rfl
  have ec (r : R) (z : Q) : e (algebraMap R Q r * z) = φ r (e z) := by
    change φ (_ * z : Q).re (b false) + φ (_ * z : Q).im (b true) = φ r (_ + _)
    simp only [Q,re_mul,im_mul,algebraMap_re,algebraMap_im,zero_mul,mul_zero,add_zero,map_mul,map_add]
    rfl
  let m := fun z => f (e z)
  have mo : m 0 = 1 := by simp [m, f0]
  have ma (x y : Q) : m (x+y) = m x * m y := by simp only [m,map_add,fadd]
  have hq : (2:Q) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap R Q) h2
  refine ⟨fun i j => m (t i * star (t j)), ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · rw [ht.zero,star_one,one_mul]
    change f (φ (1:Q).re (b false) + φ (1:Q).im (b true)) = _
    simp [re_one,im_one,fb]
  · rw [ht.zero,star_one,mul_one,hx]
    change f (φ (omega:Q).re (b false) + φ (omega:Q).im (b true)) = _
    simp [fb]
  · intro i j
    unfold m
    rw [← es (t i * _),star_mul,star_star]
  · intro i j g
    unfold m
    rw [ht.add,ht.add,star_mul,show t i * t g * (star (t g) * star (t j)) =
      t g * star (t g) * (t i * star (t j)) by ring,hts,ec,fa]
  · intro i j
    rw [ht.add,ht.b,ht.add,mul_add,mul_one,add_mul,ma]
  · intro i j
    rw [ht.add,ht.c,pow_two,mul_add,mul_add,mul_one,add_mul,add_mul,ma,ma,ht.add,ht.add,
      mul_assoc (t i) (t A) (t A)]
  · intro i j
    rw [ht.add,ht.d,pow_succ,pow_two,mul_add,mul_add,mul_one,add_mul,add_mul,ma,ma,
      ht.add,ht.add,ht.add,mul_assoc (t i) (t A) (t A), mul_assoc (t i) (_ * _) (t A)]
  · exact fun _ _ => fm _
  · intro j g r hr
    have aux (l : List Site) :
        (l.map (fun i => m (t (g+i) * star (t j)))).prod =
          m (t g * (l.map t).sum * star (t j)) := by
      induction l with
      | nil => simp [mo]
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, mul_add,
          add_mul, ma, ht.add]
    rw [aux, ht.relation hq r hr, mul_zero, zero_mul, mo]

end Kourovka1917

/-! # The two-coordinate elements in the group itself -/

namespace Kourovka1917
open Kourovka1917.Lattice

variable {G : Type*} [Group G] {s : Site → G} {u : Bool → G}

theorem SignRules.products (h : SignRules s u) : ∃ k, ProductRules s u k := by
  let _ := h.abelian
  let _ : CommGroup (signs s u) := { (inferInstance : Group (signs s u)) with mul_comm := mul_comm' }
  let M := Additive (signs s u)
  let f (x : M) : G := (x.toMul : G)
  have fi : Function.Injective f := fun x y hx => congrArg Additive.ofMul (Subtype.ext hx)
  have f0 : f 0 = 1 := rfl
  have fadd (x y : M) : f (x+y) = f x * f y := rfl
  let T (i : Site) : AddMonoid.End M :=
    { toFun := fun x => Additive.ofMul ⟨twist (s i) (f x), h.stable i _ (x.toMul.property)⟩
      map_zero' := fi (map_one (twist (s i)))
      map_add' := fun x y => fi (map_mul (twist (s i)) (f x) (f y)) }
  have ap (i : Site) (x : M) : f (T i x) = twist (s i) (f x) := rfl
  have hz : T 0 = 1 := by
    apply AddMonoidHom.ext
    intro x
    apply fi
    exact (ap _ x).trans (by rw [h.zero,tw_one]; rfl)
  have ha (i j : Site) : T (i+j) = T i * T j := by
    apply AddMonoidHom.ext
    intro x
    apply fi
    change f (T (i+j) x) = f (T i (T j x))
    rw [ap,ap,ap,add_comm,h.add,tw_mul]
  let R := Subring.closure (Set.range T)
  have hc : IsMulCommutative R := by
    apply Subring.isMulCommutative_closure
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    change T i * T j = T j * T i
    rw [← ha,← ha,add_comm]
  let _ : CommRing R := { (inferInstance : Ring R) with mul_comm := mul_comm' }
  let v (i : Site) : R := ⟨T i,Subring.subset_closure (Set.mem_range_self _)⟩
  let b (e : Bool) : M := Additive.ofMul ⟨u e,h.gen_mem e⟩
  have hv (i j) : v (i+j) = v i * v j := Subtype.ext (ha i j)
  have hrel (r : List Site) (hr : r ∈ relations) : (r.map v).sum = 0 := by
    apply R.subtype_injective
    rw [map_list_sum,List.map_map,map_zero]
    let o : AddMonoid.End M := (r.map T).sum
    have rep (x : M) (l : List Site) :
        f ((l.map T).sum x) = (l.map fun i => twist (s i) (f x)).prod := by
      induction l with
      | nil => exact f0
      | cons i l ih =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.prod_cons]
        change f (T i x + (l.map T).sum x) = _
        rw [fadd,ap,ih]
    have vanish (x : G) (hx : x ∈ signs s u) :
        o (Additive.ofMul (⟨x,hx⟩ : signs s u)) = 0 := by
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨e,j,rfl⟩ := hx
        apply fi
        rw [f0]
        refine (rep _ _).trans ?_
        change (r.map fun i => twist (s i) (signAt s u e j)).prod = 1
        simpa only [slide h.toShifts] using h.translated e j r hr
      | one => exact map_zero o
      | mul x y hx hy ix iy =>
        change o (Additive.ofMul (⟨x,hx⟩ : signs s u) + Additive.ofMul (⟨y,hy⟩ : signs s u)) = 0
        rw [map_add,ix,iy,zero_add]
      | inv x hx ix =>
        change o (-Additive.ofMul (⟨x,hx⟩ : signs s u)) = 0
        rw [map_neg,ix,neg_zero]
    exact AddMonoidHom.ext fun x => vanish (f x) x.toMul.property
  have h2 : (2 : R) = 0 := by
    rw [← one_add_one_eq_two]
    apply R.subtype_injective
    rw [map_add,map_one,map_zero]
    apply AddMonoidHom.ext
    intro x
    apply fi
    change f (x+x) = f 0
    rw [fadd,← pow_two,h.square _ x.toMul.property,f0]
  have hl : R.subtype (1 + v A + v B) (b false) = 0 := by
    apply fi
    rw [map_add,map_add,map_one]
    change f (b false + T A (b false) + T B (b false)) = f 0
    rw [fadd,fadd,ap,ap,f0]
    exact h.linear
  exact product_construction v R.subtype b (Subtype.ext hz) hv h2
    (hrel _ (by decide)) (hrel _ (by decide)) hl s u f f0 fadd (fun _ => rfl)
    (fun x => x.toMul.property) ap

end Kourovka1917

/-! # Uniqueness of the two-coordinate words, also after applying a homomorphism -/

namespace Kourovka1917
open Kourovka1917.Lattice

theorem site_induction (P : Site → Prop) (z : P 0) (neg : ∀ i, P i → P (-i))
    (a : ∀ i, P i → P (i+A)) (b : ∀ i, P i → P (i+B))
    (c : ∀ i, P i → P (i+C)) (d : ∀ i, P i → P (i+D)) (n : Site) : P n := by
  have act {i j : Site} (s : ∀ k, P k → P (k+j)) (h : P i) (m : ℤ) : P (i + m • j) := by
    induction m using Int.induction_on with
    | zero => simpa using h
    | succ m ih => rw [add_smul, one_smul, ← add_assoc]; exact s _ ih
    | pred m ih =>
      rw [sub_smul, one_smul, ← add_sub_assoc, show i + _ • j - j = -(-(i+(-(m:ℤ)) • j)+j) by abel]
      exact neg _ (s _ (neg _ ih))
  have he : 0 + n.a • A + n.b • B + n.c • C + n.d • D = n := by
    rw [zero_add]
    apply coords.injective
    change n.a • ((1,0,0,0) : ℤ × ℤ × ℤ × ℤ) + n.b • (0,1,0,0) +
      n.c • (0,0,1,0) + n.d • (0,0,0,1) = (n.a,n.b,n.c,n.d)
    simp [Prod.smul_mk]
  exact he ▸ act d (act c (act b (act a z n.a) n.b) n.c) n.d

variable {G : Type*} [Group G] {s : Site → G} {u : Bool → G} {k l : Site → Site → G}

theorem Table.side (h : Table s u k) (i j : Site) :
    k i j = twist (s j) (k (i-j) 0) := by
  simpa only [sub_add_cancel,zero_add] using h.shift (i-j) 0 j

theorem Table.line (h : Table s u k) (i : Site) :
    twist (s B) (k i 0) =
      twist (s A) (k i 0) * k (i+A) 0 * (twist (s A) (k (i-A) 0) * k i 0) := by
  have r (x : Site) : k x B = k x A * k x 0 := by
    rw [h.sym x B, ← zero_add B, h.b, zero_add, h.sym A x, h.sym 0 x]
  have q (g) : k (i+g) g = twist (s g) (k i 0) := by simpa only [zero_add] using h.shift i 0 g
  rw [← q, h.b, r, r, q, h.side i A]

theorem Table.unique (h : Table s u k) (g : Table s u l) : k = l := by
  let P (i : Site) := k i 0 = l i 0
  have opp (i) (hi : P i) : P (-i) := by
    unfold P at *
    rw [h.sym,g.sym,h.side 0 (-i),g.side 0 (-i),zero_sub,neg_neg,hi]
  have next (i) (hi : P i) (hj : P (i-A)) : P (i+A) := by
    unfold P at *
    have hv := h.line i
    rw [hi,hj,g.line] at hv
    exact (mul_left_cancel (mul_right_cancel hv)).symm
  have back (i) (hi : P i) (hj : P (i+A)) : P (i-A) := by
    have hh := next (-i) (opp _ hi) (by rw [show -i-A = -(i+A) by abel]; exact opp _ hj)
    rw [show i-A = -(-i+A) by abel]
    exact opp _ hh
  let W (i : Site) := P i ∧ P (i+A)
  have wa (i) (hi : W i) : W (i+A) :=
    ⟨hi.2,next _ hi.2 (by rw [add_sub_cancel_right]; exact hi.1)⟩
  have all (i) : W i := by
    apply site_induction W _ _ wa _ _ _ i
    · unfold W P; rw [zero_add,h.first,g.first,h.second,g.second]; exact ⟨rfl,rfl⟩
    · intro j hj
      refine ⟨opp _ hj.1,?_⟩
      rw [show -j + A = -(j-A) by abel]
      exact opp _ (back _ hj.1 hj.2)
    · intro j hj
      have r (x) (hx : W x) : P (x+B) := by
        unfold W P at hx; unfold P; rw [h.b,g.b,hx.2,hx.1]
      exact ⟨r _ hj, by rw [add_right_comm]; exact r _ (wa _ hj)⟩
    · intro j hj
      have r (x) (hx : W x) : P (x+C) := by
        have hy := (wa _ hx).2
        unfold W P at hx; unfold P at hy ⊢; rw [h.c,g.c,hy,hx.2,hx.1]
      exact ⟨r _ hj, by rw [add_right_comm]; exact r _ (wa _ hj)⟩
    · intro j hj
      have r (x) (hx : W x) : P (x+D) := by
        have hy := (wa _ (wa _ hx)).2
        unfold W P at hx; unfold P at hy ⊢; rw [h.d,g.d,hy,hx.2,hx.1]
      exact ⟨r _ hj, by rw [add_right_comm]; exact r _ (wa _ hj)⟩
  funext i j
  rw [h.side i j,g.side i j,(all _).1]

end Kourovka1917

/-! # From the nearby pairs to every pair -/

namespace Kourovka1917
open Kourovka1917.Lattice

variable {G : Type*} [Group G]

/-- The two slice equations used from the diagram of a pair. -/
structure Lamps (s : Site → G) (u : Bool → G) (k : Site → Site → G) (beta : G) : Prop
    extends SignRules s u, ProductRules s u k where
  cube : beta^3 = 1
  fixed : ∀ i, twist (s i) beta = beta
  single : Commute beta (twist (k 0 0) beta)
  nearSplit : ∀ i, Near i → Split beta (k 0 0) (k i i) (k 0 i)

variable {s : Site → G} {u : Bool → G} {k : Site → Site → G} {b : G}

theorem self_inv {x : G} (h : x^2 = 1) : x⁻¹ = x := by
  rw [← mul_eq_one_iff_inv_eq,← pow_two,h]

theorem agree_sign {x y a : G} (hy : y^2=1) :
    twist x a = twist y a ↔ Commute a (x*y) := by
  rw [← tw_fix,tw_mul]
  constructor
  · intro h; rw [h,tw_square hy]
  · intro h; exact (tw_square hy (twist x a)).symm.trans (congrArg (twist y) h)

theorem SignRules.paired (h : SignRules s u) (x y : Site → G)
    (hx : ∀ i, x i ∈ signs s u) (hy : ∀ i, y i ∈ signs s u) (r : List Site) :
    (r.map fun i => x i * y i).prod = (r.map x).prod * (r.map y).prod := by
  induction r with
  | nil => simp
  | cons i r ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    exact (h.commute (hy i) (prod_mem _ _ r (fun j _ => hx j))).mul_mul_mul_comm _ _

namespace Lamps

variable (h : Lamps s u k b)
include h

theorem simple (i : Site) : Simple b (k i i) := by
  refine ⟨h.cube,h.square _ (h.mem _ _),?_⟩
  have he := tw_comm (s i) h.single
  rw [tw_tw, h.fixed,← h.shift, zero_add] at he
  exact he

theorem nearby (i j : Site) (hn : Near (j-i)) : Split b (k i i) (k j j) (k i j) := by
  have he := (h.nearSplit (j-i) hn).map (twist (s i)).toMonoidHom
  change Split (twist (s i) b) (twist (s i) (k 0 0)) (twist (s i) (k (j-i) (j-i)))
    (twist (s i) (k 0 (j-i))) at he
  rw [h.fixed,← h.shift,← h.shift,← h.shift,zero_add,sub_add_cancel] at he
  exact he

theorem global (i j : Site) : Split b (k i i) (k j j) (k i j) := by
  suffices ∀ i j, Split b (k j j) (k i i) (k i j) by rw [h.sym i j]; exact this j i
  apply pairs
  · intro a c hn
    apply (h.nearby a c hn).swap (h.simple _) (h.simple _)
      (h.commute (h.mem _ _) (h.mem _ _)) (h.commute (h.mem _ _) (h.mem _ _))
  · intro a c ih
    rw [h.sym a c]
    exact ih.swap (h.simple _) (h.simple _) (h.commute (h.mem _ _) (h.mem _ _))
      (h.commute (h.mem _ _) (h.mem _ _))
  · intro j g r hr p hp ih
    let x (q : Site) := k (g+q) j
    let y (q : Site) := k (g+q) (g+q)
    have xx : (r.map x).prod = 1 := h.toProductRules.column j g r hr
    have yy : (r.map y).prod = 1 := by
      simpa only [y,h.diag] using h.translated false g r hr
    have xy : (r.map fun i => x i * y i).prod = 1 := by
      rw [h.paired x y (fun _ => h.mem _ _) (fun _ => h.mem _ _),xx,yy,one_mul]
    constructor
    · rw [tw_fix]
      exact isolate_comm x r (distinct r hr) p hp xx _ fun q hq hn =>
        tw_fix.mp (ih q hq hn).zero
    · rw [agree_sign (h.square _ (h.mem _ _))]
      exact isolate_comm _ r (distinct r hr) p hp xy _ fun q hq hn =>
        (agree_sign (h.square _ (h.mem _ _))).mp (ih q hq hn).one

end Lamps
end Kourovka1917

/-!
# The abelian group of rotations

The linear signs form a subgroup V. We generate the rotations by the
conjugates of the basic rotation under V. Separating one coordinate
proves the commutations, and each quadratic sign preserves this subgroup.
-/

namespace Kourovka1917
open Kourovka1917.Lattice

variable {G : Type*} [Group G]

def lin (k : Site → Site → G) : Subgroup G :=
  Subgroup.closure {x | ∃ i, x = k i i}

def rotations (k : Site → Site → G) (b : G) : Subgroup G :=
  Subgroup.closure {x | ∃ v ∈ lin k, x = twist v b}

variable {s : Site → G} {u : Bool → G} {k : Site → Site → G} {b : G}

theorem diag_mem (k : Site → Site → G) (i : Site) : k i i ∈ lin k :=
  Subgroup.subset_closure ⟨i,rfl⟩

theorem rot_mem {v : G} (h : v ∈ lin k) : twist v b ∈ rotations k b :=
  Subgroup.subset_closure ⟨v,h,rfl⟩

theorem basic_mem (k : Site → Site → G) (b : G) : b ∈ rotations k b := by
  simpa using (rot_mem (b:=b) ((lin k).one_mem))

theorem rot_lin {v x : G} (hv : v ∈ lin k) (hx : x ∈ rotations k b) :
    twist v x ∈ rotations k b := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    rw [← tw_mul]
    exact rot_mem (Subgroup.mul_mem _ hw hv)
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
  | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix

theorem left_mem {v x : G} (hv : v ∈ lin k) (hx : x ∈ rotations k b) :
    left x v ∈ rotations k b := Subgroup.inv_mem _ (Subgroup.mul_mem _ hx (rot_lin hv hx))

theorem right_mem {v x : G} (hv : v ∈ lin k) (hx : x ∈ rotations k b) :
    right x v ∈ rotations k b :=
  Subgroup.inv_mem _ (Subgroup.mul_mem _ hx (Subgroup.inv_mem _ (rot_lin hv hx)))

namespace Lamps
variable (h : Lamps s u k b)
include h

theorem small : lin k ≤ signs s u := by
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨i,rfl⟩
  exact h.mem _ _

theorem build {P : G → Prop} (one : P 1)
    (step : ∀ i v, v ∈ lin k → P v → P (k i i * v)) {v : G} (hv : v ∈ lin k) : P v := by
  induction hv using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left x hx y hy ih =>
    obtain ⟨i,rfl⟩ := hx
    exact step i y hy ih
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i,rfl⟩ := hx
    rw [self_inv (h.simple i).square]
    exact step i y hy ih

theorem signs_for (i : Site) {v : G} (hv : v ∈ lin k) :
    ∃ q ∈ signs s u, Split b (k i i) v q := by
  refine h.build (P:=fun v => ∃ q ∈ signs s u, Split b (k i i) v q) ?_ ?_ hv
  · exact ⟨1,Subgroup.one_mem _,tw_one _,rfl⟩
  · intro j w hw ih
    obtain ⟨q,hq,hq'⟩ := ih
    refine ⟨k i j*q,Subgroup.mul_mem _ (h.mem _ _) hq,?_⟩
    constructor
    · rw [tw_mul,(h.global i j).zero,hq'.zero]
    · rw [tw_mul,(h.global i j).one,tw_swap (h.commute hq (h.mem _ _)),hq'.one,
        tw_mul,tw_swap (h.commute (h.mem _ _) (h.small hw))]

theorem all_simple {v : G} (hv : v ∈ lin k) : Simple b v := by
  refine ⟨h.cube,h.square _ (h.small hv),?_⟩
  refine h.build (P:=fun v => Commute b (twist v b)) ?_ ?_ hv
  · rw [tw_one]
  · intro i w hw ih
    obtain ⟨q,hq,hs⟩ := h.signs_for i hw
    have hw' := h.square _ (h.small hw)
    have hh := tw_comm w (hs.mixed (h.simple i) ⟨h.cube,hw',ih⟩ (h.commute hq (h.small hw)))
    rw [tw_square hw'] at hh
    rw [tw_mul]
    exact hh.symm

theorem abelianR : IsMulCommutative (rotations k b) := by
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ _
  have hh := tw_comm v (h.all_simple ((lin k).mul_mem hw ((lin k).inv_mem hv))).comm
  rwa [← tw_mul,inv_mul_cancel_right] at hh

theorem commR {x y : G} (hx : x ∈ rotations k b) (hy : y ∈ rotations k b) : Commute x y := by
  let _ := h.abelianR
  exact setLike_mul_comm hx hy

theorem cubeR {x : G} (hx : x ∈ rotations k b) : x^3 = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact cube_tw h.cube _
  | one => exact one_pow _
  | mul _ _ hx hy ix iy => exact cube_mul ix iy (h.commR hx hy)
  | inv _ _ ix => exact cube_inv ix

theorem tw_prod (i j : Site) : twist (k i j) b ∈ rotations k b := by
  rw [(h.global i j).prod (h.simple _)]
  exact Subgroup.mul_mem _ (left_mem (diag_mem _ _) (basic_mem _ _))
    (rot_lin (diag_mem _ _) (right_mem (diag_mem _ _) (basic_mem _ _)))

theorem act {q : G} (hq : q ∈ signs s u) : ∀ {x}, x ∈ rotations k b → twist q x ∈ rotations k b := by
  induction hq using Subgroup.closure_induction with
  | mem q hq =>
    obtain ⟨e,i,rfl⟩ := hq
    have a : twist (signAt s u e i) b ∈ rotations k b := by
      cases e with
      | false => rw [← h.diag]; exact h.tw_prod _ _
      | true =>
        rw [signAt,← h.second,← h.shift]
        exact h.tw_prod _ _
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      rw [tw_swap (h.commute (SignRules.at_mem e i) (h.small hv))]
      exact rot_lin hv a
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
    | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix
  | one => intro x hx; rwa [tw_one]
  | mul _ _ _ _ ix iy => intro x hx; rw [tw_mul]; exact iy (ix hx)
  | inv q hq ih => rw [self_inv (h.square _ hq)]; exact ih

theorem slideL (i : Site) {x : G} (hx : x ∈ lin k) : twist (s i) x ∈ lin k := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [← h.shift]
    exact diag_mem _ _
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
  | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix

theorem slideR (i : Site) {x : G} (hx : x ∈ rotations k b) : twist (s i) x ∈ rotations k b := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    rw [tw_tw,h.fixed]
    exact rot_mem (h.slideL _ hv)
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
  | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix

end Lamps
end Kourovka1917

/-! # Separation of the differences on complementary pieces -/

namespace Kourovka1917
open Kourovka1917.Lattice

variable {G : Type*} [Group G] {z x y w : G}

theorem diff_eq (z x : G) : diff z x = z⁻¹ * twist x z := by rw [tw]; rfl

theorem diff_tw (z x y : G) :
    twist y (diff z x) = diff (twist y z) (twist y x) := by
  rw [diff_eq,diff_eq,map_mul,map_inv,tw_tw]

theorem diff_act (z x y : G) : twist y (diff z x) = (diff z y)⁻¹ * diff z (x*y) := by
  rw [difference_product,inv_mul_cancel_left,tw]

@[simp] theorem diff_one (z : G) : diff z 1 = 1 := by rw [diff_eq,tw_one,inv_mul_cancel]

structure Sep (z x y : G) : Prop where
  comm : Commute x y
  l : Commute (diff z x) y
  r : Commute (diff z y) x

namespace Sep
theorem one (z y : G) : Sep z 1 y :=
  ⟨Commute.one_left _,by rw [diff_one]; exact Commute.one_left _,Commute.one_right _⟩

theorem symm (h : Sep z x y) : Sep z y x := ⟨h.comm.symm,h.r,h.l⟩

theorem mul (h : Sep z x y) (g : Sep z w y) : Sep z (x*w) y := by
  refine ⟨h.comm.mul_left g.comm, ?_, h.r.mul_right g.r⟩
  rw [difference_product]
  exact g.l.mul_left ((g.comm.inv_left.mul_left h.l).mul_left g.comm)

theorem inv (h : Sep z x y) : Sep z x⁻¹ y := by
  refine ⟨h.comm.inv_left,?_,h.r.inv_right⟩
  have a := tw_comm x⁻¹ h.l
  rw [tw_fix.mpr h.comm.symm.inv_right,diff_act,mul_inv_cancel,diff_one,mul_one] at a
  exact Commute.inv_left_iff.mp a

theorem mul' (h : Sep z x y) (g : Sep z x w) : Sep z x (y*w) := (h.symm.mul g.symm).symm
theorem inv' (h : Sep z x y) : Sep z x y⁻¹ := h.symm.inv.symm

theorem transport (h : Sep z x y) (g : G) (hz : twist g z = z) :
    Sep z (twist g x) (twist g y) := by
  have l := tw_comm g h.l
  have r := tw_comm g h.r
  rw [diff_tw,hz] at l r
  exact ⟨tw_comm _ h.comm,l,r⟩

theorem factor (h : Sep z x y) : diff z (x*y) = diff z x * diff z y :=
  (disjoint_differences z x y h.comm h.l h.r).1

theorem cross (h : Sep z x y) : Commute (diff z x) (diff z y) :=
  (disjoint_differences z x y h.comm h.l h.r).2

end Sep

def Apart (k : Site → Site → G) (z x y : G) : Prop :=
  ∀ v ∈ lin k, ∀ w ∈ lin k, Sep z (twist v x) (twist w y)

variable {s : Site → G} {u : Bool → G} {k : Site → Site → G} {b : G}

namespace Apart
theorem basic (h : Apart k z x y) : Sep z x y := by
  simpa using h 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)

theorem one (k : Site → Site → G) (z y : G) : Apart k z 1 y :=
  fun _ _ _ _ => by rw [map_one]; exact Sep.one _ _

theorem symm (h : Apart k z x y) : Apart k z y x := fun _ hv _ hw => (h _ hw _ hv).symm

theorem mul (h : Apart k z x y) (g : Apart k z w y) : Apart k z (x*w) y :=
  fun _ hv _ hw => by rw [map_mul]; exact (h _ hv _ hw).mul (g _ hv _ hw)

theorem inv (h : Apart k z x y) : Apart k z x⁻¹ y :=
  fun _ hv _ hw => by rw [map_inv]; exact (h _ hv _ hw).inv

theorem act (h : Apart k z x y) {v : G} (hv : v ∈ lin k) : Apart k z (twist v x) y :=
  fun _ h₁ _ h₂ => by rw [← tw_mul]; exact h _ (Subgroup.mul_mem _ hv h₁) _ h₂

theorem leftSide (h : Apart k z x y) (i : Site) : Apart k z (left x (k i i)) y :=
  (h.mul (h.act (diag_mem _ _))).inv

theorem rightSide (h : Apart k z x y) (i : Site) : Apart k z (right x (k i i)) y :=
  (h.mul (h.act (diag_mem _ _)).inv).inv
end Apart

/-- Relations at the translation generator. -/
structure Full (s : Site → G) (u : Bool → G) (k : Site → Site → G) (beta z : G) : Prop
    extends Lamps s u k beta where
  fixedZ : ∀ i, twist (s i) z = z
  signsZ : ∀ q ∈ signs s u, twist q z = z
  along : Commute z (twist beta z)
  part : Sep z (left beta (k 0 0)) (right beta (k 0 0))

namespace Full
variable (h : Full s u k b z)
include h

theorem parts (i : Site) : Sep z (left b (k i i)) (right b (k i i)) := by
  have he := h.part.transport (s i) (h.fixedZ i)
  simpa only [left,right,map_inv,map_mul,tw_tw,← h.shift,zero_add,h.fixed] using he

theorem select (i : Site) {v w : G} (hv : v ∈ lin k) (hw : w ∈ lin k) :
    Sep z (left (twist v b) (k i i)) (right (twist w b) (k i i)) := by
  obtain ⟨q,hq,hs⟩ := h.signs_for i ((lin k).mul_mem hw hv)
  have hh := (h.parts i).transport (q*v) (h.signsZ _ (Subgroup.mul_mem _ hq (h.small hv)))
  rw [tw_mul,tw_mul,hs.zero,hs.one,tw_mul,tw_square (h.square _ (h.small hv))] at hh
  simpa only [left,right,map_inv,map_mul,tw_swap (h.commute (h.small hv) (h.mem i i)),
    tw_swap (h.commute (h.small hw) (h.mem i i))] using hh

end Full
end Kourovka1917

/-!
# Refinement of cells

We only need to accommodate finitely many rotations at a time. Splitting
all current cells once admits one more linear conjugation. Separation
is maintained through every refinement.
-/

namespace Kourovka1917
open Kourovka1917.Lattice

variable {G : Type*} [Group G] {s : Site → G} {u : Bool → G} {k : Site → Site → G} {b z : G}

def cut (j : Bool) (v x : G) : G := if j then right x v else left x v

theorem Apart.cut_side {x y : G} (h : Apart k z x y) (j : Bool) (i : Site) :
    Apart k z (cut j (k i i) x) y := by cases j; exact h.leftSide i; exact h.rightSide i

theorem Apart.both {x y : G} (h : Apart k z x y) (j l : Bool) (i : Site) :
    Apart k z (cut j (k i i) x) (cut l (k i i) y) :=
  ((h.cut_side j i).symm.cut_side l i).symm

structure Cells (k : Site → Site → G) (b z : G) (S : Set G) : Prop where
  sub : S ⊆ (rotations k b : Set G)
  whole : b ∈ Subgroup.closure S
  cross : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Apart k z x y
  outside : ∀ x ∈ S, Apart k z x (x⁻¹*b)

def refineSet (k : Site → Site → G) (S : Set G) (i : Site) : Set G :=
  {y | ∃ x ∈ S, ∃ j, y = cut j (k i i) x}

theorem Cells.start (k : Site → Site → G) (b z : G) : Cells k b z {b} where
  sub := Set.singleton_subset_iff.mpr (basic_mem k b)
  whole := Subgroup.subset_closure rfl
  cross := by rintro x rfl y rfl h; exact False.elim (h rfl)
  outside := by rintro x rfl; rw [inv_mul_cancel]; exact (Apart.one _ _ _).symm

namespace Full
variable (h : Full s u k b z)
include h

theorem piece {x : G} (hx : x ∈ rotations k b) (i : Site) : Simple x (k i i) :=
  ⟨h.cubeR hx,(h.simple i).square,h.commR hx (rot_lin (diag_mem _ _) hx)⟩

theorem cut_mul (j : Bool) (i : Site) {x y : G} (hx : x ∈ rotations k b) (hy : y ∈ rotations k b) :
    cut j (k i i) (x*y) = cut j (k i i) x * cut j (k i i) y := by
  have ex := rot_lin (diag_mem k i) hx
  have ey := rot_lin (diag_mem k i) hy
  cases j
  · change (x*y * twist _ (x*y))⁻¹ = (x*twist _ x)⁻¹ * (y*twist _ y)⁻¹
    rw [map_mul,(h.commR hy ex).mul_mul_mul_comm,
      (h.commR (Subgroup.mul_mem _ hx ex) (Subgroup.mul_mem _ hy ey)).eq,mul_inv_rev]
  · change (x*y * (twist _ (x*y))⁻¹)⁻¹ = (x*(twist _ x)⁻¹)⁻¹ * (y*(twist _ y)⁻¹)⁻¹
    rw [map_mul,mul_inv_rev _ (twist _ y),(h.commR ey ex).inv_left.inv_right.eq,
      (h.commR hy ex).inv_right.mul_mul_mul_comm, (h.commR (Subgroup.mul_mem _ hx
        (Subgroup.inv_mem _ ex)) (Subgroup.mul_mem _ hy (Subgroup.inv_mem _ ey))).eq,mul_inv_rev]

theorem cut_inv (j : Bool) (i : Site) {x : G} (hx : x ∈ rotations k b) :
    cut j (k i i) x⁻¹ = (cut j (k i i) x)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← h.cut_mul j i (Subgroup.inv_mem _ hx) hx,inv_mul_cancel]
  cases j <;> simp [cut,left,right]

theorem cut_sep (i : Site) {x y : G} (hx : x ∈ rotations k b) (hy : y ∈ rotations k b) :
    Sep z (cut false (k i i) x) (cut true (k i i) y) := by
  induction hx using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨v,hv,rfl⟩ := ha
    induction hy using Subgroup.closure_induction with
    | mem d hd =>
      obtain ⟨w,hw,rfl⟩ := hd
      exact h.select i hv hw
    | one => simp only [cut, ↓reduceIte, right,map_one,inv_one,mul_one]; exact (Sep.one _ _).symm
    | mul _ _ hu hw iu iw => rw [h.cut_mul _ _ hu hw]; exact iu.mul' iw
    | inv _ hu ih => rw [h.cut_inv _ _ hu]; exact ih.inv'
  | one => simp only [cut, Bool.false_eq_true, ↓reduceIte, left,map_one,inv_one,mul_one]; exact Sep.one _ _
  | mul _ _ ha hd ia id => rw [h.cut_mul _ _ ha hd]; exact ia.mul id
  | inv _ ha ih => rw [h.cut_inv _ _ ha]; exact ih.inv

theorem cut_apart (i : Site) {x y : G} (hx : x ∈ rotations k b) (hy : y ∈ rotations k b) :
    Apart k z (left x (k i i)) (right y (k i i)) := by
  intro v hv w hw
  have hh : Sep z (left (twist v x) (k i i)) (right (twist w y) (k i i)) :=
    h.cut_sep i (rot_lin hv hx) (rot_lin hw hy)
  simpa only [left,right,map_inv,map_mul,tw_swap (h.commute (h.small hv) (h.mem i i)),
    tw_swap (h.commute (h.small hw) (h.mem i i))] using hh

variable {S : Set G}

theorem grow (c : Cells k b z S) (i : Site) :
    Subgroup.closure S ≤ Subgroup.closure (refineSet k S i) := by
  apply (Subgroup.closure_le _).mpr
  intro x hx
  rw [← (h.piece (c.sub hx) i).lr]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨x,hx,false,rfl⟩)
    (Subgroup.subset_closure ⟨x,hx,true,rfl⟩)

theorem refined_twist (c : Cells k b z S) (i : Site) {x : G} (hx : x ∈ Subgroup.closure S) :
    twist (k i i) x ∈ Subgroup.closure (refineSet k S i) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rw [← (h.piece (c.sub hx) i).lr']
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨x,hx,false,rfl⟩)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨x,hx,true,rfl⟩))
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
  | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix

theorem refine_cells (c : Cells k b z S) (i : Site) : Cells k b z (refineSet k S i) := by
  refine ⟨?_,h.grow c i c.whole,?_,?_⟩
  · rintro _ ⟨a,ha,j,rfl⟩
    cases j
    · exact left_mem (diag_mem _ _) (c.sub ha)
    · exact right_mem (diag_mem _ _) (c.sub ha)
  · rintro _ ⟨x,hx,j,rfl⟩ _ ⟨y,hy,l,rfl⟩ hn
    by_cases eq : x = y
    · subst y
      have ha := h.cut_apart i (c.sub hx) (c.sub hx)
      cases j <;> cases l
      · exact False.elim (hn rfl)
      · exact ha
      · exact ha.symm
      · exact False.elim (hn rfl)
    · exact (c.cross x hx y hy eq).both j l i
  · rintro _ ⟨x,hx,j,rfl⟩
    have h1 := h.cut_apart i (c.sub hx) (c.sub hx)
    have h2 := ((c.outside _ hx).cut_side j i).symm
    have eq := (h.piece (c.sub hx) i).lr
    have eq' := (h.piece (c.sub hx) i).both.symm.eq.trans eq
    cases j
    · have he : (left x (k i i))⁻¹*b = right x (k i i)*(x⁻¹*b) := by
        conv => rhs; rhs; lhs; arg 1; rw [← eq]
        group
      change Apart _ _ (left x _) ((left x _)⁻¹*b)
      rw [he]
      exact (h1.symm.mul h2).symm
    · have he : (right x (k i i))⁻¹*b = left x (k i i)*(x⁻¹*b) := by
        conv => rhs; rhs; lhs; arg 1; rw [← eq']
        group
      change Apart _ _ (right x _) ((right x _)⁻¹*b)
      rw [he]
      exact (h1.mul h2).symm

end Full
end Kourovka1917

/-!
# Kourovka 19.17 — commutators on a cell and passage to generators

We use [x,y] = x⁻¹ y⁻¹ x y throughout. At one cell let x,y be the
two differences, and u,v the corresponding differences off that cell.
The two global differences x*u and y*v commute. Thus [x,y] commutes
with every element centralized by u and v, in particular x and y.
-/

namespace Kourovka1917

variable {G : Type*} [Group G]

theorem cell_centralizes {x y u v w : G}
    (h : Commute (x*u) (y*v)) (huy : Commute u y) (hvx : Commute v x)
    (huw : Commute u w) (hvw : Commute v w) :
    Commute (x⁻¹ * y⁻¹ * x * y) w := by
  have hprod : (x*y) * (u*v) = (y*x) * (v*u) := by
    calc
      _ = x*u*(y*v) := by simp only [mul_assoc, huy.left_comm]
      _ = y*v*(x*u) := h.eq
      _ = _ := by simp only [mul_assoc, hvx.left_comm]
  have he : x⁻¹ * y⁻¹ * x * y = (v*u) * (u*v)⁻¹ := by
    calc
      _ = (y*x)⁻¹ * ((x*y) * (u*v)) * (u*v)⁻¹ := by group
      _ = _ := by rw [hprod]; group
  rw [he]
  exact (hvw.mul_left huw).mul_left (huw.mul_left hvw).inv_left

private theorem central_extend_first {S : Set G} {y : G}
    (h : ∀ x ∈ S, ∀ w ∈ Subgroup.closure S, Commute (x⁻¹ * y⁻¹ * x * y) w) :
    ∀ x ∈ Subgroup.closure S, ∀ w ∈ Subgroup.closure S, Commute (x⁻¹ * y⁻¹ * x * y) w := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => intro w _; simp
  | mul x t hx ht ix it =>
    have he : (x*t)⁻¹ * y⁻¹ * (x*t) * y =
        (x⁻¹ * y⁻¹ * x * y) * (t⁻¹ * y⁻¹ * t * y) := by
      calc
        _ = t⁻¹ * ((x⁻¹ * y⁻¹ * x * y) * t) * (t⁻¹ * y⁻¹ * t * y) := by group
        _ = _ := by rw [(ix t ht).eq]; group
    intro w hw
    rw [he]
    exact (ix w hw).mul_left (it w hw)
  | inv x hx ix =>
    have he : x⁻¹⁻¹ * y⁻¹ * x⁻¹ * y = (x⁻¹ * y⁻¹ * x * y)⁻¹ := by
      calc
        _ = (x * (x⁻¹ * y⁻¹ * x * y)⁻¹) * x⁻¹ := by group
        _ = _ := by rw [← (ix x hx).inv_left.eq]; group
    intro w hw
    rw [he]
    exact (ix w hw).inv_left

private theorem reverse_central {x y w : G}
    (h : Commute (x⁻¹ * y⁻¹ * x * y) w) : Commute (y⁻¹ * x⁻¹ * y * x) w := by
  rw [show y⁻¹ * x⁻¹ * y * x = (x⁻¹ * y⁻¹ * x * y)⁻¹ by group]
  exact h.inv_left

theorem extends_centrality {S : Set G}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S, Commute (x⁻¹ * y⁻¹ * x * y) w) :
    ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, ∀ w ∈ Subgroup.closure S,
      Commute (x⁻¹ * y⁻¹ * x * y) w := by
  have hh (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ S) :
      ∀ w ∈ Subgroup.closure S, Commute (x⁻¹ * y⁻¹ * x * y) w := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw => exact h x hx y hy w hw
    | one => exact Commute.one_right _
    | mul _ _ _ _ ix iy => exact ix.mul_right iy
    | inv _ _ ix => exact ix.inv_right
  intro x hx y hy w hw
  apply reverse_central
  refine central_extend_first ?_ y hy w hw
  intro t ht u hu
  exact reverse_central (central_extend_first (fun a ha => hh a ha t ht) x hx u hu)

end Kourovka1917

/-!
# Kourovka 19.17 — assembling a partition

There are two differences for each cell. A global difference factors
into the local difference and the one on the complement. The local
terms commute across distinct cells. We record all of these assumptions
explicitly to separate the group calculation from support refinements.
-/

namespace Kourovka1917

variable {G ι : Type*} [Group G]

theorem partition_class_two (r : ι → Bool → G) (off : ι → Bool → G) (total : Bool → G)
    (cross : ∀ i j, i ≠ j → ∀ b c, Commute (r i b) (r j c))
    (outside : ∀ i b c, Commute (off i b) (r i c))
    (split : ∀ i b, total b = r i b * off i b)
    (whole : ∀ b c, Commute (total b) (total c)) :
    let D := Subgroup.closure {g | ∃ i b, g = r i b}
    ∀ x ∈ D, ∀ y ∈ D, ∀ w ∈ D, Commute (x⁻¹ * y⁻¹ * x * y) w := by
  apply extends_centrality
  rintro x ⟨i,b,rfl⟩ y ⟨j,c,rfl⟩ w ⟨k,d,rfl⟩
  by_cases h : i = j
  · subst j
    by_cases hh : i = k
    · subst k
      have ht := whole b c
      rw [split i b, split i c] at ht
      exact cell_centralizes ht (outside i b c) (outside i c b) (outside i b d) (outside i c d)
    · have ha := cross i k hh b d
      have hb := cross i k hh c d
      exact ((ha.inv_left.mul_left hb.inv_left).mul_left ha).mul_left hb
  · have he : (r i b)⁻¹ * (r j c)⁻¹ * r i b * r j c = 1 := by
      rw [mul_assoc ((r i b)⁻¹ * (r j c)⁻¹), (cross i j h b c).eq]
      group
    rw [he]
    exact Commute.one_left _

end Kourovka1917

/-! # Central commutators for the subgroup generated by differences -/

namespace Kourovka1917
open Kourovka1917.Lattice

variable {G : Type*} [Group G] {s : Site → G} {u : Bool → G} {k : Site → Site → G} {b z : G}

def fits (k : Site → Site → G) (b z x : G) : Prop :=
  ∀ S, Cells k b z S → ∃ T, Cells k b z T ∧ Subgroup.closure S ≤ Subgroup.closure T ∧
    x ∈ Subgroup.closure T

theorem Full.fits_all (h : Full s u k b z) {x : G} (hx : x ∈ rotations k b) : fits k b z x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    refine h.build (P:=fun v => fits k b z (twist v b)) ?_ ?_ hv
    · intro S c; rw [tw_one]; exact ⟨S,c,le_rfl,c.whole⟩
    · intro i w hw ih S c
      obtain ⟨T,d,hl,hm⟩ := ih S c
      rw [tw_mul,tw_swap (h.commute (h.small hw) (h.mem i i))]
      exact ⟨_,h.refine_cells d i,hl.trans (h.grow d i),h.refined_twist d _ hm⟩
  | one => exact fun S c => ⟨S,c,le_rfl,Subgroup.one_mem _⟩
  | mul x y _ _ ix iy =>
    intro S c
    obtain ⟨T,d,hl,hm⟩ := ix S c
    obtain ⟨U,e,hn,ho⟩ := iy T d
    exact ⟨U,e,hl.trans hn,Subgroup.mul_mem _ (hn hm) ho⟩
  | inv x _ ix =>
    intro S c
    obtain ⟨T,d,hl,hm⟩ := ix S c
    exact ⟨T,d,hl,Subgroup.inv_mem _ hm⟩

def signed (x : G) (j : Bool) : G := if j then x⁻¹ else x

theorem Sep.signed_both {x y : G} (h : Sep z x y) (i j : Bool) : Sep z (signed x i) (signed y j) := by
  cases i <;> cases j
  · exact h
  · exact h.inv'
  · exact h.inv
  · exact h.inv.inv'

def cellGroup (z : G) (S : Set G) : Subgroup G :=
  Subgroup.closure {g | ∃ i : S, ∃ j, g = diff z (signed i.val j)}

def differences (k : Site → Site → G) (b z : G) : Subgroup G :=
  Subgroup.closure {d | ∃ f ∈ rotations k b, d = diff z f}

theorem cell_mem {S : Set G} {x : G} (hx : x ∈ S) (j : Bool) :
    diff z (signed x j) ∈ cellGroup z S := Subgroup.subset_closure ⟨⟨x,hx⟩,j,rfl⟩

theorem diff_mem {f : G} (hf : f ∈ rotations k b) :
    diff z f ∈ differences k b z := Subgroup.subset_closure ⟨f,hf,rfl⟩

namespace Full

variable (h : Full s u k b z) {S : Set G}
include h

theorem cell_stable (c : Cells k b z S) {x : G} (hx : x ∈ S) {t : G} (ht : t ∈ cellGroup z S) :
    twist x t ∈ cellGroup z S := by
  induction ht using Subgroup.closure_induction with
  | mem t ht =>
    obtain ⟨⟨y,hy⟩,j,rfl⟩ := ht
    change twist x (diff z (signed y j)) ∈ _
    by_cases a : y = x
    · subst y
      rw [diff_act]
      apply Subgroup.mul_mem _ (Subgroup.inv_mem _ (cell_mem hx false))
      cases j
      · change diff z (x*x) ∈ _
        rw [cube_pair (h.cubeR (c.sub hx))]
        exact cell_mem hx true
      · change diff z (x⁻¹*x) ∈ _
        rw [inv_mul_cancel,diff_one]
        exact Subgroup.one_mem _
    · have hh : Commute (diff z (signed y j)) x :=
        ((c.cross y hy x hx a).basic.signed_both j false).l
      rw [tw_fix.mpr hh]; exact cell_mem hy j
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
  | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix

theorem cell_diff (c : Cells k b z S) {x : G} (hx : x ∈ Subgroup.closure S) :
    diff z x ∈ cellGroup z S := by
  induction hx using Subgroup.closure_induction_right with
  | one => rw [diff_one]; exact Subgroup.one_mem _
  | mul_right x _ y hy ih =>
    rw [difference_product,← tw]
    exact Subgroup.mul_mem _ (cell_mem hy false) (h.cell_stable c hy ih)
  | mul_inv_cancel x _ y hy ih =>
    rw [difference_product,← tw]
    apply Subgroup.mul_mem _ (cell_mem hy true)
    rw [← cube_pair (h.cubeR (c.sub hy)),tw_mul]
    exact h.cell_stable c hy (h.cell_stable c hy ih)

theorem cell_class (c : Cells k b z S) :
    ∀ x ∈ cellGroup z S, ∀ y ∈ cellGroup z S, ∀ t ∈ cellGroup z S,
      Commute (x⁻¹*y⁻¹*x*y) t := by
  apply partition_class_two (fun (i : S) j => diff z (signed i.val j))
    (fun i j => diff z (signed (i.val⁻¹*b) j)) (fun j => diff z (signed b j))
  · intro i j hn a d
    exact ((c.cross _ i.property _ j.property (fun e => hn (Subtype.ext e))).basic.signed_both a d).cross
  · intro i a d
    exact ((c.outside _ i.property).basic.symm.signed_both a d).cross
  · intro i j
    rw [← ((c.outside _ i.property).basic.signed_both j j).factor]
    congr 1
    cases j
    · exact (mul_inv_cancel_left _ _).symm
    · change b⁻¹ = i.val⁻¹ * (i.val⁻¹*b)⁻¹
      rw [← (c.outside _ i.property).basic.comm.inv_left.inv_right.symm.eq,← mul_inv_rev,mul_inv_cancel_left]
  · intro a d
    have hh := cyclic_differences h.cube (show Commute z (b⁻¹*z*b) by rw [← tw]; exact h.along)
    cases a <;> cases d
    · exact Commute.refl _
    · exact hh
    · exact hh.symm
    · exact Commute.refl _

theorem central :
    ∀ x ∈ differences k b z, ∀ y ∈ differences k b z, ∀ w ∈ differences k b z,
      Commute (x⁻¹*y⁻¹*x*y) w := by
  apply extends_centrality
  rintro x ⟨a,ha,rfl⟩ y ⟨d,hd,rfl⟩ w ⟨e,he,rfl⟩
  obtain ⟨S,c,_,h₁⟩ := h.fits_all ha _ (Cells.start k b z)
  obtain ⟨T,f,hl,h₂⟩ := h.fits_all hd _ c
  obtain ⟨U,g,hn,h₃⟩ := h.fits_all he _ f
  exact h.cell_class g _ (h.cell_diff g (hn (hl h₁))) _ (h.cell_diff g (hn h₂)) _ (h.cell_diff g h₃)

end Full
end Kourovka1917

/-!
# Kourovka 19.17 — the normalization argument

All commutator expressions use x⁻¹ y⁻¹ x y. The inputs are the class-two property of D and the conjugated
centralizations of its generators.
The conclusion includes both directions of normalization by z.
-/

namespace Kourovka1917

variable {G : Type*} [Group G]

private theorem swap_with_central {x y c d : G}
    (h : Commute c y) : (x*c)*(y*d) = (x*y)*(c*d) := by
  simp only [mul_assoc, h.left_comm]

/-- If every generator is moved by conjugation by an element of D
(depending on that generator), a class-two D is normalized in both directions.
The automorphism fixes all its commutators. -/
theorem normalizes_class_two (D : Subgroup G) (S : Set G) (z : G)
    (hgen : Subgroup.closure S = D)
    (hclass : ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ D, Commute (x⁻¹ * y⁻¹ * x * y) t)
    (hloc : ∀ x ∈ S, ∃ b ∈ D, Commute x (z*b)) :
    z ∈ Subgroup.normalizer (D : Set G) ∧
    (∀ x ∈ D, ∀ y ∈ D, Commute (x⁻¹ * y⁻¹ * x * y) z) ∧
    (∀ x ∈ D, ∀ y ∈ D, Commute (x⁻¹ * z⁻¹ * x * z) y) := by
  let σ : G ≃* G := (MulAut.conj z)⁻¹
  have local_action (x : G) (hx : x ∈ S) :
      ∃ b ∈ D, σ x = x * (x⁻¹ * (b⁻¹)⁻¹ * x * b⁻¹) := by
    obtain ⟨b,hb,he⟩ := hloc x hx
    refine ⟨b,hb,?_⟩
    change z⁻¹ * x * z = _
    calc
      _ = z⁻¹ * (x * (z*b)) * b⁻¹ := by group
      _ = _ := by rw [he.eq]; group
  have shift (x : G) (hx : x ∈ D) :
      ∃ c ∈ D, (∀ y ∈ D, Commute c y) ∧ σ x = x*c := by
    rw [← hgen] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨b,hb,he⟩ := local_action x hx
      have hx' : x ∈ D := hgen ▸ Subgroup.subset_closure hx
      have hb' := D.inv_mem hb
      exact ⟨_, D.mul_mem (D.mul_mem (D.mul_mem (D.inv_mem hx') (D.inv_mem hb')) hx') hb',
        hclass x hx' _ hb',he⟩
    | one => exact ⟨1,D.one_mem,fun y _ => Commute.one_left y,by simp⟩
    | mul x y hx hy ix iy =>
      obtain ⟨c,hc,cc,ex⟩ := ix
      obtain ⟨d,hd,cd,ey⟩ := iy
      refine ⟨c*d,D.mul_mem hc hd,fun w hw => (cc w hw).mul_left (cd w hw),?_⟩
      rw [map_mul,ex,ey]
      exact swap_with_central (cc y (hgen ▸ hy))
    | inv x hx ih =>
      obtain ⟨c,hc,cc,ex⟩ := ih
      refine ⟨c⁻¹,D.inv_mem hc,fun w hw => (cc w hw).inv_left,?_⟩
      rw [map_inv,ex,mul_inv_rev]
      exact (cc x (hgen ▸ hx)).inv_left.inv_right.eq
  have fixes (x : G) (hx : x ∈ D) (y : G) (hy : y ∈ D) :
      σ (x⁻¹ * y⁻¹ * x * y) = x⁻¹ * y⁻¹ * x * y := by
    obtain ⟨c,hc,cc,ex⟩ := shift x hx
    obtain ⟨d,hd,cd,ey⟩ := shift y hy
    let k := x⁻¹ * y⁻¹ * x * y
    have hk : x*y = (y*x)*k := by dsimp [k]; group
    have hkc : Commute k (c*d) := hclass x hx y hy _ (D.mul_mem hc hd)
    change σ k = k
    apply mul_left_cancel (a := σ (y*x))
    calc
      _ = σ (x*y) := by rw [← map_mul,← hk]
      _ = (x*y)*(c*d) := by rw [map_mul,ex,ey]; exact swap_with_central (cc y hy)
      _ = (y*x)*(d*c)*k := by rw [hk,mul_assoc (y*x),hkc.eq,(cc d hd).eq,mul_assoc (y*x)]
      _ = _ := by rw [map_mul,ey,ex,swap_with_central (cd x hx)]
  have backward (x : G) (hx : x ∈ D) : σ.symm x ∈ D := by
    rw [← hgen] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨b,hb,he⟩ := local_action x hx
      have hx' : x ∈ D := hgen ▸ Subgroup.subset_closure hx
      let k := x⁻¹ * (b⁻¹)⁻¹ * x * b⁻¹
      have hk : k ∈ D :=
        D.mul_mem (D.mul_mem (D.mul_mem (D.inv_mem hx') (D.inv_mem (D.inv_mem hb))) hx') (D.inv_mem hb)
      have eq : σ.symm x = x*k⁻¹ := by
        apply σ.injective
        rw [σ.apply_symm_apply,map_mul,map_inv,show σ k = k from fixes x hx' _ (D.inv_mem hb)]
        rw [show σ x = x * k from he]
        group
      rw [eq]
      exact D.mul_mem hx' (D.inv_mem hk)
    | one => simpa only [map_one] using D.one_mem
    | mul x y _ _ ix iy => rw [map_mul];exact D.mul_mem ix iy
    | inv x _ ih => rw [map_inv];exact D.inv_mem ih
  refine ⟨Subgroup.mem_normalizer_iff.mpr ?_,?_,?_⟩
  · intro x
    change x ∈ D ↔ σ.symm x ∈ D
    refine ⟨backward x, fun hx => ?_⟩
    obtain ⟨c,hc,_,he⟩ := shift (σ.symm x) hx
    rw [σ.apply_symm_apply] at he
    rw [he]
    exact D.mul_mem hx hc
  · intro x hx y hy
    let k := x⁻¹ * y⁻¹ * x * y
    have h : z⁻¹ * k * z = k := fixes x hx y hy
    change k*z = z*k
    calc
      _ = z * (z⁻¹ * k * z) := by group
      _ = _ := congrArg (z * ·) h
  · intro x hx y hy
    obtain ⟨c,_,cc,ex⟩ := shift x hx
    have h : x⁻¹ * z⁻¹ * x * z = c := by
      rw [show x⁻¹ * z⁻¹ * x * z = x⁻¹ * σ x by change _ = x⁻¹ * (z⁻¹ * x * z);group,ex]
      group
    rw [h]
    exact cc y hy

end Kourovka1917

/-!
# Kourovka 19.17 — concluding the class-two argument

Let D be generated by S and take an additional element z.
Here we prove that the whole group generated by D together with z has
central commutators. In particular this checks commutation with z itself.
-/

namespace Kourovka1917

variable {G : Type*} [Group G]

theorem extension_class_two (D : Subgroup G) (S : Set G) (z : G)
    (hgen : Subgroup.closure S = D)
    (hclass : ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ D, Commute (x⁻¹ * y⁻¹ * x * y) t)
    (hloc : ∀ x ∈ S, ∃ b ∈ D, Commute x (z*b)) :
    ∀ x ∈ Subgroup.closure (insert z (D : Set G)),
      ∀ y ∈ Subgroup.closure (insert z (D : Set G)),
        ∀ w ∈ Subgroup.closure (insert z (D : Set G)), Commute (x⁻¹ * y⁻¹ * x * y) w := by
  have sub (x : G) (hx : x ∈ S) : x ∈ D := hgen ▸ Subgroup.subset_closure hx
  have eq : Subgroup.closure (insert z (D : Set G)) = Subgroup.closure (insert z S) := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      intro x hx
      rcases hx with rfl|hx
      · exact Subgroup.subset_closure (Set.mem_insert x S)
      · have h : D ≤ Subgroup.closure (insert z S) := by
          rw [← hgen]
          exact Subgroup.closure_mono (Set.subset_insert z S)
        exact h hx
    · exact Subgroup.closure_mono (Set.insert_subset_insert (fun {x} => sub x))
  rw [eq]
  obtain ⟨_,hfix,hmove⟩ := normalizes_class_two D S z hgen hclass hloc
  have hsingle (x : G) (hx : x ∈ S) (w : G) (hw : w ∈ insert z S) :
      Commute (x⁻¹ * z⁻¹ * x * z) w := by
    rcases hw with rfl|hw
    · obtain ⟨b,hb,hc⟩ := hloc x hx
      have he : x⁻¹ * w⁻¹ * x * w = x⁻¹ * (b⁻¹)⁻¹ * x * b⁻¹ := by
        calc
          _ = x⁻¹ * w⁻¹ * (x * (w*b)) * b⁻¹ := by group
          _ = _ := by rw [hc.eq];group
      rw [he]
      exact hfix x (sub x hx) _ (D.inv_mem hb)
    · exact hmove x (sub x hx) _ (sub w hw)
  apply extends_centrality
  intro x hx y hy w hw
  rcases hx with rfl|hx
  · rcases hy with rfl|hy
    · rw [show y⁻¹ * y⁻¹ * y * y = 1 by group]
      exact Commute.one_left _
    · rw [show x⁻¹ * y⁻¹ * x * y = (y⁻¹ * x⁻¹ * y * x)⁻¹ by group]
      exact (hsingle y hy w hw).inv_left
  · rcases hy with rfl|hy
    · exact hsingle x hx w hw
    · rcases hw with rfl|hw
      · exact hfix _ (sub x hx) _ (sub y hy)
      · exact hclass _ (sub x hx) _ (sub y hy) _ (sub w hw)

end Kourovka1917

/-! # The subgroup generated by the translation and the differences -/

namespace Kourovka1917
open Kourovka1917.Lattice
open scoped commutatorElement

variable {G : Type*} [Group G] {s : Site → G} {u : Bool → G} {k : Site → Site → G} {b z : G}

def kernel (k : Site → Site → G) (b z : G) := Subgroup.closure (insert z (differences k b z : Set G))

theorem ker_diff : differences k b z ≤ kernel k b z :=
  fun _ h => Subgroup.subset_closure (Set.mem_insert_of_mem _ h)

theorem ker_base : z ∈ kernel k b z := Subgroup.subset_closure (Set.mem_insert _ _)

theorem stable_closure {S : Set G} {q : G} (a : ∀ x ∈ S, twist q x ∈ Subgroup.closure S)
    (x : G) (hx : x ∈ Subgroup.closure S) : twist q x ∈ Subgroup.closure S := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact a _ hx
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
  | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix

theorem diff_move {q : G} (a : twist q z = z)
    (c : ∀ x ∈ rotations k b, twist q x ∈ rotations k b)
    (x : G) (hx : x ∈ differences k b z) : twist q x ∈ differences k b z := by
  apply stable_closure _ x hx
  rintro _ ⟨v,hv,rfl⟩
  rw [diff_tw,a]
  exact diff_mem (c v hv)

theorem ker_move {q : G} (a : twist q z = z)
    (c : ∀ x ∈ rotations k b, twist q x ∈ rotations k b)
    (x : G) (hx : x ∈ kernel k b z) : twist q x ∈ kernel k b z := by
  apply stable_closure _ x hx
  rintro _ (rfl|hf)
  · rw [a]; exact ker_base
  · exact ker_diff (diff_move a c _ hf)

namespace Full
variable (h : Full s u k b z)
theorem diff_conj {w : G} (hw : w ∈ rotations k b) (x : G) (hx : x ∈ differences k b z) :
    twist w x ∈ differences k b z := by
  apply stable_closure _ x hx
  rintro _ ⟨v,hv,rfl⟩
  rw [diff_act]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (diff_mem hw)) (diff_mem (Subgroup.mul_mem _ hv hw))

theorem ker_conj {w : G} (hw : w ∈ rotations k b) (x : G) (hx : x ∈ kernel k b z) :
    twist w x ∈ kernel k b z := by
  apply stable_closure _ x hx
  rintro y (he|hf)
  · subst y
    rw [show twist w z = z * diff z w by rw [diff_eq,mul_inv_cancel_left]]
    exact Subgroup.mul_mem _ ker_base (ker_diff (diff_mem hw))
  · exact ker_diff (diff_conj hw _ hf)

include h

theorem inner_gen :
    Subgroup.closure {g | ∃ v ∈ lin k, ∃ w ∈ rotations k b, g = twist w (diff z (twist v b))} =
      differences k b z := by
  let S := {g | ∃ v ∈ lin k, ∃ w ∈ rotations k b, g = twist w (diff z (twist v b))}
  have e {x : G} (hx : x ∈ rotations k b) :
      ∀ w ∈ rotations k b, twist w (diff z x) ∈ Subgroup.closure S := by
    induction hx using Subgroup.closure_induction_right with
    | one =>
      intro w hw; rw [diff_one,map_one]; exact Subgroup.one_mem _
    | mul_right x hx y hy ih =>
      obtain ⟨v,hv,rfl⟩ := hy
      intro w hw
      rw [difference_product,← tw,map_mul,← tw_mul]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨v,hv,w,hw,rfl⟩)
        (ih _ (Subgroup.mul_mem _ (rot_mem hv) hw))
    | mul_inv_cancel x hx y hy ih =>
      obtain ⟨v,hv,rfl⟩ := hy
      intro w hw
      rw [← cube_pair (cube_tw h.cube v),← mul_assoc,difference_product,← tw,
        difference_product,← tw,map_mul,map_mul,map_mul,← tw_mul,← tw_mul,← tw_mul]
      have hy : twist v b ∈ rotations k b := rot_mem hv
      have hw' := Subgroup.mul_mem _ hy hw
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨v,hv,w,hw,rfl⟩)
        (Subgroup.mul_mem _ (Subgroup.subset_closure ⟨v,hv,_,hw',rfl⟩)
          (ih _ (Subgroup.mul_mem _ hy hw')))
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v,hv,w,hw,rfl⟩
    exact diff_conj hw _ (diff_mem (rot_mem hv))
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨f,hf,rfl⟩
    change diff z f ∈ Subgroup.closure S
    simpa only [tw_one] using e hf 1 (Subgroup.one_mem _)

theorem ker_class :
    ∀ x ∈ kernel k b z, ∀ y ∈ kernel k b z, ∀ t ∈ kernel k b z,
      Commute (x⁻¹*y⁻¹*x*y) t := by
  apply extension_class_two _ _ _ h.inner_gen h.central
  rintro _ ⟨v,hv,w,hw,rfl⟩
  refine ⟨diff z w,diff_mem hw,?_⟩
  have hh : Commute (diff z b) z := by rw [diff_eq]; exact (Commute.refl z).inv_left.mul_left h.along.symm
  have h1 := tw_comm v hh
  rw [diff_tw,h.signsZ _ (h.small hv)] at h1
  rw [diff_eq z w,mul_inv_cancel_left]
  exact tw_comm w h1

theorem ker_bound : ⁅⁅kernel k b z,kernel k b z⁆,⁅kernel k b z,kernel k b z⁆⁆ = ⊥ := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  rw [Subgroup.mem_centralizer_iff]
  intro t ht
  rw [commutatorElement_def]
  have he := h.ker_class x⁻¹ (Subgroup.inv_mem _ hx) y⁻¹ (Subgroup.inv_mem _ hy)
    t (Subgroup.commutator_le_self _ ht)
  rw [inv_inv,inv_inv] at he
  exact he.symm.eq

end Full
end Kourovka1917

/-! # The derived length bound -/

namespace Kourovka1917
open Kourovka1917.Lattice
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem move_join (L H : Subgroup G) (q : G)
    (a : ∀ x ∈ L, twist q x ∈ L) (c : ∀ x ∈ H, twist q x ∈ H) :
    ∀ x ∈ L ⊔ H, twist q x ∈ L ⊔ H := by
  rw [Subgroup.sup_eq_closure]
  apply stable_closure
  rintro x (hx|hx)
  · exact Subgroup.subset_closure (Or.inl (a _ hx))
  · exact Subgroup.subset_closure (Or.inr (c _ hx))

theorem abelian_step (L H : Subgroup G)
    (act : ∀ q ∈ H, ∀ x ∈ L, twist q x ∈ L)
    (comm : ∀ x ∈ H, ∀ y ∈ H, Commute x y) : ⁅L ⊔ H,L ⊔ H⁆ ≤ L := by
  have p (x : G) (hx : x ∈ L ⊔ H) : ∃ a ∈ L, ∃ b ∈ H, x = a*b := by
    rw [Subgroup.sup_eq_closure] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with h|h
      · exact ⟨x,h,1,H.one_mem,(mul_one _).symm⟩
      · exact ⟨1,L.one_mem,x,h,(one_mul _).symm⟩
    | one => exact ⟨_,L.one_mem,_,H.one_mem,(one_mul _).symm⟩
    | mul x y _ _ ix iy =>
      obtain ⟨a,ha,b,hb,rfl⟩ := ix
      obtain ⟨c,hc,d,hd,rfl⟩ := iy
      exact ⟨_,L.mul_mem ha (act _ (H.inv_mem hb) _ hc),_,H.mul_mem hb hd,by rw [tw]; group⟩
    | inv x _ ix =>
      obtain ⟨a,ha,b,hb,rfl⟩ := ix
      exact ⟨_,act b hb _ (L.inv_mem ha),_,H.inv_mem hb,by rw [tw]; group⟩
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := p _ hx
  obtain ⟨c,hc,d,hd,rfl⟩ := p _ hy
  have ea : a*b*(c*d) = a * twist b⁻¹ c * (b*d) := by rw [tw]; group
  have ec : c*d*(a*b) = c * twist d⁻¹ a * (d*b) := by rw [tw]; group
  rw [commutatorElement_def,mul_assoc (_ * _ * (_ * _)),← mul_inv_rev,ea,ec,(comm d hd b hb).eq,
    mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact L.mul_mem (L.mul_mem ha (act _ (H.inv_mem hb) c hc))
    (L.inv_mem (L.mul_mem hc (act _ (H.inv_mem hd) a ha)))

variable {s : Site → G} {u : Bool → G} {k : Site → Site → G} {b z : G}

def shiftGroup (s : Site → G) (h : Shifts s) : Subgroup G where
  carrier := Set.range s
  one_mem' := ⟨0,h.zero⟩
  mul_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨_,h.add i j⟩
  inv_mem' := by rintro _ ⟨i,rfl⟩; exact ⟨_,h.neg i⟩

theorem Full.length (h : Full s u k b z)
    (generate : ∀ H : Subgroup G, (∀ i, s i ∈ H) → (∀ e, u e ∈ H) → b ∈ H → z ∈ H → H = ⊤) :
    derivedSeries G 5 = ⊥ := by
  let N := kernel k b z
  let B := rotations k b
  let U := signs s u
  let T := shiftGroup s h.toShifts
  have e : N ⊔ B ⊔ U ⊔ T = ⊤ := by
    apply generate
    · exact fun i => Subgroup.mem_sup_right (show s i ∈ T from ⟨i,rfl⟩)
    · exact fun e => Subgroup.mem_sup_left (Subgroup.mem_sup_right (h.gen_mem e))
    · exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_sup_right (basic_mem _ _)))
    · exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_sup_left ker_base))
  have e1 : derivedSeries G 1 ≤ N ⊔ B ⊔ U := by
    rw [derivedSeries_succ,derivedSeries_zero,← e]
    apply abelian_step
    · rintro _ ⟨i,rfl⟩
      have rb : ∀ x ∈ B, twist (s i) x ∈ B := fun _ hx => h.slideR i hx
      exact move_join _ U _ (move_join _ B _ (ker_move (h.fixedZ i) rb) rb) (h.stable i)
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact h.toShifts.comm _ _
  have e2 : derivedSeries G 2 ≤ N ⊔ B := by
    rw [derivedSeries_succ]
    apply (Subgroup.commutator_mono e1 e1).trans
    apply abelian_step
    · intro q hq
      have rb : ∀ x ∈ B, twist q x ∈ B := fun _ hx => h.act hq hx
      exact move_join _ B _ (ker_move (h.signsZ _ hq) rb) rb
    · exact fun _ hx _ hy => h.commute hx hy
  have e3 : derivedSeries G 3 ≤ N := by
    rw [derivedSeries_succ]
    exact (Subgroup.commutator_mono e2 e2).trans (abelian_step _ _
      (fun _ hq => ker_conj hq) (fun _ hx _ hy => h.commR hx hy))
  have e4 : derivedSeries G 4 ≤ ⁅N,N⁆ := Subgroup.commutator_mono e3 e3
  exact le_bot_iff.mp ((Subgroup.commutator_mono e4 e4).trans h.ker_bound.le)

end Kourovka1917

/-! # The finite list of shift and sign relators -/

namespace Kourovka1917
open Kourovka1917.Lattice

abbrev Letters := Fin 8
abbrev Words := FreeGroup Letters
abbrev Small := {i : Site // Near i}
abbrev Support := {r : List Site // r ∈ relations}

instance : Finite Small := near_finite
instance : Finite Support := List.finite_toSet relations

variable {G H : Type*} [Group G] [Group H]

def Holds (f : G →* H) (S : Set G) := ∀ x ∈ S, f x = 1

theorem Holds.union (f : G →* H) (S T : Set G) :
    Holds f (S ∪ T) ↔ Holds f S ∧ Holds f T := by
  constructor
  · exact fun h => ⟨fun _ hx => h _ (Or.inl hx),fun _ hx => h _ (Or.inr hx)⟩
  · rintro ⟨a,b⟩ x (h|h)
    · exact a _ h
    · exact b _ h

theorem Holds.singleton (f : G →* H) (x : G) : Holds f {x} ↔ f x = 1 := by simp [Holds]
theorem Holds.range {I : Type*} (f : G →* H) (g : I → G) :
    Holds f (Set.range g) ↔ ∀ i, f (g i) = 1 := by simp [Holds]

def equation (x y : G) := x * y⁻¹
def central (x y : G) := equation (x*y) (y*x)

theorem eq_word (f : G →* H) (x y : G) :
    f (equation x y) = 1 ↔ f x = f y := by simp [equation,mul_inv_eq_one]
theorem comm_word (f : G →* H) (x y : G) :
    f (central x y) = 1 ↔ Commute (f x) (f y) := by rw [central,eq_word,map_mul,map_mul]; rfl

def steps (x : Letters → G) (i : Site) := shifts (x 0) (x 1) (x 2) (x 3) i
def base (x : Letters → G) (e : Bool) := if e then x 5 else x 4

theorem steps_map (f : G →* H) (x : Letters → G) (i : Site) :
    f (steps x i) = steps (f ∘ x) i := shifts_map _ _ _ _ _ _
theorem base_map (f : G →* H) (x : Letters → G) (e : Bool) :
    f (base x e) = base (f ∘ x) e := by cases e <;> rfl
theorem sign_map (f : G →* H) (x : Letters → G) (e : Bool) (i : Site) :
    f (signAt (steps x) (base x) e i) = signAt (steps (f ∘ x)) (base (f ∘ x)) e i := by
  rw [signAt,signAt,tw_map,steps_map,base_map]

def frameWords (x : Letters → G) : Set G :=
  {central (x 0) (x 1)} ∪ {central (x 0) (x 2)} ∪ {central (x 0) (x 3)} ∪
    {central (x 1) (x 2)} ∪ {central (x 1) (x 3)} ∪ {central (x 2) (x 3)}

def signWords (x : Letters → G) : Set G :=
  let t := signAt (steps x) (base x)
  frameWords x ∪
    Set.range (fun e => (base x e)^2) ∪
    Set.range (fun p : Bool × Bool × Small => central (base x p.1) (t p.2.1 p.2.2.val)) ∪
    Set.range (fun p : Bool × Support => (p.2.val.map (t p.1)).prod) ∪
    {base x false * t false A * t false B}

theorem finite_signWords (x : Letters → G) : (signWords x).Finite := by
  unfold signWords frameWords
  repeat' first | apply Set.Finite.union | apply Set.finite_singleton | apply Set.finite_range

theorem frame_iff (f : G →* H) (x : Letters → G) :
    Holds f (frameWords x) ↔ Shifts (steps (f ∘ x)) := by
  simp only [frameWords,Holds.union,Holds.singleton,comm_word]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩
    exact Frame.shifts ⟨a,b,c,d,e,g⟩
  · intro h
    obtain ⟨a,b,c,d⟩ := shifts_frame (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3))
    have q (i j) := h.comm i j
    unfold steps at q
    simp only [Function.comp_apply] at q
    exact ⟨⟨⟨⟨⟨by simpa only [a,b] using q A B,by simpa only [a,c] using q A C⟩,
      by simpa only [a,d] using q A D⟩,by simpa only [b,c] using q B C⟩,
      by simpa only [b,d] using q B D⟩,by simpa only [c,d] using q C D⟩

theorem signs_iff (f : G →* H) (x : Letters → G) :
    Holds f (signWords x) ↔ SignRules (steps (f ∘ x)) (base (f ∘ x)) := by
  simp only [signWords,Holds.union,frame_iff,Holds.singleton,Holds.range,comm_word,map_pow,
    map_list_prod,List.map_map,Function.comp_def,sign_map,base_map,map_mul]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    exact ⟨a,b,fun i j p hp => c (i,j,⟨p,hp⟩),fun i r hr => d (i,⟨r,hr⟩),e⟩
  · intro h
    exact ⟨⟨⟨⟨h.toShifts,h.order⟩,fun p => h.near _ _ _ p.2.2.property⟩,
      fun p => h.rel _ _ p.2.property⟩,h.linear⟩

def initial : Set Words := signWords FreeGroup.of

theorem initial_rules : SignRules (steps PresentedGroup.of) (base PresentedGroup.of)
    (G:=PresentedGroup initial) :=
  (signs_iff (PresentedGroup.mk initial) FreeGroup.of).mp fun _ h => PresentedGroup.one_of_mem h

theorem descends (R : Set Words) (f : Words →* G) (h : Holds f R) :
    ∃ p : PresentedGroup R →* G, ∀ x, p (PresentedGroup.mk R x) = f x := by
  let y := f ∘ FreeGroup.of
  have e : FreeGroup.lift y = f := by ext i; simp [y]
  have a : ∀ r ∈ R, FreeGroup.lift y r = 1 := by rw [e]; exact h
  exact ⟨PresentedGroup.toGroup a,fun x => (show FreeGroup.lift y x = _ from DFunLike.congr_fun e x)⟩

/-- Choose words once, in the group given by just the sign and shift relations. -/
theorem universal_words :
    ∃ w : Site → Site → Words, ∀ {H : Type} [Group H] (f : Words →* H), Holds f initial →
      ProductRules (steps (f ∘ FreeGroup.of)) (base (f ∘ FreeGroup.of)) (fun i j => f (w i j)) := by
  obtain ⟨k,hk⟩ := initial_rules.products
  choose w hw using fun i j => PresentedGroup.mk_surjective initial (k i j)
  refine ⟨w,?_⟩
  intro H _ f hf
  obtain ⟨p,hp⟩ := descends initial f hf
  have ep : (fun i j => f (w i j)) = (fun i j => p (k i j)) := by
    funext i j
    rw [← hp,hw]
  let x : Letters → PresentedGroup initial := PresentedGroup.of
  have ey : f ∘ FreeGroup.of = p ∘ x := by funext i; exact (hp _).symm
  rw [ep,ey]
  have ht := hk.toTable.map p
  have et : (fun i => p (steps x i)) = steps (p ∘ x) := funext (steps_map p x)
  have eu : (fun i => p (base x i)) = base (p ∘ x) := funext (base_map p x)
  refine ⟨?_,?_,?_⟩
  · rw [← et,← eu]; exact ht
  · intro i j
    have hh := hk.mem i j
    generalize k i j = g at hh ⊢
    induction hh using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨e,d,rfl⟩ := hg
      rw [sign_map]; exact SignRules.at_mem _ _
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ix iy => rw [map_mul]; exact Subgroup.mul_mem _ ix iy
    | inv _ _ ix => rw [map_inv]; exact Subgroup.inv_mem _ ix
  · intro j g r hr
    simpa only [map_list_prod,List.map_map,Function.comp_def,map_one] using congrArg p (hk.column j g r hr)

end Kourovka1917

/-!
# A single finite presentation

For two coordinates x,y the four characters are indexed by the two
bits of a linear form. In characteristic three the sign of xy is
-1 - χ(x) - χ(y) + χ(x+y). This is the only nonlinear row needed.
Conjugating by each linear form gives every other nonlinear row.
The displayed relators include these translates explicitly.
-/

namespace Kourovka1917
open Kourovka1917.Lattice

variable {G H : Type*} [Group G] [Group H]

def fixedWords (x : Letters → G) (g : G) : Set G :=
  {central g (x 0)} ∪ {central g (x 1)} ∪ {central g (x 2)} ∪ {central g (x 3)}

def row (k : Site → Site → G) (i : Site) (p : Bool × Bool) :=
  (if p.1 then k 0 0 else 1) * (if p.2 then k i i else 1)

theorem row_map (f : G →* H) (k : Site → Site → G) (i : Site) (p : Bool × Bool) :
    f (row k i p) = row (fun j l => f (k j l)) i p := by
  rcases p with ⟨p,q⟩
  cases p <;> cases q <;> simp [row]

def finalWords (x : Letters → G) (k : Site → Site → G) : Set G :=
  let b := x 6
  let z := x 7
  let l := left b (k 0 0)
  let r := right b (k 0 0)
  {b^3} ∪ fixedWords x b ∪ {central b (twist (k 0 0) b)} ∪
    Set.range (fun p : Small × (Bool × Bool) × (Bool × Bool) =>
      central (twist (row k p.1.val p.2.1) b) (twist (row k p.1.val p.2.2) b)) ∪
    Set.range (fun p : Small × (Bool × Bool) =>
      equation (twist (k 0 p.1.val * row k p.1.val p.2) b)
        (twist (row k p.1.val p.2) (l * twist (k p.1.val p.1.val) r))) ∪
    fixedWords x z ∪ Set.range (fun i : Bool => central z (base x i)) ∪
    {central z (twist b z)} ∪ {central (diff z l) r} ∪ {central (diff z r) l}

def rels (w : Site → Site → Words) : Set Words := initial ∪ finalWords FreeGroup.of w

theorem finite_rels (w : Site → Site → Words) : (rels w).Finite := by
  apply Set.Finite.union (finite_signWords _)
  unfold finalWords fixedWords
  repeat' first | apply Set.Finite.union | apply Set.finite_singleton | apply Set.finite_range

theorem fixed_iff (f : G →* H) (x : Letters → G) (g : G) :
    Holds f (fixedWords x g) ↔ ∀ i, twist (steps (f ∘ x) i) (f g) = f g := by
  simp only [fixedWords,Holds.union,Holds.singleton,comm_word,tw_fix,steps,Function.comp_apply]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ i
    exact (((a.zpow_right i.a).mul_right (b.zpow_right i.b)).mul_right
      (c.zpow_right i.c)).mul_right (d.zpow_right i.d)
  · intro h
    obtain ⟨a,b,c,d⟩ := shifts_frame (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3))
    exact ⟨⟨⟨by simpa only [a] using h A,by simpa only [b] using h B⟩,
      by simpa only [c] using h C⟩,by simpa only [d] using h D⟩

theorem diff_map (f : G →* H) (z x : G) : f (diff z x) = diff (f z) (f x) := by simp [diff]

structure Last (x : Letters → G) (k : Site → Site → G) : Prop where
  cube : (x 6)^3 = 1
  fixed : ∀ i, twist (steps x i) (x 6) = x 6
  single : Commute (x 6) (twist (k 0 0) (x 6))
  characters : ∀ i, Near i → ∀ p q,
    Commute (twist (row k i p) (x 6)) (twist (row k i q) (x 6))
  expansion : ∀ i, Near i → twist (k 0 i) (x 6) =
    left (x 6) (k 0 0) * twist (k i i) (right (x 6) (k 0 0))
  fixedZ : ∀ i, twist (steps x i) (x 7) = x 7
  genZ : ∀ e, Commute (x 7) (base x e)
  along : Commute (x 7) (twist (x 6) (x 7))
  leftZ : Commute (diff (x 7) (left (x 6) (k 0 0))) (right (x 6) (k 0 0))
  rightZ : Commute (diff (x 7) (right (x 6) (k 0 0))) (left (x 6) (k 0 0))

theorem last_iff (f : G →* H) (x : Letters → G) (k : Site → Site → G) :
    Holds f (finalWords x k) ↔ Last (f ∘ x) (fun i j => f (k i j)) := by
  simp only [finalWords,Holds.union,Holds.singleton,Holds.range,fixed_iff,eq_word,comm_word,
    base_map,map_pow,tw_map,left_map,right_map,diff_map,row_map,map_mul f,tw_mul]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,h⟩,j⟩,l⟩,r⟩
    exact ⟨a,b,c,fun i hi p q => d (⟨i,hi⟩,p,q),fun i hi =>
      (twist _).injective (e (⟨i,hi⟩,false,false)),g,h,j,l,r⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.cube,h.fixed⟩,h.single⟩,fun p => h.characters _ p.1.property _ _⟩,
      fun p => congrArg (twist _) (h.expansion _ p.1.property)⟩,h.fixedZ⟩,
      h.genZ⟩,h.along⟩,h.leftZ⟩,h.rightZ⟩

theorem Last.full {x : Letters → G} {k : Site → Site → G} (h : Last x k)
    (a : SignRules (steps x) (base x)) (c : ProductRules (steps x) (base x) k) :
    Full (steps x) (base x) k (x 6) (x 7) := by
  have simplify_pair (i : Site) (hi : Near i) : Split (x 6) (k 0 0) (k i i) (k 0 i) :=
    Split.of_expansion ⟨h.cube,a.square _ (c.mem _ _),h.single⟩
      (a.commute (c.mem _ _) (c.mem _ _)) (a.commute (c.mem _ _) (c.mem _ _)) (h.expansion i hi)
  have p : Lamps (steps x) (base x) k (x 6) := ⟨a,c,h.cube,h.fixed,h.single,simplify_pair⟩
  refine ⟨p,h.fixedZ,?_,h.along,⟨(p.simple 0).both,h.leftZ,h.rightZ⟩⟩
  intro q hq
  rw [tw_fix]
  induction hq using Subgroup.closure_induction with
  | mem q hq =>
    obtain ⟨e,i,rfl⟩ := hq
    have he := tw_comm (steps x i) (h.genZ e)
    rw [h.fixedZ] at he
    exact he
  | one => exact Commute.one_right _
  | mul _ _ _ _ ix iy => exact ix.mul_right iy
  | inv _ _ ih => exact ih.inv_right

def Uniform (w : Site → Site → Words) : Prop :=
  ∀ {H : Type} [Group H] (f : Words →* H), Holds f initial →
      ProductRules (steps (f ∘ FreeGroup.of)) (base (f ∘ FreeGroup.of)) (fun i j => f (w i j))

theorem Uniform.length {w : Site → Site → Words} (hw : Uniform w) :
    derivedSeries (PresentedGroup (rels w)) 5 = ⊥ := by
  let x : Letters → PresentedGroup (rels w) := PresentedGroup.of
  let f := PresentedGroup.mk (rels w)
  have hf : Holds f (rels w) := fun _ hr => PresentedGroup.one_of_mem hr
  obtain ⟨a,c⟩ := (Holds.union _ _ _).mp hf
  have h := ((last_iff _ _ _).mp c).full ((signs_iff f FreeGroup.of).mp a) (hw f a)
  apply h.length
  intro H hs hu hb hz
  have ht : ∀ i, steps x i ∈ H := hs
  obtain ⟨e₀,e₁,e₂,e₃⟩ := shifts_frame (x 0) (x 1) (x 2) (x 3)
  unfold steps at ht
  apply top_unique
  intro g _
  apply PresentedGroup.generated_by (rels w) H _ g
  intro i
  change x i ∈ H
  fin_cases i
  · exact e₀ ▸ ht A
  · exact e₁ ▸ ht B
  · exact e₂ ▸ ht C
  · exact e₃ ▸ ht D
  · exact hu false
  · exact hu true
  · exact hb
  · exact hz

theorem Uniform.lift {w : Site → Site → Words} (hw : Uniform w)
    {M : Type} [Group M] (x : Letters → M) (k : Site → Site → M)
    (h : SignRules (steps x) (base x)) (a : Table (steps x) (base x) k) (c : Last x k) :
    ∃ f : PresentedGroup (rels w) →* M, ∀ i, f (PresentedGroup.of i) = x i := by
  let p : Words →* M := FreeGroup.lift x
  have he : p ∘ FreeGroup.of = x := by funext i; simp [p]
  have hi : Holds p initial := by rw [initial,signs_iff,he]; exact h
  have hp := hw p hi
  rw [he] at hp
  have eh : Holds p (rels w) := by
    rw [rels,Holds.union,last_iff,he,hp.toTable.unique a]
    exact ⟨hi,c⟩
  exact ⟨PresentedGroup.toGroup eh,fun _ => PresentedGroup.toGroup.of eh⟩

end Kourovka1917

/-! # Checking all the relators in each finite permutation model -/

namespace Kourovka1917
open Kourovka1917.Lattice
open Multiplicative

variable {Y : Type}

def origin (x : Point Y) : Zline := if x.2 = 0 then ofAdd 1 else 1
def push (Y : Type) := trans (origin : Point Y → Zline)
def vector (f : Y → Trit) (x : Point Y) : Zline := (origin x)⁻¹ * origin (cycle f x)

theorem push_move (σ : Equiv.Perm Y) : twist (moveBy σ) (push Y) = push Y := by
  rw [moveBy,push,trans_tw]
  rfl

theorem push_sign (q : Y → Bit) : twist (sign q) (push Y) = push Y := by
  rw [sign,push,trans_tw]
  apply congrArg trans
  funext x
  change (if flipBit (q x.1) x.2 = 0 then ofAdd (1:ℤ) else 1) =
    (if x.2 = 0 then ofAdd (1:ℤ) else 1)
  by_cases h : q x.1 = 0 <;> simp [flipBit,h]

theorem push_turn (f : Y → Trit) : Commute (push Y) (twist (turn f) (push Y)) := by
  rw [push,turn,trans_tw]
  exact (Commute.all _ _).map trans

theorem push_diff (f : Y → Trit) : diff (push Y) (turn f) = trans (vector f) := by
  rw [diff_eq,push,turn,trans_tw,← map_inv,← map_mul]
  rfl

theorem push_disjoint (f g : Y → Trit) (h : ∀ i, f i = 0 ∨ g i = 0) :
    Commute (diff (push Y) (turn f)) (turn g) := by
  rw [← tw_fix,push_diff,turn,trans_tw]
  apply congrArg trans
  funext x
  change (origin (x.1,x.2+g x.1))⁻¹ * origin (x.1,x.2+g x.1+f x.1) =
    (origin (x.1,x.2))⁻¹ * origin (x.1,x.2+f x.1)
  rcases h x.1 with a|a
  · rw [a,add_zero,add_zero,inv_mul_cancel,inv_mul_cancel]
  · rw [a,add_zero]

theorem turn_split (f : Y → Trit) (q r : Y → Bit) :
    Split (turn f) (sign q) (sign r) (sign (q*r)) := by
  constructor
  · rw [left_turn,turn_tw]
    apply congrArg turn; funext y
    by_cases h : q y = 0 <;> simp [mask,h,flipBit]
  · rw [right_turn,turn_tw,turn_tw]
    apply congrArg turn; funext y
    by_cases h : q y = 1 <;> simp [mask,h,flipBit]

theorem sign_sum (l : List Site) (p : Site → Y → Bit) :
    (l.map fun i => sign (p i)).prod = sign (l.map p).sum := by
  induction l with
  | nil => exact sign_zero.symm
  | cons i l ih => rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.sum_cons,sign_add]

theorem obs_diag (f : Y → Bit) : f*f = f := by
  funext i
  exact (show ∀ a : Bit, a*a=a by decide +kernel) (f i)

namespace Sample
variable (a : Sample Y)

def prodSign (i j : Site) := sign (a.obs i * a.obs j)
def assign : Letters → Model Y :=
  ![moveBy (a.move A),moveBy (a.move B),moveBy (a.move C),moveBy (a.move D),
    a.prodSign 0 0,a.prodSign A 0,turn 1,push Y]

theorem step_eq (i : Site) : steps a.assign i = moveBy (a.move i) := ((move_shifts a).unique i).symm
theorem base_eq (e : Bool) : base a.assign e = a.prodSign (if e then A else 0) 0 := by
  cases e <;> rfl

theorem prod_shift (i j g : Site) :
    a.prodSign (i+g) (j+g) = twist (steps a.assign g) (a.prodSign i j) := by
  rw [a.step_eq,prodSign,prodSign,sign_move]
  apply congrArg sign; funext y; simp [a.slide]

theorem prod_table : Table (steps a.assign) (base a.assign) a.prodSign where
  first := rfl
  second := rfl
  sym i j := by rw [prodSign,prodSign,mul_comm]
  shift := a.prod_shift
  b i j := by
    unfold prodSign
    rw [← sign_add,← add_mul,show a.obs (i+B) = _ from funext (a.b i)]
    rfl
  c i j := by
    unfold prodSign
    rw [← sign_add,← sign_add,← add_mul,← add_mul,show a.obs (i+C) = _ from funext (a.c i)]
    rfl
  d i j := by
    unfold prodSign
    rw [← sign_add,← sign_add,← add_mul,← add_mul,show a.obs (i+D) = _ from funext (a.d i)]
    rfl

theorem prod_rel (i j : Site) (r : List Site) (hr : r ∈ relations) :
    (r.map fun n => a.prodSign (i+n) (j+n)).prod = 1 := by
  let p (n : Site) := a.obs (i+n) * a.obs (j+n)
  have hz : (r.map p).sum = 0 := by
    funext y
    have e (l : List Site) : (l.map p).sum y = (l.map (fun n => p n y)).sum := by
      induction l with
      | nil => rfl
      | cons n l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Pi.add_apply,ih]
    rw [e]; exact a.quad i j y r hr
  exact (sign_sum r p).trans (by rw [hz,sign_zero])

theorem prod_rules : SignRules (steps a.assign) (base a.assign) := by
  have he (e i) : signAt (steps a.assign) (base a.assign) e i =
      a.prodSign ((if e then A else 0)+i) (0+i) := by rw [signAt,a.base_eq,← a.prod_shift]
  constructor
  · rw [show steps a.assign = _ from funext a.step_eq]; exact move_shifts _
  · intro e
    rw [a.base_eq,prodSign,pow_two,← sign_add]
    have hs (p : Y → Bit) : p+p = 0 := funext (fun y => CharTwo.add_self_eq_zero (p y))
    rw [hs,sign_zero]
  · intro e f i _
    rw [he,a.base_eq]; exact sign_comm _ _
  · intro e r hr
    rw [List.map_congr_left (fun i _ => he e i)]
    exact a.prod_rel _ _ r hr
  · rw [← a.prod_table.first,← a.prod_table.diag,← a.prod_table.diag]
    unfold prodSign
    rw [obs_diag,obs_diag,obs_diag,← sign_add,← sign_add]
    have hh : a.obs 0 + a.obs A + a.obs B = 0 := by
      funext y
      have eh := a.b 0 y
      rw [zero_add,zero_add] at eh
      rw [Pi.add_apply,Pi.add_apply,eh,add_comm (a.obs A y),CharTwo.add_self_eq_zero]; rfl
    rw [hh,sign_zero]

theorem last_rules : Last a.assign a.prodSign := by
  constructor
  · change (turn (1 : Y → Trit))^3 = 1
    rw [pow_succ,pow_two,← turn_add,← turn_add]
    have he : (1:Y → Trit) + 1 + 1 = 0 := funext (fun _ => by exact (show (1:Trit)+1+1=0 by decide))
    rw [he,turn_zero]
  · intro i
    change twist _ (turn 1) = turn 1
    rw [a.step_eq,turn_move]; rfl
  · change Commute (turn 1) (twist _ (turn 1))
    rw [prodSign,turn_tw]; exact turn_comm _ _
  · intro i _ p q
    have er (j : Bool × Bool) : ∃ r, row a.prodSign i j = sign r := by
      rcases j with ⟨j,l⟩
      cases j <;> cases l <;> simp only [row, Bool.false_eq_true, ↓reduceIte,one_mul,mul_one,prodSign]
      · exact ⟨0,sign_zero.symm⟩
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
      · exact ⟨_,(sign_add _ _).symm⟩
    obtain ⟨r,hr⟩ := er p
    obtain ⟨s,hs⟩ := er q
    change Commute (twist _ (turn 1)) (twist _ (turn 1))
    rw [hr,hs,turn_tw,turn_tw]; exact turn_comm _ _
  · intro i _
    have ht : Split (a.assign 6) (a.prodSign 0 0) (a.prodSign i i) (a.prodSign 0 i) := by
      change Split (turn 1) _ _ _
      unfold prodSign; rw [obs_diag,obs_diag]
      exact turn_split _ _ _
    apply ht.prod
    constructor
    · change (turn (1 : Y → Trit))^3 = 1
      rw [pow_succ,pow_two,← turn_add,← turn_add]
      have he : (1:Y → Trit) + 1 + 1 = 0 := funext (fun _ => by exact (show (1:Trit)+1+1=0 by decide))
      rw [he,turn_zero]
    · exact a.prod_rules.order false
    · change Commute (turn 1) (twist _ (turn 1))
      rw [prodSign,turn_tw]; exact turn_comm _ _
  · intro i; rw [a.step_eq]; exact push_move _
  · intro e; rw [← tw_fix,a.base_eq]; exact push_sign _
  · exact push_turn _
  · change Commute (diff (push Y) (left (turn 1) (a.prodSign 0 0))) (right (turn 1) (a.prodSign 0 0))
    rw [prodSign,left_turn,right_turn]
    apply push_disjoint
    intro i; unfold mask; split <;> simp_all
  · change Commute (diff (push Y) (right (turn 1) (a.prodSign 0 0))) (left (turn 1) (a.prodSign 0 0))
    rw [prodSign,left_turn,right_turn]
    apply push_disjoint
    intro i; unfold mask; split <;> simp_all

theorem realization {w : Site → Site → Words} (hw : Uniform w) :
    ∃ f : PresentedGroup (rels w) →* Model Y, ∀ i, f (PresentedGroup.of i) = a.assign i :=
  hw.lift a.assign a.prodSign a.prod_rules a.prod_table a.last_rules

end Sample
end Kourovka1917

/-! # Producing a unit translation at each nonzero position -/

namespace Kourovka1917
open Kourovka1917.Lattice
open Multiplicative

variable {Y : Type} {G : Type*} [Group G]

theorem range_steps (a : Sample Y) (H : Subgroup (Model Y))
    (h : ∀ i, a.assign i ∈ H) (n : Site) : moveBy (a.move n) ∈ H := by
  rw [← a.step_eq]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.zpow_mem (h 0) n.a)
    (H.zpow_mem (h 1) n.b)) (H.zpow_mem (h 2) n.c)) (H.zpow_mem (h 3) n.d)

theorem range_obs (a : Sample Y) (H : Subgroup (Model Y))
    (h : ∀ i, a.assign i ∈ H) (n : Site) : sign (a.obs n) ∈ H := by
  have hs := range_steps a H h n
  have h0 : sign (a.obs 0 * a.obs 0) ∈ H := h 4
  rw [obs_diag] at h0
  have hh : twist (moveBy (a.move n)) (sign (a.obs 0)) ∈ H := by
    rw [tw]; exact H.mul_mem (H.mul_mem (H.inv_mem hs) h0) hs
  rw [sign_move] at hh
  simpa only [a.slide,zero_add] using hh

theorem range_mask (H : Subgroup (Model Y)) (q : Y → Bit) (f : Y → Trit)
    (hq : sign q ∈ H) (hf : turn f ∈ H) (a : Bit) : turn (mask a q f) ∈ H := by
  have h : twist (sign q) (turn f) ∈ H := by rw [tw]; exact H.mul_mem (H.mul_mem (H.inv_mem hq) hf) hq
  rcases (show ∀ i : Bit, i = 0 ∨ i = 1 by decide +kernel) a with rfl|rfl
  · rw [← left_turn]; exact H.inv_mem (H.mul_mem hf h)
  · rw [← right_turn]; exact H.inv_mem (H.mul_mem hf (H.inv_mem h))

theorem select_one (a : Sample Y) (H : Subgroup (Model Y))
    (h : ∀ i, a.assign i ∈ H) (y : Y) (S : Finset Y) :
    ∃ f : Y → Trit, turn f ∈ H ∧ f y = 1 ∧ ∀ t ∈ S, t ≠ y → f t = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,h 6,rfl,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨f,hf,e,hg⟩ := ih
    by_cases he : x = y
    · refine ⟨f,hf,e,?_⟩
      intro t ht hn
      exact hg _ ((Finset.mem_insert.mp ht).resolve_left (he ▸ hn)) hn
    obtain ⟨i,hi⟩ := a.separate _ _ he
    refine ⟨_,range_mask H _ _ (range_obs a H h i) hf (a.obs i y),by simp [mask,e],?_⟩
    intro t ht hn
    rcases Finset.mem_insert.mp ht with rfl|ht
    · simp [mask,hi]
    · simp [mask,hg t ht hn]

theorem single_turn [Finite Y] (a : Sample Y) (H : Subgroup (Model Y))
    (h : ∀ i, a.assign i ∈ H) (y : Y) (e : Trit) (he : e ≠ 0) :
    ∃ f : Y → Trit, turn f ∈ H ∧ f y = -e ∧ ∀ t, t ≠ y → f t = 0 := by
  let _ := Fintype.ofFinite Y
  obtain ⟨f,hf,h1,h0⟩ := select_one a H h y Finset.univ
  rcases (show ∀ e : Trit, e ≠ 0 → e = 1 ∨ e = -1 by decide +kernel) e he with rfl|rfl
  · exact ⟨-f,by rw [turn_neg]; exact H.inv_mem hf,by rw [Pi.neg_apply,h1],
      fun t ht => by rw [Pi.neg_apply,h0 t (Finset.mem_univ _) ht,neg_zero]⟩
  · exact ⟨f,hf,by rw [neg_neg,h1],fun t ht => h0 t (Finset.mem_univ _) ht⟩

theorem unit_vectors [Finite Y] (a : Sample Y) (H : Subgroup (Model Y))
    (h : ∀ i, a.assign i ∈ H) (p : Point Y) (hp : p.2 ≠ 0) :
    ∃ v : Point Y → Zline, trans v ∈ H ∧ v p = ofAdd 1 ∧ ∀ t, t.2 ≠ 0 → t ≠ p → v t = 1 := by
  obtain ⟨f,hf,hp',ho⟩ := single_turn a H h p.1 p.2 hp
  have hz : push Y ∈ H := h 7
  have eq (t : Point Y) (ht : t.2 ≠ 0) :
      vector f t = if t.2 + f t.1 = 0 then ofAdd 1 else 1 := by
    simp [vector,origin,cycle,ht]; rfl
  refine ⟨vector f,?_,by rw [eq p hp,hp',add_neg_cancel,ite_eq_left rfl],?_⟩
  · rw [← push_diff,diff]
    exact H.mul_mem (H.inv_mem hz) (H.mul_mem (H.mul_mem (H.inv_mem hf) hz) hf)
  · intro t ht hn
    rw [eq t ht,ite_eq_right]
    by_cases h1 : t.1 = p.1
    · rw [h1,hp',← sub_eq_add_neg]
      exact sub_ne_zero.mpr (fun h2 => hn (Prod.ext h1 h2))
    · rw [ho _ h1,add_zero]; exact ht

theorem basis_surj {n : ℕ} (f : G →* (Fin n → Zline))
    (h : ∀ i : Fin n, Pi.mulSingle (M:=fun _ : Fin n => Zline) i (ofAdd (1:ℤ)) ∈ f.range) : Function.Surjective f := by
  intro v
  change v ∈ f.range
  have e : v = ∏ i, Pi.mulSingle (M:=fun _ : Fin n => Zline) i (v i) := by
    funext j
    rw [Finset.prod_apply]
    simp [Pi.mulSingle_apply,Finset.prod_ite_eq]
  rw [e]
  apply Subgroup.prod_mem
  intro i _
  have hm := f.range.zpow_mem (h i) (v i).toAdd
  rwa [← Pi.mulSingle_zpow,← ofAdd_zsmul,zsmul_eq_mul,mul_one,Int.cast_id,ofAdd_toAdd] at hm

end Kourovka1917

/-! # Arbitrarily large finite samples from primitive elements -/

namespace Kourovka1917
open Kourovka1917.Lattice

theorem field_sample (K : Type*) [Field K] [Algebra Bit K] [Finite K] (hc : 9 ≤ Nat.card K) :
    Nonempty (Sample K) := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α:=Kˣ)
  have large : 7 < orderOf t := by rw [orderOf_eq_card_of_forall_mem_zpowers ht,Nat.card_units]; omega
  have h2 : (2:K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap Bit K) (show (2:Bit) = 0 by decide)
  have no (n : ℕ) (hn : 0 < n) (hm : n ≤ 7) (he : (t : K)^n = 1) : False := by
    have hu : t^n = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using he)
    exact (not_le_of_gt large) ((orderOf_le_of_pow_eq_one hn hu).trans hm)
  have hb : IsUnit ((t:K)+1) := by
    rw [isUnit_iff_ne_zero]
    intro h
    apply no 1 (by decide) (by decide)
    linear_combination h - h2
  have hc' : IsUnit ((t:K)^2+t+1) := by
    rw [isUnit_iff_ne_zero]
    intro h
    apply no 3 (by decide) (by decide)
    linear_combination ((t:K)-1)*h
  have hd : IsUnit ((t:K)^3+t+1) := by
    rw [isUnit_iff_ne_zero]
    intro h
    apply no 7 (by decide) (by decide)
    linear_combination ((t:K)^4-t^2-(t:K)+1)*h + ((t:K)^2-1)*h2
  obtain ⟨v,hv,hA⟩ := orbit_exists _ t.isUnit hb hc' hd
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one Bit (one_ne_zero : (1:K) ≠ 0)
  refine ⟨fromField v hv p hp ?_⟩
  intro y hy
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (ht (Units.mk0 y hy)))
  have he (i : ℕ) : v (i • A) = (t:K)^i := by
    induction i with
    | zero => rw [zero_nsmul,hv.zero,pow_zero]
    | succ i ih => rw [succ_nsmul,hv.add,ih,hA,pow_succ]
  exact ⟨n • A, by rw [he,← Units.val_pow_eq_pow_val,hn]; rfl⟩

theorem samples (m : ℕ) (hm : 1 ≤ m) :
    ∃ Y : Type, Finite Y ∧ Nat.card Y = 2^(4*m) ∧ Nonempty (Sample Y) := by
  have eq := GaloisField.card 2 (4*m) (by omega)
  refine ⟨GaloisField 2 (4*m),inferInstance,eq,field_sample _ ?_⟩
  rw [eq]
  exact (show 9 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Kourovka1917

/-! # Free abelian quotients on finite-index subgroups -/

namespace Kourovka1917
open SemidirectProduct
open Kourovka1917.Lattice

variable {Y : Type} {G : Type*} [Group G]

def linHom (f : G →* Model Y) : G →* Equiv.Perm (Point Y) := rightHom.comp f

def project (f : G →* Model Y) {n : ℕ} (p : Fin n → Point Y) :
    (linHom f).ker →* (Fin n → Zline) where
  toFun x i := (f x.val).left (p i)
  map_one' := by funext i; rw [Subgroup.coe_one,map_one,one_left]; rfl
  map_mul' x y := by
    have e : (f x.val).right = 1 := x.property
    funext i
    rw [Subgroup.coe_mul,map_mul,mul_left,e,map_one]
    rfl

theorem rank_bound [Finite Y] (a : Sample Y) (f : G →* Model Y)
    (h : ∀ i, a.assign i ∈ f.range) {n : ℕ} (p : Fin n ↪ Point Y)
    (h0 : ∀ i, (p i).2 ≠ 0) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ q : H →* (Fin n → Zline), Function.Surjective q := by
  classical
  let _ := Fintype.ofFinite Y
  refine ⟨(linHom f).ker,Subgroup.finiteIndex_ker _,project f p,?_⟩
  apply basis_surj
  intro i
  obtain ⟨v,⟨g,hg⟩,he,ht⟩ := unit_vectors a f.range h (p i) (h0 i)
  have hker : g ∈ (linHom f).ker := by
    change (f g).right = 1
    rw [hg]; rfl
  refine ⟨⟨g,hker⟩,?_⟩
  funext j
  change (f g).left (p j) = _
  rw [hg,trans,left_inl,Pi.mulSingle_apply]
  by_cases e : j = i
  · rw [e,ite_eq_left rfl,he]
  · rw [ite_eq_right e]; exact ht _ (h0 j) (p.injective.ne e)

def mark : Bool → Trit := fun x => if x then 1 else -1

theorem two_positions [Finite Y] (n : ℕ) (h : n ≤ 2 * Nat.card Y) :
    ∃ p : Fin n ↪ Point Y, ∀ i, (p i).2 ≠ 0 := by
  let _ := Fintype.ofFinite Y
  have hc : Fintype.card (Fin n) ≤ Fintype.card (Bool × Y) := by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,← Nat.card_eq_fintype_card]; exact h
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hc
  have hn : Function.Injective mark := by
    intro x y
    cases x <;> cases y <;> decide +kernel
  refine ⟨⟨fun i => ((p i).2,mark (p i).1),?_⟩,?_⟩
  · intro i j he
    exact p.injective (Prod.ext (hn (congrArg Prod.snd he)) (congrArg Prod.fst he))
  · intro i; exact (show ∀ a, mark a ≠ 0 by decide +kernel) _

theorem Uniform.quotient {w : Site → Site → Words} (hw : Uniform w)
    (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : n ≤ 2 * 2^(4*m)) :
    ∃ H : Subgroup (PresentedGroup (rels w)), H.FiniteIndex ∧
      ∃ q : H →* (Fin n → Multiplicative ℤ), Function.Surjective q := by
  obtain ⟨Y,hY,hc,⟨a⟩⟩ := samples m hm
  obtain ⟨p,hp⟩ := two_positions (Y:=Y) n (by rw [hc]; exact hn)
  obtain ⟨f,hf⟩ := a.realization hw
  exact rank_bound a f (fun i => ⟨_,hf i⟩) p hp

theorem Uniform.all_ranks {w : Site → Site → Words} (hw : Uniform w) (n : ℕ) :
    ∃ H : Subgroup (PresentedGroup (rels w)), H.FiniteIndex ∧
      ∃ q : H →* (Fin n → Multiplicative ℤ), Function.Surjective q := by
  apply hw.quotient (n+1) (by omega)
  have ht := Nat.lt_two_pow_self (n:=4*(n+1))
  omega

end Kourovka1917

/-! # Both answers to Kourovka Notebook 19.17 -/

namespace Kourovka1917

open Kourovka1917.Lattice

theorem Uniform.named {w : Site → Site → Words} (hw : Uniform w) :
    NotebookPresentation (rels w) := by
  have h := hw (PresentedGroup.mk initial) (fun _ hr => PresentedGroup.one_of_mem hr)
  exact ⟨w,h.first,h.second,h.sym,h.shift,h.b,h.c,h.d,rfl⟩

/-- All allowed word choices have the same image modulo the shift and sign
relations. In particular no later quotient is involved in choosing them. -/
theorem presentation_iff (R : Set Words) :
    NotebookPresentation R ↔ ∃ w, Uniform w ∧ R = rels w := by
  constructor
  · rintro ⟨w,h₀,h₁,h₂,h₃,h₄,h₅,h₆,hr⟩
    refine ⟨w,?_,hr⟩
    let q := PresentedGroup.mk initial
    have h : Table (steps (q ∘ FreeGroup.of)) (base (q ∘ FreeGroup.of))
        (fun i j => q (w i j)) := ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩
    obtain ⟨v,hv⟩ : ∃ v, Uniform v := universal_words
    have eqn := h.unique (hv q (fun _ ht => PresentedGroup.one_of_mem ht)).toTable
    intro H _ f hf
    obtain ⟨p,hp⟩ := descends initial f hf
    have e : (fun i j => f (w i j)) = (fun i j => f (v i j)) := by
      funext i j
      rw [← hp,← hp]
      exact congrArg p (congrFun (congrFun eqn i) j)
    rw [e]
    exact hv f hf
  · rintro ⟨w,hw,rfl⟩
    exact hw.named

universe u

theorem free_not_soluble (α : Type u) (hn : Nontrivial α) : ¬ Group.IsSolvable (FreeGroup α) := by
  classical
  intro hs
  obtain ⟨a,b,hne⟩ := hn.exists_pair_ne
  let σ := finRotate 5
  let τ := Equiv.swap 0 (σ 0)
  let p (i : α) := if i = a then σ else τ
  let f : FreeGroup α →* Equiv.Perm (Fin 5) := FreeGroup.lift p
  have hσ : σ ∈ f.range := ⟨FreeGroup.of a,by simp [f,p]⟩
  have hτ : τ ∈ f.range := ⟨FreeGroup.of b,by simp [f,p,hne.symm]⟩
  have hgen : Subgroup.closure ({σ,τ} : Set (Equiv.Perm (Fin 5))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by decide))
      (support_finRotate_of_le (by decide)) 0
  have htop : f.range = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact (Subgroup.closure_le _).mpr (Set.insert_subset hσ (Set.singleton_subset_iff.mpr hτ))
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective
    (MonoidHom.range_eq_top.mp htop))

/-- The bounds hold for every choice of representatives in the presentation. -/
theorem NotebookPresentation.conclusions {R : Set (FreeGroup (Fin 8))}
    (h : NotebookPresentation R) :
    R.Finite ∧
      Group.IsFinitelyPresented (PresentedGroup R) ∧
      Group.IsSolvable (PresentedGroup R) ∧
      derivedSeries (PresentedGroup R) 5 = ⊥ ∧
      (∀ m : ℕ, 1 ≤ m → ∃ H : Subgroup (PresentedGroup R), H.FiniteIndex ∧
        ∃ f : H →* (Fin (2 * 2^(4*m)) → Multiplicative ℤ), Function.Surjective f) ∧
      (∀ n : ℕ, ∃ H : Subgroup (PresentedGroup R), H.FiniteIndex ∧
        ∃ f : H →* (Fin n → Multiplicative ℤ), Function.Surjective f) ∧
      ∀ (H : Subgroup (PresentedGroup R)) (α : Type u), Nontrivial α →
        ∀ f : H →* FreeGroup α, ¬Function.Surjective f := by
  obtain ⟨w,hw,rfl⟩ := (presentation_iff R).mp h
  have hf := finite_rels w
  have hs : Group.IsSolvable (PresentedGroup (rels w)) := ⟨5,hw.length⟩
  refine ⟨hf,?_,hs,hw.length,fun m hm => hw.quotient m hm _ le_rfl,hw.all_ranks,?_⟩
  · let _ : Finite (rels w) := hf
    infer_instance
  · intro H α hn f hsurj
    exact free_not_soluble α hn (Group.isSolvable_of_surjective hsurj)

/-- One finitely presented group witnesses both answers. -/
theorem counterexample :
    ∃ R : Set (FreeGroup (Fin 8)), NotebookPresentation R ∧ R.Finite ∧
      Group.IsFinitelyPresented (PresentedGroup R) ∧
      Group.IsSolvable (PresentedGroup R) ∧
      derivedSeries (PresentedGroup R) 5 = ⊥ ∧
      (∀ m : ℕ, 1 ≤ m → ∃ H : Subgroup (PresentedGroup R), H.FiniteIndex ∧
        ∃ f : H →* (Fin (2 * 2^(4*m)) → Multiplicative ℤ), Function.Surjective f) ∧
      (∀ n : ℕ, ∃ H : Subgroup (PresentedGroup R), H.FiniteIndex ∧
        ∃ f : H →* (Fin n → Multiplicative ℤ), Function.Surjective f) ∧
      ∀ (H : Subgroup (PresentedGroup R)) (α : Type u), Nontrivial α →
        ∀ f : H →* FreeGroup α, ¬Function.Surjective f := by
  obtain ⟨w,hw⟩ : ∃ w, Uniform w := universal_words
  exact ⟨rels w,hw.named,hw.named.conclusions⟩

end Kourovka1917

end
