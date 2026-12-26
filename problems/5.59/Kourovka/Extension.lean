module
public import Kourovka.Start
public import Kourovka.Glue

/-
Proof guide to the finite extension lemma

We keep the square from the group extension argument, but construct its finite
permutation action directly. In particular no geometric developability or finite
quotient result about cube complexes is a hypothesis of this proof.

Write H for the current group, and write f for its embedding in an auxiliary group K.
The two new directions are t and s = f(g)⁻¹ t. The goal is a finite set on which H
acts faithfully by h, and permutations T, S belonging to finite p- and q-groups
containing h(A), h(B) respectively. Our shifts of labels are right shifts: the shift
by f(g) is G = h(g⁻¹). Thus the required square equation is

                         T x = S (G x).

It gives the factorization h(g) = T⁻¹ S. The difficulty is to have all the squares
close on one and the same finite set.

1. Grid, Frame, Voltage and Lift supply K, with a finite wall subgroup W. Think of
   the square at k as a crossing of walls kW and ktW. The two opposite A and B
   incidences on each wall can be read in one chart because W contains f(A),
   t f(B) t⁻¹ and t f(g)⁻¹ t. Distinct incident crossings give distinct neighbours;
   there are no triangles. In K the directions t and s have no reduced relations
   with f(A) and f(B), respectively. We only need K as a source of local labels.

2. Paths and Separate give finite prime-power groups modelling any prescribed
   finite part of those two free extensions. Sample, Board and Start combine their
   permutation actions with that of H, with a common labelling by injective charts
   on a large ball in K. Shifts in all three actions give the right local changes
   of chart, but may give different points even with identical local labels.

3. Local and Rank produce finitely many priorities for walls from local labels,
   separating even walls two steps apart. There are enough labels to see further
   than the entire number of priority rounds. This bound matters: each round
   consumes some of the radius of the charts.

4. Glue proves by descent that we can enforce all the equations, one priority
   at a time. The invariant Done says that every square with both priorities
   already processed closes. In a round we enlarge the finite set by a finite
   factor of choices of bijections. We conjugate each of the two outer actions,
   without changing its restriction to the old side group. At a crossing with
   the current priority the data of a bijection are carried across the square so
   the new equation holds. At a previously closed square the two changes on the
   extra factor commute. See Patch, Exchange, Orbit, Parallel, Switch and Rewire.

Finally Tower turns the single-element extension into whole finite rounds and
passes to the direct limit. All these constructions are within the universe
chosen for the result, after transporting the initial finite group.
-/

@[expose] public section
namespace K559.Stage
universe v
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem separate (hpq : p ≠ q) (S : Stage.{v} p q) (g x y : S.G)
    (h : Grid.common S.A S.B g x y) : x = y := by
  let f := (MulAut.conj g).toMonoidHom
  have disj := IsPGroup.disjoint_of_ne p q hpq _ _ S.ha (S.hb.map f)
  apply mul_inv_eq_one.mp
  apply Subgroup.disjoint_def.mp disj h.1
  refine Subgroup.mem_map.mpr ⟨_,h.2,?_⟩
  simp [f,mul_assoc]

/-- A simultaneous finite permutation action for the three groups at the corners. -/
theorem complete_square (hpq : p ≠ q) (S : Stage.{v} p q) (g : S.G) (hg : ¬ S.covered g) :
    ∃ (T : Stage.{v} p q) (e : Arrow S T), T.covered (e.f g) := by
  let := Fintype.ofFinite S.G
  have h : Grid.Good S.A S.B g := ⟨separate hpq S 1,separate hpq S g,hg⟩
  let R := Grid.setup h
  have : Finite R.lifted.W := R.finite_wall
  obtain ⟨I,n,π,X,hX,hx,⟨C⟩⟩ := Frame.initial (F := R.lifted) S.ha S.hb
    (R.left_free h) (R.right_free h)
  have hc : C.Done π := fun x he => False.elim (not_le_of_gt (π.lt (C.L x)) he)
  obtain ⟨Y,hY,D,hi,he⟩ := Atlas.finish π C hc
  let T : Stage.{v} p q := ⟨Equiv.Perm Y,D.P,D.Q,D.hp,D.hq⟩
  refine ⟨T,⟨D.h,hi,D.ha,D.hb⟩,_,D.P.inv_mem D.ht,_,D.hs,?_⟩
  change D.t⁻¹ * D.s = D.h g
  rw [he,map_inv,mul_inv_rev,inv_inv,inv_mul_cancel_right]

/-- The finite extension lemma, including the case of an old factorization. -/
theorem extension (hpq : p ≠ q) : Extension.{v} p q := by
  intro S g
  by_cases hg : S.covered g
  · exact ⟨S,⟨MonoidHom.id _,Function.injective_id,fun _ h => h,fun _ h => h⟩,hg⟩
  · exact complete_square hpq S g hg

end K559.Stage
