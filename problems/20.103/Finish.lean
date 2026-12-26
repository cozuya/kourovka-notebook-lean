module
public import Bridge
public import Relation
public import Flow
public import Evaluation

/-
Evaluate the nested labels on A'' at the two origins. This gives an actual
character: the outer displacement and the inner displacement both vanish.
The link calculation permits localization, while the value at zeta supplies
the independent tests. The same walk construction with just two bits gives
a small metabelian group separating any nonedge.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement

lemma lab_pos {x : A} (h : x ∈ N) : (lab.read x 1).pos = 1 := by
  let p : Labels phase Addr := ⟨fun y r => (lab.read y r).pos,
    fun x y r => by rw [lab.mul,Walk.mul_pos]⟩
  exact p.loopHom_le (E := derivedSeries A 1) (Abelianization.commutator_subset_ker phase)
    1 (fun _ _ _ _ => mul_comm _ _) x h

def character : N →* Bit where
  toFun x := (lab.read x.val 1).lab 1
  map_one' := by simp
  map_mul' x y := by
    rw [Subgroup.coe_mul,lab.mul,stillN x.property,one_mul,Walk.mul_lab,lab_pos x.property,one_mul]

lemma quietChar (t : Idx) (ht : 16 ≤ t) (x : A) (hc : x ∈ C t) (hx : x ∈ N) (b : A) :
    character ⟨MulAut.conj b x,cn hx b⟩ = 1 := by
  change (lab.read (MulAut.conj b x) 1).lab 1 = 1
  rw [lab.conj (stillN hx),linkRead t ht x hc hx,map_one,Walk.one_lab]

lemma bracketRead {x y : A} (hx : x ∈ derivedSeries A 1) (hy : y ∈ derivedSeries A 1) :
    lab.read ⁅x,y⁆ 1 = ⁅lab.read x 1,lab.read y 1⁆ := by
  simp [commutatorElement_def,lab.mul,lab.inv,still hx,still hy]
lemma iterRead (l : List A) (h : ∀ x ∈ l, x ∈ derivedSeries A 1)
    (w : A) (hw : w ∈ derivedSeries A 1) :
    lab.read (dif l w) 1 = dif (l.map fun x => lab.read x 1) (lab.read w 1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons,dif,dif,bracketRead h.1 (dif_mem hw l),ih h.2]
lemma detected : (character ⟨zeta,zMem.1⟩).toAdd = 1 := by
  have ha := (inLinks (mainC false 1 0)).1
  have hb := (inLinks (mainC true 3 0)).1
  have hm : markers.map (fun x => lab.read x 1) = tags.map markL := by
    rw [markers,List.map_map]
    exact congrArg (fun f => List.map f tags) (funext markRead)
  change (lab.read zeta 1).lab 1 = on
  unfold zeta
  rw [iterRead markers (fun x hx => (markA x hx).1) _
      (derivedSeries_antitone A (show 1 ≤ 2 by decide) (dcom ha hb)),hm,bracketRead ha hb,
      mainRead,mainRead]
  exact detectValue

lemma torsion : ∃ w : A, w ∈ N ∧ project w ∈ derivedSeries G 2 ∧ orderOf (project w) = 2 :=
  transfer zeta zMem.1 doubled (localize character quietChar zeta zMem.1 zMem.2 detected)

lemma unlike : ∃ x y : Walk Bit Bit, ¬Commute x y := by
  let x : Walk Bit Bit := ⟨on,fun _ => 1⟩
  let y : Walk Bit Bit := ⟨1,fun r => r⟩
  refine ⟨x,y,fun h => on_ne ?_⟩
  have e := congrArg (fun w => Walk.lab w 1) h.eq
  simpa [Walk.mul_lab,x,y] using e

lemma generator (i j : Idx) (h : i ≠ j) : Commute (gen i) (gen j) ↔ graph.Adj i j := by
  refine ⟨fun hc => ?_,fun hij => (edge hij).map project⟩
  by_contra hn
  obtain ⟨x,y,hxy⟩ := unlike
  let v : Idx → Walk Bit Bit := fun k => if k = i then x else if k = j then y else 1
  have hv : ∀ u v', graph.Adj u v' → Commute (v u) (v v') := by
    intro u w he
    unfold v
    split_ifs <;> first | exact Commute.refl _ | exact Commute.one_left _ | exact Commute.one_right _ |
      subst_vars; exact (hn he).elim | subst_vars; exact (hn he.symm).elim
  let f := send v hv
  have he : ⁅a i,a j⁆ ∈ derivedSeries A 3 := (QuotientGroup.eq_one_iff _).mp (show
      project ⁅a i,a j⁆ = 1 by rw [map_commutatorElement]; exact hc.commutator_eq)
  have hf : f ⁅a i,a j⁆ = 1 := dker f Walk.metabelian (derivedSeries_antitone A (show 2 ≤ 3 by decide) he)
  rw [map_commutatorElement,commutatorElement_eq_one_iff_commute] at hf
  apply hxy
  simpa [f,v,h.symm] using hf
