module
public import Difference

/-
False indexes X and true indexes Y. A tag records a choice of diagonal,
column and nonzero two-bit setting. Its marker comes from the opposite side.
The word zeta uses the (1,3) entry directly: the factors at (0,0) are
invisible after the differences and have identity label in the detector.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement
abbrev Four := Fin 4

def cyc : Four → Four := ![0,2,3,1]
def row (b : Bool) (j : Four) := if b then cyc j else j

def x1 (b : Bool) : Idx := if b then 12 else 8
def x2 (b : Bool) : Idx := if b then 13 else 9
def x3 (b : Bool) : Idx := if b then 14 else 10
def x4 (b : Bool) : Idx := if b then 15 else 11
def s1 (b : Bool) : Idx := if b then 6 else 4
def s2 (b : Bool) : Idx := if b then 7 else 5
def t (b : Bool) : Idx := if b then 17 else 16

def sw (i j : Idx) : Four → A := ![1,a i,a j,a i * a j]
def base (i j : Four) := sw 0 1 j * sw 2 3 i
def shift (b : Bool) (i j p : Four) := base i j * sw (s1 b) (s2 b) p

def core (b : Bool) := ⁅a (x2 b),a (x1 b)⁆
def pane (b : Bool) (i j p : Four) := MulAut.conj (shift b i j p) (core b)
def mainW (b : Bool) (i j : Four) := MulAut.conj (base i j) (core b)

abbrev Tag := Bool × Four × Fin 3
def markW (u : Tag) : A :=
  MulAut.conj (shift u.1 (row u.1 u.2.1) u.2.1 u.2.2.succ)
    ⁅a (x4 (!u.1)),a (x3 (!u.1))⁆
def tags : List Tag := (Finset.univ : Finset Tag).toList
def markers := tags.map markW
def zeta := dif markers ⁅mainW false 1 0,mainW true 3 0⁆

def L := markers.map red
def W (b : Bool) (i j : Four) := red (mainW b i j)
def D (b : Bool) := (C (t b)).map red
def side (b : Bool) : Subgroup H := ⁅D b,D b⁆

lemma ct (b : Bool) : 16 ≤ t b := by cases b <;> decide
lemma dc (b : Bool) : ⁅side b,side b⁆ = ⊥ := by
  have h := (Subgroup.map_eq_bot_iff ..).mpr (kills (ct b))
  simp only [Subgroup.map_commutator] at h
  exact h
lemma sideP (b : Bool) : side b ≤ P := Subgroup.commutator_mono le_top le_top
lemma sideComm {b : Bool} {x y : H} (hx : x ∈ side b) (hy : y ∈ side b) : Commute x y :=
  commuteAt (dc b) hx hy
lemma cD {b : Bool} {i : Idx} (hi : i < 8) : a i ∈ C (t b) := by
  apply inC
  have h : ∀ (b : Bool) (i : Fin 19), i < 8 → graph.Adj (t b) i := by
    intro c k hk; cases c <;> simp [graph,t] <;> omega
  exact h b i hi
lemma dcm {i j : Fin 19} (hi : i < 8) (hj : j < 8) : Commute (a i) (a j) := by
  by_cases he : i = j
  · rw [he]
  exact edge ((SimpleGraph.fromRel_adj ..).mpr ⟨he,.inl (.inl ⟨hi,hj⟩)⟩)
lemma near (b : Bool) : graph.Adj (t b) (x1 b) ∧ graph.Adj (t b) (x2 b) ∧
    graph.Adj (t b) (x3 b) ∧ graph.Adj (t b) (x4 b) ∧ graph.Adj 18 (x1 b) ∧
    graph.Adj 18 (x2 b) ∧ graph.Adj 18 (x3 b) ∧ graph.Adj 18 (x4 b) := by
  cases b <;> simp [graph,t,x1,x2,x3,x4]
lemma sw_mem {i j : Idx} {T : Subgroup A} (h : a i ∈ T) (k : a j ∈ T) (p : Four) :
    sw i j p ∈ T := by
  fin_cases p
  · exact T.one_mem
  · exact h
  · exact k
  · exact T.mul_mem h k
lemma sw_comm {i j : Idx} {x : A} (h : Commute (a i) x) (k : Commute (a j) x) (p : Four) :
    Commute (sw i j p) x := by
  fin_cases p
  · exact Commute.one_left _
  · exact h
  · exact k
  · exact h.mul_left k
lemma baseC (b : Bool) (i j : Four) : base i j ∈ C (t b) :=
  (C _).mul_mem (sw_mem (cD (by decide)) (cD (by decide)) _)
    (sw_mem (cD (by decide)) (cD (by decide)) _)
lemma shiftC (c b : Bool) (i j p : Four) : shift b i j p ∈ C (t c) :=
  (C _).mul_mem (baseC _ _ _) (sw_mem (cD (by cases b <;> decide)) (cD (by cases b <;> decide)) _)

lemma coreC (b : Bool) : core b ∈ ⁅C (t b),C (t b)⁆ :=
  Subgroup.commutator_mem_commutator (inC (near b).2.1) (inC (near b).1)
lemma coreZ (b : Bool) : core b ∈ ⁅C 18,C 18⁆ :=
  Subgroup.commutator_mem_commutator (inC (near b).2.2.2.2.2.1) (inC (near b).2.2.2.2.1)
lemma auxC (b : Bool) : ⁅a (x4 b),a (x3 b)⁆ ∈ ⁅C (t b),C (t b)⁆ :=
  Subgroup.commutator_mem_commutator (inC (near b).2.2.2.1) (inC (near b).2.2.1)
lemma auxZ (b : Bool) : ⁅a (x4 b),a (x3 b)⁆ ∈ ⁅C 18,C 18⁆ :=
  Subgroup.commutator_mem_commutator (inC (near b).2.2.2.2.2.2.2) (inC (near b).2.2.2.2.2.2.1)
lemma mainC (b : Bool) (i j : Four) : mainW b i j ∈ ⁅C (t b),C (t b)⁆ :=
  cn' (coreC b) (baseC b i j)
lemma markC (u : Tag) : markW u ∈ ⁅C (t (!u.1)),C (t (!u.1))⁆ :=
  cn' (auxC _) (shiftC (!u.1) _ _ _ _)
lemma memSide {x : A} {b : Bool} (hx : x ∈ ⁅C (t b),C (t b)⁆) : red x ∈ side b := by
  unfold side D
  rw [← Subgroup.map_commutator]
  exact ⟨_,hx,rfl⟩
lemma ws (b i j) : W b i j ∈ side b := memSide (mainC b i j)
lemma wp (b i j) : W b i j ∈ P := sideP b (ws b i j)
lemma LP : ∀ g ∈ L, g ∈ P := by
  intro g hg
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact sideP _ (memSide (markC u))

lemma inLinks {x : A} {b : Bool} (hx : x ∈ ⁅C (t b),C (t b)⁆) :
    x ∈ derivedSeries A 1 ∧ x ∈ B :=
  ⟨Subgroup.commutator_mono (le_top) (le_top) hx, CB (ct b) ((C _).commutator_le_self hx)⟩
lemma markA : ∀ x ∈ markers, x ∈ derivedSeries A 1 ∧ x ∈ B := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact inLinks (markC u)
lemma zMem : zeta ∈ N ∧ zeta ∈ B := by
  obtain ⟨h,h'⟩ := inLinks (mainC false 1 0)
  obtain ⟨k,k'⟩ := inLinks (mainC true 3 0)
  refine ⟨dif_mem (dcom h k) _,?_⟩
  unfold zeta
  have := markA
  generalize markers = l at this ⊢
  induction l with
  | nil => exact B.commutator_le_self (Subgroup.commutator_mem_commutator h' k')
  | cons g l ih =>
    rw [List.forall_mem_cons] at this
    exact B.commutator_le_self (Subgroup.commutator_mem_commutator this.1.2 (ih this.2))
