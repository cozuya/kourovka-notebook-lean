module
public import Palette

/-
The first cover need only track parity of exponent sums. Each step flips a
bit, so the partner test works in both directions. The switch coordinates
affecting each label exclude its neighbors, as checked in step_comm.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement

abbrev Board := Idx → Bit
def push (i : Idx) : Board := fun j => if j = i then on else 1
def phase := send push (fun _ _ _ => mul_comm _ _)
lemma phase_a (i : Idx) : phase (a i) = push i := send_a _ _ _
lemma still {x : A} (hx : x ∈ derivedSeries A 1) : phase x = 1 :=
  Abelianization.commutator_subset_ker phase hx
lemma stillN {x : A} (hx : x ∈ N) : phase x = 1 := still
  (derivedSeries_antitone A (show 1 ≤ 2 by decide) hx)

def read2 (r : Board) (u v : Idx) : Four :=
  if r u = on then if r v = on then 3 else 1 else if r v = on then 2 else 0

def frame (r : Board) : State := ⟨read2 r 2 3,read2 r 0 1,read2 r 4 5,read2 r 6 7⟩

def paint (i : Idx) (s : State) (r : Board) : Lamp :=
  if i = 8 then if r 9 = on then (colX s).lo else 1 else
  if i = 9 then if r 8 = on then (colX s).hi else 1 else
  if i = 10 then if r 11 = on then (colX s).ink else 1 else
  if i = 12 then if r 13 = on then (colY s).lo else 1 else
  if i = 13 then if r 12 = on then (colY s).hi else 1 else
  if i = 14 then if r 15 = on then (colY s).ink else 1 else 1

def step (i : Idx) (r : Board) := paint i (frame r) r

lemma step_neutral {i : Fin 19} (hi : i < 8 ∨ 16 ≤ i) (r : Board) : step i r = 1 := by
  simp [step,paint,show i ≠ 8 by omega,show i ≠ 9 by omega,show i ≠ 10 by omega,
    show i ≠ 12 by omega,show i ≠ 13 by omega,show i ≠ 14 by omega]

lemma paint1 (b s r) : paint (x1 b) s r = if r (x2 b) = on then (col s b).lo else 1 := by
  cases b <;> simp [paint,x1,x2,col]
lemma paint2 (b s r) : paint (x2 b) s r = if r (x1 b) = on then (col s b).hi else 1 := by
  cases b <;> simp [paint,x1,x2,col]
lemma paint3 (b s r) : paint (x3 b) s r = if r (x4 b) = on then (col s b).ink else 1 := by
  cases b <;> simp [paint,x3,x4,col]
lemma paint4 (b s r) : paint (x4 b) s r = 1 := by cases b <;> simp [paint,x4]

lemma oldCases {i : Fin 19} (h : 8 ≤ i ∧ i < 16) :
    ∃ b, i = x1 b ∨ i = x2 b ∨ i = x3 b ∨ i = x4 b := by
  have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨false, by decide⟩ | exact ⟨true, by decide⟩

lemma colorCases {b : Bool} {i : Fin 19} (hi : graph.Adj (t b) i) :
    i < 8 ∨ i = x1 b ∨ i = x2 b ∨ i = x3 b ∨ i = x4 b := by
  cases b <;> simp only [t,x1,x2,x3,x4,graph,SimpleGraph.fromRel_adj,Bool.false_eq_true,↓reduceIte] at * <;> omega

lemma zCases {i : Fin 19} (hi : graph.Adj 18 i) : 8 ≤ i ∧ i < 16 := by
  simp only [graph,SimpleGraph.fromRel_adj] at hi
  omega

lemma frame_stay (i : Fin 19) (hi : 8 ≤ i) (r : Board) : frame (r * push i) = frame r := by
  have h (j : Fin 19) (hj : j < 8) : (r * push i) j = r j := by
    simp [push,show j ≠ i by omega]
  simp only [frame,read2,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

lemma stay_high {i j : Fin 19} (hi : 16 ≤ i) (r : Board) : step j (r * push i) = step j r := by
  have h (k : Fin 19) (hk : k < 16) : (r * push i) k = r k := by
    simp [push,show k ≠ i by omega]
  simp only [step,frame_stay i (by omega),paint,h 8 (by decide),h 9 (by decide),
    h 11 (by decide),h 12 (by decide),h 13 (by decide),h 15 (by decide)]

lemma stay_low {i j : Fin 19} (hi : i < 8) (hj : 8 ≤ j ∧ j < 16) (h : graph.Adj i j)
    (r : Board) : step j (r * push i) = step j r := by
  have he : (j = 8 ∧ (i = 0 ∨ i = 1 ∨ i = 4)) ∨ (j = 9 ∧ (i = 2 ∨ i = 3 ∨ i = 5)) ∨
      (j = 12 ∧ (i = 0 ∨ i = 1 ∨ i = 6)) ∨ (j = 13 ∧ (i = 2 ∨ i = 3 ∨ i = 7)) := by
    simp only [graph,SimpleGraph.fromRel_adj] at h
    omega
  rcases he with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ <;>
    simp [step,paint,frame,colX,colY,read2,push] <;> rfl

lemma step_comm (i j : Fin 19) (h : graph.Adj i j) (r : Board) :
    step i r * step j (r * phase (a i)) = step j r * step i (r * phase (a j)) := by
  rw [phase_a,phase_a]
  rcases lt_or_ge i 16 with hi|hi
  · rcases lt_or_ge j 16 with hj|hj
    · rcases lt_or_ge i 8 with u|u <;> rcases lt_or_ge j 8 with v|v
      · simp [step_neutral (Or.inl u),step_neutral (Or.inl v)]
      · simp [step_neutral (Or.inl u),stay_low u ⟨v,hj⟩ h]
      · simp [step_neutral (Or.inl v),stay_low v ⟨u,hi⟩ h.symm]
      · simp only [graph,SimpleGraph.fromRel_adj] at h
        omega
    · simp [step_neutral (Or.inr hj),stay_high hj]
  · simp [step_neutral (Or.inr hi),stay_high hi]

def lab := (Labels.build phase step step_comm).choose
lemma lab_a (i : Idx) (r : Board) : lab.read (a i) r = step i r :=
  (Labels.build phase step step_comm).choose_spec i r
