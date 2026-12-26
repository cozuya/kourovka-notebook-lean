module
public import Board

/-
The X and Y links use only one commuting family each. On the Z link the
switch state is fixed. Extend centrality of the commutators of raw labels
to the entire subgroup they generate, called room.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement

def colors (s : State) := raw (colX s) ∪ raw (colY s)
def moves (s : State) := eff (colX s) ∪ eff (colY s)
def room (s : State) := Subgroup.closure (colors s)

lemma grow {S : Set Lamp} {x y : Lamp} (hx : x ∈ Subgroup.closure S)
    (h : ∀ v ∈ S, ∀ z ∈ Subgroup.closure S, Commute z ⁅v,y⁆) :
    ∀ z ∈ Subgroup.closure S, Commute z ⁅x,y⁆ := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul a b ha _ hi hj =>
    rw [commutatorElement_mul_left_eq_conj_mul,(hj a ha).mul_inv_cancel]
    exact fun z hz => (hj z hz).mul_right (hi z hz)
  | inv a ha hi =>
    rw [commutatorElement_inv_left,← commutatorElement_inv,(hi a ha).inv_right.inv_mul_cancel]
    exact fun z hz => (hi z hz).inv_right

lemma central {s : State} {x y z : Lamp} (hx : x ∈ room s) (hy : y ∈ room s) (hz : z ∈ room s) :
    Commute z ⁅x,y⁆ := by
  refine grow hx ?_ z hz
  intro v hv w hw
  rw [← commutatorElement_inv]
  apply Commute.inv_right
  refine grow hy ?_ w hw
  intro u hu d hd
  exact cmcl hd ((coherent s).1 u hu v hv)

lemma spread {s : State} {x y g : Lamp} (hx : x ∈ room s) (hy : y ∈ room s) (hg : g ∈ room s) :
    ⁅x*y,g⁆ = ⁅x,g⁆ * ⁅y,g⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,(central hy hg hx).mul_inv_cancel]
  exact (cconj (central hy hg hx).symm (central hy hg hg).symm).eq

lemma spread_inv {s : State} {x g : Lamp} (hx : x ∈ room s) (hg : g ∈ room s) :
    ⁅x⁻¹,g⁆ = ⁅x,g⁆⁻¹ := by
  rw [commutatorElement_inv_left,(central hg hx hx).inv_mul_cancel,commutatorElement_inv]

lemma raw_in (s : State) (b : Bool) : raw (col s b) ⊆ colors s := by
  cases b
  · exact Set.subset_union_left
  · exact Set.subset_union_right
lemma move_in (s : State) (b : Bool) : eff (col s b) ⊆ moves s := by
  cases b
  · exact Set.subset_union_left
  · exact Set.subset_union_right
lemma low (s : State) (b : Bool) : (col s b).lo ∈ room s :=
  Subgroup.subset_closure (raw_in s b (.inl rfl))
lemma high (s : State) (b : Bool) : (col s b).hi ∈ room s :=
  Subgroup.subset_closure (raw_in s b (.inr (.inl rfl)))
lemma move_room (s : State) {x : Lamp} (h : x ∈ moves s) : x ∈ room s := by
  have k (b : Bool) : eff (col s b) ⊆ (room s : Set Lamp) := by
    rintro _ (rfl|rfl)
    · exact (room s).mul_mem (low s b) (high s b)
    · exact Subgroup.subset_closure (raw_in s b (.inr (.inr rfl)))
  exact h.elim (fun hx => k false hx) (fun hx => k true hx)

lemma paint_mem {i : Idx} {b : Bool} (h : i = x1 b ∨ i = x2 b ∨ i = x3 b ∨ i = x4 b)
    (s : State) (r : Board) : paint i s r ∈ raw (col s b) ∨ paint i s r = 1 := by
  rcases h with rfl|rfl|rfl|rfl
  · rw [paint1]; split; exact .inl (.inl rfl); exact .inr rfl
  · rw [paint2]; split; exact .inl (.inr (.inl rfl)); exact .inr rfl
  · rw [paint3]; split; exact .inl (.inr (.inr rfl)); exact .inr rfl
  · rw [paint4]; exact .inr rfl

lemma mono_read (b : Bool) {x : A} (h : x ∈ C (t b)) : ∀ r, lab.read x r ∈ (ray b).range := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    intro r
    rw [lab_a]
    rcases colorCases (b := b) hi with h|h
    · rw [step_neutral (.inl h)]; exact Subgroup.one_mem _
    rcases paint_mem h (frame r) r with e|e
    · exact col_range _ _ e
    · rw [step,e]; exact Subgroup.one_mem _
  | one => simp
  | mul _ _ _ _ hi hj => intro r; rw [lab.mul]; exact Subgroup.mul_mem _ (hi _) (hj _)
  | inv _ _ hi => intro r; rw [lab.inv]; exact Subgroup.inv_mem _ (hi _)

lemma mono_comm (b : Bool) (r : Board) {x y : A} (hx : x ∈ C (t b)) (hy : y ∈ C (t b)) :
    Commute (lab.read x r) (lab.read y r) := by
  obtain ⟨u,he⟩ := mono_read b hx r
  obtain ⟨v,hf⟩ := mono_read b hy r
  rw [← he,← hf]
  exact ray_comm b u v

lemma stays {x : A} (hx : x ∈ C 18) : ∀ r, frame (r * phase x) = frame r := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [phase_a]
    exact frame_stay i (zCases hi).1
  | one => simp
  | mul _ _ _ _ hi hj => intro r; rw [map_mul,← mul_assoc,hj,hi]
  | inv x _ hi =>
    intro r
    rw [map_inv,← hi (r*(phase x)⁻¹),inv_mul_cancel_right]

lemma zread {x : A} (hx : x ∈ C 18) : ∀ r, lab.read x r ∈ room (frame r) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨b,h⟩ := oldCases (zCases hi)
    intro r
    rw [lab_a,step]
    rcases paint_mem h (frame r) r with e|e
    · exact Subgroup.subset_closure (raw_in _ _ e)
    · rw [e]; exact Subgroup.one_mem _
  | one => simp
  | mul x y hx _ hi hj =>
    intro r
    have h := hj (r*phase x)
    rw [stays hx] at h
    rw [lab.mul]
    exact Subgroup.mul_mem _ (hi _) h
  | inv x hx hi =>
    intro r
    have h := hi (r*phase x⁻¹)
    rw [stays ((C 18).inv_mem hx),map_inv] at h
    rw [lab.inv]
    exact Subgroup.inv_mem _ h
