module
public import Links

/-
Fix a label g in the room commuting with all effective labels. Commutators
with g multiply along a path by centrality. The first two labels in each
family contribute equal involutions, and the marker contributes nothing.
The resulting product telescopes by the indicator of both partner bits being
on. Thus every loop commutes with g. Applying this first to effective labels
and then to other loops gives zComm.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement

def gate (u v : Bit) (c : Lamp) := if u = on ∧ v = on then c else 1

lemma jump (u v : Bit) (c : Lamp) (h : c*c = 1) :
    gate u v c * (if v = on then c else 1) = gate (u*on) v c := by
  rcases bit_cases u with rfl|rfl <;> rcases bit_cases v with rfl|rfl <;>
    simp [gate,Ne.symm on_ne,h,bit_sq]
lemma jump' (u v : Bit) (c : Lamp) (h : c*c = 1) :
    gate u v c * (if u = on then c else 1) = gate u (v*on) c := by
  simpa only [gate,and_comm] using jump v u c h

def drops (c d : Lamp) (r : Board) := gate (r 8) (r 9) c * gate (r 12) (r 13) d

lemma drip (c d : Lamp) (hc : c*c = 1) (hd : d*d = 1) (he : Commute c d)
    (i : Fin 19) (r : Board) :
    drops c d r * (if i = 8 then if r 9 = on then c else 1 else
                   if i = 9 then if r 8 = on then c else 1 else
                   if i = 12 then if r 13 = on then d else 1 else
                   if i = 13 then if r 12 = on then d else 1 else 1) =
    drops c d (r * push i) := by
  have h (u : Bit) : Commute (gate (r 12) (r 13) d) (if u = on then c else 1) := by
    unfold gate
    split <;> split <;> simp [he.symm]
  by_cases h8 : i = 8
  · subst i
    simp [drops,push, (h (r 9)).right_comm, jump _ _ _ hc]
  by_cases h9 : i = 9
  · subst i
    simp [drops,push, (h (r 8)).right_comm, jump' _ _ _ hc]
  by_cases h12 : i = 12
  · subst i
    simp [drops,push,mul_assoc,← jump _ _ _ hd]
  by_cases h13 : i = 13
  · subst i
    simp [drops,push,mul_assoc,← jump' _ _ _ hd]
  simp [drops,push,h8,h9,h12,h13,Ne.symm h8,Ne.symm h9,Ne.symm h12,Ne.symm h13]

def watches (s : State) (g : Lamp) := ∀ z ∈ moves s, Commute z g

def pot (s : State) (g : Lamp) := drops ⁅(colX s).lo,g⁆ ⁅(colY s).lo,g⁆
lemma hiMatch {s : State} {g : Lamp} (hg : g ∈ room s) (h : watches s g) (b : Bool) :
    ⁅(col s b).hi,g⁆ = ⁅(col s b).lo,g⁆ := by
  have e := (h _ (move_in s b (.inl rfl))).commutator_eq
  rw [spread (low s b) (high s b) hg] at e
  exact (mul_left_cancel (e.trans (comm_sq (col s b).lo g).symm))

lemma dripStep {s : State} {g : Lamp} (hg : g ∈ room s) (h : watches s g)
    (i : Fin 19) (r : Board) : pot s g r * ⁅paint i s r,g⁆ = pot s g (r * push i) := by
  have e : Commute ⁅(colX s).lo,g⁆ ⁅(colY s).lo,g⁆ :=
    cconj (central (low s false) hg (low s true)).symm (central (low s false) hg hg).symm
  refine Eq.trans ?_ (drip _ _ (comm_sq ..) (comm_sq ..) e i r)
  apply congrArg (fun a => pot s g r * a)
  have u : ⁅(colX s).hi,g⁆ = ⁅(colX s).lo,g⁆ := hiMatch hg h false
  have v : ⁅(colY s).hi,g⁆ = ⁅(colY s).lo,g⁆ := hiMatch hg h true
  have w : ⁅(colX s).ink,g⁆ = 1 := (h _ (move_in s false (.inr rfl))).commutator_eq
  have z : ⁅(colY s).ink,g⁆ = 1 := (h _ (move_in s true (.inr rfl))).commutator_eq
  have hif (p : Prop) [Decidable p] (x y : Lamp) :
      ⁅if p then x else y,g⁆ = if p then ⁅x,g⁆ else ⁅y,g⁆ := by split <;> rfl
  by_cases k : i = 10
  · subst i; simp [paint,hif,w]
  simp only [paint,hif,k,↓reduceIte,u,v,z,commutatorElement_one_left,ite_self]

lemma flow {x : A} (hx : x ∈ C 18) (g : Lamp) : ∀ r, g ∈ room (frame r) → watches (frame r) g →
    pot (frame r) g r * ⁅lab.read x r,g⁆ = pot (frame r) g (r * phase x) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,_,rfl⟩ := hx
    intro r hg h
    rw [lab_a,phase_a]
    exact dripStep hg h _ _
  | one => simp
  | mul x y hx hy hi hj =>
    intro r hg h
    have a := hj (r*phase x)
    have b := zread hy (r*phase x)
    rw [stays hx] at a b
    rw [lab.mul,spread (zread hx r) b hg,← mul_assoc,hi _ hg h,a hg h,map_mul,mul_assoc]
  | inv x hx hi =>
    intro r hg h
    have a := hi (r*phase x⁻¹)
    have b := zread hx (r*phase x⁻¹)
    rw [stays ((C 18).inv_mem hx),map_inv,inv_mul_cancel_right] at a
    rw [stays ((C 18).inv_mem hx),map_inv] at b
    rw [lab.inv,map_inv,spread_inv b hg,← a hg h,mul_inv_cancel_right]

lemma watchLoop {x : A} (hx : x ∈ C 18) (hp : phase x = 1) (r : Board) {g : Lamp}
    (hg : g ∈ room (frame r)) (h : watches (frame r) g) : Commute (lab.read x r) g := by
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [hp,mul_one,mul_eq_left] using flow hx g r hg h

lemma zComm (r : Board) {x y : A} (hx : x ∈ C 18) (hy : y ∈ C 18) (hp : phase x = 1)
    (hq : phase y = 1) : Commute (lab.read x r) (lab.read y r) := by
  refine watchLoop hx hp r (zread hy r) ?_
  intro z hz
  exact (watchLoop hy hq r (move_room _ hz) (fun v hv => (coherent _).2 v hv z hz)).symm

lemma linkRead (i : Fin 19) (hi : 16 ≤ i) (x : A) (hx : x ∈ C i) (hn : x ∈ N) (r : Board) :
    lab.read x r = 1 := by
  have hp : ⁅C i,C i⁆ ≤ phase.ker := le_trans
    (Subgroup.commutator_mono le_top le_top) (Abelianization.commutator_subset_ker _)
  apply lab.loopHom_le hp r _ _ (cut_der hx hn)
  intro y hy z hz
  have e : i = 16 ∨ i = 17 ∨ i = 18 := by omega
  have a := (C i).commutator_le_self hy
  have b := (C i).commutator_le_self hz
  rcases e with rfl|rfl|rfl
  · exact mono_comm false r a b
  · exact mono_comm true r a b
  · exact zComm r a b (hp hy) (hp hz)
