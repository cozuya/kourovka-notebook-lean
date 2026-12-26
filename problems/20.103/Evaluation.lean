module
public import Board

/-
Read each distinguished square after moving the switches. Switch edges carry
identity labels; the state reached selects the required core or marker.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement

lemma squareLab (i j : Idx) (r : Board) :
    lab.read ⁅a i,a j⁆ r = step i r * step j (r*push i) * (step i (r*push j))⁻¹ * (step j r)⁻¹ := by
  have h : push i * push j * (push i)⁻¹ = push j :=
    (show Commute _ _ from mul_comm (push i) (push j)).mul_inv_cancel
  simp only [commutatorElement_def,lab.mul,lab.inv,lab_a,map_mul,map_inv,phase_a,mul_assoc r,h,
    mul_inv_cancel,mul_one]

def idle (r : Board) := ∀ i : Fin 19, 8 ≤ i → r i = 1
lemma coreLab (b : Bool) (r : Board) (h : idle r) :
    lab.read (core b) r = (col (frame r) b).lo * (col (frame r) b).hi⁻¹ := by
  have u : 8 ≤ x1 b := by cases b <;> decide
  have v : 8 ≤ x2 b := by cases b <;> decide
  unfold core
  rw [squareLab]
  simp [step,frame_stay _ u,frame_stay _ v,paint1,paint2,push,h _ u,h _ v,Ne.symm on_ne]
lemma inkLab (b : Bool) (r : Board) (h : idle r) :
    lab.read ⁅a (x4 b),a (x3 b)⁆ r = (col (frame r) b).ink := by
  have v : 8 ≤ x4 b := by cases b <;> decide
  rw [squareLab]
  simp [step,frame_stay _ v,paint3,paint4,push,h _ v,Ne.symm on_ne]

lemma neutral_sw {i j : Fin 19} (hi : i < 8) (hj : j < 8) (p : Four) (r : Board) :
    lab.read (sw i j p) r = 1 := by
  have h (k) (hk : k < 8) (r) : lab.read (a k) r = 1 := (lab_a k r).trans (step_neutral (.inl hk) _)
  fin_cases p
  · exact lab.one r
  · exact h i hi r
  · exact h j hj r
  · change lab.read (a i * a j) r = 1
    rw [lab.mul,h i hi,h j hj,one_mul]
lemma neutral_base (i j : Four) (r : Board) : lab.read (base i j) r = 1 := by
  unfold base
  rw [lab.mul,neutral_sw (by decide) (by decide),neutral_sw (by decide) (by decide),one_mul]
lemma neutral_shift (b i j p r) : lab.read (shift b i j p) r = 1 := by
  unfold shift
  rw [lab.mul,neutral_base,neutral_sw (by cases b <;> decide) (by cases b <;> decide),one_mul]

lemma sw_skip {i j k : Fin 19} (hi : k ≠ i) (hj : k ≠ j) (p : Four) :
    phase (sw i j p) k = 1 := by
  have h : phase (a i) k = 1 := by simp [phase_a,push,hi]
  have e : phase (a j) k = 1 := by simp [phase_a,push,hj]
  fin_cases p
  · exact congrFun (map_one phase) k
  · exact h
  · exact e
  · change phase (a i * a j) k = 1
    rw [map_mul,Pi.mul_apply,h,e,one_mul]
lemma base_idle (i j : Four) : idle (phase (base i j)) := by
  intro k h
  unfold base
  rw [map_mul,Pi.mul_apply,sw_skip (by omega) (by omega),sw_skip (by omega) (by omega),one_mul]
lemma shift_idle (b : Bool) (i j p : Four) : idle (phase (shift b i j p)) := by
  intro k h
  have he : k ≠ s1 b ∧ k ≠ s2 b := by
    cases b <;> simp only [s1,s2,Bool.false_eq_true,↓reduceIte] <;> omega
  unfold shift
  rw [map_mul,Pi.mul_apply,base_idle _ _ k h,sw_skip he.1 he.2,one_mul]

lemma readSw {u v : Idx} (h : u ≠ v) (p : Four) : read2 (phase (sw u v p)) u v = p := by
  fin_cases p
  · change read2 (phase 1) _ _ = 0
    simp [read2,Ne.symm on_ne]
  · change read2 (phase (a u)) _ _ = 1
    simp [read2,phase_a,push,Ne.symm h,Ne.symm on_ne]
  · change read2 (phase (a v)) _ _ = 2
    simp [read2,phase_a,push,h,Ne.symm on_ne]
  · change read2 (phase (a u*a v)) _ _ = 3
    simp [read2,map_mul,phase_a,push,h,Ne.symm h]

lemma readL {x y : Board} {u v : Idx} (h : x u = 1) (k : x v = 1) :
    read2 (x*y) u v = read2 y u v := by simp [read2,h,k]
lemma readR {x y : Board} {u v : Idx} (h : y u = 1) (k : y v = 1) :
    read2 (x*y) u v = read2 x u v := by rw [mul_comm]; exact readL h k
lemma missBase {k : Fin 19} (h : 4 ≤ k) (i j) : phase (base i j) k = 1 := by
  unfold base
  rw [map_mul,Pi.mul_apply,sw_skip (by omega) (by omega),sw_skip (by omega) (by omega),one_mul]
lemma frameB (i j : Four) : frame (phase (base i j)) = ⟨i,j,0,0⟩ := by
  have h : read2 (phase (base i j)) 2 3 = i := by
    unfold base
    rw [map_mul,readL (sw_skip (by decide) (by decide) _) (sw_skip (by decide) (by decide) _),
      readSw (by decide)]
  have k : read2 (phase (base i j)) 0 1 = j := by
    unfold base
    rw [map_mul,readR (sw_skip (by decide) (by decide) _) (sw_skip (by decide) (by decide) _),
      readSw (by decide)]
  unfold frame
  rw [h,k]
  simp [read2,missBase (k := 4) (by decide),missBase (k := 5) (by decide),
    missBase (k := 6) (by decide),missBase (k := 7) (by decide),Ne.symm on_ne]

lemma frameS (b : Bool) (i j p : Four) : frame (phase (shift b i j p)) =
    ⟨i,j,if b then 0 else p,if b then p else 0⟩ := by
  have h (k : Fin 19) (hk : k < 4) : phase (sw (s1 b) (s2 b) p) k = 1 := by
    apply sw_skip <;> cases b <;> simp only [s1,s2,Bool.false_eq_true,↓reduceIte] <;> omega
  have e := congrArg State.i (frameB i j)
  have f := congrArg State.j (frameB i j)
  dsimp only [frame] at e f
  unfold shift frame
  rw [map_mul,readR (h _ (by decide)) (h _ (by decide)),readR (h _ (by decide)) (h _ (by decide)),
    readL (missBase (by decide) _ _) (missBase (by decide) _ _),
    readL (missBase (by decide) _ _) (missBase (by decide) _ _),e,f]
  cases b
  · change State.mk i j (read2 (phase (sw 4 5 p)) 4 5) (read2 (phase (sw 4 5 p)) 6 7) = ⟨i,j,p,0⟩
    rw [readSw (by decide)]
    simp [read2,sw_skip (k := 6) (by decide : (6:Idx) ≠ 4) (by decide : (6:Idx) ≠ 5),
      sw_skip (k := 7) (by decide : (7:Idx) ≠ 4) (by decide : (7:Idx) ≠ 5),Ne.symm on_ne]
  · change State.mk i j (read2 (phase (sw 6 7 p)) 4 5) (read2 (phase (sw 6 7 p)) 6 7) = ⟨i,j,0,p⟩
    rw [readSw (by decide)]
    simp [read2,sw_skip (k := 4) (by decide : (4:Idx) ≠ 6) (by decide : (4:Idx) ≠ 7),
      sw_skip (k := 5) (by decide : (5:Idx) ≠ 6) (by decide : (5:Idx) ≠ 7),Ne.symm on_ne]

lemma mainRead (b : Bool) (i : Four) : lab.read (mainW b i 0) 1 = coreL b i := by
  unfold mainW
  have h : phase (core b) = 1 := still (dcomm _ _)
  rw [lab.conj h,neutral_base,one_mul,map_one,MulAut.one_apply,coreLab _ _ (base_idle _ _),frameB]
  cases b <;> simp [col,colX,colY,show cyc 0 = 0 from rfl,zeroL]
lemma markRead (u : Tag) : lab.read (markW u) 1 = markL u := by
  obtain ⟨b,j,k⟩ := u
  unfold markW
  rw [lab.conj (still (dcomm _ _)),neutral_shift,one_mul,map_one,MulAut.one_apply,
    inkLab _ _ (shift_idle _ _ _ _),frameS]
  cases b <;> simp [col,colX,colY,row,stain]
