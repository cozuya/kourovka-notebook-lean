module
public import Walk
public import Words

/-
A mod-two detector using functions instead of truncated polynomials. The
address consists of two core vectors and one bit per marker. The two families
of shifts are plain shifts and shifts conjugated by the function beacon.
Their commutator is a mixed difference of that function. On core directions
this is the three-entry pairing, supported at zero marker address. Each fresh
marker difference frees one bit of the support, leaving a nonzero value after
all markers. No expansion over the full address space is needed.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement

def on : Bit := Multiplicative.ofAdd 1
lemma on_ne : on ≠ 1 := fun h => one_ne_zero (α := ZMod 2) (congrArg Multiplicative.toAdd h)
lemma bit_cases (x : Bit) : x = 1 ∨ x = on := by
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  exact (h x.toAdd).imp (congrArg Multiplicative.ofAdd) (congrArg Multiplicative.ofAdd)
lemma bit_sq (x : Bit) : x*x = 1 := congrArg Multiplicative.ofAdd (CharTwo.add_self_eq_zero x.toAdd)
lemma bit_inv (x : Bit) : x⁻¹ = x := (mul_eq_one_iff_inv_eq.mp (bit_sq x))

abbrev Rod := Four → Bit
abbrev Addr := Rod × Rod × (Tag → Bit)
abbrev Lamp := Walk Addr Bit

def pairV (x y : Rod) : ZMod 2 := (x 1).toAdd * (y 3).toAdd + (x 2).toAdd * (y 1).toAdd +
  (x 3).toAdd * (y 2).toAdd

def beacon (r : Addr) := if r.2.2 = 1 then Multiplicative.ofAdd (pairV r.1 r.2.1) else (1:Bit)

def ray (b : Bool) : Addr →* Lamp where
  toFun c := ⟨c,fun r => if b then 1 else beacon (r*c)*(beacon r)⁻¹⟩
  map_one' := by refine Walk.eq rfl ?_; simp
  map_mul' c d := by
    refine Walk.eq rfl ?_
    intro r
    rw [Walk.mul_lab]
    cases b
    · change beacon (r*(c*d)) * (beacon r)⁻¹ = beacon (r*c) * (beacon r)⁻¹ *
        (beacon (r*c*d) * (beacon (r*c))⁻¹)
      rw [mul_assoc r,mul_comm (beacon (r*c)),mul_assoc,← mul_assoc (beacon (r*c)),
        mul_comm (beacon (r*c)),mul_inv_cancel_right,mul_comm]
    · exact (one_mul _).symm

lemma ray_comm (b : Bool) (x y : Addr) : Commute (ray b x) (ray b y) :=
  (show Commute x y from mul_comm x y).map _
lemma addr_sq (x : Addr) : x*x = 1 := by
  ext <;> exact bit_sq _
lemma ray_sq (b : Bool) (x : Addr) : ray b x * ray b x = 1 := by rw [← map_mul,addr_sq,map_one]
lemma ray_inv (b : Bool) (x : Addr) : (ray b x)⁻¹ = ray b x := mul_eq_one_iff_inv_eq.mp (ray_sq b x)
lemma ray_pos (b : Bool) (x : Addr) : (ray b x).pos = x := rfl

def transL (f : Addr → Bit) : Lamp := ⟨1,f⟩
lemma translate {x : Lamp} (hx : x.pos = 1) (y : Lamp) :
    Commute y x ↔ ∀ r, x.lab (r*y.pos) = x.lab r := by
  constructor
  · intro h r
    have e := congrArg (fun z : Lamp => z.lab r) h.eq
    rw [Walk.mul_lab,Walk.mul_lab,hx,mul_one,mul_comm (x.lab r)] at e
    exact mul_left_cancel e
  · intro h
    exact Walk.eq (mul_comm ..) (by simp [Walk.mul_lab,hx,h,mul_comm])

lemma posC (x y : Lamp) : (⁅x,y⁆ : Lamp).pos = 1 := by
  simp [commutatorElement_def]
lemma labC (x y : Lamp) (r : Addr) : (⁅x,y⁆ : Lamp).lab r =
    x.lab r * y.lab (r*x.pos) * (x.lab (r*y.pos))⁻¹ * (y.lab r)⁻¹ := by
  have h : x.pos*y.pos*x.pos⁻¹ = y.pos := (show Commute _ _ from mul_comm x.pos y.pos).mul_inv_cancel
  simp only [commutatorElement_def,Walk.mul_lab,Walk.inv_lab,Walk.mul_pos,Walk.inv_pos,
    mul_assoc r,h,mul_inv_cancel,mul_one]
lemma transC (x : Lamp) (f : Addr → Bit) :
    ⁅x,transL f⁆ = transL (fun r => f (r*x.pos)*(f r)⁻¹) := by
  apply Walk.eq (posC _ _)
  intro r
  rw [labC]
  change x.lab r * f (r*x.pos) * (x.lab (r*1))⁻¹ * (f r)⁻¹ = _
  rw [mul_one,mul_comm (x.lab r),mul_inv_cancel_right]
  rfl
lemma comm_sq (x y : Lamp) : ⁅x,y⁆ * ⁅x,y⁆ = 1 := Walk.eq
  (by simp [posC]) (by simp [Walk.mul_lab,posC,bit_sq])
lemma invol_comm {x y : Lamp} (hx : x*x = 1) (hy : y*y = 1) : Commute x ⁅x,y⁆ := by
  have hi := mul_eq_one_iff_inv_eq.mp (comm_sq x y)
  rw [commutatorElement_inv] at hi
  show x * ⁅x,y⁆ = ⁅x,y⁆ * x
  calc
    _ = ⁅y,x⁆ * x := by
      simp only [commutatorElement_def,mul_eq_one_iff_inv_eq.mp hx,mul_eq_one_iff_inv_eq.mp hy,
        ← mul_assoc,hx,one_mul]
      rw [mul_assoc _ x x,hx,mul_one]
    _ = _ := by rw [hi]

def axis (b : Bool) (x : Rod) : Addr := if b then (1,x,1) else (x,1,1)
def unitV (i : Four) : Rod := fun j => if j = i ∧ i ≠ 0 then on else 1
def coreL (b : Bool) (i : Four) := ray b (axis b (unitV i))
def toggle (u : Tag) : Addr := (1,1,fun v => if v = u then on else 1)
def markL (u : Tag) := ray (!u.1) (toggle u)
lemma zeroL (b : Bool) : coreL b 0 = 1 := by
  have h : axis b (unitV 0) = 1 := by
    have he : unitV 0 = 1 := by funext j; simp [unitV]
    cases b <;> simp [axis,he]
  exact (congrArg (ray b) h).trans (map_one _)
lemma axis_mul (b : Bool) (x y : Rod) : axis b x * axis b y = axis b (x*y) := by
  cases b <;> simp [axis]

lemma pairDelta (a b x y : Rod) :
    pairV (a*x) b - pairV a b - (pairV (a*x) (b*y) - pairV a (b*y)) = -pairV x y := by
  have h (u v : Bit) : (u*v).toAdd = u.toAdd + v.toAdd := rfl
  simp only [pairV,Pi.mul_apply,h]
  ring

def dotLamp (d : ZMod 2) : Lamp := transL (fun r => if r.2.2 = 1 then Multiplicative.ofAdd (-d) else 1)
lemma cross (x y : Rod) : ⁅ray false (axis false x),ray true (axis true y)⁆ = dotLamp (pairV x y) := by
  apply Walk.eq (posC _ _)
  intro r
  rw [labC]
  change beacon (r*(x,1,1)) * (beacon r)⁻¹ * 1 *
    (beacon (r*(1,y,1)*(x,1,1)) * (beacon (r*(1,y,1)))⁻¹)⁻¹ * (1:Bit)⁻¹ =
      if r.2.2 = 1 then Multiplicative.ofAdd (-pairV x y) else 1
  by_cases h : r.2.2 = 1
  · simp only [beacon,Prod.fst_mul,Prod.snd_mul,mul_one,h,↓reduceIte,inv_one]
    have hh := pairDelta r.1 r.2.1 x y
    simp only [sub_eq_add_neg] at hh
    exact congrArg Multiplicative.ofAdd hh
  · simp [beacon,h]
lemma core_dot (b : Bool) (i : Four) (d : ZMod 2) : Commute (coreL b i) (dotLamp d) := by
  apply (translate (x := dotLamp d) rfl _).mpr
  intro r
  cases b <;> simp [dotLamp,transL,coreL,ray_pos,axis]
lemma pairCore (i j : Four) : Commute (coreL false i * coreL false j)
    (coreL true i * coreL true (cyc j)) := by
  have h : ∀ i j : Four, pairV (unitV i * unitV j) (unitV i * unitV (cyc j)) = 0 := by decide
  apply commutatorElement_eq_one_iff_commute.mp
  unfold coreL
  rw [← map_mul,← map_mul,axis_mul,axis_mul,cross,h]
  exact Walk.eq rfl (by simp [dotLamp,transL])

/-- Each additional marker takes a difference in a fresh bit direction. -/
def quiet (l : List Tag) (r : Addr) : Prop := ∀ i, i ∉ l → r.2.2 i = 1

open scoped Classical in
def pulse (l : List Tag) := transL (fun r => if quiet l r then on else 1)

lemma pulseStep (u : Tag) (l : List Tag) (hu : u ∉ l) : ⁅markL u,pulse l⁆ = pulse (u::l) := by
  classical
  unfold pulse markL
  rw [transC,ray_pos]
  have e (r : Addr) : quiet l (r*toggle u) ↔ quiet (u::l) r ∧ r.2.2 u = on := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_,?_⟩
      · simp only [List.mem_cons,not_or] at hi
        simpa [toggle,hi.1] using h i hi.2
      · have k : r.2.2 u * on = 1 := by simpa [toggle] using h u hu
        rw [mul_eq_one_iff_eq_inv.mp k,bit_inv]
    · rintro ⟨h,k⟩ i hi
      by_cases hiu : i = u
      · subst i; simp [toggle,k,bit_sq]
      · simp [toggle,hiu,h i (by simp [hiu,hi])]
  have f (r : Addr) : quiet l r ↔ quiet (u::l) r ∧ r.2.2 u = 1 := by
    constructor
    · exact fun h => ⟨fun i hi => h i (fun x => hi (List.mem_cons_of_mem u x)),h u hu⟩
    · rintro ⟨h,k⟩ i hi
      by_cases hiu : i = u
      · exact hiu.symm ▸ k
      · exact h i (by simp [hiu,hi])
  apply congrArg transL
  funext r
  rw [e,f]
  rcases bit_cases (r.2.2 u) with h|h <;> simp [h,on_ne,Ne.symm on_ne,bit_inv]

lemma pulseAll (l : List Tag) (hl : l.Nodup) :
    dif (l.map markL) ⁅coreL false 1,coreL true 3⁆ = pulse l := by
  induction l with
  | nil =>
    rw [List.map_nil,dif,coreL,coreL,cross]
    have h : -pairV (unitV 1) (unitV 3) = (1:ZMod 2) := by decide
    have e (r : Addr) : quiet [] r ↔ r.2.2 = 1 := by
      simp [quiet,funext_iff]
    unfold pulse dotLamp
    apply congrArg transL
    funext r
    simp only [e,h,on]
  | cons u l ih => rw [List.map_cons,dif,ih hl.of_cons,pulseStep u l hl.notMem]

lemma detectValue : (dif (tags.map markL) ⁅coreL false 1,coreL true 3⁆).lab 1 = on := by
  rw [pulseAll tags (Finset.nodup_toList _)]
  simp [pulse,transL,quiet]
