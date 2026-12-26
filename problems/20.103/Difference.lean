module
public import Transfer

/-
Conjugation minus identity on an abelian derived group is a commutator.
We realize a product of such differences by dif, avoiding the need to present
a module over a group ring. For arguments in P, E is the commutator followed
by these differences. Its two product rules give the four-corner relation
esquare whenever the commutator at the input corner is killed.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement Classical

variable {R : Type} [Group R]

def dif : List R → R → R
  | [],x => x
  | g::gs,x => ⁅g,dif gs x⁆

lemma map_dif {S : Type} [Group S] (f : R →* S) (l : List R) (x : R) :
    f (dif l x) = dif (l.map f) (f x) := by
  induction l <;> simp_all [dif,map_commutatorElement]

lemma comm_mem {D : Subgroup R} [D.Normal] {x : R} (hx : x ∈ D) (g : R) :
    ⁅g,x⁆ ∈ D := D.mul_mem (cn hx g) (D.inv_mem hx)

lemma dif_mem {D : Subgroup R} [D.Normal] {x : R} (hx : x ∈ D) (l : List R) :
    dif l x ∈ D := by
  induction l with
  | nil => exact hx
  | cons g l ih => exact comm_mem ih g

lemma cconj {g x y : R} (h : Commute g x) (k : Commute g y) : Commute g ⁅x,y⁆ :=
  ((h.mul_right k).mul_right h.inv_right).mul_right k.inv_right

/-- A commutator identity modulo the second derived group, applied to the switches. -/
lemma four {D : Subgroup R} {g f l r : R} (ha : ⁅⁅D,D⁆,⁅D,D⁆⁆ = ⊥)
    (hg : g ∈ D) (hf : f ∈ D) (hl : l ∈ ⁅D,D⁆) (hr : r ∈ ⁅D,D⁆) :
    ⁅l*g,r*f⁆ * ⁅g,f⁆ = ⁅l*g,f⁆ * ⁅g,r*f⁆ := by
  have h := commuteAt ha hl hr
  have k := commuteAt ha hr (Subgroup.commutator_mem_commutator hg hf)
  have k' := commuteAt ha hl (Subgroup.commutator_mem_commutator hg
    (D.mul_mem (D.commutator_le_self hr) hf))
  have k'' := commuteAt ha hl (Subgroup.commutator_mem_commutator hg hf)
  have u := commuteAt ha hr (Subgroup.commutator_mem_commutator (D.commutator_le_self hl) hf)
  have v := commuteAt ha (Subgroup.commutator_mem_commutator hg (D.commutator_le_self hr))
    (Subgroup.commutator_mem_commutator (D.commutator_le_self hl) hf)
  have w := commuteAt ha (Subgroup.commutator_mem_commutator hg (D.commutator_le_self hr))
    (Subgroup.commutator_mem_commutator hg hf)
  rw [commutatorElement_mul_left_eq_conj_mul, k'.eq,mul_inv_cancel_right,
    commutatorElement_mul_left_eq_conj_mul l g f,k''.eq,mul_inv_cancel_right,
    commutatorElement_mul_right_eq_mul_conj, commutatorElement_mul_right_eq_mul_conj l,
    h.commutator_eq,one_mul, u.eq,mul_inv_cancel_right]
  rw [mul_assoc ⁅g,r⁆ r,k.eq,← mul_assoc ⁅g,r⁆,mul_inv_cancel_right]
  rw [mul_assoc ⁅g,r⁆,w.mul_right v |>.eq,mul_assoc _ ⁅g,r⁆]

lemma rectangle {D : Subgroup R} {g f s t : R} (ha : ⁅⁅D,D⁆,⁅D,D⁆⁆ = ⊥)
    (hg : g ∈ D) (hf : f ∈ D) (hs : s ∈ D) (ht : t ∈ D)
    (e : Commute s f) (d : Commute t g) (c : Commute s t) :
    MulAut.conj (s*t) ⁅g,f⁆ * ⁅g,f⁆ = MulAut.conj s ⁅g,f⁆ * MulAut.conj t ⁅g,f⁆ := by
  have he : MulAut.conj s f = f := by rw [MulAut.conj_apply,e.eq,mul_inv_cancel_right]
  have hd : MulAut.conj t g = g := by rw [MulAut.conj_apply,d.eq,mul_inv_cancel_right]
  rw [map_commutatorElement,map_commutatorElement,map_commutatorElement, he,hd,
    show MulAut.conj (s*t) g = MulAut.conj s g by rw [map_mul,MulAut.mul_apply,hd],
    show MulAut.conj (s*t) f = MulAut.conj t f by rw [c.eq,map_mul,MulAut.mul_apply,he],
    conj_eq_commutatorElement_mul,conj_eq_commutatorElement_mul]
  exact four ha hg hf (Subgroup.commutator_mem_commutator hs hg)
    (Subgroup.commutator_mem_commutator ht hf)

abbrev P := derivedSeries H 1
abbrev V := derivedSeries H 2
lemma vc {x y : H} (hx : x ∈ V) (hy : y ∈ V) : Commute x y :=
  commuteAt (D := V) hthree hx hy

lemma dmul {x y : H} (hx : x ∈ V) (hy : y ∈ V) (l : List H) :
    dif l (x*y) = dif l x * dif l y := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have he := vc (dif_mem hx l) (comm_mem (dif_mem hy l) g)
    rw [dif,ih,commutatorElement_mul_right_eq_mul_conj,mul_assoc _ (dif l x),he.eq,← mul_assoc,
      mul_inv_cancel_right,dif,dif]

lemma swapAction {x g h : H} (hx : x ∈ V) (hg : g ∈ P) (hh : h ∈ P) :
    MulAut.conj g (MulAut.conj h x) = MulAut.conj h (MulAut.conj g x) := by
  have he := vc (dcom hg hh) (cn (cn hx g) h)
  rw [← MulAut.mul_apply,← map_mul, show g*h = ⁅g,h⁆*(h*g) by rw [commutatorElement_def]; group,
    map_mul,MulAut.mul_apply, map_mul (MulAut.conj) h g,MulAut.mul_apply]
  rw [MulAut.conj_apply,he.eq,mul_inv_cancel_right]

lemma dconj {l : List H} (hl : ∀ g ∈ l, g ∈ P) {x g : H} (hx : x ∈ V) (hg : g ∈ P) :
    dif l (MulAut.conj g x) = MulAut.conj g (dif l x) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [List.forall_mem_cons] at hl
    rw [dif,ih hl.2,dif]
    change MulAut.conj h (MulAut.conj g (dif l x)) * _ =
      MulAut.conj g (MulAut.conj h (dif l x) * (dif l x)⁻¹)
    rw [swapAction (dif_mem hx _) hl.1 hg,map_mul,map_inv]

lemma dann {l : List H} (hl : ∀ g ∈ l, g ∈ P) {x g : H} (hx : x ∈ V) (he : g ∈ l)
    (hc : Commute g x) : dif l x = 1 := by
  induction l with
  | nil => simp at he
  | cons h l ih =>
    rw [List.forall_mem_cons] at hl
    rw [dif]
    rcases List.mem_cons.mp he with rfl|he
    · change MulAut.conj g (dif l x) * _ = _
      rw [← dconj hl.2 hx hl.1, MulAut.conj_apply,hc.eq,mul_inv_cancel_right,mul_inv_cancel]
    · rw [ih hl.2 he,commutatorElement_one_right]

def E (l : List H) (x y : H) := dif l ⁅x,y⁆
variable {l : List H} {x y u v d e : H}

lemma ev (l : List H) (hx : x ∈ P) (hy : y ∈ P) : E l x y ∈ V :=
  dif_mem (dcom hx hy) _

lemma etrans (hl : ∀ g ∈ l, g ∈ P) (hx : x ∈ P) (hu : u ∈ P) (hy : y ∈ P) :
    E l (x*u) y = MulAut.conj x (E l u y) * E l x y := by
  unfold E
  rw [commutatorElement_mul_left_eq_conj_mul,
    ← MulAut.conj_apply,
    dmul (cn (dcom hu hy) x) (dcom hx hy),dconj hl (dcom hu hy) hx]

lemma esym (hx : x ∈ P) (hy : y ∈ P) (h : E l x y = 1) : E l y x = 1 := by
  have he := dmul (dcom hx hy) (dcom hy hx) l
  have ho : ∀ w : List H, dif w 1 = 1 := by intro w; induction w <;> simp_all only [dif,commutatorElement_one_right]
  rw [← commutatorElement_inv x y,mul_inv_cancel,ho] at he
  unfold E at *
  rw [h,one_mul] at he
  rw [commutatorElement_inv] at he
  exact he.symm

lemma eleft (hl : ∀ g ∈ l, g ∈ P) (hx : x ∈ P) (hu : u ∈ P) (hy : y ∈ P)
    (h : E l u y = 1) : E l (x*u) y = E l x y := by rw [etrans hl hx hu hy,h,map_one,one_mul]

lemma eright (hl : ∀ g ∈ l, g ∈ P) (hx : x ∈ P) (hy : y ∈ P) (hv : v ∈ P)
    (h : E l x v = 1) : E l x (y*v) = E l x y := by
  unfold E at *
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ y, mul_assoc ⁅x,y⁆,← MulAut.conj_apply,
    dmul (dcom hx hy) (cn (dcom hx hv) y),dconj hl (dcom hx hv) hy,h,map_one,mul_one]

lemma eforce (hl : ∀ g ∈ l, g ∈ P) (hx : x ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (he : e ∈ P) (hy : y ∈ P) (h : e*x = u*v) (a : E l u y = 1) (b : E l v y = 1)
    (c : E l e y = 1) : E l x y = 1 := by
  have eq : E l (e*x) y = 1 := by rw [h,eleft hl hu hv hy b,a]
  rw [etrans hl he hx hy,c,mul_one] at eq
  exact (map_eq_one_iff _ (MulAut.conj e).injective).mp eq

lemma esquare (hl : ∀ g ∈ l, g ∈ P) (hx : x ∈ P) (hu : u ∈ P) (hy : y ∈ P) (hv : v ∈ P)
    (h : E l u v = 1) : E l (x*u) (y*v) * E l x y = E l (x*u) y * E l x (y*v) := by
  rw [etrans hl hx hu (P.mul_mem hy hv),eright hl hu hy hv h, etrans hl hx hu hy,
    mul_assoc,mul_assoc,(vc (ev l hx (P.mul_mem hy hv)) (ev l hx hy)).eq]
