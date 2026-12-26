module
public import Base

/-
An algebraic model of path labels on a cover. The multiplication rule for Walk
is concatenation in path order. Checking squares suffices to obtain labels on
all group elements, and evaluation at any point is multiplicative on loops.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped Classical commutatorElement

/-- A displacement and a label at every possible starting point. -/
structure Walk (R D : Type) where
  pos : R
  lab : R → D

namespace Walk
variable {R D : Type} [Group R] [Group D]
omit [Group R] [Group D] in
lemma eq {x y : Walk R D} (hp : x.pos = y.pos) (hl : ∀ r, x.lab r = y.lab r) : x = y := by
  cases x; cases y; congr; exact funext hl

instance : One (Walk R D) := ⟨⟨1,fun _ => 1⟩⟩
instance : Mul (Walk R D) := ⟨fun x y => ⟨x.pos*y.pos,fun r => x.lab r * y.lab (r*x.pos)⟩⟩
instance : Inv (Walk R D) := ⟨fun x => ⟨x.pos⁻¹, fun r => (x.lab (r*x.pos⁻¹))⁻¹⟩⟩

@[simp] lemma mul_pos (x y : Walk R D) : (x*y).pos = x.pos*y.pos := rfl
@[simp] lemma inv_pos (x : Walk R D) : x⁻¹.pos = x.pos⁻¹ := rfl
@[simp] lemma one_pos : (1 : Walk R D).pos = 1 := rfl
lemma mul_lab (x y : Walk R D) (r : R) : (x*y).lab r = x.lab r * y.lab (r*x.pos) := rfl
lemma inv_lab (x : Walk R D) (r : R) : x⁻¹.lab r = (x.lab (r*x.pos⁻¹))⁻¹ := rfl
@[simp] lemma one_lab (r : R) : (1 : Walk R D).lab r = 1 := rfl

instance : Group (Walk R D) where
  mul_assoc x y z := eq (mul_assoc ..) (fun _ => by simp [mul_lab,mul_assoc])
  one_mul x := eq (one_mul _) (fun _ => by simp [mul_lab])
  mul_one x := eq (mul_one _) (fun _ => by simp [mul_lab])
  inv_mul_cancel x := eq (inv_mul_cancel _) (fun _ => by simp [inv_lab,mul_lab])

def proj : Walk R D →* R where
  toFun := pos
  map_one' := rfl
  map_mul' _ _ := rfl

lemma metabelian {R D : Type} [CommGroup R] [CommGroup D] : derivedSeries (Walk R D) 2 = ⊥ := by
  have h : derivedSeries (Walk R D) 1 ≤ proj.ker := Abelianization.commutator_subset_ker _
  apply le_bot_iff.mp
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have hx' : x.pos = 1 := h hx
  have hy' : y.pos = 1 := h hy
  exact (commutatorElement_eq_one_iff_mul_comm.mpr
    (eq (mul_comm _ _) (by simp [mul_lab,hx',hy',mul_comm])))
end Walk

variable {R D : Type} [Group R] [Group D]

structure Labels (p : A →* R) (D : Type) [Group D] where
  read : A → R → D
  mul : ∀ x y r, read (x*y) r = read x r * read y (r*p x)

namespace Labels
variable {p : A →* R}

lemma build (p : A →* R) (v : Idx → R → D)
    (h : ∀ i j, graph.Adj i j → ∀ r, v i r * v j (r*p (a i)) = v j r * v i (r*p (a j))) :
    ∃ L : Labels p D, ∀ i r, L.read (a i) r = v i r := by
  let F := send (fun i => Walk.mk (p (a i)) (v i))
    (fun i j hij => Walk.eq ((edge hij).map p).eq (h i j hij))
  have he : Walk.proj.comp F = p := by
    apply PresentedGroup.ext
    intro i
    change (F (a i)).pos = _
    dsimp [F]
    erw [send_a]
  refine ⟨⟨fun x => (F x).lab,?_⟩,?_⟩
  · intro x y r
    rw [map_mul,Walk.mul_lab]
    rw [show (F x).pos = p x from DFunLike.congr_fun he x]
  · intro i r
    dsimp [F]
    erw [send_a]

variable (L : Labels p D)
@[simp] lemma one (r : R) : L.read 1 r = 1 := by
  simpa using (L.mul 1 1 r).symm

lemma inv (x : A) (r : R) : L.read x⁻¹ r = (L.read x (r*(p x)⁻¹))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa using (L.mul x⁻¹ x r).symm

lemma conj {x : A} (hx : p x = 1) (b : A) (r : R) :
    L.read (MulAut.conj b x) r = MulAut.conj (L.read b r) (L.read x (r*p b)) := by
  simp [MulAut.conj_apply,L.mul,L.inv,hx]

lemma loopHom_le {E : Subgroup A} (he : E ≤ p.ker) (r : R)
    (hc : ∀ x ∈ E, ∀ y ∈ E, Commute (L.read x r) (L.read y r)) :
    ∀ x ∈ ⁅E,E⁆, L.read x r = 1 := by
  intro x hx
  have h : ∀ x ∈ ⁅E,E⁆, p x = 1 := fun _ h => he (E.commutator_le_self h)
  rw [Subgroup.commutator_def] at hx h
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    have a : p x = 1 := he hx
    have b : p y = 1 := he hy
    simpa [commutatorElement_def,L.mul,L.inv,a,b] using (hc x hx y hy).commutator_eq
  | one => simp
  | mul x y hx _ hi hj => rw [L.mul,h x hx,mul_one,hi,hj,mul_one]
  | inv x hx hi => rw [L.inv,h x hx,inv_one,mul_one,hi,inv_one]

lemma loopHom {E : Subgroup A} (he : E ≤ p.ker) (r : R) :
    ∃ f : E →* D, ∀ x : E, f x = L.read x.val r := by
  refine ⟨⟨⟨fun x => L.read x.val r,L.one r⟩,?_⟩,fun _ => rfl⟩
  intro x y
  change L.read (x.val*y.val) r = _
  rw [L.mul,show p x.val = 1 from he x.property,mul_one]
end Labels
