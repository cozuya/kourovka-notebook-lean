module
public import Local
@[expose] public section
noncomputable section

/-
The elementary group functor and the action on matrices. Entry (i,j) is
reindexed by left translation, the scaling automorphism and right translation.
In a product through j the middle translations cancel. This constructs the
required action and proves its coefficient formula, including diagonal entries.
-/
namespace K745
open Matrix SemidirectProduct
variable {T U G W H Y : Type} [Ring T] [Ring U] [Group G] [Group W] [Group H] [Group Y]

theorem mapEL (f : Mat T →+* Mat U) (h : ∀ i j, i ≠ j → ∀ v, ∃ w, f (Matrix.single i j v) = Matrix.single i j w) :
    ∃ g : EL T →* EL U, ∀ x, valM (g x) = f (valM x) := by
  let a := Units.map f.toMonoidHom
  have ha : elem T ≤ (elem U).comap a := by
    apply (Subgroup.closure_le _).mpr
    rintro x ⟨i,j,ij,b,e⟩
    obtain ⟨w,hw⟩ := h i j ij b
    apply Subgroup.subset_closure (k := {g : (Mat U)ˣ | ∃ i j : Idx, i ≠ j ∧ ∃ b, g.val = 1 + single i j b})
    exact ⟨i,j,ij,w,show f x.val = 1 + single i j w by rw [e,map_add,map_one,hw]⟩
  exact ⟨(a.comp (elem T).subtype).codRestrict (elem U) (fun x => ha x.2),fun x => rfl⟩

def via (f : T →+* U) : EL T →* EL U :=
  (mapEL f.mapMatrix (fun _ _ _ _ => ⟨_,Matrix.map_single _ _ _ f⟩)).choose

theorem via_val (f : T →+* U) (g : EL T) : valM (via f g) = f.mapMatrix (valM g) :=
  (mapEL f.mapMatrix (fun _ _ _ _ => ⟨_,Matrix.map_single _ _ _ f⟩)).choose_spec _

theorem via_rt (f : T →+* U) {i j} (h : i ≠ j) (a : T) : via f (rt i j a) = rt i j (f a) := by
  apply injM; rw [via_val,val_rt h,val_rt h,map_add,map_one,RingHom.mapMatrix_apply,map_single]

theorem via_inj (f : T →+* U) (hf : Function.Injective f) : Function.Injective (via f) := by
  intro x y e; apply injM; apply Matrix.map_injective hf
  exact (via_val f x).symm.trans (e ▸ (via_val f y))

abbrev atom {W : Type} (v : W) (r : K) : B W := MonoidAlgebra.single v r

theorem rootInd {i j : Idx} (ij : i ≠ j) (p : E W → Prop) (one : p 1)
    (mul : ∀ x y, p x → p y → p (x*y)) (base : ∀ v a, p (rt i j (atom v a))) (b : B W) :
    p (rt i j b) := by
  change p ((roots (B W)).x i j b)
  induction b using MonoidAlgebra.induction_linear with
  | zero => rw [(roots _).zero ij]; exact one
  | add x y hx hy => rw [(roots _).add ij]; exact mul _ _ hx hy
  | single v a => exact base _ _

theorem extBasis (f g : E W →* H) (h : ∀ i j, i ≠ j → ∀ v a, f (rt i j (atom v a)) = g (rt i j (atom v a))) :
    f = g := by
  apply extEl; intro i j ij b
  refine rootInd ij (fun x => f x = g x) (by simp) ?_ (h _ _ ij) b
  intro x y hx hy; rw [map_mul,map_mul,hx,hy]

open MonoidAlgebra

def move (t : G →* MulAut W) (d : DP t) (i j : Idx) : B W →+ B W where
  toFun := mapDomain (fun v => d.left i * t d.right v * (d.left j)⁻¹)
  map_zero' := mapDomain_zero _
  map_add' := mapDomain_add _

theorem moved (t : G →* MulAut W) (d : DP t) (i j : Idx) (v : W) (a : K) :
    move t d i j (atom v a) = atom (d.left i * t d.right v * (d.left j)⁻¹) a := mapDomain_single

theorem move_mul (t : G →* MulAut W) (d : DP t) (i j k : Idx) (b c : B W) :
    move t d i k (b*c) = move t d i j b * move t d j k c := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul]
  | single v a =>
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
    | single w b =>
      simp only [atom,MonoidAlgebra.single_mul_single,moved,map_mul]
      congr 1; group

def twist (t : G →* MulAut W) (d : DP t) : Mat (B W) →+* Mat (B W) where
  toFun A := Matrix.of fun i j => move t d i j (A i j)
  map_zero' := by apply Matrix.ext; intro i j; exact map_zero (move t d i j)
  map_add' _ _ := by apply Matrix.ext; intro i j; exact map_add (move t d i j) _ _
  map_one' := by
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply,Matrix.one_apply]
    split
    · subst j; rw [MonoidAlgebra.one_def,moved,map_one,mul_one,mul_inv_cancel]
    exact map_zero _
  map_mul' A C := by
    apply Matrix.ext; intro i j; simp only [Matrix.of_apply,Matrix.mul_apply,map_sum]
    exact Finset.sum_congr rfl fun k _ => move_mul t d i k j _ _

theorem twist_single (t : G →* MulAut W) (d : DP t) (i j : Idx) (x : B W) :
    twist t d (Matrix.single i j x) = Matrix.single i j (move t d i j x) := by
  apply Matrix.ext; intro a b
  change move t d a b (Matrix.single i j x a b) = _
  rw [Matrix.single_apply,Matrix.single_apply]; split
  · obtain ⟨rfl,rfl⟩ := ‹i = a ∧ j = b›; rfl
  exact map_zero _

def actE (t : G →* MulAut W) (d : DP t) :=
  (mapEL (twist t d) (fun i j _ x => ⟨_,twist_single t d i j x⟩)).choose

theorem act_val (t : G →* MulAut W) (d : DP t) (x : E W) : valM (actE t d x) = twist t d (valM x) :=
  (mapEL (twist t d) (fun i j _ x => ⟨_,twist_single t d i j x⟩)).choose_spec _

theorem act_rt (t : G →* MulAut W) (d : DP t) {i j} (h : i ≠ j) (v : W) (a : K) :
    actE t d (rt i j (atom v a)) = rt i j (atom (d.left i * t d.right v * (d.left j)⁻¹) a) := by
  apply injM; rw [act_val,val_rt h,map_add,map_one,twist_single,moved,val_rt h]

theorem act_one (t : G →* MulAut W) (x : E W) : actE t 1 x = x := by
  suffices actE t 1 = MonoidHom.id _ from DFunLike.congr_fun this x
  apply extBasis; intro i j h v a; rw [act_rt _ _ h]; simp

theorem act_mul (t : G →* MulAut W) (d e : DP t) (x : E W) : actE t (d*e) x = actE t d (actE t e x) := by
  suffices actE t (d*e) = (actE t d).comp (actE t e) from DFunLike.congr_fun this x
  apply extBasis; intro i j h v a
  rw [MonoidHom.comp_apply,act_rt _ _ h,act_rt _ _ h,act_rt _ _ h,mul_left,mul_right,Pi.mul_apply,
    Pi.mul_apply,map_mul,MulAut.mul_apply,map_mul,map_mul,map_inv]
  change rt i j (atom (d.left i * t d.right (e.left i) * _ * (d.left j * t d.right (e.left j))⁻¹) _) = _
  rw [_root_.mul_inv_rev]; simp only [mul_assoc]

def sigma (t : G →* MulAut W) : DP t →* MulAut (E W) where
  toFun d :=
    { toFun := actE t d
      invFun := actE t d⁻¹
      left_inv := by intro x; rw [← act_mul,inv_mul_cancel,act_one]
      right_inv := by intro x; rw [← act_mul,mul_inv_cancel,act_one]
      map_mul' := map_mul _ }
  map_one' := DFunLike.ext _ _ (act_one t)
  map_mul' _ _ := DFunLike.ext _ _ (act_mul _ _ _)

theorem sigma_rt (t : G →* MulAut W) (d : DP t) {i j} (h : i ≠ j) (v : W) (a : K) :
    sigma t d (rt i j (atom v a)) = rt i j (atom (d.left i * t d.right v * (d.left j)⁻¹) a) :=
  act_rt t d h v a

theorem sigma_coeff (t : G →* MulAut W) (d : DP t) (x : E W) (i j : Idx) (v : W) :
    (valM (sigma t d x) i j).coeff (d.left i * t d.right v * (d.left j)⁻¹) = (valM x i j).coeff v := by
  change (valM (actE t d x) i j).coeff _ = _
  rw [act_val]
  let f (v : W) := d.left i * t d.right v * (d.left j)⁻¹
  have hf : Function.Injective f := fun _ _ h => (t _).injective (mul_left_cancel (mul_right_cancel h))
  exact Finsupp.mapDomain_apply_of_injective hf _ v

abbrev Total (t : G →* MulAut W) := SemidirectProduct (E W) (DP t) (sigma t)
abbrev Big := Total τ
