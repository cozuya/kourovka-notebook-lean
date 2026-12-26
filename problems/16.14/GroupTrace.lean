module
public import Fibers

/-! Inversion and diagonal operators on the group algebra. -/
@[expose] public section
noncomputable section
namespace Kourovka1614
open Module MonoidAlgebra
open LinearMap (trace mulLeft)

variable {G : Type*} [Group G]

abbrev GA (G : Type*) := MonoidAlgebra ℂ G

def inversion (G : Type*) [Group G] : End ℂ (GA G) :=
  mapDomainLinearMap ℂ ℂ (fun x ↦ x⁻¹)

theorem inversion_single (g : G) (a : ℂ) :
    inversion G (single g a) = single g⁻¹ a := mapDomainLinearMap_single ..

theorem inversion_inv (G : Type*) [Group G] : Function.Involutive (inversion G) := by
  intro x
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g a => rw [inversion_single, inversion_single, inv_inv]

theorem inversion_mul (x y : GA G) : inversion G (x * y) = inversion G y * inversion G x := by
  induction x using induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', mul_add]
  | single g a =>
    induction y using induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', add_mul]
    | single h b =>
      rw [single_mul_single, inversion_single, inversion_single, inversion_single,
        single_mul_single, mul_inv_rev, mul_comm a]

def scaleBy (f : G → ℂ) : End ℂ (GA G) :=
  (basis G ℂ).constr ℂ (fun g ↦ single g (f g))

theorem scaleBy_single (f : G → ℂ) (g : G) (a : ℂ) :
    scaleBy f (single g a) = single g (f g * a) := by
  have h : scaleBy f (single g 1) = single g (f g) := by
    rw [scaleBy, ← basis_apply, Basis.constr_basis]
  have h' : a • single g (1 : ℂ) = single g a := by rw [smul_single, smul_eq_mul, mul_one]
  rw [← h', map_smul, h, smul_single, smul_eq_mul, mul_comm]

theorem scaleBy_coeff (f : G → ℂ) (x : GA G) (g : G) :
    (scaleBy f x).coeff g = f g * x.coeff g := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, coeff_add, Finsupp.add_apply, hx, hy, mul_add]
  | single h b =>
    simp only [scaleBy_single, coeff_single, Finsupp.single_apply]
    split
    · subst h; rfl
    · rw [mul_zero]

theorem scaleBy_mul (f : G →* ℂ) (x y : GA G) :
    scaleBy f (x * y) = scaleBy f x * scaleBy f y := by
  induction x using induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | single g a =>
    induction y using induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
    | single h b =>
      rw [single_mul_single, scaleBy_single, scaleBy_single, scaleBy_single,
        single_mul_single, map_mul, mul_mul_mul_comm]

theorem scaleBy_inv (f : G → ℂ) (hf : ∀ g, f g * f g = 1) :
    Function.Involutive (scaleBy f) := by
  intro x
  apply MonoidAlgebra.ext
  ext g
  rw [scaleBy_coeff, scaleBy_coeff, ← mul_assoc, hf, one_mul]

theorem scaleBy_comm (f : G → ℂ) (hf : ∀ g, f g⁻¹ = f g) (x : GA G) :
    scaleBy f (inversion G x) = inversion G (scaleBy f x) := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single g a => rw [inversion_single, scaleBy_single, scaleBy_single, inversion_single, hf]

omit [Group G] in
theorem group_trace [Fintype G] (T : End ℂ (GA G)) :
    trace ℂ _ T = ∑ g : G, (T (single g 1)).coeff g := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (basis G ℂ), Matrix.trace]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_apply]
  rfl

theorem trace_inversion (G : Type*) [Group G] [Finite G] :
    trace ℂ _ (inversion G) = (Nat.card {x : G // x ^ 2 = 1} : ℂ) := by
  classical
  let _ := Fintype.ofFinite G
  rw [group_trace, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [inversion_single, coeff_single, Finsupp.single_apply, inv_eq_iff_mul_eq_one, sq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]

theorem trace_left [Finite G] (b : GA G) :
    wt LinearMap.id b = (Nat.card G : ℂ) * b.coeff 1 := by
  let _ := Fintype.ofFinite G
  rw [wt_id, group_trace]
  simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

end Kourovka1614
