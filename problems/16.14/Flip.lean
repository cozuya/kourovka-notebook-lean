module
public import Mathlib

/-! The local trace identity underlying the Frobenius–Schur count. -/

public section
namespace Kourovka1614
open Module LinearMap
open scoped TensorProduct

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem trace_intertwine (e : V ≃ₗ[ℂ] W) (f : End ℂ V) (g : End ℂ W)
    (h : ∀ x, e (f x) = g (e x)) : trace ℂ V f = trace ℂ W g := by
  have hf : e.conj f = g := by
    ext y
    rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]
  rw [← hf, trace_conj']

variable (V) [FiniteDimensional ℂ V]

theorem trace_flip :
    trace ℂ _ (TensorProduct.comm ℂ V V).toLinearMap = (finrank ℂ V : ℂ) := by
  classical
  let b := Module.finBasis ℂ V
  rw [trace_eq_matrix_trace ℂ (b.tensorProduct b), Matrix.trace, Fintype.sum_prod_type]
  simp [toMatrix_apply, Basis.tensorProduct_apply, Basis.tensorProduct_repr_tmul_apply,
    Finsupp.single_apply]

variable {V}

theorem trace_involution_conj (f : End ℂ V) (hf : Function.Involutive f) :
    trace ℂ (End ℂ V) (LinearEquiv.ofInvolutive f hf).conj.toLinearMap =
      trace ℂ V f ^ 2 := by
  rw [sq]
  have h := trace_tensorProduct' (Dual.transpose f) f
  rw [trace_transpose' f] at h
  rw [← h]
  symm
  apply trace_intertwine (dualTensorHomEquiv ℂ V V)
  intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    ext x
    rw [TensorProduct.map_tmul, dualTensorHomEquiv_tmul]
    change a (f x) • f b = f (dualTensorHomEquiv ℂ V V (a ⊗ₜ[ℂ] b) (f x))
    rw [dualTensorHomEquiv_tmul, map_smul]
end

/-- On a full matrix algebra the square of the trace of an anti-involution
is the dimension. On endomorphisms its conjugation action is a tensor flip
under `x ⊗ y ↦ (z ↦ x * z * f y)`. -/
theorem trace_anti_sq {A : Type*} [Ring A] [Algebra ℂ A]
    [IsAzumaya ℂ A] (f : End ℂ A) (hf : Function.Involutive f)
    (hm : ∀ x y, f (x * y) = f y * f x) :
    trace ℂ A f ^ 2 = (finrank ℂ A : ℂ) := by
  let g := LinearEquiv.ofInvolutive f hf
  let e := (TensorProduct.congr (LinearEquiv.refl ℂ A)
    (g.trans (MulOpposite.opLinearEquiv ℂ))).trans
      (AlgEquiv.ofBijective (AlgHom.mulLeftRight ℂ A) IsAzumaya.bij).toLinearEquiv
  have he (x y z : A) : e (x ⊗ₜ[ℂ] y) z = x * z * f y := by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    exact AlgHom.mulLeftRight_apply ℂ A x (MulOpposite.op (f y)) z
  rw [← trace_involution_conj f hf, ← trace_flip A]
  symm
  apply trace_intertwine e
  intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    ext z
    rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul, he]
    change y * z * f x = f (e (x ⊗ₜ[ℂ] y) (f z))
    rw [he, hm, hm, hf y, hf z, mul_assoc]

end Kourovka1614
