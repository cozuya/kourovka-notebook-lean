module
public import Small
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {n : ℕ}

theorem end_cover (A T : End F V) (hn : 2 < finrank F V) (ha : NS A) (ht : NS T)
    (hi : Function.Injective A) (hj : Function.Injective T) (hd : det T = det A ^ finrank F V) :
    T ∈ cl A ^ finrank F V := by
  by_cases h : Thin A
  · exact h.cover hn ha hi ht hd
  exact (thick_cover (fun h1 h2 h3 => quad_all h1 h2 h3) hn hi h T ht hj hd).mem

theorem sl_nonscalar (α : Matrix.SpecialLinearGroup (Fin n) F)
    (h : α ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) :
    NS (Matrix.toLinAlgEquiv' α.val) := by
  intro a ha
  apply h
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  change g.val * α.val = α.val * g.val
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul,map_mul,ha,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

theorem sl_det (α : Matrix.SpecialLinearGroup (Fin n) F) :
    det (Matrix.toLinAlgEquiv' α.val) = 1 :=
  (LinearMap.det_toLin' α.val).trans α.property

theorem sl_cover (hn : 2 < n) (α β : Matrix.SpecialLinearGroup (Fin n) F)
    (hα : α ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F))
    (hβ : β ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) :
    β.val ∈ cl α.val ^ n := by
  let e : Matrix (Fin n) (Fin n) F ≃ₐ[F] End F (Fin n → F) := Matrix.toLinAlgEquiv'
  have hd : finrank F (Fin n → F) = n := by rw [finrank_pi,Fintype.card_fin]
  have h : e β.val ∈ cl (e α.val) ^ finrank F (Fin n → F) := end_cover _ _ (by omega)
    (sl_nonscalar α hα) (sl_nonscalar β hβ)
    (inj_unit (unit_det ((sl_det α).trans_ne one_ne_zero)))
    (inj_unit (unit_det ((sl_det β).trans_ne one_ne_zero))) (by simp [e,sl_det])
  rw [hd] at h
  have hh := prod_map e.symm.toAlgHom.toRingHom.toMonoidHom h
  change e.symm (e β.val) ∈ cl (e.symm (e α.val)) ^ n at hh
  rwa [e.symm_apply_apply,e.symm_apply_apply] at hh
