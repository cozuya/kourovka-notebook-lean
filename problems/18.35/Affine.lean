module
public import Laurent

@[expose] public section
noncomputable section
namespace Kourovka1835

open scoped commutatorElement

-- Coordinates in the target, using a single copy of its group ring.
def scaleP (p : P) : MulAut (Multiplicative R) where
  toFun v := Multiplicative.ofAdd (mP p * v.toAdd)
  invFun v := Multiplicative.ofAdd (mP (p⁻¹) * v.toAdd)
  left_inv v := by
    change mP (p⁻¹) * (mP p * v.toAdd) = v.toAdd
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  right_inv v := by
    change mP p * (mP (p⁻¹) * v.toAdd) = v.toAdd
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  map_mul' v w := congrArg Multiplicative.ofAdd (mul_add (mP p) v.toAdd w.toAdd)

def actionP : P →* MulAut (Multiplicative R) where
  toFun := scaleP
  map_one' := by
    apply MulEquiv.ext
    intro v
    change mP 1 * v.toAdd = v.toAdd
    rw [map_one, one_mul]
  map_mul' p q := by
    apply MulEquiv.ext
    intro v
    change mP (p * q) * v.toAdd = mP p * (mP q * v.toAdd)
    rw [map_mul, mul_assoc]

abbrev Aff := SemidirectProduct (Multiplicative R) P actionP

def pr : Aff →* P := SemidirectProduct.rightHom
def vec (g : Aff) : R := g.left.toAdd
def tr (r : R) : Aff := ⟨Multiplicative.ofAdd r, 1⟩
def xx : Aff := ⟨Multiplicative.ofAdd 1, X⟩
def yy : Aff := ⟨Multiplicative.ofAdd 0, Y⟩
def C : R := 1 - mP Y

theorem C_ne : C ≠ 0 := sub_ne_zero.mpr (mP_ne Y_ne).symm

theorem aff_ext {g h : Aff} (hv : vec g = vec h) (hp : pr g = pr h) : g = h :=
  SemidirectProduct.ext (congrArg Multiplicative.ofAdd hv) hp

@[simp] theorem vec_mul (g h : Aff) : vec (g*h) = vec g + mP (pr g) * vec h := rfl
@[simp] theorem vec_one : vec 1 = 0 := rfl
@[simp] theorem vec_tr (r : R) : vec (tr r) = r := rfl
@[simp] theorem pr_tr (r : R) : pr (tr r) = 1 := rfl
@[simp] theorem vec_xx : vec xx = 1 := rfl
@[simp] theorem vec_yy : vec yy = 0 := rfl
@[simp] theorem pr_xx : pr xx = X := rfl
@[simp] theorem pr_yy : pr yy = Y := rfl
@[simp] theorem tr_zero : tr 0 = 1 := rfl

theorem eq_tr {g : Aff} (hg : pr g = 1) : g = tr (vec g) := aff_ext rfl hg

theorem tr_add (r s : R) : tr (r+s) = tr r * tr s := by
  apply aff_ext <;> simp

theorem tr_zsmul (n : ℤ) (r : R) : tr (n • r) = tr r ^ n := by
  exact map_zpow (SemidirectProduct.inl : Multiplicative R →* Aff) (Multiplicative.ofAdd r) n

theorem tr_conj (g : Aff) (r : R) : g * tr r * g⁻¹ = tr (mP (pr g) * r) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply aff_ext <;> simp [add_comm]

theorem tr_comm (g : Aff) (r : R) : ⁅g,tr r⁆ = tr ((mP (pr g) - 1) * r) := by
  rw [commutatorElement_def, tr_conj, mul_inv_eq_iff_eq_mul, ← tr_add]
  congr 1
  ring

theorem tr_C : ⁅xx,yy⁆ = tr C := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply aff_ext <;> simp [C, mul_comm]

theorem aff_comm {g h : Aff} (hg : pr g = 1) (hh : pr h = 1) : Commute g h := by
  show g*h = h*g
  apply aff_ext <;> simp [hg, hh, add_comm]

theorem pr_of_double_comm (g : Aff) (hg : Commute g ⁅g,tr C⁆) : pr g = 1 := by
  have he := hg.eq
  rw [tr_comm] at he
  have hv := congrArg vec he
  simp only [vec_mul, vec_tr, pr_tr, map_one, one_mul] at hv
  by_contra hn
  have h := sub_ne_zero.mpr (mP_ne hn)
  apply mul_ne_zero h (mul_ne_zero h C_ne)
  linear_combination hv

theorem P_decomp (p : P) : X ^ p.toAdd.1 * Y ^ p.toAdd.2 = p := by
  apply Multiplicative.toAdd.injective
  simp [X, Y]

theorem gen_P (H : Subgroup Aff) (hx : xx ∈ H) (hy : yy ∈ H) (p : P) :
    ∃ g ∈ H, pr g = p := by
  refine ⟨_, H.mul_mem (H.zpow_mem hx p.toAdd.1) (H.zpow_mem hy p.toAdd.2), ?_⟩
  simp [P_decomp]

-- Used for the lifted ambient group as well as the constructed group.
theorem derived_killed {G A : Type*} [Group G] [CommGroup A] (f : G →* A)
    {g : G} (h : g ∈ commutator G) : f g = 1 :=
  Abelianization.commutator_subset_ker f h

universe u

theorem aff_lift_comm : ∀ g ∈ commutator (ULift.{u} Aff),
    ∀ h ∈ commutator (ULift.{u} Aff), Commute g h := by
  intro g hg h hh
  let d : ULift.{u} Aff ≃* Aff := MulEquiv.ulift
  have hc := aff_comm (g := d g) (h := d h)
    (derived_killed (pr.comp d.toMonoidHom) hg) (derived_killed (pr.comp d.toMonoidHom) hh)
  exact d.injective ((map_mul d _ _).trans (hc.eq.trans (map_mul d _ _).symm))

end Kourovka1835
