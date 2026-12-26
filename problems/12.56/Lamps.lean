module
public import Colors

@[expose] public section
namespace Kourovka1256.Colors
open Classical
noncomputable section

abbrev Space := FreeGroup Lamp × ℤ
abbrev Act := Equiv.Perm Space

def permute (t : Equiv.Perm Lamp) : Act :=
  Equiv.prodCongr (FreeGroup.freeGroupCongr t).toEquiv (Equiv.refl _)

def light (p : Lamp) : Act :=
  Equiv.prodCongr (Equiv.mulLeft (FreeGroup.of p)) (Equiv.refl _)

def weight (p : Lamp) : ℤ := if color p then 0 else 1

def fee : FreeGroup Lamp →* Multiplicative ℤ := FreeGroup.lift (fun p => .ofAdd (weight p))

def rise (k : ℤ) : Act := Equiv.prodCongr (Equiv.refl _) (Equiv.addLeft k)

def meter : Act where
  toFun x := (x.1,(fee x.1).toAdd + x.2)
  invFun x := (x.1,x.2 - (fee x.1).toAdd)
  left_inv := by intro; simp
  right_inv := by intro; simp

theorem permute_apply (t : Equiv.Perm Lamp) (x : Space) :
    permute t x = (FreeGroup.map t x.1, x.2) := rfl

theorem light_apply (p : Lamp) (x : Space) :
    light p x = (FreeGroup.of p * x.1, x.2) := rfl

theorem rise_apply (k : ℤ) (x : Space) : rise k x = (x.1,k+x.2) := rfl

theorem meter_apply (x : Space) : meter x = (x.1,(fee x.1).toAdd + x.2) := rfl

theorem permute_mul (t u : Equiv.Perm Lamp) : permute t * permute u = permute (t * u) := by
  apply Equiv.Perm.ext
  intro x
  rw [Equiv.Perm.mul_apply,permute_apply,permute_apply,permute_apply]
  exact Prod.ext (FreeGroup.map.comp _ _ _) rfl

theorem power (k : ℕ) : permute (move 1) ^ k = permute (move k) := by
  induction k with
  | zero =>
    apply Equiv.Perm.ext
    intro x
    have he : ⇑(move (↑(0 : ℕ))) = id := by funext p; simp [move_act]
    rw [pow_zero,Equiv.Perm.one_apply,permute_apply,he,FreeGroup.map.id]
  | succ n ih =>
    rw [pow_succ,ih,permute_mul]
    congr 1
    exact Equiv.Perm.ext fun x => by simp [move_act,add_assoc]

theorem permute_light (t : Equiv.Perm Lamp) (x : Lamp) :
    permute t * light x = light (t x) * permute t := by
  exact Equiv.Perm.ext fun _ => by simp [light_apply,permute_apply]

theorem permute_meter (t : Equiv.Perm Lamp) (he : ∀ x, color x = color (t x)) :
    permute t * meter = meter * permute t := by
  have hh : fee.comp (FreeGroup.map t) = fee := by
    apply FreeGroup.ext_hom
    intro x
    simp only [fee,MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.lift_apply_of]
    have hw : weight (t x) = weight x := by simp only [weight,← he x]
    rw [hw]
  apply Equiv.Perm.ext
  intro x
  have hf : fee (FreeGroup.map t x.1) = fee x.1 := DFunLike.congr_fun hh x.1
  simp [permute_apply,meter_apply,hf]

theorem meter_light (p : Lamp) :
    meter * light p * (light p * meter)⁻¹ = rise (weight p) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Equiv.Perm.ext
  intro x
  simp [light_apply,meter_apply,rise_apply,map_mul,fee,add_assoc]

theorem rise_ne : rise 1 ≠ 1 := by
  intro h
  have he := DFunLike.congr_fun h (1,0)
  simp [rise_apply] at he

theorem rise_permute (t : Equiv.Perm Lamp) : rise 1 * permute t = permute t * rise 1 := by
  exact Equiv.Perm.ext fun _ => rfl

theorem rise_meter : rise 1 * meter = meter * rise 1 := by
  exact Equiv.Perm.ext fun _ => by simp [rise_apply,meter_apply]; omega

theorem rise_light (p : Lamp) : rise 1 * light p = light p * rise 1 := by
  exact Equiv.Perm.ext fun _ => rfl

theorem rise_zero : rise 0 = 1 := by
  exact Equiv.Perm.ext fun _ => by simp [rise_apply]

theorem mark_step (u : Pattern) (b : ℕ) :
    permute (move 1) ^ b * light (mark u 0) * (permute (move 1) ^ b)⁻¹ = light (mark u b) := by
  rw [power,mul_inv_eq_iff_eq_mul,permute_light]
  simp [move_act,mark]

theorem realize {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (b d : ℕ) (u v : Pattern)
    (h : ∀ i : ℤ, u (a*i+b) ↔ v (c*i+d)) :
    ∃ t : Act, t * meter = meter * t ∧ t * rise 1 = rise 1 * t ∧
      t * permute (move 1)^a = permute (move 1)^c * t ∧
      t * light (mark u b) = light (mark v d) * t := by
  obtain ⟨t,ht,hmove,hmark⟩ := controller ha hc b d u v h
  refine ⟨permute t, permute_meter t ht, (rise_permute t).symm, ?_, ?_⟩
  · rw [power,power,permute_mul,permute_mul]
    exact congrArg permute (Equiv.Perm.ext hmove)
  · rw [permute_light,hmark]

end
end Kourovka1256.Colors
