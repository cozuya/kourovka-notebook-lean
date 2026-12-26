module
public import Mathlib

@[expose] public section
namespace Kourovka1256.CosetTest
noncomputable section
open Classical Multiplicative

variable {G : Type} [Group G] {X : Type} [MulAction G X]

abbrev Bits (X : Type) := Multiplicative (X →₀ ZMod 2)

def shift (G X : Type) [Group G] [MulAction G X] : G →* MulAut (Bits X) where
  toFun g := AddEquiv.toMultiplicative (Finsupp.domCongr (MulAction.toPerm g))
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Multiplicative.toAdd.injective
    ext x
    change Finsupp.domCongr (MulAction.toPerm (1:G)) f.toAdd x = f.toAdd x
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
    change f.toAdd ((1:G)⁻¹ • x) = _
    simp
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro f
    apply Multiplicative.toAdd.injective
    ext x
    change Finsupp.domCongr (MulAction.toPerm (g*h)) f.toAdd x =
      Finsupp.domCongr (MulAction.toPerm g) (Finsupp.domCongr (MulAction.toPerm h) f.toAdd) x
    simp only [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
    change f.toAdd ((g*h)⁻¹ • x) = f.toAdd (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev,mul_smul]

theorem eval (g : G) (u : Bits X) (x : X) :
    ((shift G X g) u).toAdd (g • x) = u.toAdd x := by
  change Finsupp.domCongr (MulAction.toPerm g) u.toAdd (g • x) = _
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  exact congrArg u.toAdd ((MulAction.toPerm g).symm_apply_apply x)

theorem periodic {g : G} {u : Bits X} (hu : u ≠ 1) (he : shift G X g u = u) :
    ∃ x : X, ∃ k : ℕ, 0 < k ∧ g ^ k • x = x := by
  have hx : ∃ x : X, u.toAdd x ≠ 0 := by
    by_contra! h
    apply hu
    apply Multiplicative.toAdd.injective
    ext x
    exact h x
  obtain ⟨x,hx⟩ := hx
  have h (i : ℕ) : g ^ i • x ∈ u.toAdd.support := by
    have hi : shift G X (g ^ i) u = u := by
      induction i with
      | zero => rw [pow_zero,map_one]; rfl
      | succ i ih =>
        rw [pow_succ,map_mul,MulAut.mul_apply,he,ih]
    have hy := eval (g^i) u x
    rw [hi] at hy
    exact Finsupp.mem_support_iff.mpr (hy.symm ▸ hx)
  let f (i : ℕ) : ↥(u.toAdd.support) := ⟨_,h i⟩
  have hn : ¬Function.Injective f := fun hi => by have : Finite ℕ := Finite.of_injective f hi; exact not_finite ℕ
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hn
  have aux (a b : ℕ) (hlt : a < b) (heq : f a = f b) : ∃ k : ℕ, 0 < k ∧ g^k • x = x := by
    have hb : g^a • x = g^b • x := congrArg Subtype.val heq
    refine ⟨b-a,by omega,?_⟩
    apply MulAction.injective (g^a)
    dsimp only
    rw [← mul_smul,← pow_add,Nat.add_sub_of_le hlt.le,hb]
  exact ⟨x,(lt_or_gt_of_ne hne).elim (fun h => aux i j h hij) (fun h => aux j i h hij.symm)⟩

abbrev Places (w : G) := G ⧸ Subgroup.zpowers w
abbrev Test (w : G) := SemidirectProduct (Bits (Places w)) G (shift G (Places w))

def origin (w : G) : Places w := QuotientGroup.mk 1

def unitBit (w : G) : Bits (Places w) := ofAdd (Finsupp.single (origin w) 1)

def lamp (w : G) : Test w := SemidirectProduct.inl (unitBit w)

theorem lamp_ne (w : G) : lamp w ≠ 1 := by
  intro h
  have he : unitBit w = 1 := congrArg SemidirectProduct.left h
  have h' := congrArg (fun z : Bits (Places w) => z.toAdd (origin w)) he
  simp [unitBit] at h'

theorem lamp_order (w : G) : lamp w * lamp w = 1 := by
  rw [lamp,← map_mul]
  have h : unitBit w * unitBit w = 1 := by
    apply Multiplicative.toAdd.injective
    change Finsupp.single (origin w) (1:ZMod 2) + Finsupp.single (origin w) (1:ZMod 2) = 0
    rw [← Finsupp.single_add, show (1:ZMod 2)+1 = 0 by decide, Finsupp.single_zero]
  rw [h,map_one]

theorem lamp_fixed (w : G) : SemidirectProduct.inr w * lamp w = lamp w * SemidirectProduct.inr w := by
  have hw : w • origin w = origin w := by
    change (QuotientGroup.mk (w*1) : Places w) = QuotientGroup.mk (1:G)
    symm
    rw [QuotientGroup.eq,inv_one,one_mul,mul_one]
    exact Subgroup.mem_zpowers w
  have hh : shift G (Places w) w (unitBit w) = unitBit w := by
    apply Multiplicative.toAdd.injective
    ext x
    obtain ⟨x,rfl⟩ := (MulAction.toPerm w).surjective x
    change (shift G (Places w) w (unitBit w)).toAdd (w • x) = (unitBit w).toAdd (w • x)
    rw [eval]
    by_cases hx : x = origin w
    · rw [hx,hw]
    have hn : w • x ≠ origin w := fun h => hx (MulAction.injective w (h.trans hw.symm))
    simp [unitBit,hx,hn]
  apply SemidirectProduct.ext <;> simp [lamp,hh]

theorem detects {w : G} (u v : Test w) (hu : u ≠ 1) (hr : u.right = 1) (hc : v*u = u*v) :
    ∃ (x : G) (k : ℕ) (m : ℤ), 0 < k ∧ x⁻¹ * v.right ^ k * x = w ^ m := by
  have he : shift G (Places w) v.right u.left = u.left := by
    have hh := congrArg SemidirectProduct.left hc
    simp only [SemidirectProduct.mul_left,hr,map_one,MulAut.one_apply] at hh
    rw [mul_comm u.left] at hh
    exact mul_left_cancel hh
  have hl : u.left ≠ 1 := fun h => hu (SemidirectProduct.ext h hr)
  obtain ⟨q,k,hk,hq⟩ := periodic hl he
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  change (QuotientGroup.mk (v.right^k*x) : Places w) = QuotientGroup.mk x at hq
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp hq.symm)
  exact ⟨x,k,m,hk,by rw [mul_assoc,hm]⟩

end
end Kourovka1256.CosetTest
