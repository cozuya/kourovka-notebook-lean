module
public import Kourovka.Voltage

/-
The finite frame alone need not have free outer directions. Lift it to a regular
wreath product. The two components of the value along a step t from k are signed
free letters indexed by ktQ and kP. On the wall subgroup the first component is
trivial and the second telescopes, so the lift of that subgroup is still finite.
On a reduced path in one outer direction the relevant letters at successive
steps have distinct indices (Turns); they cannot cancel. The path test is in
Voltage. The freedom is used only to make the finite tests in Start possible.
-/

@[expose] public section
namespace K559
universe v
open RegularWreathProduct Route
variable {H K : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}

theorem Grid.Good.flip (h : Grid.Good A B g) : Grid.Good B A g⁻¹ where
  first x y hxy := h.first x y ⟨by simpa using hxy.2, by simpa using hxy.1⟩
  second x y hxy := by
    have e := h.second (g*x) (g*y) ⟨by simpa [mul_assoc] using hxy.2,
      by simpa [mul_assoc] using hxy.1⟩
    exact mul_left_cancel e
  out := by
    rintro ⟨a,ha,b,hb,eq⟩
    exact h.out ⟨_,A.inv_mem hb,_,B.inv_mem ha,by rw [← mul_inv_rev, eq, inv_inv]⟩

theorem turns (h : Grid.Good A B g) (f : H →* K) (C : Subgroup K) (t : K)
    (hc : ∀ x, f x ∈ C → x ∈ B) (ht : f g⁻¹ * t ∈ C) :
    Turns (f.comp A.subtype) t C := by
  intro a b c ha hn
  change (afterStep t b)⁻¹ * step t b * f a.val * afterStep t c ∈ C at hn
  cases b <;> cases c <;> simp [afterStep,step] at hn
  · have he : g⁻¹*a.val ∈ B := hc _ (by rw [map_mul]; simpa [mul_assoc] using C.mul_mem ht hn)
    exact h.out ⟨_,a.property,_,B.inv_mem he,by simp⟩
  · have he : g⁻¹ * a.val * g ∈ B := hc _ (by
      rw [map_mul,map_mul]
      simpa [mul_assoc] using C.mul_mem (C.mul_mem ht hn) (C.inv_mem ht))
    have e : a.val = 1 := h.second a.val 1 ⟨by simp,by simpa using he⟩
    exact Bool.false_ne_true (ha (Subtype.ext e))
  · have e : a.val = 1 := h.first a.val 1 ⟨by simp,by simpa using hc _ hn⟩
    exact Bool.false_ne_true (ha (Subtype.ext e)).symm
  · have he : a.val*g ∈ B := hc _ (by rw [map_mul]; simpa [mul_assoc] using C.mul_mem hn (C.inv_mem ht))
    exact h.out ⟨_,A.inv_mem a.property,_,he,by simp⟩

namespace Setup
variable (S : Setup A B g K)

abbrev Pair := FreeGroup (K ⧸ S.Q) × FreeGroup (K ⧸ S.P)
abbrev Space := S.Pair ≀ᵣ K

noncomputable def X (k : K) := letter S.Q S.sign k (k*S.t)
noncomputable def Y (k : K) := letter S.P S.sign k k
noncomputable def T : S.Space := ⟨fun u => (S.X u⁻¹, S.Y u⁻¹), S.t⟩

def F : H →* S.Space := inl.comp S.f

theorem s_g : S.sign (S.f g) = 1 := by
  have e := S.sw _ S.wT
  rw [map_mul,map_mul,map_inv,map_inv,mul_comm _ (S.sign S.t),← mul_assoc,
    show S.sign S.t * S.sign S.t = 1 from (by
      have hn : ∀ i : Multiplicative (ZMod 2), i*i = 1 := by decide
      exact hn _),one_mul,inv_eq_one] at e
  exact e

noncomputable def V (k : K) : S.Pair := (1,S.Y k)

noncomputable def walls : Subgroup S.Space where
  carrier := {x | x.right ∈ S.W ∧ ∀ k, wire x k = S.V k * (S.V (k*x.right))⁻¹}
  one_mem' := ⟨S.W.one_mem,fun k => by simp [wire]⟩
  mul_mem' {x y} hx hy := ⟨S.W.mul_mem hx.1 hy.1, fun k => by
    rw [wire_mul,hx.2,hy.2,mul_right,mul_assoc k, mul_assoc,inv_mul_cancel_left]⟩
  inv_mem' {x} hx := ⟨S.W.inv_mem hx.1,fun k => by
    rw [wire_inv,hx.2, inv_mul_cancel_right,inv_right,mul_inv_rev,inv_inv]⟩

theorem wt (k : K) : wire S.T k = (S.X k,S.Y k) := by simp [T,wire]

theorem wall_A (u : H) (hu : u ∈ A) : S.F u ∈ S.walls := by
  refine ⟨S.wA u hu, fun k => ?_⟩
  have e : S.Y k = S.Y (k*S.f u) :=
    letter_eq (by rw [map_mul,S.sw _ (S.wA _ hu),mul_one]) (by simpa using S.pa u hu)
  change 1 = _ * (S.V (k*S.f u))⁻¹
  unfold V
  rw [← e,mul_inv_cancel]

theorem wall_B (u : H) (hu : u ∈ B) : S.T * S.F u * S.T⁻¹ ∈ S.walls := by
  refine ⟨S.wB u hu, fun k => ?_⟩
  let w := S.t*S.f u*S.t⁻¹
  have e : S.X k = S.X (k*w) :=
    letter_eq (by rw [map_mul,S.sw _ (S.wB _ hu),mul_one])
      (by simpa [w,mul_assoc] using S.qb u hu)
  rw [wire_mul,wire_mul,wire_inv,wt,wt]
  change (S.X k, S.Y k) * 1 * (S.X (k*(S.t*S.f u)*S.t⁻¹), S.Y (k*(S.t*S.f u)*S.t⁻¹))⁻¹ =
    S.V k * (S.V (k*w))⁻¹
  rw [mul_one, mul_assoc k, e]
  simp [V,w]

theorem wall_T : S.T * S.F g⁻¹ * S.T ∈ S.walls := by
  refine ⟨S.wT,fun k => ?_⟩
  let z := S.t*S.f g⁻¹
  have hn : S.sign (k*z) ≠ S.sign k := by
    simp [z,S.s_g,S.st]
  have e : S.X (k*z) = (S.X k)⁻¹ := letter_inv hn (by
    simpa [z,mul_assoc] using S.qt)
  have e' : S.Y (k*z) = (S.Y (k*z*S.t))⁻¹ := letter_inv (by
    rw [map_mul S.sign (k*z)]; exact fun he => S.st (mul_left_cancel (he.symm.trans (mul_one _).symm)))
    (by simpa [mul_assoc] using S.pt)
  rw [wire_mul,wire_mul,wt,wt]
  change (S.X k,S.Y k)*1*(S.X (k*z),S.Y (k*z)) = S.V k * (S.V (k*(z*S.t)))⁻¹
  rw [mul_one, e, e',← mul_assoc k z]
  simp [V]

noncomputable def lifted : Frame A B g S.Space where
  f := S.F
  inj := fun _ _ eq => S.inj (congrArg RegularWreathProduct.right eq)
  t := S.T
  W := S.walls
  wA := S.wall_A
  wB := S.wall_B
  wT := S.wall_T
  apart k l hk hl eq := by
    have h := S.apart _ _ hk.1 hl.1 (congrArg RegularWreathProduct.right eq)
    apply wire_ext h
    intro u
    rw [hl.2,h,mul_one,mul_inv_cancel]
    rfl
  direct k l hk hl eq := S.direct _ _ hk.1 hl.1 (congrArg RegularWreathProduct.right eq)
  sign := S.sign.comp rightHom
  st := S.st
  sw _ hw := S.sw _ hw.1

theorem finite_wall [Finite K] : Finite S.lifted.W := by
  apply Finite.of_injective (fun x : S.walls => x.val.right)
  intro x y eq
  change x.val.right = y.val.right at eq
  exact Subtype.ext (wire_ext eq (by intro k; rw [x.property.2,y.property.2,eq]))

theorem left_free (h : Grid.Good A B g) (n : ℕ) :
    short (S.lifted.f.comp A.subtype) S.lifted.t n := by
  apply free (S.f.comp A.subtype) S.t S.Q S.T (MonoidHom.fst _ _) rfl _
    (turns h _ _ _ S.qh (by simpa using S.Q.inv_mem S.qt)) n
  intro k
  rw [S.wt]
  exact ⟨_,rfl⟩

theorem right_free (h : Grid.Good A B g) (n : ℕ) :
    short (S.lifted.f.comp B.subtype) (S.lifted.f g⁻¹ * S.lifted.t) n := by
  apply free (S.f.comp B.subtype) (S.f g⁻¹ * S.t) S.P (S.F g⁻¹ * S.T)
    (MonoidHom.snd _ _) rfl _ (turns h.flip _ _ _ S.ph (by simpa using S.pt)) n
  intro k
  rw [wire_mul,S.wt]
  change ∃ _, (1 : S.Pair).2 * S.Y (k * S.f g⁻¹) = _
  have he : S.Y (k * S.f g⁻¹) = letter S.P S.sign (k*S.f g⁻¹) (k*(S.f g⁻¹ * S.t)) :=
    letter_eq rfl (by simpa [mul_assoc] using S.pt)
  rw [he]
  exact ⟨_,one_mul _⟩
end Setup
end K559
