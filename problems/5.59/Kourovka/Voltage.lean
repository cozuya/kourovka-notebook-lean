module
public import Kourovka.Frame
public import Kourovka.Separate
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section
namespace K559
open RegularWreathProduct Route
universe v
variable {H K E : Type v} [Group H] [Group K] [Group E]

def wire (z : E ≀ᵣ K) (k : K) := z.left k⁻¹

theorem wire_mul (x y : E ≀ᵣ K) (k : K) : wire (x*y) k = wire x k * wire y (k*x.right) := by
  simp [wire]

theorem wire_inv (x : E ≀ᵣ K) (k : K) : wire x⁻¹ k = (wire x (k*x.right⁻¹))⁻¹ := by
  simp [wire]

theorem wire_inl (x k : K) : wire (inl x : E ≀ᵣ K) k = 1 := rfl

omit [Group E] in
theorem wire_ext {x y : E ≀ᵣ K} (hr : x.right = y.right) (h : ∀ k, wire x k = wire y k) : x = y := by
  exact RegularWreathProduct.ext (funext fun k => by simpa [wire] using h k⁻¹) hr

open Classical in
noncomputable def letter (C : Subgroup K) (s : K →* Multiplicative (ZMod 2)) (k z : K) :
    FreeGroup (K ⧸ C) := FreeGroup.mk [(z,decide (s k = 1))]

theorem letter_eq {C : Subgroup K} {s : K →* Multiplicative (ZMod 2)} {k z l u : K}
    (h : s k = s l) (he : z⁻¹*u ∈ C) : letter C s k z = letter C s l u := by
  have eq : (z : K ⧸ C) = u := QuotientGroup.eq.mpr he
  unfold letter; simp only [eq,h]

theorem letter_inv {C : Subgroup K} {s : K →* Multiplicative (ZMod 2)} {k z l u : K}
    (h : s k ≠ s l) (he : z⁻¹*u ∈ C) : letter C s k z = (letter C s l u)⁻¹ := by
  have eq : (z : K ⧸ C) = u := QuotientGroup.eq.mpr he
  have e : ∀ x y : Multiplicative (ZMod 2), x ≠ y → decide (x = 1) = !decide (y = 1) := by
    decide
  unfold letter
  rw [FreeGroup.inv_mk,eq, e _ _ h]
  rfl

section Escape
variable {D : Type v} [Group D]

def afterStep (t : K) (b : Bool) : K := if b then t else 1

variable (j : D →* K) (t : K) (C : Subgroup K)

def Turns : Prop := ∀ a b c, (a = 1 → b = c) →
    (afterStep t b)⁻¹ * step t b * j a * afterStep t c ∉ C

variable (T : E ≀ᵣ K) (pr : E →* FreeGroup (K ⧸ C)) (ht : T.right = t)
  (hv : ∀ k, ∃ b : Bool, pr (wire T k) = FreeGroup.mk [(((k*t : K) : K ⧸ C),b)] )
include ht hv

theorem one_letter (k : K) (b : Bool) : ∃ d : Bool,
    pr (wire (step T b) k) = FreeGroup.mk [(((k * afterStep t b : K) : K ⧸ C),d)] := by
  cases b
  · rw [show step T false = T⁻¹ by rfl, wire_inv, ht, map_inv]
    obtain ⟨d,hd⟩ := hv (k*t⁻¹)
    rw [hd,inv_mul_cancel_right,FreeGroup.inv_mk]
    exact ⟨!d,by simp [afterStep,FreeGroup.invRev]⟩
  · exact hv k

variable (turn : Turns j t C)
include turn

theorem word (w : Route D) (k : K) (hc : w.clean) :
    ∃ l : List ((K ⧸ C) × Bool),
      pr (wire (ev (inl.comp j) T w) k) = FreeGroup.mk l ∧
      FreeGroup.IsReduced l ∧ l.length = w.len ∧
      ∀ a b v, w = cons a b v → ∃ d r, l = (((k * j a * afterStep t b : K) : K ⧸ C),d) :: r := by
  induction w generalizing k with
  | nil a =>
    refine ⟨[],map_one pr,FreeGroup.IsReduced.nil,rfl,?_⟩
    intro _ _ _ h; contradiction
  | cons a b w ih =>
    let z := k*j a
    obtain ⟨d,hd⟩ := one_letter t C T pr ht hv z b
    obtain ⟨r,he,hr,hl,hfirst⟩ := ih (z * step t b) hc.2
    refine ⟨(((z * afterStep t b : K) : K ⧸ C),d) :: r, ?_, ?_, by simp [len,hl], ?_⟩
    · have he' : (step T b).right = step t b := by cases b <;> simp [step,ht]
      rw [ev,mul_assoc,MonoidHom.comp_apply,wire_mul,wire_inl,one_mul,right_inl,
        wire_mul, he', map_mul, hd, he, FreeGroup.mul_mk]
      rfl
    · cases w with
      | nil =>
        have : r = [] := List.length_eq_zero_iff.mp hl
        rw [this]; exact FreeGroup.IsReduced.singleton
      | cons x c v =>
        obtain ⟨e,l,rfl⟩ := hfirst x c v rfl
        rw [FreeGroup.isReduced_cons_cons]
        refine ⟨fun eq => ?_,hr⟩
        have hmem := QuotientGroup.eq.mp (show ((z * afterStep t b : K) : K ⧸ C) =
          ((z * step t b * j x * afterStep t c : K) : K ⧸ C) from eq)
        exact False.elim (turn x b c hc.1 (by simpa [mul_assoc] using hmem))
    · intro x c v h
      cases h
      exact ⟨d, r, rfl⟩

theorem free (n : ℕ) : short (inl.comp j) T n := by
  intro w hc _ he
  obtain ⟨l,h,hr,hl,_⟩ := word j t C T pr ht hv turn w 1 hc
  rw [he, show wire (1 : E ≀ᵣ K) 1 = 1 by rfl, map_one, FreeGroup.one_eq_mk] at h
  obtain ⟨m, hm, hm'⟩ := FreeGroup.Red.exact.mp h
  rw [← hl, ← (hr.red_iff_eq.mp hm'), FreeGroup.Red.nil_iff.mp hm]
  rfl
end Escape
end K559
