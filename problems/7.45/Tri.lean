module
public import Baum
@[expose] public section
noncomputable section

/-
Unitriangular coordinates, functorial reduction, and the two scaling
characters. The generation lemma vgen includes the third coordinate via
commutators, not as a separate orbit of generators.
-/
namespace K745
open MulAut Multiplicative
open scoped commutatorElement

structure Tri (T : Type) where
  x : T
  y : T
  z : T
namespace Tri
variable {T S : Type} [CommRing T] [CommRing S]
omit [CommRing T] in
theorem ext {a b : Tri T} (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) : a = b := by
  cases a; cases b; congr
instance : Mul (Tri T) := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.x*b.y⟩⟩
instance : One (Tri T) := ⟨⟨0,0,0⟩⟩
instance : Inv (Tri T) := ⟨fun a => ⟨-a.x,-a.y,-a.z+a.x*a.y⟩⟩
theorem mul_mk (a b : Tri T) : a*b = ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.x*b.y⟩ := rfl
theorem one_mk : (1 : Tri T) = ⟨0,0,0⟩ := rfl
theorem inv_mk (a : Tri T) : a⁻¹ = ⟨-a.x,-a.y,-a.z+a.x*a.y⟩ := rfl
instance : Group (Tri T) where
  mul_assoc a b c := by simp only [mul_mk]; congr 1 <;> ring
  one_mul a := by simp [one_mk,mul_mk]
  mul_one a := by simp [one_mk,mul_mk]
  inv_mul_cancel a := by simp only [inv_mk,mul_mk,one_mk]; congr 1 <;> ring
def xy (a : Tri T) : T × T × T := (a.x,a.y,a.z)
def coords : Tri T ≃ T × T × T := ⟨xy,fun a => ⟨a.1,a.2.1,a.2.2⟩,fun _ => rfl,fun _ => rfl⟩
instance [Finite T] : Finite (Tri T) := Finite.of_injective _ coords.injective

def map (f : T →+* S) : Tri T →* Tri S where
  toFun a := ⟨f a.x,f a.y,f a.z⟩
  map_one' := by apply ext <;> exact map_zero f
  map_mul' a b := by
    apply ext
    · exact map_add f _ _
    · exact map_add f _ _
    · change f (_+_+_*_) = _; rw [map_add,map_add,map_mul]; rfl

def ax (t : T) : Tri T := ⟨t,0,0⟩
def cy (t : T) : Tri T := ⟨0,t,0⟩
def zz (t : T) : Tri T := ⟨0,0,t⟩

theorem triple (a : Tri T) : a*a*a = ⟨3*a.x,3*a.y,3*(a.z+a.x*a.y)⟩ := by
  simp only [mul_mk]; congr 1 <;> ring

theorem ax_add (t s : T) : ax (t+s) = ax t * ax s := by simp [ax,mul_mk]
theorem cy_add (t s : T) : cy (t+s) = cy t * cy s := by simp [cy,mul_mk]
theorem br (x y : T) : ⁅ax x,cy y⁆ = zz (x*y) := by
  simp only [commutatorElement_def,ax,cy,zz,mul_mk,inv_mk]; congr 1 <;> ring

theorem central (x : T) (g : Tri T) : Commute (zz x) g := by
  show zz x * g = g * zz x
  simp [zz,mul_mk,add_comm]

theorem rep (v : Tri T) : cy v.y * ax v.x * zz v.z = v := by simp [cy,ax,zz,mul_mk]

def dil (u v : T) (a : Tri T) : Tri T := ⟨u*a.x,v*a.y,u*v*a.z⟩
theorem dil_mul (u v : T) (a b : Tri T) : dil u v (a*b) = dil u v a * dil u v b := by
  simp only [dil,mul_mk]; congr 1 <;> ring
theorem dil_dil (u v w t : T) (a : Tri T) : dil u v (dil w t a) = dil (u*w) (v*t) a := by
  simp only [dil]; congr 1 <;> ring
theorem dil_one (a : Tri T) : dil 1 1 a = a := by simp [dil]

def aut : Tˣ × Tˣ →* MulAut (Tri T) where
  toFun p :=
    { toFun := dil p.1 p.2
      invFun := dil ↑p.1⁻¹ ↑p.2⁻¹
      left_inv := by intro a; rw [dil_dil,Units.inv_mul,Units.inv_mul,dil_one]
      right_inv := by intro a; rw [dil_dil,Units.mul_inv,Units.mul_inv,dil_one]
      map_mul' := dil_mul _ _ }
  map_one' := DFunLike.ext _ _ fun _ => dil_one _
  map_mul' _ _ := DFunLike.ext _ _ fun _ => (dil_dil ..).symm
end Tri

abbrev P := Fin 4 → L
abbrev V := Tri R

def leftQ : P →* Q where
  toFun p := (p 0,p 1)
  map_one' := rfl
  map_mul' _ _ := rfl
def rightQ : P →* Q where
  toFun p := (p 2,p 3)
  map_one' := rfl
  map_mul' _ _ := rfl

def pa : Q →* P where
  toFun q := ![q.1,q.2,1,1]
  map_one' := by funext i; fin_cases i <;> rfl
  map_mul' _ _ := by funext i; fin_cases i <;> simp

def pc : Q →* P where
  toFun q := ![1,1,q.1,q.2]
  map_one' := by funext i; fin_cases i <;> rfl
  map_mul' _ _ := by funext i; fin_cases i <;> simp

theorem splitP (p : P) : p = pa (leftQ p) * pc (rightQ p) := by
  funext i; fin_cases i <;> simp [pa,pc,leftQ,rightQ]

def τ : P →* MulAut V := Tri.aut.comp ((unitsQ.comp leftQ).prod (unitsQ.comp rightQ))
open Tri

theorem tau (p : P) (v : V) : τ p v = dil (mon (leftQ p)) (mon (rightQ p)) v := rfl

theorem tauA (p : P) (x : R) : τ p (ax x) = ax (mon (leftQ p)*x) := by simp [tau,dil,ax]
theorem tauC (p : P) (x : R) : τ p (cy x) = cy (mon (rightQ p)*x) := by simp [tau,dil,cy]

theorem vgen (H : Subgroup V) (a : ∀ p, τ p (ax 1) ∈ H) (c : ∀ p, τ p (cy 1) ∈ H) : ∀ v, v ∈ H := by
  have A (r : R) : ax r ∈ H := by
    refine rind (fun r => ax r ∈ H) (fun x y hx hy => by rw [ax_add]; exact H.mul_mem hx hy) ?_ r
    intro q; have h := a (pa q); rw [tauA,mul_one] at h; exact h
  have C (r : R) : cy r ∈ H := by
    refine rind (fun r => cy r ∈ H) (fun x y hx hy => by rw [cy_add]; exact H.mul_mem hx hy) ?_ r
    intro q; have h := c (pc q); rw [tauC,mul_one] at h; exact h
  intro v; rw [← rep v]
  apply H.mul_mem (H.mul_mem (C _) (A _))
  have h := br v.z 1; rw [mul_one] at h; rw [← h,commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem (A _) (C _)) (H.inv_mem (A _))) (H.inv_mem (C _))
