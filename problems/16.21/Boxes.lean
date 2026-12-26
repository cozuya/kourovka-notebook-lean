module
public import Twos
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise
universe u v

abbrev Vec (F : Type*) := Fin 4 → F
abbrev Mat (F : Type*) := Matrix (Fin 4) (Fin 4) F

structure Box where
  a00 : ℕ
  a01 : ℕ
  a02 : ℕ
  a03 : ℕ
  a10 : ℕ
  a11 : ℕ
  a12 : ℕ
  a13 : ℕ
  a20 : ℕ
  a21 : ℕ
  a22 : ℕ
  a23 : ℕ
  a30 : ℕ
  a31 : ℕ
  a32 : ℕ
  a33 : ℕ

namespace Box

def ident : Box := ⟨1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1⟩

def times (p : ℕ) (A B : Box) : Box :=
  ⟨(A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20 + A.a03 * B.a30) % p,
   (A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21 + A.a03 * B.a31) % p,
   (A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22 + A.a03 * B.a32) % p,
   (A.a00 * B.a03 + A.a01 * B.a13 + A.a02 * B.a23 + A.a03 * B.a33) % p,
   (A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20 + A.a13 * B.a30) % p,
   (A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31) % p,
   (A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32) % p,
   (A.a10 * B.a03 + A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33) % p,
   (A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20 + A.a23 * B.a30) % p,
   (A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31) % p,
   (A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32) % p,
   (A.a20 * B.a03 + A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33) % p,
   (A.a30 * B.a00 + A.a31 * B.a10 + A.a32 * B.a20 + A.a33 * B.a30) % p,
   (A.a30 * B.a01 + A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31) % p,
   (A.a30 * B.a02 + A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32) % p,
   (A.a30 * B.a03 + A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33) % p⟩

def plus (p : ℕ) (A B : Box) : Box :=
  ⟨(A.a00 + B.a00) % p,
   (A.a01 + B.a01) % p,
   (A.a02 + B.a02) % p,
   (A.a03 + B.a03) % p,
   (A.a10 + B.a10) % p,
   (A.a11 + B.a11) % p,
   (A.a12 + B.a12) % p,
   (A.a13 + B.a13) % p,
   (A.a20 + B.a20) % p,
   (A.a21 + B.a21) % p,
   (A.a22 + B.a22) % p,
   (A.a23 + B.a23) % p,
   (A.a30 + B.a30) % p,
   (A.a31 + B.a31) % p,
   (A.a32 + B.a32) % p,
   (A.a33 + B.a33) % p⟩

def addDiag (p : ℕ) (A : Box) (c : ℕ) : Box :=
  ⟨(A.a00 + c) % p,
   (A.a01) % p,
   (A.a02) % p,
   (A.a03) % p,
   (A.a10) % p,
   (A.a11 + c) % p,
   (A.a12) % p,
   (A.a13) % p,
   (A.a20) % p,
   (A.a21) % p,
   (A.a22 + c) % p,
   (A.a23) % p,
   (A.a30) % p,
   (A.a31) % p,
   (A.a32) % p,
   (A.a33 + c) % p⟩

def red (p : ℕ) (A : Box) : Box :=
  ⟨(A.a00) % p,
   (A.a01) % p,
   (A.a02) % p,
   (A.a03) % p,
   (A.a10) % p,
   (A.a11) % p,
   (A.a12) % p,
   (A.a13) % p,
   (A.a20) % p,
   (A.a21) % p,
   (A.a22) % p,
   (A.a23) % p,
   (A.a30) % p,
   (A.a31) % p,
   (A.a32) % p,
   (A.a33) % p⟩

variable (F : Type u) [Field F]

def mat (A : Box) : Mat F :=
  !![(A.a00 : F), (A.a01 : F), (A.a02 : F), (A.a03 : F);
     (A.a10 : F), (A.a11 : F), (A.a12 : F), (A.a13 : F);
     (A.a20 : F), (A.a21 : F), (A.a22 : F), (A.a23 : F);
     (A.a30 : F), (A.a31 : F), (A.a32 : F), (A.a33 : F)]

def act (A : Box) : End F (Vec F) := Matrix.toLin' (mat F A)

theorem mat_id : mat F ident = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat,ident]

theorem act_id : act F ident = 1 := by rw [act,mat_id,Matrix.toLin'_one]; rfl

variable (p : ℕ) [CharP F p]

theorem val_mod (x : ℕ) : ((x % p : ℕ) : F) = (x : F) := (CharP.cast_eq_mod F p x).symm

theorem eq_times (A B : Box) : mat F (times p A B) = mat F A * mat F B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat,times,val_mod F p,Matrix.mul_apply, Fin.sum_univ_four]

theorem eq_plus (A B : Box) : mat F (plus p A B) = mat F A + mat F B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat,plus,val_mod F p]

theorem eq_addDiag (A : Box) (c : ℕ) : mat F (addDiag p A c) = mat F A + (c:F) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat,addDiag,val_mod F p]

theorem eq_red (A : Box) : mat F (red p A) = mat F A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat,red,val_mod F p]

theorem act_times (A B : Box) : act F (times p A B) = act F A * act F B := by
  unfold act; rw [eq_times,Matrix.toLin'_mul]; rfl

theorem act_plus (A B : Box) : act F (plus p A B) = act F A + act F B := by
  unfold act; rw [eq_plus,map_add]

theorem act_diag (A : Box) (c : ℕ) : act F (addDiag p A c) = act F A + (c:F) • 1 := by
  unfold act; rw [eq_addDiag,map_add,map_smul,Matrix.toLin'_one]; rfl

theorem act_red (A : Box) : act F (red p A) = act F A := by unfold act; rw [eq_red]

end Box

namespace Box

def Factor (p : ℕ) (A X : Box) := ∃ P Q : Box, times p P Q = ident ∧ times p P A = times p X P

def Onto (p : ℕ) (A B C D : Box) (c : ℕ) := ∃ X Y Z W : Box,
  plus p (plus p (times p (addDiag p A c) X) (times p (addDiag p B c) Y))
    (plus p (times p (addDiag p C c) Z) (times p (addDiag p D c) W)) = ident

def Good (p : ℕ) (A T : Box) := ∃ X Y Z W : Box,
  Factor p A X ∧ Factor p A Y ∧ Factor p A Z ∧ Factor p A W ∧
  times p (times p X Y) (times p Z W) = T ∧
  Onto p X Y Z W (p-1) ∧ Onto p X Y Z W 1

variable {p : ℕ} {A B C D T : Box}

variable (F : Type u) [Field F] [CharP F p]

theorem Factor.conj (h : Factor p A B) : IsConj (act F A) (act F B) := by
  obtain ⟨P,Q,h1,h2⟩ := h
  have hp := IsUnit.of_mul_eq_one (act F Q) (show act F P * act F Q = 1 by
    rw [← act_times F p,h1,act_id])
  exact ⟨hp.unit, show act F P * act F A = act F B * act F P by
    rw [← act_times F p,← act_times F p,h2]⟩

variable {F} {f : Dual F (Vec F)} {a : F} {c : ℕ}

theorem zeros (h : Left f a (act F A)) (hc : a + (c:F) = 0) (x : Vec F) :
    f ((act F (addDiag p A c)) x) = 0 := by
  rw [act_diag, LinearMap.add_apply,map_add,h _,LinearMap.smul_apply,End.one_apply,map_smul,
    smul_eq_mul,← add_mul,hc,zero_mul]

theorem Onto.kill (h : Onto p A B C D c) (hc : a + (c:F) = 0)
    (h1 : Left f a (act F A)) (h2 : Left f a (act F B))
    (h3 : Left f a (act F C)) (h4 : Left f a (act F D)) : f = 0 := by
  obtain ⟨X,Y,Z,W,he⟩ := h
  have e := congrArg (act F) he
  simp only [act_plus,act_times,act_id] at e
  apply LinearMap.ext; intro x
  change f x = 0
  calc f x
    _ = f ((1 : End F (Vec F)) x) := rfl
    _ = 0 := by
      rw [← e]
      simp only [LinearMap.add_apply,map_add,End.mul_apply,zeros h1 hc,zeros h2 hc,
        zeros h3 hc,zeros h4 hc,add_zero]

theorem neg_one (F : Type u) [Field F] (p : ℕ) [CharP F p] (hp : 1 ≤ p) :
    ((p - 1 : ℕ) : F) = -1 := by rw [Nat.cast_sub hp,CharP.cast_eq_zero F p]; simp

theorem Good.strong (h : Good p A T) (F : Type u) [Field F] [CharP F p] (hp : 1 ≤ p)
    (hs : ¬Large F) (hi : Function.Injective (act F A)) : Strong (act F A) 4 (act F T) := by
  obtain ⟨X,Y,Z,W,h1,h2,h3,h4,he,h5,h6⟩ := h
  have hw := ((Word.single (h1.conj F)).append (Word.single (h2.conj F))).append
    ((Word.single (h3.conj F)).append (Word.single (h4.conj F)))
  rw [← act_times F p,← act_times F p,← act_times F p,he] at hw
  refine ⟨_,hw,?_⟩
  intro a f hf
  have hx := hf (act F X) (by simp)
  have hy := hf (act F Y) (by simp)
  have hz := hf (act F Z) (by simp)
  have hw := hf (act F W) (by simp)
  by_cases h0 : a = 0
  · exact hx.zero (by simpa [h0,Avoids] using inj_sim (h1.conj F) hi)
  by_cases h' : a = 1
  · exact h5.kill (by rw [h',neg_one F p hp]; simp) hx hy hz hw
  have : a = -1 := by_contradiction fun h'' => hs ⟨a,h0,h',h''⟩
  exact h6.kill (by simp [this]) hx hy hz hw

end Box
