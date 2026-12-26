module
public import Tri
@[expose] public section
noncomputable section

/-
Integrating the two additive rows and their mixed commutators. The balanced
character acts by inverse multipliers on the rows and fixes the initial
commutator. This gives centrality and the monomial product formula. Additive
induction gives the product formula over the entire localization. The maps
from separate copies of the triangular group commute and are equivariant.
-/
namespace K745
open Tri MulAut
open scoped commutatorElement
variable {G J : Type} [Group G]

theorem fixq (f : Q →* MulAut G) (x : G) (hx : f Xq x = x) (hy : f Yq x = x) (q : Q) : f q x = x := by
  let H := (MulAction.stabilizer (MulAut G) x).comap f
  have h : q ∈ H := by rw [← qform q]; exact H.mul_mem (H.zpow_mem hx _) (H.zpow_mem hy _)
  exact h

theorem allcm (s : Q →* MulAut G) (u : J → G) (h : RowRels s u) (i j : J) (p q : Q) :
    Commute (s p (u i)) (s q (u j)) := by
  have inv {i j} {p} (h : Commute (u j) (s p (u i))) : Commute (u i) (s p⁻¹ (u j)) := by
    have e := h.symm.map (s p⁻¹)
    rwa [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] at e
  have pos (i j) (n : ℕ) (m : ℤ) : Commute (u i) (s (Xq^m*Yq^n) (u j)) := by
    induction n generalizing m with
    | zero =>
      rw [pow_zero,mul_one]
      have a (i j) (n : ℕ) : Commute (u i) (s (Xq^n) (u j)) := by
        simpa using baum s u h i j 0 n
      cases m with
      | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast]; apply a
      | negSucc n => rw [zpow_negSucc]; exact inv (a _ _ _)
    | succ n ih =>
      rw [pow_succ,← mul_assoc,map_mul,MulAut.mul_apply,h.step,map_mul,
        ← MulAut.mul_apply,← map_mul,mul_right_comm,← zpow_add_one]
      exact (ih m).mul_right (ih _)
  have base (q : Q) : Commute (u i) (s q (u j)) := by
    rw [← qform q]
    generalize q.1.toAdd = m; generalize q.2.toAdd = n
    cases n with
    | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact pos i j _ _
    | negSucc n =>
      have e := inv (pos j i (n+1) (-m))
      rwa [mul_inv_rev,zpow_neg,inv_inv,mul_comm,← zpow_negSucc] at e
  have e := (base (p⁻¹*q)).map (s p)
  rwa [← MulAut.mul_apply,← map_mul,mul_inv_cancel_left] at e

structure Sol (s : P →* MulAut G) (l : P →* Q) (a : J → G) where
  f : J → R → G
  add : ∀ i x y, f i (x+y) = f i x * f i y
  one : ∀ i, f i 1 = a i
  eqv : ∀ p i x, s p (f i x) = f i (mon (l p)*x)
  cm : ∀ i j x y, Commute (f i x) (f j y)

theorem solveRow (s : P →* MulAut G) (l : P →* Q) (a : J → G) (p c : Q →* P)
    (split : ∀ q, ∃ t, q = p (l q) * c t)
    (h : RowRels (s.comp p) a) (fix : ∀ i q, s (c q) (a i) = a i) : Nonempty (Sol s l a) := by
  have ex (i : J) : ∃ f : R → G, (∀ x y, f (x+y) = f x * f y) ∧ f 1 = a i ∧
      ∀ q x, f (mon q * x) = s (p q) (f x) := by
    obtain ⟨f,fa,fo,fx,fy⟩ := polyAct _ _ h i
    obtain ⟨g,ga,go,gq⟩ := localAct (s.comp p) f fa fx fy
    exact ⟨g,ga,go.trans fo,gq⟩
  choose f fa fo fq using ex
  have fm i q : f i (mon q) = s (p q) (a i) := by rw [← fo i,← fq,mul_one]
  refine ⟨f,fa,fo,?_,?_⟩
  · intro q i x
    have fc (t : Q) : s (c t) (f i x) = f i x := by
      refine rind (fun y => s (c t) (f i y) = f i y) ?_ ?_ x
      · intro a b ha hb; rw [fa,map_mul,ha,hb]
      intro b; rw [fm,← MulAut.mul_apply,← map_mul,mul_comm,map_mul,MulAut.mul_apply,fix]
    obtain ⟨t,ht⟩ := split q
    rw [fq]; conv => lhs; rw [ht,map_mul,MulAut.mul_apply,fc]
  intro i j x y
  refine rind (fun x => Commute (f i x) (f j y)) ?_ ?_ x
  · intro a b ha hb; rw [fa]; exact ha.mul_left hb
  intro q
  refine rind (fun y => Commute (f i (mon q)) (f j y)) ?_ ?_ y
  · intro a b ha hb; rw [fa]; exact ha.mul_right hb
  intro t; rw [fm,fm]; exact allcm _ _ h i j q t

def bal : Q →* P := pa * pc⁻¹

theorem rawTri {a c z : R → G}
    (aa : ∀ x y, a (x+y) = a x * a y) (ca : ∀ x y, c (x+y) = c x * c y)
    (za : ∀ x y, z (x+y) = z x * z y)
    (zc : ∀ x y, Commute (z x) (c y)) (zt : ∀ x y, Commute (z x) (a y))
    (br : ∀ x y, ⁅a x,c y⁆ = z (x*y)) (v w : V) :
    c (v*w).y * a (v*w).x * z (v*w).z = c v.y * a v.x * z v.z * (c w.y * a w.x * z w.z) := by
  have e := cj_comm (br v.x w.y)
  rw [conj_apply,mul_inv_eq_iff_eq_mul] at e
  have zz (x y) : Commute (z x) (z y) := by show _ * _ = _ * _; rw [← za,← za,add_comm]
  rw [mul_mk,ca,aa,za,za]
  simp only [mul_assoc]
  rw [(zc v.z w.y).left_comm,(zt v.z w.x).left_comm,← mul_assoc (a v.x) (c w.y),e]
  simp only [mul_assoc]
  rw [(zc (v.x*w.y) _).left_comm,(zt (v.x*w.y) _).left_comm,(zt (v.x*w.y) _).left_comm,
    (zz (v.x*w.y) _).left_comm,(zz (v.x*w.y) _).eq]

structure Mixed (s : P →* MulAut G) (a c : J → G) : Prop where
  ha : RowRels (s.comp pa) a
  hc : RowRels (s.comp pc) c
  af : ∀ i, s (pc Xq) (a i) = a i ∧ s (pc Yq) (a i) = a i
  cf : ∀ i, s (pa Xq) (c i) = c i ∧ s (pa Yq) (c i) = c i
  cross : ∀ i j, i ≠ j → Commute (a i) (c j)
  zfix : ∀ i, s (bal Xq) ⁅a i,c i⁆ = ⁅a i,c i⁆ ∧ s (bal Yq) ⁅a i,c i⁆ = ⁅a i,c i⁆
  zac : ∀ i, Commute ⁅a i,c i⁆ (a i) ∧ Commute ⁅a i,c i⁆ (c i)

variable {s : P →* MulAut G} {a c : J → G} (A : Sol s leftQ a) (C : Sol s rightQ c)

theorem leftM (q : Q) (i : J) : s (pa q) (A.f i 1) = A.f i (mon q) := by rw [A.eqv,mul_one]; rfl
theorem rightM (q : Q) (i : J) : s (pc q) (C.f i 1) = C.f i (mon q) := by rw [C.eqv,mul_one]; rfl

theorem mixmon (i j : J) (q t : Q) : ⁅A.f i (mon q),C.f j (mon t)⁆ = s (pa q*pc t) ⁅a i,c j⁆ := by
  rw [← A.one,← C.one,map_commutatorElement,A.eqv,C.eqv,map_mul leftQ,map_mul rightQ,
    show leftQ (pc t) = 1 from rfl, show rightQ (pa q) = 1 from rfl,mul_one,one_mul,mul_one,mul_one]; rfl

theorem mixdiag (h : Mixed s a c) (i : J) (q t : Q) :
    ⁅A.f i (mon q),C.f i (mon t)⁆ = s (pa (q*t)) ⁅a i,c i⁆ := by
  rw [mixmon, map_mul pa]
  have e : pa q * pa t = pa q * pc t * bal t := by
    change _ = _ * (pa t * (pc t)⁻¹); rw [mul_assoc,← mul_assoc (pc t),mul_comm (pc t),mul_assoc,
      mul_inv_cancel,mul_one]
  rw [e,map_mul s _ (bal t),MulAut.mul_apply]
  exact congrArg (s (pa q*pc t)) (fixq (s.comp bal) _ (h.zfix i).1 (h.zfix i).2 t).symm

theorem diagCenter (h : Mixed s a c) (i : J) (x : R) : ∀ y,
    Commute ⁅A.f i x,C.f i 1⁆ (A.f i y) ∧ Commute ⁅A.f i x,C.f i 1⁆ (C.f i y) := by
  let center (z : G) := ∀ y, Commute z (A.f i y) ∧ Commute z (C.f i y)
  have stable {z} (hz : center z) (p : P) : center (s p z) := by
    intro y
    have H (l : P →* Q) (p : P) : mon (l p) * (mon (l p⁻¹)*y) = y := by
      rw [← mul_assoc,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,one_mul]
    have h1 := (hz (mon (leftQ p⁻¹)*y)).1.map (s p)
    have h2 := (hz (mon (rightQ p⁻¹)*y)).2.map (s p)
    rw [A.eqv,H] at h1; rw [C.eqv,H] at h2; exact ⟨h1,h2⟩
  have base : center ⁅a i,c i⁆ := by
    intro y; refine rind (fun y => Commute ⁅a i,c i⁆ (A.f i y) ∧ Commute ⁅a i,c i⁆ (C.f i y)) ?_ ?_ y
    · intro u v hu hv; rw [A.add,C.add]; exact ⟨hu.1.mul_right hv.1,hu.2.mul_right hv.2⟩
    intro q
    have f := fixq (s.comp bal) _ (h.zfix i).1 (h.zfix i).2
    have h1 := (h.zac i).1.map (s (bal q))
    have h2 := (h.zac i).2.map (s (bal q⁻¹))
    change ∀ q, s (bal q) ⁅a i,c i⁆ = _ at f
    have eq : rightQ (bal q⁻¹) = q := by simp [bal,pa,pc,rightQ]
    rw [f,show s (bal q) (a i) = A.f i (mon q) by rw [← A.one,A.eqv,mul_one];simp [leftQ,bal,pa,pc]] at h1
    rw [f,show s (bal q⁻¹) (c i) = C.f i (mon q) by rw [← C.one,C.eqv,mul_one,eq]] at h2
    exact ⟨h1,h2⟩
  refine rind (fun x => center ⁅A.f i x,C.f i 1⁆) ?_ ?_ x
  · intro u v hu hv
    rw [A.add,br_mul (hv u).1.symm]
    exact fun y => ⟨(hv y).1.mul_left (hu y).1,(hv y).2.mul_left (hu y).2⟩
  intro q
  have e := mixdiag A C h i q 1; rw [map_one,mul_one] at e
  rw [e]; exact stable base _

def ze (i : J) (x : R) := ⁅A.f i x,C.f i 1⁆

theorem zeadd (h : Mixed s a c) (i : J) (x y : R) : ze A C i (x+y) = ze A C i x * ze A C i y := by
  unfold ze; rw [A.add,br_mul (diagCenter A C h i y x).1.symm,
    (cm_br (diagCenter A C h i y x).1 (diagCenter A C h i y 1).2).eq]

theorem brAC (h : Mixed s a c) (i : J) (x y : R) : ⁅A.f i x,C.f i y⁆ = ze A C i (x*y) := by
  refine rind (fun x => ⁅A.f i x,C.f i y⁆ = ze A C i (x*y)) ?_ ?_ x
  · intro u v hu hv
    rw [add_comm,A.add,br_mul (by rw [hu]; exact (diagCenter A C h i _ _).1.symm),hu,hv,
      add_mul,add_comm (v*y),zeadd A C h]
  intro q
  refine rind (fun y => ⁅A.f i (mon q),C.f i y⁆ = ze A C i (mon q*y)) ?_ ?_ y
  · intro u v hu hv
    rw [C.add,mul_br (by rw [hv]; exact (diagCenter A C h i _ _).2.symm),hu,hv,mul_add,zeadd A C h]
  intro t
  have e := mixdiag A C h i (q*t) 1; rw [map_one,mul_one] at e
  rw [mixdiag A C h,ze,← map_mul,e]

theorem crossAC (h : Mixed s a c) {i j : J} (ij : i ≠ j) (x y : R) : Commute (A.f i x) (C.f j y) := by
  refine rind (fun x => Commute (A.f i x) (C.f j y)) ?_ ?_ x
  · intro u v hu hv; rw [A.add]; exact hu.mul_left hv
  intro q
  refine rind (fun y => Commute (A.f i (mon q)) (C.f j y)) ?_ ?_ y
  · intro u v hu hv; rw [C.add]; exact hu.mul_right hv
  intro t; rw [← commutatorElement_eq_one_iff_commute,mixmon,
    commutatorElement_eq_one_iff_commute.mpr (h.cross _ _ ij),map_one]

def homTri (h : Mixed s a c) (i : J) : V →* G where
  toFun v := C.f i v.y * A.f i v.x * ze A C i v.z
  map_mul' := rawTri (A.add i) (C.add i) (zeadd A C h i) (fun x y => (diagCenter A C h i x y).2)
    (fun x y => (diagCenter A C h i x y).1) (brAC A C h i)
  map_one' := by rw [one_mk]; simp only [addzero (C.add i),addzero (A.add i),addzero (zeadd A C h i),mul_one]

theorem solveMixed (h : Mixed s a c) : ∃ g : J → V →* G,
    (∀ i, g i (ax 1) = a i ∧ g i (cy 1) = c i) ∧
    (∀ i j, i ≠ j → ∀ v w, Commute (g i v) (g j w)) ∧ ∀ p i v, s p (g i v) = g i (τ p v) := by
  obtain ⟨U⟩ := solveRow s leftQ a pa pc (fun p => ⟨rightQ p,splitP p⟩) h.ha
    (fun i => fixq (s.comp pc) _ (h.af i).1 (h.af i).2)
  obtain ⟨W⟩ := solveRow s rightQ c pc pa (fun p => ⟨leftQ p,(splitP p).trans (mul_comm ..)⟩) h.hc
    (fun i => fixq (s.comp pa) _ (h.cf i).1 (h.cf i).2)
  refine ⟨homTri U W h,?_,?_,?_⟩
  · intro i
    simp [homTri,ax,cy,addzero (W.add i),addzero (U.add i),addzero (zeadd U W h i),U.one,W.one]
  · intro i j ij v w
    have lift {i : J} {b : G} (ha : ∀ x, Commute b (U.f i x)) (hc : ∀ x, Commute b (W.f i x)) (v : V) :
        Commute b (homTri U W h i v) :=
      ((hc _).mul_right (ha _)).mul_right (cm_br (ha _) (hc _))
    apply Commute.symm
    exact lift (fun x => (lift (U.cm i j x) (crossAC U W h ij x) w).symm)
      (fun x => (lift (fun y => (crossAC U W h ij.symm y x).symm) (W.cm i j x) w).symm) v
  intro p i v
  have e : s p (ze U W i v.z) = ze U W i (mon (leftQ p)*mon (rightQ p)*v.z) := by
    unfold ze; rw [map_commutatorElement,U.eqv,W.eqv,brAC U W h,mul_one,mul_right_comm]; rfl
  change s p (_ * _ * ze U W i v.z) = _
  rw [map_mul,map_mul,e,U.eqv,W.eqv]; rfl
