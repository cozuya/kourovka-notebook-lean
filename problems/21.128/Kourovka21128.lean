module
public import Mathlib

/-!
# Kourovka Notebook 21.128

The last theorem, `Kourovka21128.artin_F4_H4_not_commensurable`, answers the question: the
Artin groups A[F₄] and A[H₄] are not commensurable. It has no hypotheses.

A `Crown` is a pattern of nine group elements with prescribed commutations; on the other pairs
even equal positive powers do not commute. A group is `Shadeable` when its elements can be given
three colors, properly on every such pattern. This passes to any group with a finite-index
subgroup that embeds in it (`Shadeable.ofVirtualEmbedding`).

* A[F₄] is shadeable (`F4_shadeable`): the sections from Reversing to Shade build its lattice
  order from the dual presentation and color its elements by the walls of periodic flats.
* A[H₄] is not (`H4_not_shadeable`): powers of generators and of their products form such a
  pattern, seen in a matrix representation, and conjugating it forces two equal colors on an edge.

The project was one file for each section; this file joins them, in import order.
-/

@[expose] public section

/-! ## Crown -/

section

namespace Kourovka21128

variable {G H : Type} [Group G] [Group H]

/-- No equal positive powers commute. In particular a common centralizer
containing such a pair is not virtually abelian. -/
def Apart (x y : G) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Commute (x ^ n) (y ^ n)

/-- The nine vertices come from the connected proper subintervals of a
four-node path. In the triangulated sphere of compatible triples we
require commutation on edges and separation across flips. -/
structure Crown (a b c d p q r t u : G) : Prop where
  eac : Commute a c
  ead : Commute a d
  eap : Commute a p
  ear : Commute a r
  eat : Commute a t
  ebd : Commute b d
  ebp : Commute b p
  ebq : Commute b q
  ebt : Commute b t
  ebu : Commute b u
  ecq : Commute c q
  ecr : Commute c r
  ect : Commute c t
  ecu : Commute c u
  edp : Commute d p
  edr : Commute d r
  edu : Commute d u
  ept : Commute p t
  eqt : Commute q t
  equ : Commute q u
  eru : Commute r u
  nab : Apart a b
  naq : Apart a q
  nau : Apart a u
  nbc : Apart b c
  nbr : Apart b r
  ncd : Apart c d
  ncp : Apart c p
  ndq : Apart d q
  ndt : Apart d t
  npq : Apart p q
  npr : Apart p r
  npu : Apart p u
  nqr : Apart q r
  nrt : Apart r t
  ntu : Apart t u

/-- Only the degree-five vertices are colored. -/
structure Palette (a b c d t u : Fin 3) : Prop where
  kac : a ≠ c
  kad : a ≠ d
  kat : a ≠ t
  kbd : b ≠ d
  kbt : b ≠ t
  kbu : b ≠ u
  kct : c ≠ t
  kcu : c ≠ u
  kdu : d ≠ u

def Shadeable (G : Type) [Group G] : Prop :=
  ∃ k : G → Fin 3, ∀ a b c d p q r t u : G, Crown a b c d p q r t u →
    Palette (k a) (k b) (k c) (k d) (k t) (k u)

theorem Crown.transfer {a b c d p q r t u : G} (w : Crown a b c d p q r t u)
    (f : G → H) (m : ∀ x y, Commute x y → Commute (f x) (f y))
    (z : ∀ x y, Apart x y → Apart (f x) (f y)) :
    Crown (f a) (f b) (f c) (f d) (f p) (f q) (f r) (f t) (f u) where
  eac := m _ _ w.eac
  ead := m _ _ w.ead
  eap := m _ _ w.eap
  ear := m _ _ w.ear
  eat := m _ _ w.eat
  ebd := m _ _ w.ebd
  ebp := m _ _ w.ebp
  ebq := m _ _ w.ebq
  ebt := m _ _ w.ebt
  ebu := m _ _ w.ebu
  ecq := m _ _ w.ecq
  ecr := m _ _ w.ecr
  ect := m _ _ w.ect
  ecu := m _ _ w.ecu
  edp := m _ _ w.edp
  edr := m _ _ w.edr
  edu := m _ _ w.edu
  ept := m _ _ w.ept
  eqt := m _ _ w.eqt
  equ := m _ _ w.equ
  eru := m _ _ w.eru
  nab := z _ _ w.nab
  naq := z _ _ w.naq
  nau := z _ _ w.nau
  nbc := z _ _ w.nbc
  nbr := z _ _ w.nbr
  ncd := z _ _ w.ncd
  ncp := z _ _ w.ncp
  ndq := z _ _ w.ndq
  ndt := z _ _ w.ndt
  npq := z _ _ w.npq
  npr := z _ _ w.npr
  npu := z _ _ w.npu
  nqr := z _ _ w.nqr
  nrt := z _ _ w.nrt
  ntu := z _ _ w.ntu

theorem Shadeable.pull (h : Shadeable H) (f : G → H)
    (m : ∀ x y, Commute x y → Commute (f x) (f y))
    (z : ∀ x y, Apart x y → Apart (f x) (f y)) : Shadeable G := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k ∘ f, fun _ _ _ _ _ _ _ _ _ w => hk _ _ _ _ _ _ _ _ _ (w.transfer f m z)⟩

theorem Apart.push {x y : G} (h : Apart x y) (f : G →* H) (hf : Function.Injective f) :
    Apart (f x) (f y) := by
  intro n hn e
  apply h n hn
  apply hf
  simpa only [map_mul, map_pow] using e.eq

/-- This form of the obstruction doesn't require a finite index image. -/
theorem Shadeable.ofVirtualEmbedding (h : Shadeable H) (U : Subgroup G) [U.FiniteIndex]
    (f : U →* H) (hf : Function.Injective f) : Shadeable G := by
  let m := U.normalCore.index
  have hm : 0 < m := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U.normalCore))
  let g : G → U := fun x => ⟨x ^ m, U.normalCore_le (U.normalCore.pow_index_mem x)⟩
  apply h.pull (fun x => f (g x))
  · intro x y e
    apply Commute.map _ f
    exact Subtype.ext (e.pow_pow m m).eq
  · intro x y e
    apply Apart.push _ f hf
    intro n hn eq
    apply e (m*n) (Nat.mul_pos hm hn)
    rw [pow_mul, pow_mul]
    exact (eq.map U.subtype).eq

/-- A proper coloring of these six vertices has just two possible forms,
up to permuting colors. -/
theorem Palette.cases3 {a b c d t u : Fin 3} (w : Palette a b c d t u) :
    (a = b ∧ c = d ∧ t = u) ∨ (a = u ∧ b = c ∧ d = t) := by
  rcases w with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  omega

end Kourovka21128

namespace Kourovka21128

variable {G : Type} [Group G]

/-- Conjugation in the ambient group, restricted to a normal subgroup. -/
def actP (P : Subgroup G) [P.Normal] (g : G) : P ≃* P where
  toFun x := ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⟩
  invFun x := ⟨g⁻¹ * x.val * (g⁻¹)⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⁻¹⟩
  left_inv x := Subtype.ext (by dsimp; group)
  right_inv x := Subtype.ext (by dsimp; group)
  map_mul' x y := Subtype.ext (by dsimp; group)

def actZ (P : Subgroup G) [P.Normal] (g : G) :
    P ⧸ Subgroup.center P ≃* P ⧸ Subgroup.center P :=
  QuotientGroup.congr _ _ (actP P g)
    (Subgroup.characteristic_iff_map_eq.mp inferInstance _)

abbrev projZ (P : Subgroup G) : P →* P ⧸ Subgroup.center P :=
  QuotientGroup.mk' _

theorem actZ_eval (P : Subgroup G) [P.Normal] (g : G) (x : P) :
    actZ P g (projZ P x) = projZ P (actP P g x) :=
  QuotientGroup.congr_mk _ _ _ _ x

theorem actZ_one (P : Subgroup G) [P.Normal] (x : P) :
    actZ P 1 (projZ P x) = projZ P x := by
  rw [actZ_eval]; apply congrArg; apply Subtype.ext
  change 1 * x.val * (1 : G)⁻¹ = x.val
  simp

theorem actZ_step (P : Subgroup G) [P.Normal] (g s : G) {x y : P}
    (h : s * x.val = y.val * s) :
    actZ P (g*s) (projZ P x) = actZ P g (projZ P y) := by
  rw [actZ_eval, actZ_eval]; apply congrArg; apply Subtype.ext
  change g * s * x.val * (g*s)⁻¹ = g * y.val * g⁻¹
  rw [mul_assoc g s, h]; group

theorem Palette.det_d {a b c d t u : Fin 3} (w : Palette a b c d t u) :
    b = if d = t then c else a := by
  rcases w.cases3 with ⟨rfl,rfl,_⟩|⟨_,h,j⟩
  · rw [ite_eq_right w.kct]
  · rw [ite_eq_left j, h]

theorem Palette.det_u {a b c d t u : Fin 3} (w : Palette a b c d t u) :
    b = if t = u then a else c := by
  rcases w.cases3 with ⟨rfl,_,e⟩|⟨rfl,h,_⟩
  · rw [ite_eq_left e]
  · rw [ite_eq_right w.kat.symm, h]

/-- Conjugate the entire pattern, tracking the color of the second atom.
Its color is fixed under each of the first three generators for different
reasons. Two odd braid relations then give equal colors on an edge. -/
theorem obstruction {P : Subgroup G} [P.Normal] {a b c d p q r t u : P}
    (w : Crown (projZ P a) (projZ P b) (projZ P c) (projZ P d) (projZ P p)
      (projZ P q) (projZ P r) (projZ P t) (projZ P u))
    (x y z : G) (xa : a.val = x ^ 2) (yb : b.val = y ^ 2) (zc : c.val = z ^ 2)
    (hxy : x*y*x*y*x = y*x*y*x*y) (hyz : y*z*y = z*y*z)
    (hxc : Commute x c.val) (hxd : Commute x d.val) (hxt : Commute x t.val)
    (hza : Commute z a.val) (hzt : Commute z t.val) (hzu : Commute z u.val) :
    ¬ Shadeable (P ⧸ Subgroup.center P) := by
  rintro ⟨k, hk⟩
  let K := fun (g : G) (v : P) => k (actZ P g (projZ P v))
  have fix (g s : G) (v : P) (h : Commute s v.val) : K (g*s) v = K g v :=
    congrArg k (actZ_step P g s h.eq)
  have pal (g : G) : Palette (K g a) (K g b) (K g c) (K g d) (K g t) (K g u) := by
    let f := actZ P g
    apply hk _ _ _ _ (f (projZ P p)) (f (projZ P q)) (f (projZ P r))
    exact w.transfer f (fun _ _ h => h.map f) (fun _ _ h => h.push f.toMonoidHom f.injective)
  have ax (g : G) : K (g*x) b = K g b := by
    rw [(pal (g*x)).det_d, (pal g).det_d, fix g x a (by rw [xa]; exact (Commute.refl x).pow_right 2),
      fix g x c hxc, fix g x d hxd, fix g x t hxt]
  have ay (g : G) : K (g*y) b = K g b :=
    fix g y b (by rw [yb]; exact (Commute.refl y).pow_right 2)
  have az (g : G) : K (g*z) b = K g b := by
    rw [(pal (g*z)).det_u, (pal g).det_u, fix g z c (by rw [zc]; exact (Commute.refl z).pow_right 2),
      fix g z a hza, fix g z t hzt, fix g z u hzu]
  have sw (s l : G) (h : s*y = l*s) : s * y^2 = l^2 * s := by
    rw [sq, sq, ← mul_assoc, h, mul_assoc, h, mul_assoc]
  have eq₁ : K 1 a = K 1 b := by
    have e : K (1*(y*x*y*x)) b = K 1 a := congrArg k (actZ_step P _ _ (by
      rw [yb, xa]; apply sw; rw [← hxy]; simp only [mul_assoc]))
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ax, ay, ax, ay] at e
    exact e.symm
  have eq₂ : K 1 c = K 1 b := by
    have e : K (1*(y*z)) b = K 1 c := congrArg k (actZ_step P _ _ (by
      rw [yb, zc]; apply sw; rw [hyz, mul_assoc]))
    rw [← mul_assoc, az, ay] at e
    exact e.symm
  exact (pal 1).kac (eq₁.trans eq₂.symm)

end Kourovka21128

end

/-! ## Separating -/

section

namespace Kourovka21128

abbrev RM := Matrix (Fin 4) (Fin 4) ℝ

/-- Matrices with minimal polynomial dividing (T-1)(T-s), s positive. -/
def Scaled (X : RM) : Prop := ∃ s : ℝ, 0 < s ∧ (X - 1)*X = s • (X - 1)

theorem Scaled.power {X : RM} (h : Scaled X) {n : ℕ} (hn : 0 < n) :
    ∃ a : ℝ, 0 < a ∧ X ^ n - 1 = a • (X - 1) := by
  obtain ⟨s, hs, e⟩ := h
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases h : n = 0
    · exact ⟨1, one_pos, by rw [h, zero_add, pow_one, one_smul]⟩
    obtain ⟨a, ha, f⟩ := ih (Nat.pos_of_ne_zero h)
    refine ⟨a*s+1, by positivity, ?_⟩
    rw [add_smul, one_smul, mul_smul, ← e, ← smul_mul_assoc, ← f, sub_mul, one_mul, pow_succ]
    abel

theorem Scaled.symmetric {X I : RM} (h : Scaled X) {n : ℕ} (hn : 0 < n)
    (hi : X ^ n * I = 1) :
    ∃ t : ℝ, 0 < t ∧ t • I = (1+t) • (1 : RM) - X ^ n := by
  obtain ⟨a, _, ha⟩ := h.power hn
  obtain ⟨s, hs, e⟩ := h
  have f (k : ℕ) : (X - 1) * X^k = s^k • (X-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, e, pow_succ, mul_smul]
  refine ⟨s^n, by positivity, ?_⟩
  have g : (X ^ n - 1) * X ^ n = s^n • (X ^ n - 1) := by
    rw [ha, smul_mul_assoc, f, smul_comm]
  have m := congrArg (fun U => U * I) g
  rw [mul_assoc, hi, mul_one, smul_mul_assoc, sub_mul, one_mul, hi, smul_sub] at m
  rw [add_smul, one_smul]
  calc
    _ = s^n • (1 : RM) - (s^n • (1 : RM) - s^n • I) := by abel
    _ = _ := by rw [← m]; abel

theorem dropScale {A B : RM} {a : ℝ} (ha : 0 < a) (h : Commute A (a • B)) :
    Commute A B := by
  apply smul_right_injective RM ha.ne'
  change a • (A*B) = a • (B*A)
  simpa only [mul_smul_comm, smul_mul_assoc] using h.eq

theorem doubleLie {A B I : RM} (h : Commute A (B*A*I)) (k : Commute A (I*A*B))
    {t : ℝ} (ht : 0 < t) (e : t • I = (1+t) • (1 : RM) - B) :
    Commute A (B*A - A*B) := by
  have f := (h.smul_right t).sub_right (k.smul_right t)
  rw [← mul_smul_comm, ← smul_mul_assoc t (I*A), ← smul_mul_assoc t I, e, mul_sub,
    sub_mul, sub_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one,
    one_mul, mul_assoc B A B, sub_sub_sub_cancel_right, ← smul_sub] at f
  exact dropScale (by positivity) f

theorem Scaled.descent {X Y : RM} (x : Scaled X) (y : Scaled Y) {n : ℕ} (hn : 0 < n)
    (e : Commute (X^n) (Y^n * X^n - X^n * Y^n)) : Commute X (Y*X - X*Y) := by
  obtain ⟨a, ha, fa⟩ := x.power hn
  obtain ⟨b, hb, fb⟩ := y.power hn
  have f : (Y^n-1)*(X^n-1) - (X^n-1)*(Y^n-1) = Y^n * X^n - X^n * Y^n := by
    noncomm_ring
  have g : (Y-1)*(X-1) - (X-1)*(Y-1) = Y*X-X*Y := by noncomm_ring
  rw [← f, fa, fb, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_comm a b, ← smul_sub, ← smul_sub, g] at e
  have j := (dropScale ha (dropScale hb e)).sub_left (Commute.one_left _)
  rw [fa] at j
  simpa using ((dropScale ha j.symm).symm.add_left (Commute.one_left _))

variable {G : Type} [Group G]

theorem commutes_conj {x y : G} (e : Commute (QuotientGroup.mk' (Subgroup.center G) x)
    (QuotientGroup.mk' (Subgroup.center G) y)) : Commute x (y*x*y⁻¹) := by
  have h : y*x*y⁻¹*x⁻¹ ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (Subgroup.center G) _ = _
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, e.symm.mul_inv_cancel, mul_inv_cancel]
  have he := Subgroup.mem_center_iff.mp h x
  rw [mul_assoc _ x⁻¹ x, inv_mul_cancel, mul_one, ← mul_assoc, mul_inv_eq_iff_eq_mul] at he
  exact he

/-- Detection survives arbitrary positive powers and passage to the
quotient by the center, with no need to identify the center. -/
theorem detectApart (P : Subgroup G) (ρ : G →* RM) (x y : P)
    (hx : Scaled (ρ x.val)) (hy : Scaled (ρ y.val))
    (hnc : ¬ Commute (ρ x.val) (ρ y.val * ρ x.val - ρ x.val * ρ y.val)) :
    Apart (projZ P x) (projZ P y) := by
  intro n hn e
  rw [← map_pow, ← map_pow] at e
  have ei := e.inv_right
  rw [← map_inv] at ei
  let f := ρ.comp P.subtype
  have e₁ := (commutes_conj e).map f
  have e₂ := (commutes_conj ei).map f
  rw [map_mul, map_mul, map_pow, map_pow] at e₁
  rw [inv_inv, map_mul, map_mul, map_pow, map_pow] at e₂
  obtain ⟨t, ht, et⟩ := hy.symmetric hn (I := f ((y^n)⁻¹)) (by
    change f y ^ n * _ = 1; rw [← map_pow, ← map_mul, mul_inv_cancel, map_one])
  exact hnc (hx.descent hy hn (doubleLie e₁ e₂ ht et))

end Kourovka21128

end

/-! ## HWords -/

section

namespace Kourovka21128

variable {G : Type} [Group G] {a b c d : G}

structure PathH (a b c d : G) : Prop where
  hab : a*b*a*b*a = b*a*b*a*b
  hbc : b*c*b = c*b*c
  hcd : c*d*c = d*c*d
  hac : a*c = c*a
  had : a*d = d*a
  hbd : b*d = d*b

namespace PathH
variable (h : PathH a b c d)
include h

theorem Rab : a*(b*(a*(b*(a)))) = b*(a*(b*(a*(b)))) := by
  simpa only [mul_assoc] using h.hab

theorem Sab (s : G) : a*(b*(a*(b*(a*(s))))) = b*(a*(b*(a*(b*(s))))) := by
  simpa only [mul_assoc] using congrArg (fun z => z * s) h.hab

theorem Rbc : b*(c*(b)) = c*(b*(c)) := by
  simpa only [mul_assoc] using h.hbc

theorem Sbc (s : G) : b*(c*(b*(s))) = c*(b*(c*(s))) := by
  simpa only [mul_assoc] using congrArg (fun z => z * s) h.hbc

theorem Rcd : c*(d*(c)) = d*(c*(d)) := by
  simpa only [mul_assoc] using h.hcd

theorem Scd (s : G) : c*(d*(c*(s))) = d*(c*(d*(s))) := by
  simpa only [mul_assoc] using congrArg (fun z => z * s) h.hcd

theorem Rac : a*(c) = c*(a) := by
  simpa only [mul_assoc] using h.hac

theorem Sac (s : G) : a*(c*(s)) = c*(a*(s)) := by
  simpa only [mul_assoc] using congrArg (fun z => z * s) h.hac

theorem Rad : a*(d) = d*(a) := by
  simpa only [mul_assoc] using h.had

theorem Sad (s : G) : a*(d*(s)) = d*(a*(s)) := by
  simpa only [mul_assoc] using congrArg (fun z => z * s) h.had

theorem Rbd : b*(d) = d*(b) := by
  simpa only [mul_assoc] using h.hbd

theorem Sbd (s : G) : b*(d*(s)) = d*(b*(s)) := by
  simpa only [mul_assoc] using congrArg (fun z => z * s) h.hbd

theorem apComm : Commute a ((a*b)^5) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = a*(b*(a*(b*(a*(b*(b*(a*(b*(a*(b)))))))))) := congrArg (fun z => a*(z)) (h.Sab (b*(a*(b*(a*(b))))))
    _ = a*(b*(a*(b*(a*(b*(a*(b*(a*(b*(a)))))))))) := congrArg (fun z => a*(b*(a*(b*(a*(b*(z))))))) h.Rab.symm

theorem bpComm : Commute b ((a*b)^5) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = b*(a*(b*(a*(b*(b*(a*(b*(a*(b*(b)))))))))) := congrArg (fun z => b*(a*(b*(a*(b*(z)))))) (h.Sab (b))
    _ = a*(b*(a*(b*(a*(b*(a*(b*(a*(b*(b)))))))))) := (h.Sab (b*(a*(b*(a*(b*(b))))))).symm

theorem bqComm : Commute b ((b*c)^3) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = b*(c*(b*(c*(c*(b*(c)))))) := congrArg (fun z => b*(z)) (h.Sbc (c*(b*(c))))
    _ = b*(c*(b*(c*(b*(c*(b)))))) := congrArg (fun z => b*(c*(b*(c*(z))))) h.Rbc.symm

theorem cqComm : Commute c ((b*c)^3) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = c*(b*(c*(c*(b*(c*(c)))))) := congrArg (fun z => c*(b*(c*(z)))) (h.Sbc (c))
    _ = b*(c*(b*(c*(b*(c*(c)))))) := (h.Sbc (c*(b*(c*(c))))).symm

theorem crComm : Commute c ((c*d)^3) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = c*(d*(c*(d*(d*(c*(d)))))) := congrArg (fun z => c*(z)) (h.Scd (d*(c*(d))))
    _ = c*(d*(c*(d*(c*(d*(c)))))) := congrArg (fun z => c*(d*(c*(d*(z))))) h.Rcd.symm

theorem drComm : Commute d ((c*d)^3) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = d*(c*(d*(d*(c*(d*(d)))))) := congrArg (fun z => d*(c*(d*(z)))) (h.Scd (d))
    _ = c*(d*(c*(d*(c*(d*(d)))))) := (h.Scd (d*(c*(d*(d))))).symm

theorem atComm : Commute a ((a*b*c)^5) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = a*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(a*(b*(z)))) (h.Sac (b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))))).symm
    _ = a*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(a*(b*(a*(z))))) (h.Sbc (a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))).symm
    _ = a*(a*(b*(a*(b*(c*(b*(a*(b*(a*(c*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(a*(b*(a*(b*(c*(b*(a*(b*(z)))))))))) (h.Sac (b*(c*(a*(b*(c)))))).symm
    _ = a*(a*(b*(a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(a*(b*(a*(b*(c*(b*(a*(b*(a*(z))))))))))) (h.Sbc (a*(b*(c)))).symm
    _ = a*(a*(b*(a*(b*(c*(a*(b*(a*(b*(a*(c*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(a*(b*(a*(b*(c*(z))))))) (h.Sab (c*(b*(a*(b*(c)))))).symm
    _ = a*(a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(a*(b*(a*(b*(c*(a*(b*(a*(b*(z))))))))))) (h.Sac (b*(a*(b*(c)))))
    _ = a*(a*(b*(a*(b*(a*(c*(b*(a*(b*(c*(a*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(a*(b*(a*(b*(z)))))) (h.Sac (b*(a*(b*(c*(a*(b*(a*(b*(c)))))))))).symm
    _ = a*(b*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(z)) (h.Sab (c*(b*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))
    _ = a*(b*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(a*(z)))))) (h.Sbc (a*(b*(c*(a*(b*(a*(b*(c)))))))))
    _ = a*(b*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(z))))) (h.Sac (b*(c*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))
    _ = a*(b*(a*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(a*(b*(z)))))))) (h.Sac (b*(c*(a*(b*(a*(b*(c)))))))).symm
    _ = a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(a*(b*(a*(z))))))))) (h.Sbc (a*(b*(a*(b*(c)))))).symm
    _ = a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(a*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(z))))))))))) (h.Sab (c)).symm
    _ = a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(z))))))))))))))) h.Rac
    _ = a*(b*(a*(b*(c*(a*(b*(a*(b*(a*(c*(b*(a*(b*(c*(a))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(a*(b*(a*(b*(z)))))))))) (h.Sac (b*(a*(b*(c*(a)))))).symm
    _ = a*(b*(a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(z)))))) (h.Sab (c*(b*(a*(b*(c*(a)))))))
    _ = a*(b*(a*(c*(b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a))))))))))))))) := congrArg (fun z => a*(b*(a*(z)))) (h.Sbc (a*(b*(a*(b*(c*(b*(a*(b*(c*(a)))))))))))
    _ = a*(b*(a*(c*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a))))))))))))))) := congrArg (fun z => a*(b*(a*(c*(b*(c*(a*(b*(a*(z)))))))))) (h.Sbc (a*(b*(c*(a)))))
    _ = a*(b*(c*(a*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a))))))))))))))) := congrArg (fun z => a*(b*(z))) (h.Sac (b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a)))))))))))))
    _ = a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(c*(a*(b*(z))))))))) (h.Sac (b*(c*(a*(b*(c*(a)))))))

theorem btComm : Commute b ((a*b*c)^5) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = b*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => b*(a*(b*(z)))) (h.Sac (b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))))).symm
    _ = b*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => b*(a*(b*(a*(z))))) (h.Sbc (a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))).symm
    _ = a*(b*(a*(b*(a*(c*(b*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := (h.Sab (c*(b*(a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))))).symm
    _ = a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(z))))) (h.Sac (b*(a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))))
    _ = a*(b*(a*(b*(c*(a*(b*(a*(b*(a*(c*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(a*(b*(a*(b*(z)))))))))) (h.Sac (b*(c*(a*(b*(c)))))).symm
    _ = a*(b*(a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(z)))))) (h.Sab (c*(b*(c*(a*(b*(c)))))))
    _ = a*(b*(a*(c*(b*(c*(a*(b*(a*(b*(c*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(z)))) (h.Sbc (a*(b*(a*(b*(c*(b*(c*(a*(b*(c)))))))))))
    _ = a*(b*(a*(c*(b*(c*(a*(b*(a*(c*(b*(c*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(a*(c*(b*(c*(a*(b*(a*(z)))))))))) (h.Sbc (c*(a*(b*(c)))))
    _ = a*(b*(c*(a*(b*(c*(a*(b*(a*(c*(b*(c*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(z))) (h.Sac (b*(c*(a*(b*(a*(c*(b*(c*(c*(a*(b*(c)))))))))))))
    _ = a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(c*(a*(b*(z))))))))) (h.Sac (b*(c*(c*(a*(b*(c)))))))
    _ = a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(c*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(z))))))))))))) (h.Sac (b*(c))).symm
    _ = a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(b))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(z)))))))))))))) h.Rbc.symm

theorem ctComm : Commute c ((a*b*c)^5) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = a*(c*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := (h.Sac (b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))).symm
    _ = a*(b*(c*(b*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(z)) (h.Sbc (a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))).symm
    _ = a*(b*(c*(b*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(b*(a*(b*(z))))))) (h.Sac (b*(c*(a*(b*(c*(a*(b*(c))))))))).symm
    _ = a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(b*(a*(b*(a*(z)))))))) (h.Sbc (a*(b*(c*(a*(b*(c))))))).symm
    _ = a*(b*(c*(a*(b*(a*(b*(a*(c*(b*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(z)))) (h.Sab (c*(b*(a*(b*(c*(a*(b*(c))))))))).symm
    _ = a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(a*(b*(z)))))))) (h.Sac (b*(a*(b*(c*(a*(b*(c))))))))
    _ = a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(a*(c*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(z))))))))))))) (h.Sac (b*(c))).symm
    _ = a*(b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(a*(b*(c*(z))))))))) (h.Sab (c*(b*(c))))
    _ = a*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(a*(b*(c*(b*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(a*(z))))))) (h.Sbc (a*(b*(a*(b*(c*(b*(c))))))))
    _ = a*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(a*(c*(b*(c*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(a*(z))))))))))))) (h.Sbc (c))
    _ = a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(a*(c*(b*(c*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(z)))))) (h.Sac (b*(c*(a*(b*(a*(c*(b*(c*(c))))))))))
    _ = a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(c))))))))))))))) := congrArg (fun z => a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(z)))))))))))) (h.Sac (b*(c*(c))))

theorem revT : (a*b*c)^5 = (c*b*a)^5 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = a*(b*(a*(c*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))))))) := congrArg (fun z => a*(b*(z))) (h.Sac (b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))))).symm
    _ = a*(b*(a*(b*(c*(b*(a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))))))) := congrArg (fun z => a*(b*(a*(z)))) (h.Sbc (a*(b*(c*(a*(b*(c*(a*(b*(c)))))))))).symm
    _ = a*(b*(a*(b*(c*(b*(a*(b*(a*(c*(b*(c*(a*(b*(c)))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(b*(a*(b*(z))))))))) (h.Sac (b*(c*(a*(b*(c)))))).symm
    _ = a*(b*(a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(a*(b*(c)))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(b*(a*(b*(a*(z)))))))))) (h.Sbc (a*(b*(c)))).symm
    _ = a*(b*(a*(b*(c*(a*(b*(a*(b*(a*(c*(b*(a*(b*(c)))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(z)))))) (h.Sab (c*(b*(a*(b*(c)))))).symm
    _ = a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))))) := congrArg (fun z => a*(b*(a*(b*(c*(a*(b*(a*(b*(z)))))))))) (h.Sac (b*(a*(b*(c)))))
    _ = a*(b*(a*(b*(a*(c*(b*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))))) := congrArg (fun z => a*(b*(a*(b*(z))))) (h.Sac (b*(a*(b*(c*(a*(b*(a*(b*(c)))))))))).symm
    _ = b*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))))) := (h.Sab (c*(b*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))
    _ = b*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))))) := congrArg (fun z => b*(a*(b*(a*(z))))) (h.Sbc (a*(b*(c*(a*(b*(a*(b*(c)))))))))
    _ = b*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))))) := congrArg (fun z => b*(a*(b*(z)))) (h.Sac (b*(c*(a*(b*(c*(a*(b*(a*(b*(c)))))))))))
    _ = b*(a*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(a*(b*(c)))))))))))))) := congrArg (fun z => b*(a*(b*(c*(a*(b*(z))))))) (h.Sac (b*(c*(a*(b*(a*(b*(c)))))))).symm
    _ = b*(a*(b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(a*(b*(c)))))))))))))) := congrArg (fun z => b*(a*(b*(c*(a*(b*(a*(z)))))))) (h.Sbc (a*(b*(a*(b*(c)))))).symm
    _ = b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(a*(c)))))))))))))) := congrArg (fun z => b*(a*(b*(c*(a*(b*(a*(b*(c*(z)))))))))) (h.Sab (c)).symm
    _ = b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(a*(b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(z)))))))))))))) h.Rac
    _ = b*(a*(b*(c*(a*(b*(a*(b*(a*(c*(b*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(a*(b*(c*(a*(b*(a*(b*(z))))))))) (h.Sac (b*(a*(b*(c*(a)))))).symm
    _ = b*(a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(a*(b*(c*(z))))) (h.Sab (c*(b*(a*(b*(c*(a)))))))
    _ = b*(a*(c*(b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(a*(z))) (h.Sbc (a*(b*(a*(b*(c*(b*(a*(b*(c*(a)))))))))))
    _ = b*(a*(c*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(a*(c*(b*(c*(a*(b*(a*(z))))))))) (h.Sbc (a*(b*(c*(a)))))
    _ = b*(c*(a*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(z)) (h.Sac (b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a)))))))))))))
    _ = b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(c*(a*(b*(c*(a*(b*(z)))))))) (h.Sac (b*(c*(a*(b*(c*(a)))))))
    _ = b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(c*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(c*(a*(b*(z))))) (h.Sac (b*(c*(a*(b*(c*(a*(b*(c*(a)))))))))).symm
    _ = b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(c*(a*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(c*(a*(b*(a*(z)))))) (h.Sbc (a*(b*(c*(a*(b*(c*(a)))))))).symm
    _ = b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(a*(c*(b*(c*(a)))))))))))))) := congrArg (fun z => b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(z))))))))))) (h.Sac (b*(c*(a)))).symm
    _ = b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(a)))))))))))))) := congrArg (fun z => b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(a*(z)))))))))))) (h.Sbc (a)).symm
    _ = b*(c*(a*(b*(a*(b*(c*(a*(b*(a*(b*(a*(c*(b*(a)))))))))))))) := congrArg (fun z => b*(c*(a*(b*(a*(b*(c*(z)))))))) (h.Sab (c*(b*(a)))).symm
    _ = b*(c*(a*(b*(a*(b*(a*(c*(b*(a*(b*(a*(c*(b*(a)))))))))))))) := congrArg (fun z => b*(c*(a*(b*(a*(b*(z))))))) (h.Sac (b*(a*(b*(a*(c*(b*(a)))))))).symm
    _ = b*(c*(b*(a*(b*(a*(b*(c*(b*(a*(b*(a*(c*(b*(a)))))))))))))) := congrArg (fun z => b*(c*(z))) (h.Sab (c*(b*(a*(b*(a*(c*(b*(a)))))))))
    _ = c*(b*(c*(a*(b*(a*(b*(c*(b*(a*(b*(a*(c*(b*(a)))))))))))))) := (h.Sbc (a*(b*(a*(b*(c*(b*(a*(b*(a*(c*(b*(a)))))))))))))
    _ = c*(b*(c*(a*(b*(a*(c*(b*(c*(a*(b*(a*(c*(b*(a)))))))))))))) := congrArg (fun z => c*(b*(c*(a*(b*(a*(z))))))) (h.Sbc (a*(b*(a*(c*(b*(a)))))))
    _ = c*(b*(a*(c*(b*(a*(c*(b*(c*(a*(b*(a*(c*(b*(a)))))))))))))) := congrArg (fun z => c*(b*(z))) (h.Sac (b*(a*(c*(b*(c*(a*(b*(a*(c*(b*(a)))))))))))).symm
    _ = c*(b*(a*(c*(b*(a*(c*(b*(a*(c*(b*(a*(c*(b*(a)))))))))))))) := congrArg (fun z => c*(b*(a*(c*(b*(a*(c*(b*(z))))))))) (h.Sac (b*(a*(c*(b*(a)))))).symm

theorem buComm : Commute b ((b*c*d)^4) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = b*(b*(c*(b*(d*(c*(d*(b*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(b*(c*(z)))) (h.Sbd (c*(d*(b*(c*(d*(b*(c*(d))))))))).symm
    _ = b*(c*(b*(c*(d*(c*(d*(b*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(z)) (h.Sbc (d*(c*(d*(b*(c*(d*(b*(c*(d))))))))))
    _ = b*(c*(b*(d*(c*(d*(d*(b*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(b*(z)))) (h.Scd (d*(b*(c*(d*(b*(c*(d))))))))
    _ = b*(c*(d*(b*(c*(d*(d*(b*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(z))) (h.Sbd (c*(d*(d*(b*(c*(d*(b*(c*(d))))))))))
    _ = b*(c*(d*(b*(c*(d*(b*(d*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(z))))))) (h.Sbd (c*(d*(b*(c*(d)))))).symm
    _ = b*(c*(d*(b*(c*(d*(b*(c*(d*(c*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(z)))))))) (h.Scd (b*(c*(d)))).symm
    _ = b*(c*(d*(b*(c*(d*(b*(c*(d*(b*(c*(b*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(c*(d*(z)))))))))) (h.Sbc (d)).symm
    _ = b*(c*(d*(b*(c*(d*(b*(c*(d*(b*(c*(d*(b)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(c*(d*(b*(c*(z)))))))))))) h.Rbd

theorem cuComm : Commute c ((b*c*d)^4) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = b*(c*(b*(d*(b*(c*(d*(b*(c*(d*(b*(c*(d)))))))))))) := (h.Sbc (d*(b*(c*(d*(b*(c*(d*(b*(c*(d))))))))))).symm
    _ = b*(c*(d*(b*(b*(c*(d*(b*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(z))) (h.Sbd (b*(c*(d*(b*(c*(d*(b*(c*(d))))))))))
    _ = b*(c*(d*(b*(b*(c*(b*(d*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(b*(c*(z))))))) (h.Sbd (c*(d*(b*(c*(d)))))).symm
    _ = b*(c*(d*(b*(c*(b*(c*(d*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(z))))) (h.Sbc (d*(c*(d*(b*(c*(d)))))))
    _ = b*(c*(d*(b*(c*(b*(d*(c*(d*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(b*(z))))))) (h.Scd (d*(b*(c*(d)))))
    _ = b*(c*(d*(b*(c*(d*(b*(c*(d*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(z)))))) (h.Sbd (c*(d*(d*(b*(c*(d)))))))
    _ = b*(c*(d*(b*(c*(d*(b*(c*(d*(b*(d*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(c*(d*(z)))))))))) (h.Sbd (c*(d))).symm
    _ = b*(c*(d*(b*(c*(d*(b*(c*(d*(b*(c*(d*(c)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(c*(d*(b*(z))))))))))) h.Rcd.symm

theorem duComm : Commute d ((b*c*d)^4) := by
  unfold Commute SemiconjBy
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = b*(d*(c*(d*(b*(c*(d*(b*(c*(d*(b*(c*(d)))))))))))) := (h.Sbd (c*(d*(b*(c*(d*(b*(c*(d*(b*(c*(d)))))))))))).symm
    _ = b*(c*(d*(c*(b*(c*(d*(b*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(z)) (h.Scd (b*(c*(d*(b*(c*(d*(b*(c*(d)))))))))).symm
    _ = b*(c*(d*(b*(c*(b*(d*(b*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(z)))) (h.Sbc (d*(b*(c*(d*(b*(c*(d)))))))).symm
    _ = b*(c*(d*(b*(c*(d*(b*(b*(c*(d*(b*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(z)))))) (h.Sbd (b*(c*(d*(b*(c*(d)))))))
    _ = b*(c*(d*(b*(c*(d*(b*(b*(c*(b*(d*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(b*(c*(z)))))))))) (h.Sbd (c*(d))).symm
    _ = b*(c*(d*(b*(c*(d*(b*(c*(b*(c*(d*(c*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(z)))))))) (h.Sbc (d*(c*(d))))
    _ = b*(c*(d*(b*(c*(d*(b*(c*(b*(d*(c*(d*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(c*(b*(z)))))))))) (h.Scd (d))
    _ = b*(c*(d*(b*(c*(d*(b*(c*(d*(b*(c*(d*(d)))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(d*(b*(c*(z))))))))) (h.Sbd (c*(d*(d))))

theorem revU : (b*c*d)^4 = (b*c*d*b*c*b)*(b*c*b*d*c*b) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    _ = b*(c*(d*(b*(c*(b*(d*(c*(d*(b*(c*(d))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(z)))))) (h.Sbd (c*(d*(b*(c*(d)))))).symm
    _ = b*(c*(d*(b*(c*(b*(c*(d*(c*(b*(c*(d))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(b*(z))))))) (h.Scd (b*(c*(d)))).symm
    _ = b*(c*(d*(b*(c*(b*(c*(d*(b*(c*(b*(d))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(b*(c*(d*(z))))))))) (h.Sbc (d)).symm
    _ = b*(c*(d*(b*(c*(b*(c*(d*(b*(c*(d*(b))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(b*(c*(d*(b*(c*(z))))))))))) h.Rbd
    _ = b*(c*(d*(b*(c*(b*(c*(b*(d*(c*(d*(b))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(b*(c*(z)))))))) (h.Sbd (c*(d*(b)))).symm
    _ = b*(c*(d*(b*(c*(b*(c*(b*(c*(d*(c*(b))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(b*(c*(b*(z))))))))) (h.Scd (b)).symm
    _ = b*(c*(d*(b*(c*(b*(b*(c*(b*(d*(c*(b))))))))))) := congrArg (fun z => b*(c*(d*(b*(c*(b*(z))))))) (h.Sbc (d*(c*(b)))).symm

omit h in
theorem liftT {z : G} (hz : Commute z ((a*b*c)^5)) : Commute z ((a*b*c)^10) := by
  rw [show (10:ℕ) = 5*2 from rfl, pow_mul]
  exact hz.pow_right 2

end PathH

theorem stepTwo {x v : G} (hx : x ^ 2 = 1) : x * (x * v) = v := by
  rw [← mul_assoc, ← sq, hx, one_mul]

namespace PathH
variable (h : PathH a b c d)
include h

omit h in
theorem scalarTwo {x y : G} (e : x*y*x = y*x*y)
    (hx : x^2 = 1) (hy : y^2 = 1) : (x*y)^3 = 1 := by
  rw [show (x*y)^3 = x*y*x*(y*x*y) from by simp only [pow_succ, pow_zero, one_mul, mul_assoc], e]
  simp only [mul_assoc, stepTwo hy, stepTwo hx]
  exact (sq _).symm.trans hy

theorem inPure (ha : a^2 = 1) (hb : b^2 = 1) (hc : c^2 = 1) (hd : d^2 = 1) :
    (a*b)^5 = 1 ∧ (b*c)^3 = 1 ∧ (c*d)^3 = 1 ∧ (a*b*c)^10 = 1 ∧ (b*c*d)^4 = 1 := by
  refine ⟨?_, scalarTwo h.hbc hb hc, scalarTwo h.hcd hc hd, ?_, ?_⟩
  · rw [show (a*b)^5 = a*b*a*b*a*(b*a*b*a*b) from by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc], h.hab]
    simp only [mul_assoc, stepTwo hb, stepTwo ha]
    exact (sq _).symm.trans hb
  · rw [show (10:ℕ) = 5+5 from rfl, pow_add]
    nth_rw 2 [h.revT]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, stepTwo ha, stepTwo hb, stepTwo hc]
    exact (sq _).symm.trans ha
  · rw [h.revU]
    simp only [mul_assoc, stepTwo hb, stepTwo hc, stepTwo hd]
    exact (sq _).symm.trans hb

end PathH
end Kourovka21128

end

/-! ## Representation -/

section

namespace Kourovka21128.HMatrix

abbrev ZM := Matrix (Fin 4) (Fin 4) (Zsqrtd 5)

def times (x y : ZM) : ZM := Matrix.of fun i j =>
  x i 0 * y 0 j + x i 1 * y 1 j + x i 2 * y 2 j + x i 3 * y 3 j

theorem times_eq (x y : ZM) : x * y = times x y := by
  ext i j : 1
  simp only [Matrix.mul_apply, Fin.sum_univ_four, times, Matrix.of_apply]

theorem same {x y : ZM} (e : ∀ i j : Fin 4, x i j = y i j) : x = y := Matrix.ext e


def A : ZM := !![-4, ⟨1,1⟩,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]
def B : ZM := !![1,0,0,0; ⟨1,1⟩,-4,2,0; 0,0,1,0; 0,0,0,1]
def C : ZM := !![1,0,0,0; 0,1,0,0; 0,2,-4,2; 0,0,0,1]
def D : ZM := !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,2,-4]


def w4 : ZM := !![⟨2,2⟩, ⟨-4,-4⟩, ⟨2,2⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨-4,0⟩, ⟨2,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw4 : A * B = w4 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w5 : ZM := !![⟨-8,-8⟩, ⟨8,0⟩, ⟨2,2⟩, ⟨0,0⟩; ⟨-4,-4⟩, ⟨2,2⟩, ⟨2,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw5 : w4 * A = w5 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w6 : ZM := !![⟨0,0⟩, ⟨-32,0⟩, ⟨18,2⟩, ⟨0,0⟩; ⟨8,0⟩, ⟨-8,-8⟩, ⟨6,4⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw6 : w5 * B = w6 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w7 : ZM := !![⟨0,0⟩, ⟨-32,0⟩, ⟨18,2⟩, ⟨0,0⟩; ⟨-32,0⟩, ⟨0,0⟩, ⟨6,4⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw7 : w6 * A = w7 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w8 : ZM := !![⟨-4,0⟩, ⟨1,1⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨-4,-4⟩, ⟨2,2⟩, ⟨2,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw8 : B * A = w8 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w9 : ZM := !![⟨2,2⟩, ⟨-4,-4⟩, ⟨2,2⟩, ⟨0,0⟩; ⟨8,0⟩, ⟨-8,-8⟩, ⟨6,4⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw9 : w8 * B = w9 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w10 : ZM := !![⟨-8,-8⟩, ⟨8,0⟩, ⟨2,2⟩, ⟨0,0⟩; ⟨-32,0⟩, ⟨0,0⟩, ⟨6,4⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw10 : w9 * A = w10 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w11 : ZM := !![⟨0,0⟩, ⟨-32,0⟩, ⟨18,2⟩, ⟨0,0⟩; ⟨-32,0⟩, ⟨0,0⟩, ⟨6,4⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw11 : w10 * B = w11 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w12 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨0,0⟩, ⟨-8,0⟩, ⟨4,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw12 : B * C = w12 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w13 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨0,0⟩, ⟨-8,0⟩, ⟨4,0⟩; ⟨2,2⟩, ⟨-8,0⟩, ⟨0,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw13 : w12 * B = w13 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w14 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨-4,0⟩, ⟨2,0⟩, ⟨0,0⟩; ⟨2,2⟩, ⟨-8,0⟩, ⟨0,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw14 : C * B = w14 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w15 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨0,0⟩, ⟨-8,0⟩, ⟨4,0⟩; ⟨2,2⟩, ⟨-8,0⟩, ⟨0,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw15 : w14 * C = w15 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w16 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨0,0⟩, ⟨-8,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩]
theorem mulw16 : C * D = w16 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w17 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨0,0⟩, ⟨-8,0⟩; ⟨0,0⟩, ⟨4,0⟩, ⟨-8,0⟩, ⟨0,0⟩]
theorem mulw17 : w16 * C = w17 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w18 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨4,0⟩, ⟨-8,0⟩, ⟨0,0⟩]
theorem mulw18 : D * C = w18 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w19 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨0,0⟩, ⟨-8,0⟩; ⟨0,0⟩, ⟨4,0⟩, ⟨-8,0⟩, ⟨0,0⟩]
theorem mulw19 : w18 * D = w19 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w20 : ZM := !![⟨-4,0⟩, ⟨1,1⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw20 : A * C = w20 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w21 : ZM := !![⟨-4,0⟩, ⟨1,1⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw21 : C * A = w21 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w22 : ZM := !![⟨-4,0⟩, ⟨1,1⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩]
theorem mulw22 : A * D = w22 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w23 : ZM := !![⟨-4,0⟩, ⟨1,1⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩]
theorem mulw23 : D * A = w23 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w24 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨-4,0⟩, ⟨2,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩]
theorem mulw24 : B * D = w24 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w25 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨-4,0⟩, ⟨2,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩]
theorem mulw25 : D * B = w25 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pathZ : A*B*A*B*A=B*A*B*A*B ∧ B*C*B=C*B*C ∧ C*D*C=D*C*D ∧
    A*C=C*A ∧ A*D=D*A ∧ B*D=D*B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mulw4, mulw5, mulw6, mulw7, mulw8, mulw9, mulw10, mulw11]; rfl
  · rw [mulw12, mulw13, mulw14, mulw15]; rfl
  · rw [mulw16, mulw17, mulw18, mulw19]; rfl
  · rw [mulw20, mulw21]; rfl
  · rw [mulw22, mulw23]; rfl
  · rw [mulw24, mulw25]; rfl

def twA : ZM := !![⟨16,0⟩, ⟨-3,-3⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem multwA : A * A = twA := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerA : (A)^2 = twA := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [multwA]

theorem scaleA : (twA - 1) * twA = (16 : ZM) * (twA - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def twB : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨-3,-3⟩, ⟨16,0⟩, ⟨-6,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem multwB : B * B = twB := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerB : (B)^2 = twB := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [multwB]

theorem scaleB : (twB - 1) * twB = (16 : ZM) * (twB - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def twC : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨-6,0⟩, ⟨16,0⟩, ⟨-6,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem multwC : C * C = twC := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerC : (C)^2 = twC := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [multwC]

theorem scaleC : (twC - 1) * twC = (16 : ZM) * (twC - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def twD : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨-6,0⟩, ⟨16,0⟩]
theorem multwD : D * D = twD := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerD : (D)^2 = twD := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [multwD]

theorem scaleD : (twD - 1) * twD = (16 : ZM) * (twD - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w30 : ZM := !![⟨-32,-32⟩, ⟨128,0⟩, ⟨-46,2⟩, ⟨0,0⟩; ⟨-32,0⟩, ⟨0,0⟩, ⟨6,4⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw30 : w6 * w4 = w30 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w31 : ZM := !![⟨-256,0⟩, ⟨256,256⟩, ⟨-174,-126⟩, ⟨0,0⟩; ⟨-64,-64⟩, ⟨128,128⟩, ⟨-58,-60⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw31 : w30 * w4 = w31 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def twP : ZM := !![⟨1024,0⟩, ⟨0,0⟩, ⟨-174,-126⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1024,0⟩, ⟨-570,-60⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem multwP : w31 * w4 = twP := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerP : (A*B)^5 = twP := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [mulw4, show w4*w4 = w6 from by rw [← mulw4, ← mul_assoc, mulw4, mulw5, mulw6], mulw30, mulw31, multwP]

theorem scaleP : (twP - 1) * twP = (1024 : ZM) * (twP - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w33 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨-16,0⟩, ⟨32,0⟩, ⟨-12,0⟩; ⟨2,2⟩, ⟨-8,0⟩, ⟨0,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw33 : w12 * w12 = w33 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def twQ : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨-15,-15⟩, ⟨64,0⟩, ⟨0,0⟩, ⟨-12,0⟩; ⟨-6,-6⟩, ⟨0,0⟩, ⟨64,0⟩, ⟨-30,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem multwQ : w33 * w12 = twQ := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerQ : (B*C)^3 = twQ := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [mulw12, mulw33, multwQ]

theorem scaleQ : (twQ - 1) * twQ = (64 : ZM) * (twQ - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w35 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨-16,0⟩, ⟨32,0⟩; ⟨0,0⟩, ⟨4,0⟩, ⟨-8,0⟩, ⟨0,0⟩]
theorem mulw35 : w16 * w16 = w35 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def twR : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨-30,0⟩, ⟨64,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨-12,0⟩, ⟨0,0⟩, ⟨64,0⟩]
theorem multwR : w35 * w16 = twR := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerR : (C*D)^3 = twR := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [mulw16, mulw35, multwR]

theorem scaleR : (twR - 1) * twR = (64 : ZM) * (twR - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w37 : ZM := !![⟨2,2⟩, ⟨0,0⟩, ⟨-8,-8⟩, ⟨4,4⟩; ⟨1,1⟩, ⟨0,0⟩, ⟨-8,0⟩, ⟨4,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw37 : w4 * C = w37 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w38 : ZM := !![⟨24,8⟩, ⟨-16,-16⟩, ⟨-64,0⟩, ⟨36,4⟩; ⟨12,4⟩, ⟨-16,0⟩, ⟨-16,-16⟩, ⟨12,8⟩; ⟨2,2⟩, ⟨-8,0⟩, ⟨0,0⟩, ⟨2,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw38 : w37 * w37 = w38 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w39 : ZM := !![⟨32,32⟩, ⟨-128,0⟩, ⟨-128,-128⟩, ⟨100,68⟩; ⟨48,16⟩, ⟨-32,-32⟩, ⟨-64,-64⟩, ⟨44,40⟩; ⟨16,0⟩, ⟨0,0⟩, ⟨-32,-32⟩, ⟨18,16⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw39 : w38 * w37 = w39 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w40 : ZM := !![⟨256,0⟩, ⟨-256,-256⟩, ⟨0,0⟩, ⟨100,68⟩; ⟨64,64⟩, ⟨-128,-128⟩, ⟨-512,0⟩, ⟨300,40⟩; ⟨32,32⟩, ⟨-64,-64⟩, ⟨0,0⟩, ⟨18,16⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw40 : w39 * w37 = w40 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w41 : ZM := !![⟨-1024,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨100,68⟩; ⟨0,0⟩, ⟨-1024,0⟩, ⟨0,0⟩, ⟨300,40⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨-1024,0⟩, ⟨530,16⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw41 : w40 * w37 = w41 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w42 : ZM := !![⟨-2048,-2048⟩, ⟨0,0⟩, ⟨8192,8192⟩, ⟨-3996,-4028⟩; ⟨-1024,-1024⟩, ⟨0,0⟩, ⟨8192,0⟩, ⟨-3796,40⟩; ⟨0,0⟩, ⟨-2048,0⟩, ⟨4096,0⟩, ⟨-1518,16⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw42 : w41 * w37 = w42 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w43 : ZM := !![⟨-24576,-8192⟩, ⟨16384,16384⟩, ⟨65536,0⟩, ⟨-36764,-4028⟩; ⟨-12288,-4096⟩, ⟨16384,0⟩, ⟨16384,16384⟩, ⟨-11988,-8152⟩; ⟨-2048,-2048⟩, ⟨8192,0⟩, ⟨0,0⟩, ⟨-1518,16⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw43 : w42 * w37 = w43 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w44 : ZM := !![⟨-32768,-32768⟩, ⟨131072,0⟩, ⟨131072,131072⟩, ⟨-102300,-69564⟩; ⟨-49152,-16384⟩, ⟨32768,32768⟩, ⟨65536,65536⟩, ⟨-44756,-40920⟩; ⟨-16384,0⟩, ⟨0,0⟩, ⟨32768,32768⟩, ⟨-17902,-16368⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw44 : w43 * w37 = w44 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w45 : ZM := !![⟨-262144,0⟩, ⟨262144,262144⟩, ⟨0,0⟩, ⟨-102300,-69564⟩; ⟨-65536,-65536⟩, ⟨131072,131072⟩, ⟨524288,0⟩, ⟨-306900,-40920⟩; ⟨-32768,-32768⟩, ⟨65536,65536⟩, ⟨0,0⟩, ⟨-17902,-16368⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem mulw45 : w44 * w37 = w45 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def twT : ZM := !![⟨1048576,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨-102300,-69564⟩; ⟨0,0⟩, ⟨1048576,0⟩, ⟨0,0⟩, ⟨-306900,-40920⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1048576,0⟩, ⟨-542190,-16368⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩]
theorem multwT : w45 * w37 = twT := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerT : (A*B*C)^10 = twT := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [mulw4, mulw37, mulw38, mulw39, mulw40, mulw41, mulw42, mulw43, mulw44, mulw45, multwT]

theorem scaleT : (twT - 1) * twT = (1048576 : ZM) * (twT - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w47 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨-16,0⟩; ⟨0,0⟩, ⟨2,0⟩, ⟨0,0⟩, ⟨-8,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨2,0⟩, ⟨-4,0⟩]
theorem mulw47 : w12 * D = w47 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w48 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨0,0⟩, ⟨-32,0⟩, ⟨64,0⟩; ⟨2,2⟩, ⟨0,0⟩, ⟨-16,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨4,0⟩, ⟨-8,0⟩, ⟨0,0⟩]
theorem mulw48 : w47 * w47 = w48 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def w49 : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨1,1⟩, ⟨-64,0⟩, ⟨128,0⟩, ⟨0,0⟩; ⟨2,2⟩, ⟨-32,0⟩, ⟨0,0⟩, ⟨128,0⟩; ⟨4,4⟩, ⟨-16,0⟩, ⟨0,0⟩, ⟨0,0⟩]
theorem mulw49 : w48 * w47 = w49 := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def twU : ZM := !![⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨-63,-63⟩, ⟨256,0⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨-30,-30⟩, ⟨0,0⟩, ⟨256,0⟩, ⟨0,0⟩; ⟨-12,-12⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨256,0⟩]
theorem multwU : w49 * w47 = twU := by
  rw [times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem powerU : (B*C*D)^4 = twU := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [mulw12, mulw47, mulw48, mulw49, multwU]

theorem scaleU : (twU - 1) * twU = (256 : ZM) * (twU - 1) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem invA : A*A = -3*A + (4 : ZM) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem invB : B*B = -3*B + (4 : ZM) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem invC : C*C = -3*C + (4 : ZM) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem invD : D*D = -3*D + (4 : ZM) := by
  rw [times_eq, times_eq]
  apply same
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem lieAB : ¬ Commute twA (twB*twA-twA*twB) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieAQ : ¬ Commute twA (twQ*twA-twA*twQ) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieAU : ¬ Commute twA (twU*twA-twA*twU) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieBC : ¬ Commute twB (twC*twB-twB*twC) := by
  intro h
  have he := congrArg (fun M : ZM => (M 1 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieBR : ¬ Commute twB (twR*twB-twB*twR) := by
  intro h
  have he := congrArg (fun M : ZM => (M 1 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieCD : ¬ Commute twC (twD*twC-twC*twD) := by
  intro h
  have he := congrArg (fun M : ZM => (M 2 1).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieCP : ¬ Commute twC (twP*twC-twC*twP) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 1).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieDQ : ¬ Commute twD (twQ*twD-twD*twQ) := by
  intro h
  have he := congrArg (fun M : ZM => (M 1 2).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieDT : ¬ Commute twD (twT*twD-twD*twT) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 2).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem liePQ : ¬ Commute twP (twQ*twP-twP*twQ) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem liePR : ¬ Commute twP (twR*twP-twP*twR) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 1).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem liePU : ¬ Commute twP (twU*twP-twP*twU) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieQR : ¬ Commute twQ (twR*twQ-twQ*twR) := by
  intro h
  have he := congrArg (fun M : ZM => (M 1 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieRT : ¬ Commute twR (twT*twR-twR*twT) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 1).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

theorem lieTU : ¬ Commute twT (twU*twT-twT*twU) := by
  intro h
  have he := congrArg (fun M : ZM => (M 0 0).re) h.eq
  simp only [times_eq] at he
  exact absurd he (by decide +kernel)

end Kourovka21128.HMatrix

end

/-! ## Source -/

section

namespace Kourovka21128.HMatrix

noncomputable def liftM : ZM →+* RM := (Zsqrtd.toReal (d := 5) (by decide)).mapMatrix

theorem liftM_inj : Function.Injective liftM := by
  apply Matrix.map_injective
  apply Zsqrtd.toReal_injective
  intro n e
  have h : (2 : ℤ) = (n%3)*(n%3) % 3 := by
    rw [← Int.mul_emod, ← e]
    norm_num
  have m : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases m with m|m|m <;> rw [m] at h <;> norm_num at h

noncomputable def unitM (x : ZM) (h : x * x = -3*x + 4) : RMˣ where
  val := liftM x
  inv := (1/4:ℝ) • (liftM x + 3)
  val_inv := by
    have e := congrArg liftM h
    simp only [map_mul, map_add, map_neg, map_ofNat] at e
    rw [mul_smul_comm, mul_add, e]
    have he : -3 * liftM x + 4 + liftM x * 3 = (4:ℝ) • (1:RM) := by
      rw [show (4:ℝ) • (1:RM) = 4 from by
        simpa using (Nat.cast_smul_eq_nsmul ℝ 4 (1:RM))]
      noncomm_ring
    rw [he, smul_smul]; norm_num
  inv_val := by
    have e := congrArg liftM h
    simp only [map_mul, map_add, map_neg, map_ofNat] at e
    rw [smul_mul_assoc, add_mul, e]
    have he : -3 * liftM x + 4 + 3 * liftM x = (4:ℝ) • (1:RM) := by
      rw [show (4:ℝ) • (1:RM) = 4 from by
        simpa using (Nat.cast_smul_eq_nsmul ℝ 4 (1:RM))]
      noncomm_ring
    rw [he, smul_smul]; norm_num

noncomputable def U₁ := unitM A invA
noncomputable def U₂ := unitM B invB
noncomputable def U₃ := unitM C invC
noncomputable def U₄ := unitM D invD

theorem unitPath : PathH U₁ U₂ U₃ U₄ := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := pathZ
  constructor <;> apply Units.ext <;> simp only [Units.val_mul, U₁, U₂, U₃, U₄, unitM]
  · simpa only [map_mul] using congrArg liftM e₁
  · simpa only [map_mul] using congrArg liftM e₂
  · simpa only [map_mul] using congrArg liftM e₃
  · simpa only [map_mul] using congrArg liftM e₄
  · simpa only [map_mul] using congrArg liftM e₅
  · simpa only [map_mul] using congrArg liftM e₆

theorem liftScaled {X : ZM} {n : ℕ} (hn : 0 < n) (h : (X-1)*X = (n:ZM)*(X-1)) :
    Scaled (liftM X) := by
  refine ⟨n, by exact_mod_cast hn, ?_⟩
  have e := congrArg liftM h
  rw [map_mul, map_sub, map_one, map_mul, map_natCast, map_sub, map_one] at e
  rw [e, Nat.cast_smul_eq_nsmul, ← nsmul_eq_mul]

variable {G : Type} [Group G]

theorem viaM {P : Subgroup G} {x y : P} (ρ : G →* RM) {X Y : ZM}
    (e : ρ x.val = liftM X) (f : ρ y.val = liftM Y)
    (h : Scaled (liftM X)) (j : Scaled (liftM Y))
    (k : ¬ Commute X (Y*X-X*Y)) : Apart (projZ P x) (projZ P y) := by
  refine detectApart P ρ x y (e.symm ▸ h) (f.symm ▸ j) ?_
  rw [e, f]
  intro z
  apply k
  apply liftM_inj
  simpa only [map_mul, map_sub] using z.eq

end Kourovka21128.HMatrix

namespace Kourovka21128
open HMatrix

variable {G : Type} [Group G]

theorem PathH.map {a b c d : G} (h : PathH a b c d) {L : Type} [Group L] (f : G →* L) :
    PathH (f a) (f b) (f c) (f d) := by
  constructor
  · simpa only [map_mul] using congrArg f h.hab
  · simpa only [map_mul] using congrArg f h.hbc
  · simpa only [map_mul] using congrArg f h.hcd
  · simpa only [map_mul] using congrArg f h.hac
  · simpa only [map_mul] using congrArg f h.had
  · simpa only [map_mul] using congrArg f h.hbd

theorem projectEdge {P : Subgroup G} {x y : P} (h : Commute x.val y.val) :
    Commute (projZ P x) (projZ P y) :=
  (show Commute x y from Subtype.ext h.eq).map (projZ P)

/-- A representation of the H path on a subgroup containing generator
squares suffices for the negative coloring result. -/
theorem noColorsOfRep (P : Subgroup G) [P.Normal] {a b c d : G} (h : PathH a b c d)
    (ha : a^2 ∈ P) (hb : b^2 ∈ P) (hc : c^2 ∈ P) (hd : d^2 ∈ P)
    (ρ : G →* RM) (e₁ : ρ a = liftM A) (e₂ : ρ b = liftM B)
    (e₃ : ρ c = liftM C) (e₄ : ρ d = liftM D) : ¬ Shadeable (P ⧸ Subgroup.center P) := by
  let π := QuotientGroup.mk' P
  have two (x : G) (hx : x^2 ∈ P) : π x ^ 2 = 1 := by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hx
  obtain ⟨hp,hq,hr,ht,hu⟩ := (h.map π).inPure (two _ ha) (two _ hb) (two _ hc) (two _ hd)
  let ia : P := ⟨a^2, ha⟩
  let ib : P := ⟨b^2, hb⟩
  let ic : P := ⟨c^2, hc⟩
  let id : P := ⟨d^2, hd⟩
  let ip : P := ⟨(a*b)^5, (QuotientGroup.eq_one_iff _).mp (by
    change π _ = _; simpa only [map_mul, map_pow] using hp)⟩
  let iq : P := ⟨(b*c)^3, (QuotientGroup.eq_one_iff _).mp (by
    change π _ = _; simpa only [map_mul, map_pow] using hq)⟩
  let ir : P := ⟨(c*d)^3, (QuotientGroup.eq_one_iff _).mp (by
    change π _ = _; simpa only [map_mul, map_pow] using hr)⟩
  let it : P := ⟨(a*b*c)^10, (QuotientGroup.eq_one_iff _).mp (by
    change π _ = _; simpa only [map_mul, map_pow] using ht)⟩
  let iu : P := ⟨(b*c*d)^4, (QuotientGroup.eq_one_iff _).mp (by
    change π _ = _; simpa only [map_mul, map_pow] using hu)⟩
  have ma : ρ ia.val = liftM twA := by
    dsimp only [ia]
    rw [← powerA]
    simp only [map_pow, e₁]
  have sa : Scaled (liftM twA) :=
    liftScaled (n := 16) (by decide) scaleA
  have mb : ρ ib.val = liftM twB := by
    dsimp only [ib]
    rw [← powerB]
    simp only [map_pow, e₂]
  have sb : Scaled (liftM twB) :=
    liftScaled (n := 16) (by decide) scaleB
  have mc : ρ ic.val = liftM twC := by
    dsimp only [ic]
    rw [← powerC]
    simp only [map_pow, e₃]
  have sc : Scaled (liftM twC) :=
    liftScaled (n := 16) (by decide) scaleC
  have md : ρ id.val = liftM twD := by
    dsimp only [id]
    rw [← powerD]
    simp only [map_pow, e₄]
  have sd : Scaled (liftM twD) :=
    liftScaled (n := 16) (by decide) scaleD
  have mp : ρ ip.val = liftM twP := by
    dsimp only [ip]
    rw [← powerP]
    simp only [map_pow, map_mul, e₁, e₂]
  have sp : Scaled (liftM twP) :=
    liftScaled (n := 1024) (by decide) scaleP
  have mq : ρ iq.val = liftM twQ := by
    dsimp only [iq]
    rw [← powerQ]
    simp only [map_pow, map_mul, e₂, e₃]
  have sq : Scaled (liftM twQ) :=
    liftScaled (n := 64) (by decide) scaleQ
  have mr : ρ ir.val = liftM twR := by
    dsimp only [ir]
    rw [← powerR]
    simp only [map_pow, map_mul, e₃, e₄]
  have sr : Scaled (liftM twR) :=
    liftScaled (n := 64) (by decide) scaleR
  have mt : ρ it.val = liftM twT := by
    dsimp only [it]
    rw [← powerT]
    simp only [map_pow, map_mul, e₁, e₂, e₃]
  have st : Scaled (liftM twT) :=
    liftScaled (n := 1048576) (by decide) scaleT
  have mu : ρ iu.val = liftM twU := by
    dsimp only [iu]
    rw [← powerU]
    simp only [map_pow, map_mul, e₂, e₃, e₄]
  have su : Scaled (liftM twU) :=
    liftScaled (n := 256) (by decide) scaleU
  have ac : Commute a c := h.hac
  have ad : Commute a d := h.had
  have bd : Commute b d := h.hbd
  have atc := PathH.liftT h.atComm
  have btc := PathH.liftT h.btComm
  have ctc := PathH.liftT h.ctComm
  apply obstruction (a := ia) (b := ib) (c := ic) (d := id) (p := ip) (q := iq) (r := ir)
    (t := it) (u := iu) _ a b c rfl rfl rfl h.hab h.hbc (ac.pow_right 2) (ad.pow_right 2)
      atc (ac.symm.pow_right 2) ctc h.cuComm
  constructor
  · exact projectEdge (ac.pow_pow 2 2)
  · exact projectEdge (ad.pow_pow 2 2)
  · exact projectEdge (h.apComm.pow_left 2)
  · exact projectEdge ((ac.mul_right ad).pow_pow 2 3)
  · exact projectEdge (atc.pow_left 2)
  · exact projectEdge (bd.pow_pow 2 2)
  · exact projectEdge (h.bpComm.pow_left 2)
  · exact projectEdge (h.bqComm.pow_left 2)
  · exact projectEdge (btc.pow_left 2)
  · exact projectEdge (h.buComm.pow_left 2)
  · exact projectEdge (h.cqComm.pow_left 2)
  · exact projectEdge (h.crComm.pow_left 2)
  · exact projectEdge (ctc.pow_left 2)
  · exact projectEdge (h.cuComm.pow_left 2)
  · exact projectEdge ((ad.symm.mul_right bd.symm).pow_pow 2 5)
  · exact projectEdge (h.drComm.pow_left 2)
  · exact projectEdge (h.duComm.pow_left 2)
  · exact projectEdge ((atc.mul_left btc).pow_left 5)
  · exact projectEdge ((btc.mul_left ctc).pow_left 3)
  · exact projectEdge ((h.buComm.mul_left h.cuComm).pow_left 3)
  · exact projectEdge ((h.cuComm.mul_left h.duComm).pow_left 3)
  · exact viaM ρ ma mb sa sb lieAB
  · exact viaM ρ ma mq sa sq lieAQ
  · exact viaM ρ ma mu sa su lieAU
  · exact viaM ρ mb mc sb sc lieBC
  · exact viaM ρ mb mr sb sr lieBR
  · exact viaM ρ mc md sc sd lieCD
  · exact viaM ρ mc mp sc sp lieCP
  · exact viaM ρ md mq sd sq lieDQ
  · exact viaM ρ md mt sd st lieDT
  · exact viaM ρ mp mq sp sq liePQ
  · exact viaM ρ mp mr sp sr liePR
  · exact viaM ρ mp mu sp su liePU
  · exact viaM ρ mq mr sq sr lieQR
  · exact viaM ρ mr mt sr st lieRT
  · exact viaM ρ mt mu st su lieTU
end Kourovka21128

end

/-! ## Reversing -/

section

namespace Kourovka21128

/-- Right complements of simples. We keep identity factors as padding:
reversing then takes place in a rectangle, and the cube law is exact. -/
structure Tiles (S : Type) [Zero S] where
  c : S → S → S
  right : ∀ a, c a 0 = 0
  left : ∀ a, c 0 a = a
  same : ∀ a, c a a = 0
  cube : ∀ a b d, c (c a b) (c a d) = c (c b a) (c b d)
  full : S
  cap : ∀ a, c full a = 0
  turn : ∀ a, (fun b => c (c b full) full)^[6] a = a

namespace Tiles
variable {S : Type} [Zero S] (D : Tiles S)

def sweep (a : S) : List S → List S × S
  | [] => ([],a)
  | b::y => let p := sweep (D.c b a) y; (D.c a b :: p.1, p.2)

def cross : List S → List S → List S × List S
  | [],y => (y,[])
  | a::x,y => let p := D.sweep a y; let q := cross x p.1; (q.1,p.2 :: q.2)

theorem swap (x y : List S) : (D.cross x y).1 = (D.cross y x).2 ∧
    (D.cross x y).2 = (D.cross y x).1 := by
  have left (a : S) (y x : List S) :
      D.cross y (a::x) = ((D.sweep a y).2 :: (D.cross (D.sweep a y).1 x).1,
        (D.cross (D.sweep a y).1 x).2) := by
    induction y generalizing a x with
    | nil => rfl
    | cons b y ih => simp only [cross,sweep,ih]
  induction x generalizing y with
  | nil =>
    suffices D.cross y [] = ([],y) by rw [this,cross]; exact ⟨rfl,rfl⟩
    induction y with
    | nil => rfl
    | cons _ _ ih => simp only [cross,sweep,ih]
  | cons a x ih =>
    rw [left,cross]
    exact ⟨(ih _).1,congrArg _ (ih _).2⟩

def r (x y : List S) := (D.cross x y).1

@[simp] theorem nil_r (y : List S) : D.r [] y = y := rfl
@[simp] theorem r_nil (x : List S) : D.r x [] = [] := (D.swap _ _).1
@[simp] theorem r_one (a b : S) : D.r [a] [b] = [D.c a b] := rfl

theorem r_append_left (x y z : List S) : D.r (x++y) z = D.r y (D.r x z) := by
  induction x generalizing z with
  | nil => rfl
  | cons a x ih => exact ih _

theorem r_append_right (x y z : List S) : D.r x (y++z) = D.r x y ++ D.r (D.r y x) z := by
  have l (a : S) (v x : List S) : D.r x (a::v) = D.r x [a] ++ D.r (D.r [a] x) v := by
    have e (t : List S) : D.r x (a::t) = (D.sweep a x).2 :: D.r (D.r [a] x) t := by
      unfold r
      rw [(D.swap _ _).1, cross]
      exact congrArg _ (D.swap _ _).2
    rw [e,e,D.r_nil]; rfl
  induction y generalizing x with
  | nil => simp
  | cons a y ih =>
    rw [List.cons_append,l,ih,l a y x,List.append_assoc]
    rw [show a::y = [a]++y by rfl,D.r_append_left]

@[simp] theorem size (x y : List S) : (D.r x y).length = y.length := by
  induction y generalizing x with
  | nil => simp
  | cons a y ih =>
    rw [show a::y = [a]++y by rfl, D.r_append_right,List.length_append,ih]
    have h (t : List S) : (D.r t [a]).length = 1 := by
      clear ih
      induction t generalizing a with
      | nil => rfl
      | cons b t ih => rw [show b::t = [b]++t by rfl,D.r_append_left,D.r_one,ih]
    rw [h]; simp [add_comm]

def Faces (x y z : List S) := D.r (D.r x y) (D.r x z) = D.r (D.r y x) (D.r y z)

theorem Faces.symm {D : Tiles S} {x y z : List S} (h : D.Faces x y z) : D.Faces y x z := Eq.symm h

theorem glue {x y z v : List S} (h : D.Faces x y z) (k : D.Faces v (D.r x y) (D.r x z)) :
    D.Faces (x++v) y z := by
  unfold Faces at *
  rw [D.r_append_left,D.r_append_left,k,h,D.r_append_right,D.r_append_left]

theorem stack {x y z v : List S} (h : D.Faces x y z) (p : D.Faces x z y)
    (q : D.Faces y z x) (k : D.Faces (D.r z x) (D.r z y) v) : D.Faces x y (z++v) := by
  unfold Faces at *
  rw [D.r_append_right,D.r_append_right,D.r_append_right y,D.r_append_right _ (D.r y z),h,p,q,k]

theorem box (x y z : List S) : D.Faces x y z := by
  have atoms (u v w : List S) (lu : u.length = 1) (lv : v.length = 1) (lw : w.length = 1) :
      D.Faces u v w := by
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp lu
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp lv
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp lw
    exact congrArg (fun z => [z]) (D.cube a b c)
  have two (u v w : List S) (lu : u.length = 1) (lv : v.length = 1) : D.Faces u v w := by
    induction w generalizing u v with
    | nil => simp [Faces]
    | cons d w ih =>
      exact D.stack (atoms _ _ [d] lu lv rfl) (atoms _ _ _ lu rfl lv) (atoms _ _ _ lv rfl lu)
        (ih _ _ (by simpa) (by simpa))
  have one (u v w : List S) (lu : u.length = 1) : D.Faces u v w := by
    induction v generalizing u w with
    | nil => simp [Faces]
    | cons b v ih => exact (D.glue (two _ [b] _ lu rfl).symm (ih _ _ (by simpa)).symm).symm
  induction x generalizing y z with
  | nil => simp [Faces]
  | cons a x ih => exact D.glue (one [a] _ _ rfl) (ih _ _)

end Tiles
end Kourovka21128

end

/-! ## Positive -/

section

namespace Kourovka21128.Tiles
variable {S : Type} [Zero S] (D : Tiles S) {x y z : List S}

def Blank (v : List S) := ∀ a ∈ v, a = (0:S)

@[simp] theorem nil_blank : Blank ([] : List S) := by simp [Blank]
@[simp] theorem app_blank (p q : List S) : Blank (p++q) ↔ Blank p ∧ Blank q := by
  simp [Blank,or_imp,forall_and]
@[simp] theorem cons_blank (a : S) (q : List S) : Blank (a::q) ↔ a = 0 ∧ Blank q := by
  simp [Blank,or_imp,forall_and]

theorem blank_left (h : Blank x) (y : List S) : D.r x y = y := by
  have z (t : List S) : D.r [0] t = t := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      rw [show a::t = [a]++t by rfl,D.r_append_right,D.r_one,D.r_one,D.right,D.left,ih]
  induction x generalizing y with
  | nil => rfl
  | cons a x ih =>
    obtain ⟨rfl,k⟩ := (cons_blank _ _).mp h
    rw [show (0:S)::x = [0]++x by rfl,D.r_append_left,z,ih k]

theorem blank_right (y : List S) (h : Blank x) : D.r y x = x := by
  have z (t : List S) : D.r t [0] = [0] := by
    induction t with
    | nil => rfl
    | cons a t ih => rw [show a::t = [a]++t by rfl,D.r_append_left,D.r_one,D.right,ih]
  induction x generalizing y with
  | nil => simp
  | cons a x ih =>
    obtain ⟨rfl,k⟩ := (cons_blank _ _).mp h
    rw [show (0:S)::x = [0]++x by rfl,D.r_append_right,z,ih _ k]

/-- Over x y means that y left divides x. -/
def Over (x y : List S) := Blank (D.r x y)

theorem append_over (x y z : List S) : D.Over (x++y) z ↔ D.Over y (D.r x z) := by
  unfold Over; rw [D.r_append_left]

theorem over_append (x y z : List S) : D.Over x (y++z) ↔ D.Over x y ∧ D.Over (D.r y x) z := by
  unfold Over; rw [D.r_append_right,app_blank]

theorem over_refl (x : List S) : D.Over x x := by
  induction x with
  | nil => exact nil_blank
  | cons a x ih =>
    rw [show a::x = [a]++x by rfl,D.append_over,D.r_append_right,D.r_one,D.same,
      D.blank_left (by simp),D.over_append,D.blank_left (by simp)]
    exact ⟨by unfold Over; rw [D.blank_right _ (by simp : Blank [(0:S)])]; simp,ih⟩

theorem cancel (x y z : List S) : D.Over (x++y) (x++z) ↔ D.Over y z := by
  have b : Blank (D.r x x) := D.over_refl x
  rw [D.append_over,D.r_append_right,D.blank_left b,D.over_append,D.blank_left b,
    and_iff_right]
  unfold Over; rwa [D.blank_right _ b]

theorem over_start (x y : List S) : D.Over (x++y) x := by
  rw [D.append_over]; unfold Over; rw [D.blank_right _ (D.over_refl x)]; exact D.over_refl x

theorem over_join (x y z : List S) :
    D.Over z (x++D.r x y) ↔ D.Over z x ∧ D.Over z y := by
  rw [D.over_append,and_congr_right_iff]
  intro h
  unfold Over
  have f := D.box x z y
  unfold Faces at f
  rw [f,D.blank_left h]

variable {D}
theorem Over.trans (h : D.Over x y) (k : D.Over y z) : D.Over x z := by
  have m := D.box x y z
  unfold Faces at m
  rw [D.blank_left h,D.blank_right _ k] at m
  unfold Over; rw [m]; exact k

theorem Over.suffix (h : D.Over x y) (t) : D.Over (x++t) y := (D.over_start _ _).trans h

variable (D)
def Equal (x y : List S) := D.Over x y ∧ D.Over y x

theorem cancel_eq (x y z : List S) : D.Equal (x++y) (x++z) ↔ D.Equal y z := by
  unfold Equal; rw [D.cancel,D.cancel]

theorem balance (x y : List S) : D.Equal (x++D.r x y) (y++D.r y x) := by
  have f := (D.over_join x y _).mp (D.over_refl _)
  have g := (D.over_join y x _).mp (D.over_refl _)
  exact ⟨(D.over_join _ _ _).mpr f.symm,(D.over_join _ _ _).mpr g.symm⟩

theorem equiv : Equivalence D.Equal :=
  ⟨fun x => ⟨D.over_refl x,D.over_refl x⟩,fun e => e.symm,
    fun e f => ⟨e.1.trans f.1,f.2.trans e.2⟩⟩

theorem congr (x x' y y' : List S) (h : D.Equal x x') (k : D.Equal y y') :
    D.Equal (x++y) (x'++y') := by
  suffices l : ∀ u u' v : List S, D.Equal u u' → D.Over (u++v) (u'++v) from
    D.equiv.trans ⟨l _ _ _ h,l _ _ _ (D.equiv.symm h)⟩ ((D.cancel_eq _ _ _).mpr k)
  rintro u u' v ⟨a,b⟩
  rw [D.over_append,D.r_append_right,D.blank_left a,D.append_over (D.r u' u),D.blank_left b]
  exact ⟨a.suffix _,D.over_refl _⟩

def rel : Setoid (List S) := ⟨D.Equal,D.equiv⟩
def M := Quotient D.rel
def word : List S → D.M := Quotient.mk D.rel

theorem repr (w : D.M) : ∃ x, D.word x = w := Quotient.exists_rep w

theorem word_eq (x y : List S) : D.word x = D.word y ↔ D.Equal x y := Quotient.eq

instance : Monoid D.M where
  one := D.word []
  mul := Quotient.map₂ (· ++ ·) (fun _ _ h _ _ k => D.congr _ _ _ _ h k)
  mul_assoc := by
    intro x y z
    obtain ⟨a,rfl⟩ := D.repr x; obtain ⟨b,rfl⟩ := D.repr y; obtain ⟨c,rfl⟩ := D.repr z
    exact congrArg D.word (List.append_assoc a b c)
  one_mul := by intro x; obtain ⟨a,rfl⟩ := D.repr x; rfl
  mul_one := by intro x; obtain ⟨a,rfl⟩ := D.repr x; exact congrArg D.word a.append_nil

def letter (a : S) : D.M := D.word [a]

theorem word_nil : D.word [] = 1 := rfl
theorem word_app (x y : List S) : D.word (x++y) = D.word x * D.word y := rfl
theorem word_cons (a : S) (x : List S) : D.word (a::x) = D.letter a * D.word x := rfl

theorem cancel_left {a x y : D.M} (h : a*x = a*y) : x = y := by
  obtain ⟨a,rfl⟩ := D.repr a; obtain ⟨x,rfl⟩ := D.repr x; obtain ⟨y,rfl⟩ := D.repr y
  exact (D.word_eq _ _).mpr ((D.cancel_eq a x y).mp ((D.word_eq _ _).mp h))

theorem word_blank (h : Blank x) : D.word x = 1 :=
  (D.word_eq x []).mpr ⟨by simp [Over],h⟩

theorem word_square (x y : List S) : D.word x * D.word (D.r x y) = D.word y * D.word (D.r y x) :=
  (D.word_eq _ _).mpr (D.balance x y)

theorem word_factor (h : D.Over x y) : D.word y * D.word (D.r y x) = D.word x := by
  rw [D.word_square,D.word_blank h,mul_one]

theorem over_of (x y z : List S) (h : D.word x = D.word y * D.word z) : D.Over x y :=
  ((D.word_eq x _).mp h).1.trans (D.over_start y z)

theorem zero : D.letter 0 = 1 := D.word_blank (by simp)

theorem square (a b : S) :
    D.letter a * D.letter (D.c a b) = D.letter b * D.letter (D.c b a) := D.word_square [a] [b]

theorem finish (a : S) : D.letter a * D.letter (D.c a D.full) = D.letter D.full := by
  rw [D.square,D.cap,D.zero,mul_one]

end Kourovka21128.Tiles

end

/-! ## Fractions -/

section

namespace Kourovka21128.Tiles
variable {S : Type} [Zero S] (D : Tiles S)

def rot (a : S) := D.c (D.c a D.full) D.full

theorem through (a : S) : D.letter a * D.letter D.full = D.letter D.full * D.letter (D.rot a) := by
  conv => lhs; arg 2; rw [← D.finish (D.c a D.full)]
  rw [← mul_assoc,D.finish]; rfl

theorem iterate (n : ℕ) (a : S) : D.letter a * D.letter D.full ^ n =
    D.letter D.full ^ n * D.letter (D.rot^[n] a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc,ih,mul_assoc,D.through,← mul_assoc,Function.iterate_succ_apply']

def scalar := D.letter D.full ^ 6

theorem central (w : D.M) : Commute D.scalar w := by
  obtain ⟨x,rfl⟩ := D.repr w
  induction x with
  | nil => exact Commute.one_right _
  | cons a x ih =>
    rw [D.word_cons]; refine Commute.mul_right ?_ ih
    have k : D.rot^[6] a = a := D.turn _
    exact (by rw [k] : D.letter D.full ^ 6 * D.letter a = D.letter D.full ^ 6 * D.letter (D.rot^[6] a)).trans
      (D.iterate _ _).symm

theorem reach (w : D.M) : ∃ n : ℕ, ∃ t, w*t = D.scalar^n := by
  obtain ⟨x,rfl⟩ := D.repr w
  induction x with
  | nil => exact ⟨0,1,by rw [D.word_nil,one_mul,pow_zero]⟩
  | cons a x ih =>
    obtain ⟨n,t,h⟩ := ih
    refine ⟨n+1,t*(D.letter (D.c a D.full)*D.letter D.full^5),?_⟩
    rw [D.word_cons, ← mul_assoc, mul_assoc (D.letter a),h,
      ((D.central _).pow_left n).eq.symm,mul_assoc,← mul_assoc (D.letter a),D.finish,
      ← pow_succ',pow_succ D.scalar]; rfl

theorem cover (w : D.M) : ∃ t : D.M, w*t=t*w ∧ ∀ v, (w*t)*v=v*(w*t) := by
  obtain ⟨n,t,h⟩ := D.reach w
  have c (v : D.M) : (w*t)*v=v*(w*t) := by rw [h]; exact ((D.central _).pow_left _).eq
  exact ⟨t,D.cancel_left (by rw [← mul_assoc w t,c]),c⟩

theorem cancel_right {a x y : D.M} (h : x*a = y*a) : x = y := by
  obtain ⟨t,_,c⟩ := D.cover a
  apply D.cancel_left (a := a*t)
  rw [c,c y,← mul_assoc,h,mul_assoc]

theorem common (x y : D.M) : ∃ u v : D.M, u*x = v*y := by
  obtain ⟨t,h,c⟩ := D.cover y
  exact ⟨y*t,x*t,by rw [c,h,mul_assoc]⟩

noncomputable instance : OreLocalization.OreSet (⊤ : Submonoid D.M) where
  ore_right_cancel _ _ _ h := ⟨1,by rw [D.cancel_right h]⟩
  oreNum x y := (D.common x y.val).choose_spec.choose
  oreDenom x y := ⟨(D.common x y.val).choose,trivial⟩
  ore_eq x y := (D.common x y.val).choose_spec.choose_spec

abbrev GroupOf := (OreLocalization (⊤ : Submonoid D.M) D.M)ˣ

noncomputable def embed : D.M →* D.GroupOf where
  toFun x := OreLocalization.numeratorUnit (⟨x,trivial⟩ : (⊤ : Submonoid D.M))
  map_one' := Units.ext ((OreLocalization.numeratorHom (S := (⊤ : Submonoid D.M))).map_one)
  map_mul' x y := Units.ext ((OreLocalization.numeratorHom (S := (⊤ : Submonoid D.M))).map_mul x y)

theorem faithful : Function.Injective D.embed := by
  intro x y h
  have g := congrArg Units.val h
  change OreLocalization.numeratorHom x = (OreLocalization.numeratorHom y :
    OreLocalization (⊤ : Submonoid D.M) D.M) at g
  obtain ⟨u,v,m,l⟩ := OreLocalization.oreDiv_eq_iff.mp g
  change u.val * 1 = v * 1 at l
  rw [mul_one,mul_one] at l
  change u.val * y = v * x at m
  rw [← l] at m
  exact D.cancel_left m.symm

noncomputable def sym (a : S) := D.embed (D.letter a)

theorem sym_zero : D.sym 0 = 1 := by rw [sym,D.zero,map_one]
theorem product (a b : S) (h : D.c b a = 0) : D.sym a * D.sym (D.c a b) = D.sym b := by
  unfold sym; rw [← map_mul,D.square,h,D.zero,mul_one]

end Kourovka21128.Tiles

end

/-! ## Realize -/

section

namespace Kourovka21128

/-- The certificate includes two maps: labels in the presented group,
and a representation of that group in the group of fractions. -/
structure Model {S : Type} [Zero S] (D : Tiles S) (G : Type) [Group G] where
  g : S → G
  empty : g 0 = 1
  square : ∀ x y, g x * g (D.c x y) = g y * g (D.c y x)
  generate : Subgroup.closure (Set.range g) = ⊤
  π : G →* D.GroupOf
  match_g : ∀ x, π (g x) = D.sym x
  ht : G → ℤ
  add : ∀ a b, ht (a*b) = ht a + ht b
  pos : ∀ x, x ≠ 0 → 0 < ht (g x)
  four : ht (g D.full) = 4

namespace Model
variable {S G : Type} [Zero S] [Group G] {D : Tiles S} (A : Model D G)

def val (x : List S) := (x.map A.g).prod
abbrev top := A.g D.full

@[simp] theorem nil : A.val [] = 1 := rfl
@[simp] theorem single (x : S) : A.val [x] = A.g x := by simp [val]
theorem app (x y : List S) : A.val (x++y) = A.val x * A.val y := by simp [val]
theorem cons (a : S) (x : List S) : A.val (a::x) = A.g a * A.val x := rfl

theorem pad {x : List S} (h : Tiles.Blank x) : A.val x = 1 := by
  induction x with
  | nil => rfl
  | cons a x ih => obtain ⟨rfl,t⟩ := (Tiles.cons_blank _ _).mp h; rw [A.cons,A.empty,ih t,one_mul]

theorem matched (x : List S) : A.π (A.val x) = D.embed (D.word x) := by
  induction x with
  | nil => rw [A.nil,D.word_nil,map_one,map_one]
  | cons a x ih => rw [A.cons,D.word_cons,map_mul,map_mul,A.match_g,ih]; rfl

theorem compare {x y : List S} (e : A.val x = A.val y) : D.Equal x y := by
  have q := congrArg A.π e
  rw [A.matched,A.matched] at q
  exact (D.word_eq _ _).mp (D.faithful q)

theorem rhombus (x y : List S) : A.val x * A.val (D.r x y) = A.val y * A.val (D.r y x) := by
  have link {u v w : List S} (h : A.val u * A.val (D.r u w) = A.val w * A.val (D.r w u))
      (k : A.val v * A.val (D.r v (D.r u w)) = A.val (D.r u w) * A.val (D.r (D.r u w) v)) :
      A.val (u++v) * A.val (D.r (u++v) w) = A.val w * A.val (D.r w (u++v)) := by
    rw [D.r_append_left,D.r_append_right,A.app,A.app,mul_assoc,k,← mul_assoc,h,mul_assoc]
  have one (a : S) (t : List S) : A.val [a] * A.val (D.r [a] t) = A.val t * A.val (D.r t [a]) := by
    induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      refine (link (u := [b]) (v := t) (w := [a]) ?_ (ih _).symm).symm
      simp only [A.single,D.r_one,A.square b a]
  induction x generalizing y with
  | nil => simp
  | cons a x ih => exact link (one a _) (ih _)

theorem factor {x y : List S} (h : D.Over x y) : A.val y * A.val (D.r y x) = A.val x := by
  rw [A.rhombus,A.pad h,mul_one]

theorem finish (a : S) : A.g a * A.g (D.c a D.full) = A.top := by
  rw [A.square,D.cap,A.empty,mul_one]

theorem turn (a : S) : A.g a * A.top = A.top * A.g (D.rot a) := by
  conv => lhs; arg 2; rw [← A.finish (D.c a D.full)]
  rw [← mul_assoc,A.finish]; rfl

theorem scalar (v : G) : Commute (A.top ^ 6) v := by
  have c (a : S) (n : ℕ) : A.g a * A.top ^ n = A.top ^ n * A.g (D.rot^[n] a) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc,ih,mul_assoc,A.turn,← mul_assoc,Function.iterate_succ_apply']
  have hv : v ∈ Subgroup.closure (Set.range A.g) := A.generate.symm ▸ Subgroup.mem_top _
  induction hv using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨a,rfl⟩ := h
    have k := c a 6
    rw [show D.rot^[6] a = a from D.turn _] at k
    exact k.symm
  | one => exact Commute.one_right _
  | mul _ _ _ _ h k => exact h.mul_right k
  | inv _ _ h => exact h.inv_right

theorem slide (x : List S) : A.val x * A.top = A.top * A.val (x.map D.rot) := by
  induction x with
  | nil => simp
  | cons a x ih => rw [List.map_cons,A.cons,A.cons,mul_assoc,ih,← mul_assoc,A.turn,mul_assoc]

theorem slide_many (x : List S) (m : ℕ) : ∃ t, A.val x * A.top ^ m = A.top ^ m * A.val t := by
  induction m with
  | zero => exact ⟨x,by simp⟩
  | succ m ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨t.map D.rot,by rw [pow_succ,← mul_assoc,h,mul_assoc,A.slide,← mul_assoc]⟩

def Bound (a : G) := ∃ (n : ℕ), ∃ x, A.top^n * a = A.val x

theorem Bound.mul {A : Model D G} {a b : G} (ha : A.Bound a) (hb : A.Bound b) : A.Bound (a*b) := by
  obtain ⟨n,x,h⟩ := ha; obtain ⟨m,y,k⟩ := hb
  obtain ⟨t,e⟩ := A.slide_many x (5*m)
  have c : Commute (A.top^(6*m)) (A.val x) := by rw [pow_mul]; exact (A.scalar _).pow_left _
  refine ⟨6*m+n,List.replicate (5*m) D.full ++ t ++ y,?_⟩
  rw [A.app,A.app,show A.val (List.replicate (5*m) D.full) = A.top^(5*m) by simp [val,top],← k,
    pow_add,mul_assoc,← mul_assoc _ a,h,← mul_assoc,c.eq,show 6*m = 5*m+m by omega,pow_add,
    ← mul_assoc (A.val x),e,mul_assoc]

theorem bound (a : G) : A.Bound a := by
  have h : a ∈ Subgroup.closure (Set.range A.g) := by rw [A.generate]; trivial
  suffices g : A.Bound a ∧ A.Bound a⁻¹ from g.1
  induction h using Subgroup.closure_induction with
  | mem _ f =>
    obtain ⟨i,rfl⟩ := f
    refine ⟨⟨0,[i],by simp⟩,⟨6,[D.c i D.full]++ List.replicate 5 D.full,?_⟩⟩
    rw [(A.scalar _).inv_right.eq,A.app,A.single,show A.val (List.replicate 5 D.full) = A.top^5 by simp [val,top, pow_succ'],
      show A.top^6 = A.top * A.top^5 from pow_succ' _ 5,← mul_assoc]
    conv => lhs; arg 1; arg 2; rw [← A.finish i]
    rw [inv_mul_cancel_left]
  | one => simpa using And.intro (show A.Bound 1 from ⟨0,[],by simp⟩) (show A.Bound 1 from ⟨0,[],by simp⟩)
  | mul _ _ _ _ u v => exact ⟨u.1.mul v.1,by rw [mul_inv_rev]; exact v.2.mul u.2⟩
  | inv _ _ u => rw [inv_inv]; exact u.symm

end Model
end Kourovka21128

end

/-! ## Cone -/

section

/-!
Discrete separation argument for full rank flats. Work with commuting
shifts written additively. The cone consists of those shifts sending a
fixed vertex upwards. The five-step property comes from a meet chain in
a lattice interval of grade four.
-/

namespace Kourovka21128

structure ShiftCone (L : Type) [AddCommGroup L] where
  pos : L → Prop
  d : L
  zero : pos 0
  add : ∀ {x y}, pos x → pos y → pos (x+y)
  up : pos d
  down : ¬pos (-d)
  unit : ∀ x, ∃ n : ℤ, pos (x - n • d)
  root : ∀ {x} {n : ℤ}, 0 < n → pos (n • x) → pos x
  five : ∀ {x}, pos ((5:ℤ) • x + d) → pos x

namespace ShiftCone
variable {L : Type} [AddCommGroup L] (C : ShiftCone L)

theorem times {x : L} (hx : C.pos x) {n : ℤ} (hn : 0 ≤ n) : C.pos (n • x) := by
  lift n to ℕ using hn
  induction n with
  | zero => simpa using C.zero
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    exact C.add ih hx

theorem upn {n : ℤ} (hn : 0 ≤ n) : C.pos (n • C.d) := C.times C.up hn

theorem along {x : L} {a b : ℤ} (h : C.pos (x-a • C.d)) (e : b ≤ a) :
    C.pos (x-b • C.d) := by
  have hh := C.add h (C.upn (sub_nonneg.mpr e))
  rwa [sub_smul, sub_add_sub_cancel] at hh

/-- A strengthening of a rational lower bound, using the five-step test. -/
theorem improve {x : L} {n m : ℤ} (h : C.pos (n • x - m • C.d))
    (q p : ℤ) (hn : 0 < n) (hq : 0 < q) (he : 5*n*p ≤ 5*m*q+n) :
    C.pos (q • x - p • C.d) := by
  apply C.five
  apply C.root hn
  have h₁ := C.times h (show 0 ≤ 5*q by omega)
  have h₂ := C.upn (show 0 ≤ 5*m*q+n-5*n*p by omega)
  convert C.add h₁ h₂ using 1
  module

/-- Every twelfth-step cut is either on the boundary or can be raised. -/
theorem bump (x : L) (m : ℤ)
    (h : C.pos ((4:ℤ) • ((12:ℤ) • x - m • C.d) - C.d)) :
    C.pos ((12:ℤ) • x - (m+1) • C.d) := by
  let y := x - (m/12) • C.d
  let r := m%12
  have er : m = 12*(m/12) + r := by unfold r; omega
  have e : (12:ℤ) • x - m • C.d = (12:ℤ) • y - r • C.d := by
    unfold y
    conv => lhs; arg 2; arg 1; rw [er]
    module
  have h' : C.pos ((48:ℤ) • y - (4*r+1) • C.d) := by
    rw [e] at h
    convert h using 1
    module
  rw [add_smul, one_smul, ← sub_sub, e, sub_sub, ← show (r+1) • C.d = r • C.d + C.d from by rw [add_smul, one_smul]]
  have hr : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr' : r < 12 := Int.emod_lt_of_pos _ (by decide)
  interval_cases r
  ·
    have u0 := C.improve h' 39 1 (by decide) (by decide) (by decide)
    have u1 := C.improve u0 32 1 (by decide) (by decide) (by decide)
    have u2 := C.improve u1 26 1 (by decide) (by decide) (by decide)
    have u3 := C.improve u2 21 1 (by decide) (by decide) (by decide)
    have u4 := C.improve u3 17 1 (by decide) (by decide) (by decide)
    have u5 := C.improve u4 14 1 (by decide) (by decide) (by decide)
    exact C.improve u5 12 1 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 8 1 (by decide) (by decide) (by decide)
    have u1 := C.improve u0 7 1 (by decide) (by decide) (by decide)
    have u2 := C.improve u1 6 1 (by decide) (by decide) (by decide)
    exact C.improve u2 12 2 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 5 1 (by decide) (by decide) (by decide)
    have u1 := C.improve u0 4 1 (by decide) (by decide) (by decide)
    exact C.improve u1 12 3 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 3 1 (by decide) (by decide) (by decide)
    exact C.improve u0 12 4 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 8 3 (by decide) (by decide) (by decide)
    have u1 := C.improve u0 5 2 (by decide) (by decide) (by decide)
    have u2 := C.improve u1 2 1 (by decide) (by decide) (by decide)
    exact C.improve u2 12 5 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 2 1 (by decide) (by decide) (by decide)
    exact C.improve u0 12 6 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 15 8 (by decide) (by decide) (by decide)
    have u1 := C.improve u0 9 5 (by decide) (by decide) (by decide)
    have u2 := C.improve u1 7 4 (by decide) (by decide) (by decide)
    have u3 := C.improve u2 5 3 (by decide) (by decide) (by decide)
    exact C.improve u3 12 7 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 3 2 (by decide) (by decide) (by decide)
    exact C.improve u0 12 8 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 7 5 (by decide) (by decide) (by decide)
    have u1 := C.improve u0 4 3 (by decide) (by decide) (by decide)
    exact C.improve u1 12 9 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 5 4 (by decide) (by decide) (by decide)
    have u1 := C.improve u0 1 1 (by decide) (by decide) (by decide)
    exact C.improve u1 12 10 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 1 1 (by decide) (by decide) (by decide)
    exact C.improve u0 12 11 (by decide) (by decide) (by decide)
  ·
    have u0 := C.improve h' 1 1 (by decide) (by decide) (by decide)
    exact C.improve u0 12 12 (by decide) (by decide) (by decide)

def small (x : L) : Prop := C.pos x ∧ ∀ n : ℤ, 0 ≤ n → ¬C.pos (n • x - C.d)

theorem compactCut {x : L} (h : C.pos x) (e : ¬C.pos ((4:ℤ) • x - C.d)) :
    C.small x := by
  refine ⟨h, ?_⟩
  intro n hn
  lift n to ℕ using hn
  induction n with
  | zero =>
    simpa using C.down
  | succ n ih =>
    intro u
    by_cases b : n < 4
    · apply e
      have a := C.add u (C.times h (show (0 : ℤ) ≤ 4-↑(n+1) by omega))
      convert a using 1
      module
    apply ih
    apply C.five
    have a := C.add (C.times u (show (0 : ℤ) ≤ 4 by decide))
      (C.times h (show (0:ℤ) ≤ n-4 by omega))
    convert a using 1
    push_cast
    module

theorem zeroSmall : C.small 0 := by
  exact ⟨C.zero, fun _ _ => by simpa using C.down⟩

theorem smaller {x y : L} (hx : C.pos x) (hy : C.small y) (e : C.pos (y-x)) :
    C.small x := by
  refine ⟨hx, fun n hn he => hy.2 n hn ?_⟩
  convert C.add he (C.times e hn) using 1
  module

theorem smallScale {x : L} (hx : C.small x) {n : ℤ} (hn : 0 ≤ n) : C.small (n • x) := by
  refine ⟨C.times hx.1 hn, ?_⟩
  intro m hm
  rw [← mul_smul]; exact hx.2 _ (mul_nonneg hm hn)

structure Face (s : Set L) : Prop where
  zero : (0 : L) ∈ s
  add : ∀ {x y}, x ∈ s → y ∈ s → x+y ∈ s
  bd : ∀ {x}, x ∈ s → C.small x

def Facet := {s : Set L // Maximal C.Face s}

variable {C}

theorem Face.times {s : Set L} (f : C.Face s) {x : L} (hx : x ∈ s) {n : ℤ} (hn : 0 ≤ n) :
    n • x ∈ s := by
  lift n to ℕ using hn
  induction n with
  | zero => simpa using f.zero
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact f.add ih hx

theorem inFacet {x : L} (hx : C.small x) : ∃ F : C.Facet, x ∈ F.val := by
  let s : Set L := {y | ∃ n : ℤ, 0 ≤ n ∧ y = n • x}
  have f : C.Face s := by
    refine ⟨⟨0, le_rfl, (zero_smul ℤ x).symm⟩, ?_, ?_⟩
    · rintro _ _ ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩
      exact ⟨n+m, add_nonneg hn hm, (add_smul ..).symm⟩
    · rintro _ ⟨n, hn, rfl⟩; exact C.smallScale hx hn
  have z (c : Set (Set L)) (hc : c ⊆ {s | C.Face s}) (hi : IsChain (· ⊆ ·) c)
      (ne : c.Nonempty) : ∃ t ∈ {s | C.Face s}, ∀ u ∈ c, u ⊆ t := by
    obtain ⟨a, ha⟩ := ne
    have face {b} (h : b ∈ c) : C.Face b := hc h
    refine ⟨⋃₀ c, ⟨Set.mem_sUnion.mpr ⟨a, ha, (face ha).zero⟩, ?_, ?_⟩,
      fun u hu => Set.subset_sUnion_of_mem hu⟩
    · rintro y w ⟨b, hb, hy⟩ ⟨d, hd, hw⟩
      rcases hi.total hb hd with e|e
      · exact ⟨d, hd, (face hd).add (e hy) hw⟩
      · exact ⟨b, hb, (face hb).add hy (e hw)⟩
    · rintro y ⟨b, hb, hy⟩; exact (face hb).bd hy
  obtain ⟨m, sm, h⟩ := zorn_subset_nonempty _ z s f
  exact ⟨⟨m,h⟩, sm ⟨1, by decide, (one_smul ℤ x).symm⟩⟩

namespace Facet
variable (F : C.Facet)

theorem face : C.Face F.val := F.property.prop

theorem mem_of_small {x : L} (hx : C.pos x) (h : ∀ y ∈ F.val, C.small (x+y)) : x ∈ F.val := by
  let s : Set L := {z | ∃ y ∈ F.val, ∃ n : ℤ, 0 ≤ n ∧ z = y+n • x}
  have sub : F.val ⊆ s := fun y hy => ⟨y, hy, 0, le_rfl, by simp⟩
  have f : C.Face s := by
    refine ⟨sub F.face.zero, ?_, ?_⟩
    · rintro _ _ ⟨y, hy, n, hn, rfl⟩ ⟨z, hz, m, hm, rfl⟩
      exact ⟨y+z, F.face.add hy hz, n+m, add_nonneg hn hm, by rw [add_smul]; abel⟩
    · rintro _ ⟨y, hy, n, hn, rfl⟩
      have py := (F.face.bd hy).1
      apply C.smaller (C.add py (C.times hx hn)) (C.smallScale (h y hy) (show 0 ≤ n+1 by omega))
      convert C.add hx (C.times py hn) using 1
      module
  exact F.property.le_of_ge f sub ⟨0, F.face.zero, 1, by decide, by simp⟩

/-- The integral coordinate at a maximal face. -/
def IsCoord (x : L) (m : ℤ) : Prop :=
  ∃ y ∈ F.val, (12:ℤ) • x - m • C.d + y ∈ F.val

theorem upper {x y : L} {m : ℤ} (hy : y ∈ F.val) (h : C.pos ((12:ℤ) • x - m • C.d + y))
    {n : ℤ} (hn : F.IsCoord x n) : m ≤ n := by
  obtain ⟨z,hz,he⟩ := hn
  by_contra! ne
  apply (F.face.bd (F.face.add he hy)).2 1 (by decide)
  have pz := (F.face.bd hz).1
  convert C.add (C.add h pz) (C.upn (show 0 ≤ m-n-1 by omega)) using 1
  module

end Facet

/-- Find the highest integral cut modulo a (possibly non-maximal) face. -/
theorem Face.cut {s : Set L} (h : C.Face s) (x : L) :
    ∃ (m : ℤ) (y : L), y ∈ s ∧ C.pos ((12:ℤ) • x - m • C.d + y) ∧
      ∀ z ∈ s, C.small ((12:ℤ) • x - m • C.d + y + z) := by
  let P := fun m : ℤ => ∃ y ∈ s, C.pos ((12:ℤ) • x - m • C.d + (12:ℤ) • y)
  have hbd : ∃ b, ∀ m, P m → m ≤ b := by
    obtain ⟨n, hn⟩ := C.unit (-((12:ℤ) • x))
    refine ⟨-n, ?_⟩
    rintro m ⟨y,hy,hm⟩
    by_contra! hne
    apply (h.bd hy).2 12 (by decide)
    convert C.add (C.add hn hm) (C.upn (show 0 ≤ m+n-1 by omega)) using 1
    module
  obtain ⟨n,hn⟩ := C.unit ((12:ℤ) • x)
  have hP : P n := ⟨0, h.zero, by simpa using hn⟩
  obtain ⟨m,⟨y,hy,hm⟩,maxi⟩ := Int.exists_greatest_of_bdd hbd ⟨n,hP⟩
  refine ⟨m, (12:ℤ) • y, h.times hy (by decide), hm, ?_⟩
  intro z hz
  have pz := (h.bd hz).1
  apply C.compactCut (C.add hm pz)
  intro e
  have hb : C.pos ((4:ℤ) • ((12:ℤ) • (x+(y+z)) - m • C.d) - C.d) := by
    convert C.add e (C.times pz (show (0:ℤ) ≤ 44 by decide)) using 1
    module
  apply absurd (maxi (m+1) ⟨y+z, h.add hy hz, ?_⟩) (by omega)
  convert C.bump _ _ hb using 1
  module

namespace Facet
variable (F : C.Facet)

theorem exists_coord (x : L) : ∃ m, F.IsCoord x m := by
  obtain ⟨m,y,hy,h,he⟩ := F.face.cut x
  exact ⟨m,y,hy,F.mem_of_small h he⟩

noncomputable def get (x : L) := (F.exists_coord x).choose

theorem get_spec (x : L) : F.IsCoord x (F.get x) := (F.exists_coord x).choose_spec

theorem get_eq {x : L} {m : ℤ} (h : F.IsCoord x m) : F.get x = m := by
  have h' := F.get_spec x
  obtain ⟨u,hu,pu⟩ := h'
  obtain ⟨v,hv,pv⟩ := h
  exact le_antisymm (F.upper hu (F.face.bd pu).1 ⟨v,hv,pv⟩)
    (F.upper hv (F.face.bd pv).1 ⟨u,hu,pu⟩)

noncomputable def coord : L →+ ℤ where
  toFun := F.get
  map_zero' := F.get_eq ⟨0,F.face.zero,by simpa using F.face.zero⟩
  map_add' x y := by
    obtain ⟨u,hu,pu⟩ := F.get_spec x
    obtain ⟨v,hv,pv⟩ := F.get_spec y
    apply F.get_eq
    refine ⟨u+v, F.face.add hu hv, ?_⟩
    convert F.face.add pu pv using 1
    module

theorem coord_d : F.coord C.d = 12 :=
  F.get_eq ⟨0,F.face.zero,by simpa using F.face.zero⟩

theorem coord_nonneg {x : L} (h : C.pos x) : 0 ≤ F.coord x :=
  F.upper F.face.zero (by simpa using C.times h (show (0:ℤ) ≤ 12 by decide)) (F.get_spec x)

theorem coord_zero {x : L} (h : x ∈ F.val) : F.coord x = 0 :=
  F.get_eq ⟨0,F.face.zero,by simpa using F.face.times h (show (0:ℤ) ≤ 12 by decide)⟩

theorem mem_of_zero {x : L} (h : C.pos x) (z : F.coord x = 0) : x ∈ F.val := by
  have hz := F.get_spec x
  change F.get x = 0 at z
  rw [z] at hz
  obtain ⟨y,hy,he⟩ := hz
  apply F.mem_of_small h
  intro w hw
  apply C.smaller (C.add h (F.face.bd hw).1) (F.face.bd (F.face.add he hw))
  convert C.add (C.times h (show (0:ℤ) ≤ 11 by decide)) (F.face.bd hy).1 using 1
  module

theorem distinct {H : C.Facet} (e : F ≠ H) :
    ∃ x ∈ F.val, 0 < H.coord x := by
  by_contra! hn
  apply e; apply Subtype.ext; apply F.property.eq_of_le H.face
  intro x hx
  have p := (F.face.bd hx).1
  exact H.mem_of_zero p (le_antisymm (hn x hx) (H.coord_nonneg p))

end Facet

variable (C)
theorem separate (x : L) : ∃ F : C.Facet,
    C.pos ((12:ℤ) • x - F.coord x • C.d) := by
  have h : C.Face {0} := by
    refine ⟨rfl, ?_, ?_⟩
    · intro y z hy hz; rw [Set.mem_singleton_iff.mp hy, Set.mem_singleton_iff.mp hz, add_zero]; rfl
    · intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact C.zeroSmall
  obtain ⟨m,y,hy,hx,hb⟩ := h.cut x
  obtain rfl := Set.mem_singleton_iff.mp hy
  have bd := hb 0 rfl
  simp only [add_zero] at bd hx
  obtain ⟨F,hF⟩ := inFacet bd
  have he : F.coord x = m := F.get_eq ⟨0,F.face.zero,by rwa [add_zero]⟩
  exact ⟨F,he.symm ▸ hx⟩

theorem pos_iff {x : L} : C.pos x ↔ ∀ F : C.Facet, 0 ≤ F.coord x := by
  refine ⟨fun h F => F.coord_nonneg h, fun he => ?_⟩
  obtain ⟨F,hF⟩ := C.separate x
  apply C.root (show (0:ℤ) < 12 by decide)
  simpa using C.add hF (C.upn (he F))

end ShiftCone
end Kourovka21128

end

/-! ## LatticeWidth -/

section

namespace Kourovka21128
namespace ShiftCone

variable {L : Type} [AddCommGroup L] {C : ShiftCone L}

theorem Facet.apart {F H : C.Facet} (e : F ≠ H) :
    ∃ x ∈ F.val, ∃ y ∈ H.val, C.pos (x+y-C.d) := by
  obtain ⟨x,hx,p⟩ := F.distinct e
  have h : ¬ ∀ y ∈ H.val, C.small (x+y) := fun f =>
    p.ne' (H.coord_zero (H.mem_of_small (F.face.bd hx).1 f))
  push Not at h
  obtain ⟨y,hy,u⟩ := h
  have hm : C.pos ((4:ℤ) • (x+y) - C.d) := by
    by_contra a
    exact u (C.compactCut (C.add (F.face.bd hx).1 (H.face.bd hy).1) a)
  rw [smul_add] at hm
  exact ⟨_, F.face.times hx (show (0:ℤ) ≤ 4 by decide), _, H.face.times hy (by decide), hm⟩

theorem Face.sum {s : Set L} (f : C.Face s) {ι : Type} (t : Finset ι) (v : ι → L)
    (h : ∀ i, v i ∈ s) : ∑ i ∈ t, v i ∈ s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using f.zero
  | insert i t hi ih => rw [Finset.sum_insert hi]; exact f.add (h i) ih

theorem Facet.witnesses {ι : Type} [Fintype ι] (F : ι ↪ C.Facet) :
    ∃ v : ι → L, (∀ i, v i ∈ (F i).val) ∧ ∀ i j, i ≠ j → C.pos (v i+v j-C.d) := by
  classical
  have pair (i j : ι) : ∃ x y, x ∈ (F i).val ∧ y ∈ (F j).val ∧
      (i ≠ j → C.pos (x+y-C.d)) := by
    by_cases e : i = j
    · exact ⟨0,0,(F i).face.zero,(F j).face.zero,fun h => (h e).elim⟩
    obtain ⟨x,hx,y,hy,h⟩ := Facet.apart (F.injective.ne e)
    exact ⟨x,y,hx,hy,fun _ => h⟩
  choose a b ha hb p using pair
  let v (i : ι) := (∑ j, a i j) + (∑ j, b j i)
  have aS (i : ι) (s : Finset ι) := (F i).face.sum s (a i) (ha i)
  have bS (i : ι) (s : Finset ι) := (F i).face.sum s (fun j => b j i) (fun j => hb j i)
  refine ⟨v, fun i => (F i).face.add (aS i _) (bS i _), ?_⟩
  intro i j hne
  have q := C.add (p i j hne) (C.add
    ((F i).face.bd ((F i).face.add (aS i (Finset.univ.erase j)) (bS i Finset.univ))).1
    ((F j).face.bd ((F j).face.add (aS j Finset.univ) (bS j (Finset.univ.erase i)))).1)
  unfold v
  rw [← Finset.sum_erase_add Finset.univ (a i) (Finset.mem_univ j),
      ← Finset.sum_erase_add Finset.univ (fun t => b t j) (Finset.mem_univ i)]
  convert q using 1
  abel

end ShiftCone

variable {V : Type} [Lattice V]

/-- Height four and cofinality are the global assumptions on the ordered
space. No metric or geometric realization of it is used. -/
structure Room (V : Type) [Lattice V] where
  ht : V → ℤ
  strict : StrictMono ht
  shift : ℤ → V ≃o V
  zero : ∀ v, shift 0 v = v
  add : ∀ n m v, shift (n+m) v = shift n (shift m v)
  inc : ∀ v, v ≤ shift 1 v
  cofinal : ∀ u v, ∃ n, u ≤ shift n v
  grade : ∀ n v, ht (shift n v) = ht v + 4*n

namespace Room

variable (R : Room V)

theorem sh_le {i j : ℤ} (e : i ≤ j) (x : V) : R.shift i x ≤ R.shift j x := by
  obtain ⟨m, rfl⟩ := Int.le.dest e
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, R.add _ 1]
    exact (ih (by omega)).trans ((R.shift _).monotone (R.inc _))

theorem sh_move {n : ℤ} {x y : V} : R.shift n x ≤ y ↔ x ≤ R.shift (-n) y := by
  rw [← (R.shift n).le_iff_le (x := x), ← R.add, add_neg_cancel, R.zero]

theorem sh_back {n : ℤ} {x y : V} : x ≤ R.shift n y ↔ R.shift (-n) x ≤ y := by
  rw [R.sh_move, neg_neg]

theorem width {ι : Type} [Fintype ι] (x : V) (u w : ι → V) (hi : ∀ i, u i ≤ x)
    (lo : ∀ i, R.shift (-1) x ≤ w i) (ne : ∀ i, ¬u i ≤ w i)
    (ok : ∀ i j, i ≠ j → u i ≤ w j) : Fintype.card ι ≤ 4 := by
  classical
  have bounds (s : Finset ι) : ∃ y, y ≤ x ∧ (∀ j ∉ s, y ≤ w j) ∧
      R.ht x - 4 + s.card ≤ R.ht y := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨R.shift (-1) x, ?_, fun j _ => lo j, ?_⟩
      · simpa only [R.zero] using R.sh_le (show (-1:ℤ) ≤ 0 by decide) x
      · rw [R.grade]; simp
    | insert i s h ih =>
      obtain ⟨y,hx,hy,ht⟩ := ih
      refine ⟨y ⊔ u i, sup_le hx (hi i), ?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_insert, not_or] at hj
        exact sup_le (hy j hj.2) (ok _ _ (Ne.symm hj.1))
      have hlt := R.strict (show y < y ⊔ u i from
        lt_of_le_not_ge le_sup_left (fun h' => ne i (le_sup_right.trans (h'.trans (hy i h)))))
      rw [Finset.card_insert_of_notMem h]; omega
  obtain ⟨y,h,_,ht⟩ := bounds Finset.univ
  rw [Finset.card_univ] at ht
  have := R.strict.monotone h
  omega
end Room
end Kourovka21128

end

/-! ## Travel -/

section

namespace Kourovka21128

/-- A commuting family of shifts, including the diagonal. -/
structure Travel {V : Type} [Lattice V] (R : Room V) (L : Type) [AddCommGroup L] where
  mov : L → V ≃o V
  diag : L
  zero : ∀ v, mov 0 v = v
  add : ∀ x y v, mov (x+y) v = mov x (mov y v)
  along : ∀ (n : ℤ), mov (n • diag) = R.shift n

namespace Travel
variable {V L : Type} [Lattice V] [AddCommGroup L] {R : Room V} (A : Travel R L)

theorem diag_eq : A.mov A.diag = R.shift 1 := by simpa using A.along 1

theorem swap (x y : L) (v : V) : A.mov x (A.mov y v) = A.mov y (A.mov x v) := by
  rw [← A.add, add_comm, A.add]

theorem commute (x : L) (n : ℤ) (v : V) : A.mov x (R.shift n v) = R.shift n (A.mov x v) := by
  rw [← A.along, A.swap]

theorem diff {x y : L} {v : V} : A.mov x v ≤ A.mov y v ↔ v ≤ A.mov (y-x) v := by
  rw [← (A.mov x).le_iff_le (x := v), ← A.add, add_sub_cancel]

theorem act_back {x : L} {v w : V} : A.mov x v ≤ w ↔ v ≤ A.mov (-x) w := by
  rw [← (A.mov x).le_iff_le (x := v), ← A.add, add_neg_cancel, A.zero]

def good (x : L) : Prop := ∃ v, v ≤ A.mov x v

/-- Starting with a witness for one shift, impose a second while
retaining all the previous inequalities. -/
theorem extend (x : L) (h : A.good x) (v : V) :
    ∃ w, w ≤ A.mov x w ∧ ∀ y, v ≤ A.mov y v → w ≤ A.mov y w := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨n,hn⟩ := R.cofinal u v
  have l : R.shift (-n) u ≤ v := R.sh_back.mp hn
  let b := R.shift (-n) u
  have hb : b ≤ A.mov x b := by unfold b; rw [A.commute]; exact (R.shift _).monotone hu
  let S := fun w => b ≤ w ∧ ∀ y, v ≤ A.mov y v → w ≤ A.mov y w
  obtain ⟨_, ⟨w,⟨hw,he⟩,rfl⟩,hm⟩ := Int.exists_greatest_of_bdd
    (P := fun i => ∃ w, S w ∧ -R.ht w = i)
    ⟨-R.ht b, fun _ ⟨w,h,e⟩ => e ▸ neg_le_neg (R.strict.monotone h.1)⟩
    ⟨_, v, ⟨l,fun _ e => e⟩, rfl⟩
  refine ⟨w, ?_, he⟩
  have f : S (w ⊓ A.mov x w) := by
    refine ⟨le_inf hw (hb.trans ((A.mov x).monotone hw)), fun y h => ?_⟩
    rw [map_inf, A.swap y]
    exact inf_le_inf (he y h) ((A.mov x).monotone (he y h))
  have g := hm _ ⟨_, f, rfl⟩
  by_contra e
  have := R.strict (show w ⊓ A.mov x w < w from
    lt_of_le_not_ge inf_le_left fun a => e (a.trans inf_le_right))
  omega

variable [Nonempty V]

theorem together (s : Finset L) (h : ∀ x ∈ s, A.good x) :
    ∃ v, ∀ x ∈ s, v ≤ A.mov x v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary V, by simp⟩
  | insert x s hx ih =>
    obtain ⟨v,hv⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    obtain ⟨w,hw,f⟩ := A.extend x (h x (Finset.mem_insert_self ..)) v
    exact ⟨w,fun y hy => (Finset.mem_insert.mp hy).elim
      (fun e => e.symm ▸ hw) (fun e => f y (hv _ e))⟩

omit [Nonempty V] in
theorem good_add {x y : L} (hx : A.good x) (hy : A.good y) : A.good (x+y) := by
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw,e⟩ := A.extend x hx v
  exact ⟨w,by rw [A.add]; exact hw.trans ((A.mov x).monotone (e y hv))⟩

theorem good_zero : A.good 0 := ⟨Classical.arbitrary V, by rw [A.zero]⟩

theorem good_times {x : L} (hx : A.good x) {n : ℤ} (hn : 0 ≤ n) : A.good (n • x) := by
  lift n to ℕ using hn
  induction n with
  | zero => simpa using A.good_zero
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact A.good_add ih hx

omit [Nonempty V] in
theorem meet_finite (x : L) (v : V) (k : ℕ) :
    ∃ w, ∀ z, z ≤ w ↔ ∀ i : ℕ, i ≤ k → z ≤ A.mov (i • x) v := by
  induction k with
  | zero => exact ⟨v,by simp [A.zero]⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w ⊓ A.mov (k.succ • x) v, fun z => ?_⟩
    rw [le_inf_iff, hw]
    exact ⟨fun ⟨h,e⟩ i hi => (Nat.eq_or_lt_of_le hi).elim (fun u => u.symm ▸ e)
      (fun u => h i (by omega)), fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩⟩

omit [Nonempty V] in
theorem good_root {x : L} {n : ℤ} (hn : 0 < n) (e : A.good (n • x)) : A.good x := by
  lift n to ℕ using hn.le
  rw [natCast_zsmul] at e
  obtain ⟨v,hv⟩ := e
  obtain ⟨w,hw⟩ := A.meet_finite x v (n-1)
  have h := (hw w).mp le_rfl
  have hwv := h 0 (Nat.zero_le _)
  rw [zero_smul, A.zero] at hwv
  refine ⟨w, ?_⟩
  rw [← (A.mov x).symm.le_iff_le, OrderIso.symm_apply_apply, hw]
  intro i hi
  rw [OrderIso.symm_apply_le, ← A.add, add_comm, ← succ_nsmul]
  rcases show i+1 = n ∨ i+1 ≤ n-1 by omega with he|he
  · rw [he]; exact hwv.trans hv
  · exact h _ he

/-- Five successive translates above the preceding diagonal force one
nonnegative displacement: otherwise their successive meets drop five
grades inside an interval of grade four. -/
theorem five {x : L} (he : A.good ((5:ℤ) • x + A.diag)) : A.good x := by
  classical
  let t : ℕ → L := fun i => (i:ℤ) • x + A.diag
  have u (i : ℕ) (hi : i < 6) : A.good (t i) := by
    have g : A.good A.diag := ⟨Classical.arbitrary V, by rw [A.diag_eq]; exact R.inc _⟩
    apply A.good_root (show (0:ℤ) < 5 by decide)
    convert A.good_add (A.good_times he (Int.natCast_nonneg i))
      (A.good_times g (show (0:ℤ) ≤ 5-i by omega)) using 1
    unfold t
    module
  obtain ⟨v,hv⟩ := A.together ((Finset.range 6).image t) (by
    intro w hw
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hw
    exact u i (Finset.mem_range.mp h))
  by_contra bad
  choose w hw using A.meet_finite x v
  have ht (i : ℕ) : R.ht (w i) ≤ R.ht v - i := by
    induction i with
    | zero =>
      have e := (hw 0 (w 0)).mp le_rfl 0 le_rfl
      rw [zero_smul, A.zero] at e
      simpa using R.strict.monotone e
    | succ i ih =>
      have f := (hw (i+1) (w (i+1))).mp le_rfl
      have e : w (i+1) ≤ w i := (hw _ _).mpr fun j hj => f j (by omega)
      have p : w (i+1) ≤ A.mov x (w i) := by
        rw [← (A.mov x).symm.le_iff_le, OrderIso.symm_apply_apply, hw]
        intro j hj
        rw [OrderIso.symm_apply_le, ← A.add, add_comm x, ← succ_nsmul]
        exact f _ (by omega)
      have := R.strict (lt_of_le_not_ge e fun l => bad ⟨_,l.trans p⟩)
      omega
  have l : R.shift (-1) v ≤ w 5 := by
    rw [hw]
    intro i hi
    have e := hv (t i) (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
    unfold t at e
    rw [add_comm, A.add, A.diag_eq, natCast_zsmul] at e
    exact R.sh_back.mp e
  have h := R.strict.monotone l
  rw [R.grade] at h
  have := ht 5
  omega


def cone : ShiftCone L where
  pos := A.good
  d := A.diag
  zero := A.good_zero
  add := A.good_add
  up := ⟨Classical.arbitrary V, by rw [A.diag_eq]; exact R.inc _⟩
  down := by
    rintro ⟨v,hv⟩
    rw [← A.act_back, A.diag_eq] at hv
    have := R.strict.monotone hv
    rw [R.grade] at this; omega
  unit x := by
    let v := Classical.arbitrary V
    obtain ⟨n,hn⟩ := R.cofinal v (A.mov x v)
    exact ⟨-n,v,by rw [sub_eq_add_neg, neg_smul, neg_neg, add_comm, A.add, A.along]; exact hn⟩
  root := A.good_root
  five := A.five

/-- Realize the selected positive inequalities at one vertex. -/
theorem realize {ι : Type} [Finite ι] (f g : ι → L)
    (h : ∀ i, A.cone.pos (g i - f i)) : ∃ v, ∀ i, A.mov (f i) v ≤ A.mov (g i) v := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨v,hv⟩ := A.together (Finset.univ.image fun i => g i - f i) (by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact h i)
  exact ⟨v,fun i => A.diff.mpr (hv _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩

theorem bound {ι : Type} [Fintype ι] (F : ι ↪ A.cone.Facet) : Fintype.card ι ≤ 4 := by
  classical
  obtain ⟨a,ha,e⟩ := ShiftCone.Facet.witnesses F
  let s := Finset.univ.image a ∪
    (((Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2)).image
      (fun p => a p.1 + a p.2 - A.diag))
  obtain ⟨v,hv⟩ := A.together s (by
    intro x h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact ((F i).face.bd (ha i)).1
    · obtain ⟨⟨i,j⟩,ij,rfl⟩ := Finset.mem_image.mp h
      exact e _ _ (Finset.mem_filter.mp ij).2)
  have pos (i : ι) : v ≤ A.mov (a i) v :=
    hv _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  apply R.width v (fun i => A.mov (-a i) v) (fun i => A.mov (a i-A.diag) v)
  · intro i; rw [A.act_back, neg_neg]; exact pos i
  · intro i; rw [sub_eq_add_neg, add_comm, A.add, ← neg_one_zsmul A.diag, A.along]
    exact (R.shift _).monotone (pos i)
  · intro i h
    apply ((F i).face.bd (ha i)).2 2 (by decide)
    have k : v ≤ A.mov ((2:ℤ) • a i-A.diag) v := by
      rw [show (2:ℤ) • a i-A.diag = a i - A.diag - -a i by module]; exact A.diff.mp h
    exact ⟨v,k⟩
  · intro i j h
    rw [A.diff, sub_neg_eq_add, show a j-A.diag+a i = a i+a j-A.diag by abel]
    exact hv _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))

theorem facets_finite : Finite A.cone.Facet := by
  by_contra! h
  have e : Fin 5 ↪ A.cone.Facet := (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  have := A.bound e; simp at this

end Travel
end Kourovka21128

end

/-! ## Chart -/

section

namespace Kourovka21128

abbrev Vec := Fin 4 → ℤ

/-- Unit vectors, in the shift parameter group or the space of the flat. -/
def axis (i : Fin 4) : Vec := fun j => if i=j then 1 else 0

@[simp] theorem axis_self (i : Fin 4) : axis i i = 1 := by simp [axis]

theorem axis_other {i j : Fin 4} (h : i ≠ j) : axis i j = 0 := by simp [axis,h]

theorem axis_nonneg (i : Fin 4) : (0 : Vec) ≤ axis i := by
  intro j; simp [axis]; split <;> omega

theorem axis_le (i : Fin 4) : axis i ≤ (1 : Vec) := by
  intro j; simp [axis]; split <;> omega

theorem vec_sum (p : Vec) : ∑ i, (p i) • axis i = p := by
  ext j
  simp [Finset.sum_apply, axis]

theorem sum_axis : ∑ i, axis i = (1 : Vec) := by simpa using vec_sum 1

theorem multiple_surject {L M : Type} [AddCommGroup L] [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (f : L →ₗ[ℤ] M) (hf : Function.Injective f)
    (he : Module.finrank ℤ L = Module.finrank ℤ M) :
    ∃ n : ℤ, 0 < n ∧ ∀ y, ∃ x, f x = n • y := by
  let _ := f.range.finiteQuotientOfFreeOfRankEq ((LinearMap.finrank_range_of_inj hf).trans he)
  let _ := Fintype.ofFinite (M ⧸ f.range)
  refine ⟨Fintype.card (M ⧸ f.range), by positivity, fun y => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero f.range).mp
  rw [natCast_zsmul, Submodule.Quotient.mk_smul, card_nsmul_eq_zero]

variable {V L : Type} [Lattice V] [Nonempty V] [AddCommGroup L] {R : Room V}

namespace Travel

variable (A : Travel R L)

def Free : Prop := ∀ x v, A.mov x v = v → x = 0

noncomputable def coords : L →ₗ[ℤ] (A.cone.Facet → ℤ) :=
  LinearMap.pi fun F => F.coord.toIntLinearMap

theorem coords_injective (hf : A.Free) : Function.Injective A.coords := by
  intro x y e
  have g : A.good (x-y) := A.cone.pos_iff.mpr fun i => by
    rw [map_sub, show i.coord x = i.coord y from congrFun e i, sub_self]
  have k : A.good (-(x-y)) := A.cone.pos_iff.mpr fun i => by
    rw [map_neg, map_sub, show i.coord x = i.coord y from congrFun e i, sub_self, neg_zero]
  obtain ⟨v,hv⟩ := k
  obtain ⟨w,hw,he⟩ := A.extend _ g v
  exact sub_eq_zero.mp (hf _ w (le_antisymm (A.act_back.mpr (he _ hv)) hw))

structure Chart where
  f : L →ₗ[ℤ] Vec
  inj : Function.Injective f
  test : ∀ x, A.good x ↔ 0 ≤ f x
  diag : f A.diag = (12:ℤ) • (1 : Vec)
  N : ℤ
  inc : 0 < N
  tr : Vec → L
  periodic : ∀ p, f (tr p) = (12*N) • p

theorem hasChart (hf : A.Free) (hr : Module.finrank ℤ L = 4) : Nonempty A.Chart := by
  let _ := A.facets_finite
  let _ := Fintype.ofFinite A.cone.Facet
  have e : Fintype.card A.cone.Facet = 4 := by
    refine le_antisymm (A.bound (Function.Embedding.refl _)) ?_
    simpa only [hr, Module.finrank_pi] using
      LinearMap.finrank_le_finrank_of_injective (A.coords_injective hf)
  let u := (Fintype.equivFinOfCardEq e).symm
  let f := LinearMap.pi fun i => (u i).coord.toIntLinearMap
  have hinj : Function.Injective f := by
    intro x y h; apply A.coords_injective hf
    ext j; obtain ⟨i,rfl⟩ := u.surjective j; exact congrFun h i
  obtain ⟨n,hn,H⟩ := multiple_surject f hinj (by rw [hr,Module.finrank_pi,Fintype.card_fin])
  choose t ht using H
  refine ⟨f, hinj, ?_, ?_, n, hn, fun p => (12:ℤ) • t p, fun p => ?_⟩
  · intro x
    change A.cone.pos x ↔ _
    rw [A.cone.pos_iff]
    refine ⟨fun h i => h (u i), fun h j => ?_⟩
    obtain ⟨i,rfl⟩ := u.surjective j; exact h i
  · ext i
    change (u i).coord A.cone.d = (12:ℤ) • (1:ℤ)
    rw [ShiftCone.Facet.coord_d]; norm_num
  · rw [map_smul, ht, mul_smul]

end Travel
end Kourovka21128

end

/-! ## Period -/

section

namespace Kourovka21128

variable {V L : Type} [Lattice V] [AddCommGroup L] {R : Room V}

structure Period {V : Type} [Lattice V] (R : Room V) where
  N : ℤ
  inc : 0 < N
  move : Vec → V ≃o V
  zero : ∀ v, move 0 v = v
  add : ∀ p q v, move (p+q) v = move p (move q v)
  diag : move 1 = R.shift N
  sh : ∀ p n v, move p (R.shift n v) = R.shift n (move p v)
  lower : ∀ {n p v}, v ≤ R.shift n (move p v) → ∀ i, 0 ≤ n + N*p i
  height : ∀ p v w, R.ht (move p v) - R.ht v = R.ht (move p w) - R.ht w
  base : ∃ v, ∀ i, v ≤ move (axis i) v

namespace Travel.Chart
variable {A : Travel R L} (C : A.Chart)

theorem tr_add (p q : Vec) : C.tr (p+q) = C.tr p + C.tr q := by
  apply C.inj
  rw [map_add, C.periodic, C.periodic, C.periodic, smul_add]

theorem tr_zero : C.tr 0 = 0 := by
  apply C.inj
  rw [C.periodic, smul_zero, map_zero]

theorem tr_diag (n : ℤ) : C.tr (n • (1 : Vec)) = (C.N*n) • A.diag := by
  apply C.inj
  rw [C.periodic, map_smul, C.diag]
  module

variable [Nonempty V]
def toPeriod (H : ∀ x v w, R.ht (A.mov x v) - R.ht v = R.ht (A.mov x w) - R.ht w) :
    Period R where
  N := C.N
  inc := C.inc
  move p := A.mov (C.tr p)
  zero v := by rw [C.tr_zero, A.zero]
  add p q v := by rw [C.tr_add, A.add]
  diag := by
    have k := C.tr_diag 1
    rw [one_smul, mul_one] at k
    rw [k, A.along]
  sh p := A.commute _
  lower := by
    intro n p v h i
    rw [← A.along, ← A.add] at h
    have e := (C.test _).mp ⟨v,h⟩ i
    rw [map_add, map_smul, C.diag, C.periodic] at e
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul] at e
    linarith
  height p := H _
  base := by
    classical
    obtain ⟨v,h⟩ := A.together (Finset.univ.image fun i => C.tr (axis i)) (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      rw [C.test, C.periodic]
      have := C.inc
      exact smul_nonneg (by positivity) (axis_nonneg i))
    exact ⟨v,fun i => h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
end Travel.Chart

namespace Period
variable (P : Period R)

def act (n : ℤ) (p : Vec) : V ≃o V := (P.move p).trans (R.shift n)

theorem act_def (n : ℤ) (p : Vec) (v : V) : P.act n p v = R.shift n (P.move p v) := rfl

theorem act_add (n m : ℤ) (p q : Vec) (v : V) :
    P.act (n+m) (p+q) v = P.act n p (P.act m q v) := by
  simp only [P.act_def, R.add, P.add, P.sh]

theorem swap (n m : ℤ) (p q : Vec) (v : V) :
    P.act n p (P.act m q v) = P.act m q (P.act n p v) := by
  rw [← P.act_add, add_comm n, add_comm p, P.act_add]

theorem act_zero (v : V) : P.act 0 0 v = v := by rw [P.act_def, P.zero, R.zero]

theorem act_diff {n m : ℤ} {p q : Vec} {v : V} :
    P.act n p v ≤ P.act m q v ↔ v ≤ P.act (m-n) (q-p) v := by
  rw [← (P.act n p).le_iff_le (x := v), ← P.act_add, add_sub_cancel, add_sub_cancel]

theorem alone (k : ℤ) : P.move (k • (1 : Vec)) = R.shift (P.N*k) := by
  ext v
  induction k using Int.induction_on with
  | zero => rw [zero_smul, P.zero, mul_zero, R.zero]
  | succ k ih => rw [add_smul, one_smul, P.add, P.diag, P.sh, ih, mul_add, mul_one,
      add_comm _ P.N, R.add]
  | pred k ih =>
    apply (R.shift P.N).injective
    nth_rw 1 [← P.diag]
    rw [← P.add, sub_smul, one_smul, add_sub_cancel, ih, ← R.add]
    congr 2; ring

def Full (v : V) := ∀ i, v ≤ P.move (axis i) v

theorem sum_move {ι : Type} {x : V} (t : Finset ι) (f : ι → Vec)
    (h : ∀ i, x ≤ P.move (f i) x) : x ≤ P.move (∑ i ∈ t, f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, P.zero]
  | insert i s e ih =>
    rw [Finset.sum_insert e, P.add]
    exact (h i).trans ((P.move _).monotone ih)

theorem zmove {x : V} {p : Vec} (h : x ≤ P.move p x) {k : ℤ} (hk : 0 ≤ k) :
    x ≤ P.move (k • p) x := by
  lift k to ℕ using hk
  induction k with
  | zero => simp [P.zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_smul, one_smul, P.add]
    exact ih.trans ((P.move _).monotone h)

theorem positive {v : V} (h : P.Full v) {p : Vec} (hp : 0 ≤ p) : v ≤ P.move p v := by
  rw [← vec_sum p]
  exact P.sum_move _ _ (fun i => P.zmove (h i) (hp i))

theorem act_pos {v : V} (h : P.Full v) {n : ℤ} {p : Vec} :
    v ≤ P.act n p v ↔ ∀ i, 0 ≤ n + P.N*p i := by
  refine ⟨fun e => P.lower e, fun e => ?_⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have k : 0 ≤ p - p j • (1:Vec) := by
    intro i
    simpa using sub_nonneg.mpr (hj i (Finset.mem_univ _))
  have b := P.positive h k
  have u := (R.shift 0).le_iff_le.mpr b
  have z := u.trans (R.sh_le (e j) _)
  rw [R.zero, R.add, ← P.alone, ← P.add, add_sub_cancel] at z
  exact z

theorem act_le {v : V} (h : P.Full v) {n m : ℤ} {p q : Vec} :
    P.act n p v ≤ P.act m q v ↔ ∀ i, n + P.N*p i ≤ m + P.N*q i := by
  rw [P.act_diff, P.act_pos h]
  simp only [Pi.sub_apply, mul_sub]
  exact ⟨fun e i => by have := e i; omega, fun e i => by have := e i; omega⟩

end Period
end Kourovka21128

end

/-! ## Grid -/

section

namespace Kourovka21128
variable {V : Type} [Lattice V] {R : Room V} {P : Period R}

/-- In a lattice with an integral strict grading, every nonempty bounded
set has a least upper bound. -/
theorem Room.lub (R : Room V) (s : Set V) (a : s.Nonempty) (b : BddAbove s) :
    ∃ w, IsLUB s w := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  obtain ⟨_, ⟨w,hw,rfl⟩,h⟩ := Int.exists_greatest_of_bdd
    (P := fun i => ∃ w ∈ upperBounds s, -R.ht w = i)
    ⟨-R.ht x,fun _ ⟨w,h,e⟩ => e ▸ neg_le_neg (R.strict.monotone (h hx))⟩
    ⟨_,y,hy,rfl⟩
  refine ⟨w,hw,?_⟩
  intro z hz
  have m := h _ ⟨w ⊓ z,fun _ hv => le_inf (hw hv) (hz hv),rfl⟩
  by_contra e
  have := R.strict (show w ⊓ z < w from
    lt_of_le_not_ge inf_le_left fun a => e (a.trans inf_le_right))
  omega

structure Grid {V : Type} [Lattice V] {R : Room V} (P : Period R) where
  F : Vec → V
  order : ∀ {p q}, F p ≤ F q ↔ p ≤ q
  trans : ∀ (p : Vec) (n : ℤ) (a : Vec),
    F (p+n • (1:Vec)+P.N • a) = P.act n a (F p)

namespace Period

variable (P)

def lowers (v : V) (x : Vec) := {y : V | ∃ (n : ℤ) (p : Vec),
    (∀ i, n + P.N*p i ≤ x i) ∧ y = P.act n p v}

theorem step_lo (x : Vec) (i : Fin 4) :
    ∃ p : Vec, p i = 0 ∧ ∀ j, x i + P.N*p j ≤ x j := by
  refine ⟨fun j => (x j-x i) / P.N, by simp, fun j => ?_⟩
  have e := Int.emod_add_mul_ediv (x j - x i) P.N
  have := Int.emod_nonneg (x j - x i) P.inc.ne'
  change x i + P.N*((x j - x i) / P.N) ≤ x j
  omega

theorem step_hi (x : Vec) (i : Fin 4) :
    ∃ p : Vec, p i = 0 ∧ ∀ j, x j ≤ x i + P.N*p j := by
  obtain ⟨p,hp,h⟩ := P.step_lo (-x) i
  exact ⟨-p, by simp [hp], fun j => by simpa [mul_neg] using (show
    x j ≤ x i + P.N*(-p j) from by have a := h j; simp only [Pi.neg_apply] at a; rw [mul_neg]; omega)⟩

variable {P}

theorem Full.grid {v : V} (h : P.Full v) : ∃ B : Grid P, B.F 0 = v := by
  have ex (x : Vec) : ∃ w, IsLUB (P.lowers v x) w := by
    obtain ⟨a,_,e⟩ := P.step_lo x 0
    obtain ⟨b,_,f⟩ := P.step_hi x 0
    refine R.lub _ ⟨_,x 0,a,e,rfl⟩ ⟨P.act (x 0) b v,?_⟩
    rintro _ ⟨n,p,k,rfl⟩
    exact (P.act_le h).mpr fun j => (k j).trans (f j)
  choose F hf using ex
  have t (x : Vec) (n : ℤ) (a : Vec) : F (x+n • (1:Vec)+P.N • a) = P.act n a (F x) := by
    apply le_antisymm
    · apply (hf _).2
      rintro _ ⟨m,p,e,rfl⟩
      rw [← add_sub_cancel n m, ← add_sub_cancel a p, P.act_add]
      apply (P.act n a).monotone
      refine (hf x).1 ⟨m-n,p-a,?_,rfl⟩
      intro i
      have ee := e i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,mul_one] at ee
      rw [Pi.sub_apply, mul_sub]; omega
    · rw [← OrderIso.le_symm_apply]
      apply (hf _).2
      rintro _ ⟨m,p,e,rfl⟩
      rw [OrderIso.le_symm_apply, ← P.act_add]
      refine (hf _).1 ⟨n+m,a+p,?_,rfl⟩
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mul_add]
      have := e i; omega
  have o {x y : Vec} : F x ≤ F y ↔ x ≤ y := by
    constructor
    · intro e i
      obtain ⟨a,ea,ha⟩ := P.step_lo x i
      obtain ⟨b,eb,hb⟩ := P.step_hi y i
      have s : P.act (x i) a v ≤ F x := (hf x).1 ⟨_,_,ha,rfl⟩
      have r : F y ≤ P.act (y i) b v := by
        apply (hf _).2
        rintro _ ⟨m,p,f,rfl⟩
        exact (P.act_le h).mpr fun j => (f j).trans (hb j)
      simpa [ea,eb] using (P.act_le h).mp (s.trans (e.trans r)) i
    · intro e
      apply (hf x).2
      rintro _ ⟨n,p,f,rfl⟩
      exact (hf y).1 ⟨_,_,fun j => (f j).trans (e j),rfl⟩
  refine ⟨⟨F, o, t⟩, show F 0 = v from ?_⟩
  apply le_antisymm
  · apply (hf 0).2
    rintro _ ⟨n,p,f,rfl⟩
    simpa only [P.act_zero] using (P.act_le h (n := n) (p := p) (m := 0) (q := 0)).mpr
      (by simpa using f)
  · exact (hf 0).1 ⟨0,0,by simp,(P.act_zero v).symm⟩
end Period

namespace Grid
variable (B : Grid P)

theorem inj : Function.Injective B.F :=
  fun _ _ e => le_antisymm (B.order.mp e.le) (B.order.mp e.ge)

theorem mono : Monotone B.F := fun _ _ h => B.order.mpr h

theorem strict : StrictMono B.F :=
  fun _ _ h => lt_of_le_not_ge (B.mono h.le) fun e => h.not_ge (B.order.mp e)

theorem diag (p : Vec) (n : ℤ) : B.F (p + n • (1:Vec)) = R.shift n (B.F p) := by
  simpa only [smul_zero,add_zero,P.act_def,P.zero] using B.trans p n 0

theorem period (p a : Vec) : B.F (p + P.N • a) = P.move a (B.F p) := by
  simpa only [zero_smul,add_zero,P.act_def,R.zero] using B.trans p 0 a

theorem full (p : Vec) : P.Full (B.F p) := by
  intro i; rw [← B.period]; exact B.mono (le_add_of_nonneg_right (smul_nonneg P.inc.le (axis_nonneg i)))

theorem gain (p : Vec) (i : Fin 4) : R.ht (B.F p) < R.ht (B.F (p+axis i)) := by
  apply R.strict; apply B.strict
  exact lt_add_of_pos_right _ (lt_of_le_of_ne (axis_nonneg _) (by
    intro h; simpa using congrFun h i))

theorem gain_many (p : Vec) (s : Finset (Fin 4)) :
    R.ht (B.F p) + s.card ≤ R.ht (B.F (p + ∑ i ∈ s, axis i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have := B.gain (p + ∑ j ∈ s, axis j) i
    rw [Finset.sum_insert hi, add_comm (axis i), ← add_assoc, Finset.card_insert_of_notMem hi]
    omega

theorem grade (p : Vec) (i : Fin 4) : R.ht (B.F (p+axis i)) = R.ht (B.F p) + 1 := by
  have g := B.gain_many (p+axis i) (Finset.univ.erase i)
  rw [add_assoc, add_comm (axis i), Finset.sum_erase_add _ _ (Finset.mem_univ i),
      sum_axis, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at g
  have e := B.diag p 1
  rw [one_smul] at e
  rw [e, R.grade] at g
  have := B.gain p i
  omega

end Grid
end Kourovka21128

end

/-! ## Steps -/

section

namespace Kourovka21128
variable {V : Type} [Lattice V] {R : Room V} {P : Period R}

namespace Room
variable (R : Room V)

theorem rigid {u v : V} (h : u ≤ v) (e : R.ht v ≤ R.ht u) : u = v :=
  h.eq_or_lt.resolve_right (fun l => (R.strict l).not_ge e)

theorem unit {x y z : V} (h : x < y) (k : y ≤ z) (e : R.ht z = R.ht x + 1) : y = z := by
  apply R.rigid k; have := R.strict h; omega
end Room

namespace Period
variable (P)

theorem axis_ht (i : Fin 4) (v : V) : R.ht (P.move (axis i) v) = R.ht v + P.N := by
  obtain ⟨x,h⟩ := P.base
  obtain ⟨B,_⟩ := Full.grid (P := P) h
  have e (n : ℕ) : R.ht (B.F ((n:ℤ) • axis i)) = R.ht (B.F 0) + n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, B.grade, ih]; omega
  have m := e P.N.toNat
  rw [Int.toNat_of_nonneg P.inc.le, ← zero_add (P.N • axis i), B.period] at m
  have := P.height (axis i) v (B.F 0)
  omega

/-- Bounds for moving in a singleton block. -/
structure Ready (i : Fin 4) (v : V) : Prop where
  lo : v ≤ P.move (axis i) v
  hi : P.move (axis i) v ≤ R.shift P.N v

/-- A singleton step is given by a lattice expression even when acting on
an arrangement of three blocks rather than all four. -/
def T (i : Fin 4) (v : V) := v ⊔ P.act (1-P.N) (axis i) v
def B (i : Fin 4) (v : V) := v ⊓ P.act (P.N-1) (-axis i) v

theorem Tmono (i : Fin 4) : Monotone (P.T i) :=
  fun _ _ e => sup_le_sup e ((P.act ..).monotone e)

theorem Bmono (i : Fin 4) : Monotone (P.B i) :=
  fun _ _ e => inf_le_inf e ((P.act ..).monotone e)

theorem Tact (i : Fin 4) (n : ℤ) (p : Vec) (x : V) :
    P.T i (P.act n p x) = P.act n p (P.T i x) := by
  unfold T; rw [map_sup, P.swap]

theorem Bact (i : Fin 4) (n : ℤ) (p : Vec) (x : V) :
    P.B i (P.act n p x) = P.act n p (P.B i x) := by
  unfold B; rw [map_inf, P.swap]

theorem Tsh (i : Fin 4) (n : ℤ) (x : V) : P.T i (R.shift n x) = R.shift n (P.T i x) := by
  simpa only [P.act_def,P.zero] using P.Tact i n 0 x

theorem Tmove (i : Fin 4) (p : Vec) (x : V) : P.T i (P.move p x) = P.move p (P.T i x) := by
  simpa only [P.act_def,R.zero] using P.Tact i 0 p x

theorem Bsh (i : Fin 4) (n : ℤ) (x : V) : P.B i (R.shift n x) = R.shift n (P.B i x) := by
  simpa only [P.act_def,P.zero] using P.Bact i n 0 x

theorem Bmove (i : Fin 4) (p : Vec) (x : V) : P.B i (P.move p x) = P.move p (P.B i x) := by
  simpa only [P.act_def,R.zero] using P.Bact i 0 p x

theorem T_lt (i : Fin 4) (v : V) : v < P.T i v := by
  refine lt_of_le_not_ge le_sup_left fun e => ?_
  have g := le_sup_right.trans e
  rw [P.act_def, R.sh_move, ← (P.move (-axis i)).le_iff_le, ← P.add, neg_add_cancel,
      P.zero, P.sh] at g
  have a := P.lower g i
  simp only [Pi.neg_apply,axis_self,mul_neg,mul_one] at a; omega

theorem B_lt (i : Fin 4) (v : V) : P.B i v < v := by
  refine lt_of_le_not_ge inf_le_left fun e => ?_
  have a := P.lower (n := P.N-1) (p := -axis i) (e.trans inf_le_right) i
  simp only [Pi.neg_apply,axis_self,mul_neg,mul_one] at a; omega

theorem adj {i : Fin 4} {v w : V} : P.T i v ≤ w ↔ v ≤ P.B i w := by
  unfold T B
  rw [sup_le_iff, le_inf_iff, ← (P.act (1-P.N) (axis i)).le_iff_le (x := v)
    (y := P.act (P.N-1) (-axis i) w), ← P.act_add, add_neg_cancel,
    show (1:ℤ)-P.N+(P.N-1) = 0 by omega, P.act_zero]

variable {P} {x : V} {i j : Fin 4}

theorem Ready.step (h : P.Ready i x) (j : Fin 4) : P.Ready i (P.T j x) :=
  ⟨by rw [← P.Tmove]; exact P.Tmono _ h.lo,
   by rw [← P.Tmove, ← P.Tsh]; exact P.Tmono _ h.hi⟩

theorem Ready.up (h : P.Ready i x) : P.T i x ≤ R.shift 1 x := by
  apply sup_le (R.inc x)
  rw [P.act_def]
  apply ((R.shift _).monotone h.hi).trans
  rw [← R.add, sub_add_cancel]

theorem Ready.travel (h : P.Ready i x) (k : ℕ) (hk : (k:ℤ) ≤ P.N) :
    (P.T i)^[k] x ≤ P.move (axis i) x ∧ (P.T i)^[k] x ≤ R.shift k x := by
  induction k with
  | zero => simpa [Function.iterate_zero, R.zero] using h.lo
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    refine ⟨sup_le a ?_,(P.Tmono i b).trans ?_⟩
    · apply ((P.act _ _).monotone b).trans
      rw [P.act_def, P.sh, ← R.add]
      simpa only [R.zero] using R.sh_le (show 1-P.N+(k:ℤ) ≤ 0 by omega) (P.move (axis i) x)
    · rw [P.Tsh, R.add]; exact (R.shift _).monotone h.up

theorem advance (P : Period R) (i : Fin 4) (v : V) (k : ℕ) :
    R.ht v + k ≤ R.ht ((P.T i)^[k] v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := R.strict (P.T_lt i ((P.T i)^[k] v)); omega

theorem Ready.travelN (h : P.Ready i x) : (P.T i)^[P.N.toNat] x = P.move (axis i) x := by
  have := P.inc
  apply R.rigid (h.travel _ (by omega)).1
  rw [P.axis_ht]
  have := P.advance i x P.N.toNat; omega

theorem Ready.grade (h : P.Ready i x) : R.ht (P.T i x) = R.ht x + 1 := by
  have l := P.inc
  have m := P.advance i (P.T i x) (P.N.toNat - 1)
  rw [← Function.iterate_succ_apply, show (P.N.toNat - 1).succ = P.N.toNat by omega,
      h.travelN, P.axis_ht] at m
  have := R.strict (P.T_lt i x)
  omega

theorem Ready.back (h : P.Ready i x) : P.B i (P.T i x) = x := by
  symm; apply R.rigid (P.adj.mp le_rfl)
  have := R.strict (P.B_lt i (P.T i x)); have := h.grade; omega

theorem Ready.prev (h : P.Ready i x) : P.T i (P.B i x) = x := by
  have l := P.inc
  let k := P.N.toNat-1
  have r (n : ℕ) : P.Ready i ((P.T i)^[n] x) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.step i
  have f := (r k).back
  have g : P.T i ((P.T i)^[k] x) = P.move (axis i) x := by
    rw [← Function.iterate_succ_apply' (P.T i), show k.succ = P.N.toNat by unfold k; omega, h.travelN]
  apply (P.move (axis i)).injective
  rw [← P.Tmove, ← P.Bmove, ← g, f]

end Period

namespace Grid
variable (F : Grid P)

theorem ready (p : Vec) (i : Fin 4) : P.Ready i (F.F p) := by
  refine ⟨F.full p i, ?_⟩
  rw [← F.period, ← F.diag]
  exact F.mono (add_le_add le_rfl (smul_le_smul_of_nonneg_left (axis_le i) P.inc.le))

theorem step (p : Vec) (i : Fin 4) : P.T i (F.F p) = F.F (p + axis i) := by
  apply R.unit (P.T_lt i _) _ (F.grade p i)
  apply sup_le (F.mono (le_add_of_nonneg_right (axis_nonneg _)))
  rw [P.act_def, ← F.period, ← F.diag]
  apply F.mono
  intro j
  have h := P.inc
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,axis]
  split <;> simp; omega

theorem back (p : Vec) (i : Fin 4) : P.B i (F.F p) = F.F (p - axis i) := by
  simpa only [F.step,sub_add_cancel] using (F.ready (p-axis i) i).back
end Grid
end Kourovka21128

end

/-! ## Covers -/

section

namespace Kourovka21128
variable {V : Type} [Lattice V] {R : Room V} {P : Period R}

/-- A set of vertices cut out by positivity of a collection of periods. -/
structure Zone {V : Type} [Lattice V] {R : Room V} (P : Period R) where
  mem : V → Prop
  join : ∀ {v w}, mem v → mem w → mem (v ⊔ w)
  sh : ∀ {v}, mem v → ∀ n, mem (R.shift n v)
  prev : ∀ {v}, mem v → ∀ i, mem (P.B i v)

namespace Zone
variable (Z : Zone P)

structure Next (x y : V) : Prop where
  lt : x < y
  mem : Z.mem y
  top : ∀ z, Z.mem z → x < z → z ≤ y → z = y

theorem next {x v : V} (m : Z.mem v) (h : x < v) : ∃ y, Z.Next x y ∧ y ≤ v := by
  obtain ⟨_, ⟨w,hw,e,l,rfl⟩,maxi⟩ := Int.exists_greatest_of_bdd
    (P := fun i => ∃ w, Z.mem w ∧ x < w ∧ w ≤ v ∧ -R.ht w = i)
    ⟨-R.ht x,fun _ ⟨w,_,e,_,f⟩ => f ▸ neg_le_neg (R.strict e).le⟩
    ⟨_,v,m,h,le_rfl,rfl⟩
  refine ⟨w, ⟨e, hw, ?_⟩, l⟩
  intro z mz hz zw
  apply R.rigid zw
  exact neg_le_neg_iff.mp (maxi _ ⟨_,mz,hz,zw.trans l,rfl⟩)

variable {Z} {x y w : V}

theorem Next.reduce (h : Z.Next x y) (m : Z.mem x) (f : V → V)
    (e : Z.mem (f y)) (l : f y ≤ y) (n : ¬f y ≤ x) (a : x ≤ w) (b : f y ≤ w) : y ≤ w := by
  have p := h.top (x ⊔ f y) (Z.join m e)
    (lt_of_le_not_ge le_sup_left (fun g => n (le_sup_right.trans g))) (sup_le h.lt.le l)
  exact p ▸ sup_le a b

theorem Next.diag (h : Z.Next x y) (m : Z.mem x) : y ≤ R.shift 1 x := by
  by_contra e
  have hy (v : V) : R.shift (-1) v ≤ v := R.sh_back.mp (R.inc v)
  have s : ∀ k : ℕ, y ≤ R.shift k x → False := by
    intro k
    induction k with
    | zero => simp only [Nat.cast_zero, R.zero]; exact h.lt.not_ge
    | succ k ih =>
      intro u
      have j : x ≤ R.shift k x := by
        simpa only [R.zero] using R.sh_le (Int.natCast_nonneg k) x
      rw [Nat.cast_succ, add_comm, R.add] at u
      exact ih (h.reduce m (R.shift (-1)) (Z.sh h.mem _) (hy _)
        (mt R.sh_back.mpr e) j (R.sh_back.mp u))
  obtain ⟨n,u⟩ := R.cofinal y x
  exact s n.toNat (u.trans (R.sh_le (by omega) _))

theorem Next.remove (h : Z.Next x y) (m : Z.mem x) (i : Fin 4)
    (n : ¬P.T i x ≤ y) (ready : P.Ready i x)
    (a : x ≤ w) (b : y ≤ P.T i w) (r : P.Ready i y) (r' : P.Ready i w) : y ≤ w := by
  apply h.reduce m (P.B i) (Z.prev h.mem i) (P.B_lt i y).le _ a
  · exact (P.Bmono _ b).trans r'.back.le
  intro u
  have e : y ≤ P.T i x := by simpa only [r.prev] using P.Tmono i u
  exact n (R.unit h.lt e ready.grade).ge
end Zone

namespace Period
variable (P)

theorem move_swap (p q : Vec) (v : V) : P.move p (P.move q v) = P.move q (P.move p v) := by
  rw [← P.add, add_comm, P.add]

def fullZone : Zone P where
  mem := P.Full
  join h e i := by rw [map_sup]; exact sup_le_sup (h i) (e i)
  sh h n i := by rw [P.sh]; exact (R.shift _).monotone (h i)
  prev h j i := by rw [← P.Bmove]; exact P.Bmono _ (h i)

def goodPair (i j : Fin 4) (x : V) : Prop :=
  x ≤ P.move (axis i) x ∧ x ≤ P.move (axis j) x ∧ x ≤ P.move (1-axis i-axis j) x

def wall (i j : Fin 4) : Zone P where
  mem := P.goodPair i j
  join := by
    intro v w h e
    exact ⟨by rw [map_sup]; exact sup_le_sup h.1 e.1,
      by rw [map_sup]; exact sup_le_sup h.2.1 e.2.1,
      by rw [map_sup]; exact sup_le_sup h.2.2 e.2.2⟩
  sh := by
    intro v h n
    exact ⟨by rw [P.sh]; exact (R.shift _).monotone h.1,
      by rw [P.sh]; exact (R.shift _).monotone h.2.1,
      by rw [P.sh]; exact (R.shift _).monotone h.2.2⟩
  prev := by
    intro v h k
    exact ⟨by rw [← P.Bmove]; exact P.Bmono _ h.1,
      by rw [← P.Bmove]; exact P.Bmono _ h.2.1,
      by rw [← P.Bmove]; exact P.Bmono _ h.2.2⟩

variable {P} {i j : Fin 4} {v w : V}

theorem Full.ready (h : P.Full v) (i : Fin 4) : P.Ready i v := by
  refine ⟨h i, ?_⟩
  have e := P.positive h (sub_nonneg.mpr (axis_le i))
  have g := (P.move (axis i)).monotone e
  rwa [← P.add, add_sub_cancel, P.diag] at g

theorem Full.wall (h : P.Full v) (e : i ≠ j) : P.goodPair i j v := by
  refine ⟨h i, h j, P.positive h ?_⟩
  intro k
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply, axis]
  split_ifs <;> omega

theorem goodPair.ready (h : P.goodPair i j v) : P.Ready i v := by
  refine ⟨h.1, ?_⟩
  have a := h.2.1.trans ((P.move _).monotone h.2.2)
  have f := (P.move (axis i)).monotone a
  rwa [← P.add, ← P.add, show axis i + axis j + (1-axis i-axis j) = 1 by abel, P.diag] at f

theorem goodPair.flip (h : P.goodPair i j v) : P.goodPair j i v :=
  ⟨h.2.1, h.1, by rw [sub_right_comm]; exact h.2.2⟩

theorem goodPair.step (h : P.goodPair i j v) (k : Fin 4) : P.goodPair i j (P.T k v) :=
  ⟨by rw [← P.Tmove]; exact P.Tmono _ h.1,
    by rw [← P.Tmove]; exact P.Tmono _ h.2.1,
    by rw [← P.Tmove]; exact P.Tmono _ h.2.2⟩

theorem goodPair.two (h : P.goodPair i j v) : P.T i (P.T j v) ≤ R.shift 1 v := by
  apply sup_le h.flip.ready.up
  rw [T, map_sup]
  apply sup_le
  · exact le_sup_right.trans h.ready.up
  rw [← P.act_add, P.act_def]
  have m := (P.move (axis i+axis j)).monotone h.2.2
  rw [← P.add, show axis i+axis j+(1-axis i-axis j) = 1 by abel, P.diag] at m
  apply ((R.shift _).monotone m).trans
  rw [← R.add]
  have := P.inc
  exact R.sh_le (by omega) _

/-- The third step, covering two coordinates. -/
def S (P : Period R) (i j : Fin 4) (v : V) := R.shift 1 (P.B j (P.B i v))

theorem goodPair.toS (h : P.goodPair i j v) : v ≤ P.S i j v := by
  unfold S
  rw [← P.Bsh, ← P.Bsh, ← P.adj, ← P.adj]
  exact h.two

theorem Smono (P : Period R) (i j : Fin 4) : Monotone (P.S i j) := fun _ _ h =>
  (R.shift _).monotone (P.Bmono _ (P.Bmono _ h))

theorem goodPair.s (h : P.goodPair i j v) : P.goodPair i j (P.S i j v) :=
  (P.wall i j).sh ((P.wall i j).prev ((P.wall i j).prev h _) _) _

theorem goodPair.Sback (h : P.goodPair i j v) : P.T i (P.T j (P.S i j v)) = R.shift 1 v := by
  have a : P.goodPair i j (P.B i v) := (P.wall i j).prev h _
  unfold S
  rw [P.Tsh, P.Tsh, a.flip.ready.prev, h.ready.prev]

theorem goodPair.gradeS (h : P.goodPair i j v) : R.ht (P.S i j v) = R.ht v + 2 := by
  have a := congrArg R.ht h.Sback
  rw [(h.s.step j).ready.grade, h.s.flip.ready.grade, R.grade] at a
  omega

theorem goodPair.choose (h : P.goodPair i j v) (e : (P.wall i j).Next v w)
    (ni : ¬ P.T i v ≤ w) (nj : ¬ P.T j v ≤ w) : w ≤ P.S i j v := by
  have k : P.goodPair i j w := e.mem
  apply e.remove h j nj h.flip.ready h.toS _ k.flip.ready h.s.flip.ready
  apply e.remove h i ni h.ready (h.toS.trans (P.T_lt _ _).le) _ k.ready (h.s.step j).ready
  rw [h.Sback]; exact e.diag h

end Period
end Kourovka21128

end

/-! ## GridRange -/

section

namespace Kourovka21128
namespace Grid

variable {V : Type} [Lattice V] {R : Room V} {P : Period R} (D : Grid P)

theorem below (v : V) : ∃ p, D.F p ≤ v ∧ ∀ i, ¬D.F (p+axis i) ≤ v := by
  obtain ⟨n,h⟩ := R.cofinal (D.F 0) v
  rw [R.sh_back, ← D.diag] at h
  obtain ⟨_,⟨p,hp,rfl⟩,maxi⟩ := Int.exists_greatest_of_bdd
    (P := fun k => ∃ p, D.F p ≤ v ∧ R.ht (D.F p) = k)
    ⟨R.ht v,fun _ ⟨_,h,e⟩ => e ▸ R.strict.monotone h⟩ ⟨_,_,h,rfl⟩
  refine ⟨p,hp,fun i hi => ?_⟩
  exact (D.gain p i).not_ge (maxi _ ⟨_,hi,rfl⟩)

theorem one_step {p : Vec} {w : V} (h : P.fullZone.Next (D.F p) w) :
    ∃ i, D.F (p+axis i) ≤ w := by
  by_contra! e
  have remove (q : Vec) (b : p ≤ q) (i : Fin 4) (l : w ≤ D.F (q+axis i)) : w ≤ D.F q := by
    have f : P.Full w := h.mem
    rw [← D.step] at l
    exact h.remove (D.full p) i (by rw [D.step]; exact e i) (D.ready _ _) (D.mono b) l
      (f.ready i) (D.ready _ _)
  have erase (s : Finset (Fin 4)) (hw : w ≤ D.F (p + ∑ i ∈ s, axis i)) : False := by
    induction s using Finset.induction_on with
    | empty => exact h.lt.not_ge (by simpa using hw)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (axis i), ← add_assoc] at hw
      exact ih (remove _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => axis_nonneg _)) i hw)
  apply erase Finset.univ
  rw [sum_axis, show D.F (p+1) = R.shift 1 (D.F p) by simpa using D.diag p 1]
  exact h.diag (D.full p)

theorem covers {x : V} (h : P.Full x) : ∃ p, D.F p = x := by
  obtain ⟨p,hp,e⟩ := D.below x
  rcases hp.eq_or_lt with k|k
  · exact ⟨_,k⟩
  obtain ⟨v,hv,l⟩ := P.fullZone.next h k
  obtain ⟨i,hi⟩ := D.one_step hv
  exact (e i (hi.trans l)).elim

theorem preserves_sup (p q : Vec) : D.F (p ⊔ q) = D.F p ⊔ D.F q := by
  obtain ⟨r,hr⟩ := D.covers (P.fullZone.join (D.full p) (D.full q))
  exact le_antisymm (by
    rw [← hr, D.order, sup_le_iff, ← D.order, ← D.order, hr]; exact ⟨le_sup_left,le_sup_right⟩)
    (sup_le (D.mono le_sup_left) (D.mono le_sup_right))

theorem preserves_inf (p q : Vec) : D.F (p ⊓ q) = D.F p ⊓ D.F q := by
  have f : P.Full (D.F p ⊓ D.F q) := fun i => by
    rw [map_inf]; exact inf_le_inf (D.full _ i) (D.full _ i)
  obtain ⟨r,hr⟩ := D.covers f
  exact le_antisymm (le_inf (D.mono inf_le_left) (D.mono inf_le_right)) (by
    rw [← hr, D.order, le_inf_iff, ← D.order, ← D.order, hr]; exact ⟨inf_le_left,inf_le_right⟩)

/-- An order symmetry commuting with all periods is a translation on the grid. -/
theorem translated (g : V ≃o V) (hg : ∀ v, g (R.shift 1 v) = R.shift 1 (g v))
    (h : ∀ i v, g (P.move (axis i) v) = P.move (axis i) (g v)) :
    ∃ p, ∀ q, g (D.F q) = D.F (p+q) := by
  have a (n : ℤ) (v : V) : g (R.shift n v) = R.shift n (g v) := by
    induction n using Int.induction_on with
    | zero => simp [R.zero]
    | succ n ih => rw [add_comm, R.add, hg, ih, ← R.add, add_comm]
    | pred n ih =>
      apply (R.shift 1).injective
      rw [← hg, ← R.add, ← R.add, add_sub_cancel, ih]
  have m : P.Full (g (D.F 0)) := fun i => by rw [← h]; exact g.monotone (D.full 0 i)
  obtain ⟨p,hp⟩ := D.covers m
  refine ⟨p,?_⟩
  let s := fun q => g (D.F q) = D.F (p+q)
  have move (q : Vec) (i : Fin 4) (e : s q) : s (q+axis i) := by
    unfold s at *
    rw [← add_assoc, ← D.step, ← D.step, Period.T, map_sup, P.act_def, a, h, e]
    rfl
  have plus (q : Vec) (eq : s q) (r : Vec) (hr : 0 ≤ r) : s (q+r) := by
    have k (x : Vec) (j : Fin 4) (hx : s x) (n : ℤ) (hn : 0 ≤ n) : s (x+n • axis j) := by
      lift n to ℕ using hn
      induction n with
      | zero => simpa using hx
      | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]; exact move _ _ ih
    have u (t : Finset (Fin 4)) : s (q+∑ i ∈ t, r i • axis i) := by
      induction t using Finset.induction_on with
      | empty => simpa using eq
      | insert i t e ih =>
        rw [Finset.sum_insert e, add_comm (r i • _), ← add_assoc]
        exact k _ _ ih _ (hr i)
    simpa only [vec_sum] using u Finset.univ
  intro q
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  have h0 : s (q i • (1:Vec)) := by
    have f := D.diag 0 (q i)
    rw [zero_add] at f
    unfold s; rw [f,a,← hp,D.diag]
  have e := plus _ h0 (q-q i • (1:Vec)) (by
    intro j; simpa using sub_nonneg.mpr (hi j (Finset.mem_univ _)))
  rwa [add_sub_cancel] at e

end Grid
end Kourovka21128

end

/-! ## Branches -/

section

namespace Kourovka21128
variable {V : Type} [Lattice V] {R : Room V} {P : Period R}
namespace Period

variable (P)
theorem TT (i j : Fin 4) (v : V) : P.T i (P.T j v) = P.T j (P.T i v) := by
  unfold T
  rw [map_sup, map_sup, P.swap _ _ (axis i) (axis j)]
  ac_rfl

variable {P} {i j : Fin 4} {v w : V}

theorem goodPair.prev (h : P.goodPair i j v) (k : Fin 4) : P.goodPair i j (P.B k v) :=
  (P.wall i j).prev h k

theorem goodPair.sh (h : P.goodPair i j v) (n : ℤ) : P.goodPair i j (R.shift n v) :=
  (P.wall i j).sh h n

theorem goodPair.trans (h : P.goodPair i j v) (p : Vec) : P.goodPair i j (P.move p v) := by
  refine ⟨?_,?_,?_⟩
  · rw [P.move_swap]; exact (P.move p).monotone h.1
  · rw [P.move_swap]; exact (P.move p).monotone h.2.1
  · rw [P.move_swap]; exact (P.move p).monotone h.2.2

theorem Ready.Tle (h : P.Ready i v) (k : P.Ready i w) : P.T i v ≤ P.T i w ↔ v ≤ w :=
  ⟨fun e => by simpa only [h.back,k.back] using P.Bmono i e, fun e => P.Tmono i e⟩

theorem goodPair.Sle (h : P.goodPair i j v) (k : P.goodPair i j w) :
    P.S i j v ≤ P.S i j w ↔ v ≤ w := by
  rw [← h.s.flip.ready.Tle k.s.flip.ready,
      ← (h.s.step j).ready.Tle (k.s.step j).ready, h.Sback, k.Sback, OrderIso.le_iff_le]

theorem goodPair.TS (h : P.goodPair i j v) (k : Fin 4) :
    P.T k (P.S i j v) = P.S i j (P.T k v) := by
  have eq : P.T i (P.T j (P.T k (P.S i j v))) = P.T i (P.T j (P.S i j (P.T k v))) := by
    rw [(h.step k).Sback, P.TT j k, P.TT i k, h.Sback, P.Tsh]
  have e := congrArg (P.B j ∘ P.B i) eq
  simp only [Function.comp_apply, ((h.s.step k).step j).ready.back,
    (((h.step k).s).step j).ready.back, (h.s.step k).flip.ready.back,
    (h.step k).s.flip.ready.back] at e
  exact e

theorem goodPair.BS (h : P.goodPair i j v) {k : Fin 4} (e : P.Ready k v) :
    P.B k (P.S i j v) = P.S i j (P.B k v) := by
  have g := (h.prev k).TS k
  rw [e.prev] at g
  rw [← g]
  apply Ready.back
  have a : P.Ready k (P.B k v) :=
    ⟨by rw [← P.Bmove]; exact P.Bmono _ e.lo,
     by rw [← P.Bmove, ← P.Bsh]; exact P.Bmono _ e.hi⟩
  have b (z) (m : P.Ready k z) (l) : P.Ready k (P.B l z) :=
    ⟨by rw [← P.Bmove]; exact P.Bmono _ m.lo,
     by rw [← P.Bmove, ← P.Bsh]; exact P.Bmono _ m.hi⟩
  have c := b _ (b _ a i) j
  unfold S
  exact ⟨by rw [P.sh]; exact (R.shift _).monotone c.lo,
    by rw [P.sh, ← R.add, add_comm P.N, R.add]; exact (R.shift _).monotone c.hi⟩

theorem goodPair.Sflip (h : P.goodPair i j v) : P.S i j v = P.S j i v := by
  have e := h.flip.Sback
  rw [P.TT] at e
  have a := congrArg (P.B j ∘ P.B i) (h.Sback.trans e.symm)
  simpa only [Function.comp_apply,(h.s.step j).ready.back, (h.flip.s.flip.step j).ready.back,
    h.s.flip.ready.back, h.flip.s.ready.back] using a

/-- A third double-block choice with at least one non-returning continuation. -/
structure Ray (P : Period R) (i j : Fin 4) (v w z : V) : Prop where
  base : P.goodPair i j v
  mid : P.goodPair i j w
  tip : P.goodPair i j z
  a : v < w
  b : w < P.S i j v
  c : w < z
  d : z < P.S i j w
  no : z ≠ P.S i j v

theorem nonsimple (P : Period R) (j : Fin 4) (v : V) : ¬ P.T j (P.T j v) ≤ R.shift 1 v := by
  intro l₂
  have b₁ : P.act (1-P.N) (axis j) (P.act (1-P.N) (axis j) v) ≤ R.shift 1 v :=
    (P.act _ _).monotone (show P.act (1-P.N) (axis j) v ≤ P.T j v from le_sup_right)
      |>.trans (le_sup_right.trans l₂)
  rw [← P.act_add,P.act_def, R.sh_move] at b₁
  have l₃ := (P.move (-(axis j+axis j))).monotone b₁
  rw [← P.add, neg_add_cancel, P.zero, P.sh, P.sh, ← R.add] at l₃
  have bad := P.lower l₃ j
  simp only [Pi.neg_apply, Pi.add_apply, axis_self] at bad
  linarith

namespace Ray
variable {z : V} (e : P.Ray i j v w z)
include e

theorem grade : R.ht w = R.ht v + 1 := by
  have := e.base.gradeS; have := R.strict e.a; have := R.strict e.b; omega

theorem grade' : R.ht z = R.ht w + 1 := by
  have := e.mid.gradeS; have := R.strict e.c; have := R.strict e.d; omega

theorem flip : P.Ray j i v w z :=
  ⟨e.base.flip,e.mid.flip,e.tip.flip,e.a,e.base.Sflip ▸ e.b,e.c,
    e.mid.Sflip ▸ e.d,by rw [← e.base.Sflip]; exact e.no⟩

theorem step : P.Ray i j (P.T i v) (P.T i w) (P.T i z) := by
  have l {u u' : V} (a : P.goodPair i j u) (b : P.goodPair i j u') (h : u < u') :
      P.T i u < P.T i u' := lt_of_le_not_ge (P.Tmono i h.le)
        (fun n => h.not_ge ((b.ready.Tle a.ready).mp n))
  refine ⟨e.base.step i, e.mid.step i, e.tip.step i, l e.base e.mid e.a,
    by rw [← e.base.TS]; exact l e.mid e.base.s e.b, l e.mid e.tip e.c,
    by rw [← e.mid.TS]; exact l e.tip e.mid.s e.d, ?_⟩
  rw [← e.base.TS]
  intro h
  apply e.no
  simpa only [e.tip.ready.back,e.base.s.ready.back] using congrArg (P.B i) h

theorem back : P.Ray i j (P.B i v) (P.B i w) (P.B i z) := by
  have l {u u' : V} (a : P.goodPair i j u) (b : P.goodPair i j u') (h : u < u') :
      P.B i u < P.B i u' := by
    apply lt_of_le_not_ge (P.Bmono i h.le)
    intro hn
    exact h.not_ge (by simpa only [a.ready.prev,b.ready.prev] using P.Tmono i hn)
  refine ⟨e.base.prev i,e.mid.prev i,e.tip.prev i,l e.base e.mid e.a,
    by rw [← e.base.BS e.base.ready]; exact l e.mid e.base.s e.b, l e.mid e.tip e.c,
    by rw [← e.mid.BS e.mid.ready]; exact l e.tip e.mid.s e.d, ?_⟩
  rw [← e.base.BS e.base.ready]
  intro h
  apply e.no
  simpa only [e.tip.ready.prev,e.base.s.ready.prev] using congrArg (P.T i) h

theorem shift (n : ℤ) : P.Ray i j (R.shift n v) (R.shift n w) (R.shift n z) := by
  have f (u : V) : P.S i j (R.shift n u) = R.shift n (P.S i j u) := by
    unfold S; rw [P.Bsh,P.Bsh, ← R.add, ← R.add, add_comm]
  refine ⟨e.base.sh n,e.mid.sh n,e.tip.sh n,(R.shift n).strictMono e.a,?_,
    (R.shift n).strictMono e.c,?_,?_⟩
  · rw [f]; exact (R.shift n).strictMono e.b
  · rw [f]; exact (R.shift n).strictMono e.d
  · rw [f]; exact (R.shift n).injective.ne e.no

/-- The continuation leaves the interval under the incoming complement. -/
theorem outside : ¬ z ≤ R.shift 1 (P.B i v) := by
  intro h
  have u : P.T j (P.S i j v) = R.shift 1 (P.B i v) := by
    unfold S; rw [P.Tsh, (e.base.prev i).flip.ready.prev]
  rw [← u] at h
  have l : P.S i j v < P.S i j v ⊔ z := by
    refine lt_of_le_not_ge le_sup_left fun k => e.no (R.rigid (le_sup_right.trans k) ?_)
    have := e.grade; have := e.grade'; have := e.base.gradeS; omega
  have g := R.unit l (sup_le (P.T_lt _ _).le h) e.base.s.flip.ready.grade
  have m : P.T j (P.S i j v) ≤ P.S i j w := by
    rw [← g]; exact sup_le (P.Smono _ _ e.a.le) e.d.le
  rw [e.base.TS, (e.base.step j).Sle e.mid] at m
  have q := R.unit (P.T_lt _ _) m e.grade
  have f := e.b
  rw [← q] at f
  exact P.nonsimple j v ((P.Tmono j f.le).trans ((P.T_lt i _).le.trans e.base.Sback.le))
end Ray
end Period
end Kourovka21128

end

/-! ## Walls -/

section

namespace Kourovka21128

structure Four (i j k l : Fin 4) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

namespace Four
variable {i j k l : Fin 4} (h : Four i j k l)
include h

theorem flip : Four j i k l := ⟨h.ij.symm,h.jk,h.jl,h.ik,h.il,h.kl⟩
theorem rev : Four i j l k := ⟨h.ij,h.il,h.ik,h.jl,h.jk,h.kl.symm⟩
theorem swap : Four i k j l := ⟨h.ik,h.ij,h.il,h.jk.symm,h.kl,h.jl⟩

theorem cases (x : Fin 4) : x=i ∨ x=j ∨ x=k ∨ x=l := by
  obtain ⟨a,b,c,d,e,f⟩ := h; omega

theorem axes : axis i + axis j + axis k + axis l = (1:Vec) := by
  ext x
  have e := h.cases x
  obtain ⟨a,b,c,d,g,f⟩ := h
  simp only [Pi.add_apply,axis,Pi.one_apply]
  split_ifs <;> omega

theorem decompose (v : Vec) : ∃ x y z t : ℤ,
    v = x • axis i + y • axis j + z • axis k + t • (1:Vec) := by
  refine ⟨v i-v l,v j-v l,v k-v l,v l,?_⟩
  ext p
  have ep := h.cases p
  obtain ⟨a,b,c,d,e,f⟩ := h
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply,smul_eq_mul,mul_one,axis]
  rcases ep with rfl|rfl|rfl|rfl <;> split_ifs <;> simp <;> omega
end Four

namespace Grid
variable {V : Type} [Lattice V] {R : Room V} {P : Period R}
variable (D : Grid P) {i j k l : Fin 4} {p : Vec}

theorem block (h : i ≠ j) (q : Vec) : P.goodPair i j (D.F q) := (D.full q).wall h

theorem double (h : Four i j k l) (q : Vec) :
    P.S i j (D.F q) = D.F (q + axis k + axis l) := by
  unfold Period.S
  rw [D.back,D.back,← D.diag,one_smul,← h.axes]
  congr 1; abel

theorem axis_lt (q : Vec) (i : Fin 4) : D.F q < D.F (q + axis i) := by
  rw [← D.step]; exact P.T_lt _ _

theorem ray (h : Four i j k l) (q : Vec) :
    P.Ray i j (D.F q) (D.F (q+axis k)) (D.F (q+axis k+axis k)) := by
  refine ⟨D.block h.ij _, D.block h.ij _, D.block h.ij _, D.axis_lt _ _,
    by rw [D.double h]; exact D.axis_lt _ _, D.axis_lt _ _,
    by rw [D.double h]; exact D.axis_lt _ _, ?_⟩
  rw [D.double h]
  intro g
  have m := congrFun (add_left_cancel (D.inj g)) k
  simp [axis,h.kl.symm] at m

/-- A point off the chosen grid which itself has two continuations. -/
def Excursion (i j : Fin 4) : Prop :=
  ∃ v, P.goodPair i j v ∧ (∀ q, v ≠ D.F q) ∧
    ∃ a b, P.goodPair i j a ∧ P.goodPair i j b ∧ a ≠ b ∧
      v < a ∧ a < P.S i j v ∧ v < b ∧ b < P.S i j v

def Branch (i j : Fin 4) (p : Vec) : Prop :=
  ∃ w z, P.Ray i j (D.F p) w z ∧ ∀ q, w ≠ D.F q

theorem excursion_branch (h : Four i j k l) (e : D.Excursion i j) : ∃ p, D.Branch i j p := by
  obtain ⟨v,m,n,u⟩ := e
  obtain ⟨q,b,ne⟩ := D.below v
  obtain ⟨w,a,t⟩ := (P.wall i j).next m (lt_of_le_of_ne b (n q).symm)
  have mq := D.block h.ij q
  have mw : P.goodPair i j w := a.mem
  have small {y} (hy : y ≤ v) (i) : ¬ P.T i (D.F q) ≤ y := fun f =>
    ne i (by rw [← D.step]; exact f.trans hy)
  have ltS : w < P.S i j (D.F q) := by
    refine lt_of_le_of_ne (mq.choose a (small t _) (small t _)) (fun e => ne k ?_)
    rw [e, D.double h] at t
    exact (D.axis_lt _ l).le.trans t
  have off (r) : w ≠ D.F r := by
    intro eq
    rw [eq] at t
    have f := D.order.mp (a.lt.le.trans eq.le)
    by_cases g : q = r
    · exact a.lt.ne (g ▸ eq.symm)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp g
    apply ne x
    apply le_trans _ t
    rw [D.order]
    intro y
    have := f y
    simp only [Pi.add_apply,axis]
    split
    · subst y; exact Int.add_one_le_of_lt (lt_of_le_of_ne (f x) hx)
    · simpa
  refine ⟨q,w,?_⟩
  rcases t.eq_or_lt with e|e
  · subst v
    obtain ⟨y,z,my,mz,neq,wy,ys,wz,zs⟩ := u
    by_cases ey : y = P.S i j (D.F q)
    · exact ⟨z,⟨mq,mw,mz,a.lt,ltS,wz,zs,fun ez => neq (ey.trans ez.symm)⟩,off⟩
    exact ⟨y,⟨mq,mw,my,a.lt,ltS,wy,ys,ey⟩,off⟩
  obtain ⟨z,ez,zv⟩ := (P.wall i j).next m e
  have zz : ¬ P.S i j (D.F q) ≤ z := by
    rw [D.double h]; exact fun m => ne k ((D.axis_lt _ l).le.trans (m.trans zv))
  have nz (i) : ¬ P.T i w ≤ z := fun f => small zv i ((P.Tmono _ a.lt.le).trans f)
  have le := mw.choose ez (nz _) (nz _)
  exact ⟨z,⟨mq,mw,ez.mem,a.lt,ltS,ez.lt,lt_of_le_not_ge le
    (fun g => zz ((P.Smono _ _ a.lt.le).trans g)),fun g => zz g.ge⟩,off⟩

variable {D}
namespace Branch

theorem flip (e : D.Branch i j p) : D.Branch j i p := by
  obtain ⟨w,z,h,r⟩ := e; exact ⟨w,z,h.flip,r⟩

theorem step (e : D.Branch i j p) : D.Branch i j (p+axis i) := by
  obtain ⟨w,z,h,r⟩ := e
  refine ⟨_,_,by rw [← D.step]; exact h.step,?_⟩
  intro q eq
  have f := congrArg (P.B i) eq
  rw [h.mid.ready.back, D.back] at f
  exact r _ f

theorem prev (e : D.Branch i j p) : D.Branch i j (p-axis i) := by
  obtain ⟨w,z,h,r⟩ := e
  refine ⟨_,_,by rw [← D.back]; exact h.back,?_⟩
  intro q eq
  have f := congrArg (P.T i) eq
  rw [h.mid.ready.prev, D.step] at f
  exact r _ f

theorem slide (e : D.Branch i j p) (n : ℤ) : D.Branch i j (p+n • axis i) := by
  induction n using Int.induction_on with
  | zero => simpa using e
  | succ n ih => rw [add_smul,one_smul,← add_assoc]; exact ih.step
  | pred n ih => rw [sub_smul,one_smul,← add_sub_assoc]; exact ih.prev

theorem shift (e : D.Branch i j p) (n : ℤ) : D.Branch i j (p+n • (1:Vec)) := by
  obtain ⟨w,z,h,r⟩ := e
  refine ⟨_,_,by rw [D.diag]; exact h.shift n,?_⟩
  intro q eq
  have f := congrArg (R.shift (-n)) eq
  rw [← R.add, neg_add_cancel, R.zero, ← D.diag] at f
  exact r _ f
end Branch

theorem crossing (h : Four i j k l) (e : D.Excursion i j) (f : D.Excursion i k) :
    ∃ p, D.Branch i j p ∧ D.Branch i k p := by
  obtain ⟨p,a⟩ := D.excursion_branch h e
  obtain ⟨q,b⟩ := D.excursion_branch h.swap f
  obtain ⟨x,y,z,t,eq⟩ := h.decompose (q-p)
  refine ⟨_,(((a.slide x).flip.slide y).flip.shift t), ?_⟩
  rw [show p+x • axis i+y • axis j+t • (1:Vec) = q+(-z) • axis k by
    rw [neg_smul,sub_eq_iff_eq_add.mp eq]; abel]
  exact (b.flip.slide (-z)).flip

end Grid
end Kourovka21128

end

/-! ## House -/

section

namespace Kourovka21128

variable {G : Type} [Group G] [Lattice G]

/-- The data needed from a group equipped with a graded Garside lattice. -/
structure House (G : Type) [Group G] [Lattice G] extends Room G where
  left : ∀ a x y : G, a*x ≤ a*y ↔ x ≤ y
  grade_mul : ∀ a x, ht (a*x) = ht a + ht x
  sh_mul : ∀ n a x, shift n (a*x) = a * shift n x
  finite : ∀ a b : G, (Set.Icc a b).Finite
  scalar : ∀ a x, shift 6 (a*x) = shift 6 a * x

namespace House
variable (H : House G)

def deck (a : G) : G ≃o G where
  toEquiv := Equiv.mulLeft a
  map_rel_iff' := H.left a _ _

theorem deck_eval (a v : G) : H.deck a v = a*v := rfl

include H in
theorem left_sup (a x y : G) : a*(x ⊔ y) = a*x ⊔ a*y := (H.deck a).map_sup x y

include H in
theorem left_inf (a x y : G) : a*(x ⊓ y) = a*x ⊓ a*y := (H.deck a).map_inf x y

theorem right_six (n : ℤ) (a x : G) : H.shift (6*n) (a*x) = H.shift (6*n) a * x := by
  induction n using Int.induction_on with
  | zero => simp [H.zero]
  | succ n ih => rw [mul_add, mul_one, add_comm, H.add, ih, H.scalar, ← H.add]
  | pred n ih =>
    apply (H.shift 6).injective
    rw [H.scalar _ x, ← H.add, ← H.add, show (6:ℤ)+6*(-(n:ℤ)-1) = 6*(-(n:ℤ)) by ring, ih]

theorem central (n : ℤ) (x a : G) : Commute (H.shift (6*n) x * x⁻¹) a := by
  have f : H.shift (6*n) x * x⁻¹ = H.shift (6*n) 1 := by
    rw [← H.right_six,mul_inv_cancel]
  rw [f]
  unfold Commute SemiconjBy
  rw [← H.right_six,← H.sh_mul,one_mul,mul_one]

theorem shift_value (v : G) (n : ℤ) : H.shift n v = v * H.shift n 1 := by
  rw [← H.sh_mul, mul_one]

theorem shift_pow (v : G) (n : ℤ) : H.shift n v = v * (H.shift 1 1)^n := by
  induction n using Int.induction_on with
  | zero => simp [H.zero]
  | succ n ih => rw [add_comm,H.add,H.shift_value,ih,add_comm (1:ℤ),zpow_add_one,mul_assoc]
  | pred n ih =>
    apply (H.shift 1).injective
    rw [← H.add, add_sub_cancel,ih,H.shift_value (v * _) 1, mul_assoc, ← zpow_add_one, sub_add_cancel]

/-- Two commuting left translations and the right diagonal. -/
def double (x y : G) (e : Commute x y) : Travel H.toRoom (ℤ × ℤ × ℤ) where
  diag := (0,0,1)
  mov v := (H.shift v.2.2).trans (H.deck (x^v.1 * y^v.2.1))
  zero v := by simp [deck_eval,H.zero]
  add p q v := by
    simp only [OrderIso.trans_apply,deck_eval,Prod.fst_add,Prod.snd_add,zpow_add,H.sh_mul,H.add]
    rw [mul_assoc (x^p.1), ← mul_assoc (x^q.1), ((e.zpow_left q.1).zpow_right p.2.1).eq]
    simp only [mul_assoc]
  along n := by ext v; simp [deck_eval]

include H in
/-- If two translations commute modulo the center of a subgroup containing
them, then they already commute. Conjugation gives an entire family of
positivity inequalities with a fixed bound. -/
theorem commute_aux (a b c : G) (p : Commute a c) (q : Commute b c)
    (e : a*b*a⁻¹ = c*b) : c = 1 := by
  have st (n : ℤ) : a^(n+1) * b * (a^(n+1))⁻¹ = c * (a^n * b * (a^n)⁻¹) := by
    calc
      _ = a^n * (a*b*a⁻¹) * (a^n)⁻¹ := by rw [zpow_add_one]; group
      _ = _ := by rw [e,← mul_assoc,(p.zpow_left n).eq]; simp only [mul_assoc]
  have eq (n : ℤ) : a^n * b * (a^n)⁻¹ = c^n*b := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [st,ih,add_comm,zpow_add,zpow_one,mul_assoc]
    | pred n ih =>
      apply mul_left_cancel (a := c)
      rw [← st,sub_add_cancel,ih,← mul_assoc,← zpow_one_add,add_sub_cancel]
  let A := H.double c b q.symm
  obtain ⟨k,hk⟩ := H.cofinal 1 b
  have pos (n : ℤ) : A.good (n,1,k) := by
    refine ⟨a^n,?_⟩
    change a^n ≤ c^n * b^ (1:ℤ) * H.shift k (a^n)
    have f := (H.left (a^n) _ _).mpr hk
    rw [mul_one, ← H.sh_mul] at f
    rw [zpow_one, ← eq, ← H.sh_mul]
    simpa [mul_assoc] using f
  let u : ℤ × ℤ × ℤ := (1,0,0)
  have z (F : A.cone.Facet) : F.coord u = 0 := by
    let m := F.coord (0,1,k)
    have up (n : ℤ) : 0 ≤ n*F.coord u + m := by
      have f := F.coord_nonneg (x := (n,1,k)) (pos n)
      rw [show (n,(1:ℤ),k) = n • u + (0,1,k) by simp [u],map_add,map_zsmul,smul_eq_mul] at f
      exact f
    have r : 0 ≤ m := by simpa using up 0
    rcases lt_trichotomy (F.coord u) 0 with g|g|g
    · have := up (m+1); nlinarith
    · exact g
    · have := up (-(m+1)); nlinarith
  have h : A.good u := A.cone.pos_iff.mpr fun F => (z F).ge
  obtain ⟨v,hv⟩ := h
  have g : A.good (-u) := A.cone.pos_iff.mpr fun F => by rw [map_neg,z,neg_zero]
  obtain ⟨w,hw,he⟩ := A.extend _ g v
  have f : w = A.mov u w := le_antisymm (he u hv) (A.act_back.mpr hw)
  have t : w = c*w := by simpa [A,double,u,H.zero,deck_eval] using f
  exact mul_right_cancel (t.symm.trans (one_mul _).symm)

include H in
theorem liftCommute {U : Subgroup G} {x y : U} (e : Commute (projZ U x) (projZ U y)) :
    Commute x.val y.val := by
  let c := x*y*x⁻¹*y⁻¹
  have m : c ∈ Subgroup.center U := by
    apply (QuotientGroup.eq_one_iff c).mp
    change projZ U c = 1
    unfold c; rw [map_mul, map_mul, map_mul, map_inv, map_inv, e.mul_inv_cancel, mul_inv_cancel]
  have k (z : U) : Commute z.val c.val := congrArg Subtype.val (Subgroup.mem_center_iff.mp m z)
  have f := H.commute_aux _ _ _ (k x) (k y) (by simp [c])
  exact commutatorElement_eq_one_iff_mul_comm.mp f

end House
end Kourovka21128

end

/-! ## Dominance -/

section

namespace Kourovka21128.Model
variable {S G : Type} [Zero S] [Group G] {D : Tiles S} (A : Model D G)

def Below (a b : G) := ∃ x, a * A.val x = b

theorem refl (a : G) : A.Below a a := ⟨[],by simp⟩

theorem left (u a b : G) : A.Below (u*a) (u*b) ↔ A.Below a b := by simp [Below,mul_assoc]

theorem trans {a b c : G} (h : A.Below a b) (k : A.Below b c) : A.Below a c := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := k
  exact ⟨x++y,by rw [A.app,mul_assoc]⟩

theorem zero : A.ht 1 = 0 := by have := A.add 1 1; rw [one_mul] at this; omega

theorem mono {a b : G} (h : A.Below a b) : a=b ∨ A.ht a < A.ht b := by
  obtain ⟨x,rfl⟩ := h
  induction x generalizing a with
  | nil => simp
  | cons i x ih =>
    by_cases z : i = 0
    · rw [A.cons,z,A.empty,one_mul]; exact ih
    rw [A.cons,← mul_assoc]
    have ht := A.add a (A.g i)
    have g := A.pos i z
    right
    rcases @ih (a * A.g i) with h|h
    · rw [← h]; omega
    omega

theorem anti {a b : G} (h : A.Below a b) (k : A.Below b a) : a = b := by
  rcases A.mono h with e|e
  · exact e
  rcases A.mono k with f|f
  · exact f.symm
  omega

theorem leq {a b : G} (h : A.Below a b) : A.ht a ≤ A.ht b :=
  (A.mono h).elim (fun e => (congrArg _ e).le) LT.lt.le

theorem le_word (x y : List S) : A.Below (A.val x) (A.val y) ↔ D.Over y x := by
  constructor
  · rintro ⟨z,e⟩
    rw [← A.app] at e
    exact (A.compare e).2.trans (D.over_start _ _)
  exact fun h => ⟨_,A.factor h⟩

theorem button (x y : List S) (v : G) : A.Below (A.val (x++D.r x y)) v ↔
    A.Below (A.val x) v ∧ A.Below (A.val y) v := by
  by_cases h : A.Below (A.val x) v
  · obtain ⟨z,rfl⟩ := h
    rw [← A.app,A.le_word,A.le_word,A.le_word,D.over_join]
  apply iff_of_false _ (fun p => h p.1)
  exact fun e => h (A.trans ((A.le_word _ _).mpr (D.over_start x _)) e)

theorem stair (m n : ℕ) (h : m ≤ n) {a : G} (p : A.Below 1 (A.top^m*a)) :
    A.Below 1 (A.top^n*a) := by
  obtain ⟨x,hx⟩ := p
  rw [one_mul] at hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨List.replicate k D.full ++ x,?_⟩
  rw [one_mul,A.app,hx,add_comm,pow_add,mul_assoc]
  simp [val,top]

theorem common (a b : G) : ∃ (u : G) (x y : List S), u*a = A.val x ∧ u*b = A.val y := by
  obtain ⟨m,x,e⟩ := A.bound a
  obtain ⟨n,y,f⟩ := A.bound b
  obtain ⟨v,hv⟩ := A.stair m (max m n) (le_max_left _ _) (a := a) ⟨x,by rw [one_mul,e]⟩
  obtain ⟨w,hw⟩ := A.stair n (max m n) (le_max_right _ _) (a := b) ⟨y,by rw [one_mul,f]⟩
  rw [one_mul] at hv hw
  exact ⟨_,v,w,hv.symm,hw.symm⟩

theorem lub (a b : G) : ∃ v, ∀ c, A.Below v c ↔ A.Below a c ∧ A.Below b c := by
  obtain ⟨u,x,y,e,f⟩ := A.common a b
  refine ⟨u⁻¹*A.val (x++D.r x y),fun c => ?_⟩
  rw [← A.left u, ← A.left u a,← A.left u b,mul_inv_cancel_left,e,f,A.button]

theorem glb (a b : G) : ∃ v, ∀ c, A.Below c v ↔ A.Below c a ∧ A.Below c b := by
  let mem := fun v => A.Below v a ∧ A.Below v b
  obtain ⟨u,x,y,e,f⟩ := A.common a b
  have m : mem u⁻¹ := ⟨⟨x,by rw [← e,inv_mul_cancel_left]⟩,⟨y,by rw [← f,inv_mul_cancel_left]⟩⟩
  obtain ⟨_, ⟨v,hv,rfl⟩,h⟩ := Int.exists_greatest_of_bdd (P := fun i => ∃ z, mem z ∧ A.ht z = i)
    ⟨A.ht a, fun _ ⟨z,hz,l⟩ => l ▸ A.leq hz.1⟩ ⟨_,_,m,rfl⟩
  refine ⟨v,fun c => ⟨fun g => ⟨A.trans g hv.1,A.trans g hv.2⟩,fun p => ?_⟩⟩
  obtain ⟨w,hw⟩ := A.lub c v
  have g := h _ ⟨w,⟨(hw _).mpr ⟨p.1,hv.1⟩,(hw _).mpr ⟨p.2,hv.2⟩⟩,rfl⟩
  obtain ⟨l,k⟩ := (hw _).mp (A.refl _)
  rwa [(A.mono k).resolve_right (not_lt.mpr g)]

noncomputable abbrev lattice : Lattice G where
  le := A.Below
  le_refl := A.refl
  le_trans _ _ _ := A.trans
  le_antisymm _ _ := A.anti
  sup a b := (A.lub a b).choose
  le_sup_left a b := (((A.lub a b).choose_spec _).mp (A.refl _)).1
  le_sup_right a b := (((A.lub a b).choose_spec _).mp (A.refl _)).2
  sup_le a b c e f := ((A.lub a b).choose_spec c).mpr ⟨e,f⟩
  inf a b := (A.glb a b).choose
  inf_le_left a b := (((A.glb a b).choose_spec _).mp (A.refl _)).1
  inf_le_right a b := (((A.glb a b).choose_spec _).mp (A.refl _)).2
  le_inf c a b e f := ((A.glb a b).choose_spec c).mpr ⟨e,f⟩

theorem move {a b : G} (e : A.Below a b) : A.Below (a*A.top) (b*A.top) := by
  obtain ⟨x,rfl⟩ := e
  exact ⟨x.map D.rot,by rw [mul_assoc,← A.slide,mul_assoc]⟩

theorem translate (n : ℤ) (a b : G) : A.Below (a*A.top^n) (b*A.top^n) ↔ A.Below a b := by
  have k (x y : G) : A.Below (x*A.top) (y*A.top) ↔ A.Below x y := by
    refine ⟨fun e => ?_,A.move⟩
    have f := A.move (A.move (A.move (A.move (A.move e))))
    simp only [mul_assoc] at f
    rw [← A.left (A.top^6), (A.scalar _).eq,(A.scalar y).eq]
    simpa [pow_succ',mul_assoc] using f
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one,← mul_assoc,← mul_assoc,k]; exact ih
  | pred n ih => rw [← k, mul_assoc,mul_assoc b,← zpow_add_one,sub_add_cancel]; exact ih

theorem finite [Finite S] (a b : G) : {t | A.Below a t ∧ A.Below t b}.Finite := by
  by_cases h : A.Below a b
  · obtain ⟨x,rfl⟩ := h
    apply ((List.finite_length_eq S x.length).image (fun y => a * A.val x * (A.val y)⁻¹)).subset
    rintro t ⟨⟨y,rfl⟩,e⟩
    have k := (A.le_word y x).mp ((A.left _ _ _).mp e)
    exact ⟨_,D.size y x,by dsimp only; rw [← A.factor k,← mul_assoc,mul_inv_cancel_right]⟩
  exact Set.finite_empty.subset (fun t e => (h (A.trans e.1 e.2)).elim)

theorem grade (n : ℤ) (a : G) : A.ht (a * A.top^n) = A.ht a + 4*n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one,← mul_assoc,A.add,ih,A.four]; ring
  | pred n ih =>
    have h := A.add (a * A.top ^ (-(n:ℤ)-1)) A.top
    rw [mul_assoc,← zpow_add_one,sub_add_cancel,ih,A.four] at h; omega

noncomputable def house [Finite S] : letI := A.lattice; House G :=
  letI := A.lattice
  { ht := A.ht
    strict := fun _ _ h => (A.mono h.le).resolve_left h.ne
    shift := fun n => { toEquiv := Equiv.mulRight (A.top^n), map_rel_iff' := A.translate n _ _ }
    zero := fun v => show v*A.top^(0:ℤ) = v by simp
    add := fun n m v => show v*A.top^(n+m) = v*A.top^m*A.top^n by rw [add_comm,zpow_add,mul_assoc]
    inc := fun v => show A.Below v (v * A.top^(1:ℤ)) from ⟨[D.full],by rw [A.single,zpow_one]⟩
    cofinal := by
      intro u v
      obtain ⟨n,x,e⟩ := A.bound (u⁻¹*v)
      obtain ⟨t,h⟩ := A.stair n (6*n) (by omega) (a := u⁻¹*v) ⟨x,by rw [one_mul,e]⟩
      rw [one_mul,pow_mul, ((A.scalar _).pow_left n).eq] at h
      exact ⟨(6*n : ℕ),t,show u*A.val t = v * A.top ^ (↑(6*n):ℤ) by
        rw [h,zpow_natCast,pow_mul,← mul_assoc,mul_inv_cancel_left]⟩
    grade := A.grade
    left := A.left
    grade_mul := A.add
    sh_mul := fun n a x => mul_assoc a x (A.top^n)
    finite := A.finite
    scalar := fun a x => show a*x*A.top^(6:ℤ) = a*A.top^(6:ℤ)*x by
      rw [mul_assoc, mul_assoc, show A.top^(6:ℤ) = A.top^6 from zpow_natCast _ 6, (A.scalar x).eq] }

end Kourovka21128.Model

end

/-! ## Kernel -/

section

namespace Kourovka21128

def runTest (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => runTest p n && p n

theorem runTest_iff {p : ℕ → Bool} {n : ℕ} : runTest p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [runTest]
  | succ n ih => rw [runTest,Bool.and_eq_true,ih,Nat.forall_lt_succ_right]

def finTest {m : ℕ} (p : Fin m → Bool) : Bool :=
  runTest (fun n => if h : n < m then p ⟨n,h⟩ else false) m

theorem finTest_iff {m : ℕ} {p : Fin m → Bool} : finTest p = true ↔ ∀ i, p i = true := by
  simp only [finTest,runTest_iff]
  constructor
  · rintro h ⟨i,l⟩; simpa only [dite_eq_left l] using h i l
  · intro h i l; rw [dite_eq_left l]; exact h _

/-- Fixed width columns, numbered from the low end of the integer. -/
def col (n k i : ℕ) := (n >>> (k*i)) % (2^k)

def readCols (n k : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => col n k m :: readCols n k m

end Kourovka21128

end

/-! ## DualData -/

section

namespace Kourovka21128.Dual

/-- The interval and quotient tables from the F case in the supplied verifier.
These are just data. No correctness of the Coxeter group enumeration is needed. -/
abbrev S := Fin 105

def wrap (n : ℕ) : S := ⟨n % 105,Nat.mod_lt _ (by decide)⟩

def last : S := 104

def up (x : S) := col 0x100000000000000000000000000c00000000000000000000000005000000000000000000000000024000000000000000000000000110000000000000000000000000840000000000000000000000004100000000000000000000000020400000000000000000000000101000000000000000000000000804000000000000000000000004010000000000000000000000020040000000000000000000000100100000000000000000000000800400000000000000000000004001000000000000000000000020004000000000000000000000100010000000000000000000000800040000000000000000000004000100000000000000000000020000400000000000000000000100001000000000000000000000800004000000000000000000004000010000000000000000000020000040000000000000000000100000100000000000000000000c01000400000000000000000005028001000000000000000000022100004000000000000000000121000010000000000000000000d040080400000000000000000050002001000000000000000000302010004000000000000000001c0110001000000000000000000a88010004000000000000000004100400010000000000000000024042000040000000000000000124048000100000000000000000801040000400000000000000004404200001000000000000000021020000004000000000000000118200400010000000000000000808080000040000000000000004081400000100000000000000020008800000400000000000000100808000001000000000000000844010000004000000000000004010080000010000000000000020106000000040000000000000108428000000100000000000000810008000000400000000000004048000000001000000000000020a002000000040000000000001062002000000100000000000008181200000000400000000000040240000000001000000000000200a0080000000400000000000101840400000001000000000000808801000000004000000000004002010000000010000000000020190040000000040000000000100102000000000100000000000801210000000000400000000004001040000000001000000000020014400000000004000000000100321000000000010000000000800e0080000000004000000000400100800000000010000000002000c10000000000040000000010002040000000000100000000080010100000000000400000000400080400000000001000000002000220000000000004000000010000240000000000010000000080004a00000000000040000000400053000000000000100000002000344000000000000400000010000520000000000001000000080001c8000000000000400000040000280000000000001000000200000e0000000000000400000140a08044081000000001000000c090404104002000000040000048484004082010000000100000221210040082008000000400001089020000208041000001000008280880020401000010004000040814400001020010080010000200a04800000804200200040001e0b310c9200204010200010000acd21230408420840080004000696125068404084100200010003a223440f090001200040004001000a24000000004211000010009312d1003c2008042010000400461ca50003c04080442000010020008a40000400008802000040103874c0000e2090030400001008465d100000f8011041000004041cc948000003e204204000010203b80e0000000fc18004000041003e39000000001fa40800001080030500000000003402000004400081c000000000070080000120003fe000000000007fc000005ffffffffffffffffffffffffff 105 x.val

def weight (x : S) := col 0x46db6db6db6db6db6db492492492492492492492492492492492492492491249249249249249248 3 x.val

def join (x y : S) := wrap (col 0x68d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d19f468d1a3468d1a3468d1a3468d1a3468d1a3468d19f468d19f467cfa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d19f468d1a3468cfa33e7d1a3468d1a3468d1a3468cfa3466d1a3468d1a3468d1a3468d1a3468d1a3468d1a3466d1a3466d19b368d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d19b468d1a3468d19b368cda3468d1a3468d1a3468d19b468d197468d1a3468d1a3468d1a3468d1a3468d1a3468d1a32e5d1a3468d1972e8d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468cba3468d1a32e8cba3465d1a3468d1a3468d1a32e8d1a3464d1a3468d1a3468d1a3468d1a3468d1a3468d1a3268d1a3468c9a3468d193464d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3268d1a3468c9a3268d193468d1a3468d1a3464d1a3468d18f468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3463c7a3468d18f468c7a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c7a3468d18f468d1a31e8d18f468d1a3468c7a3468d1a3462d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3462d18b468d1a3468d1a3468d1a3468c58b468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3168d1a3462d1a3168d1a3462d1a3468d18b468d1a3468d187468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c3a3468d1a3461d1a30e1d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c3a3468d1a3461d1a30e8c3a3468d1a30e8d1a3468d1a3460d1a3468d1a3468d1a3468d1a3468d1a3460d1a3068c1a3468d1a3468c1a3468d1a3468d183068c1a3460c1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183468c1a3468c183068d1a3460d183068d1a3460d1a3468d1a3468d17f468d1a3468d1a3468d1a3468d1a2fdfd17f468d1a3468d1a3468d1a3468bf7f45fd1a3468d1a2fe8bfa345fd1a3468d1a3468d1a3468d1a3468d1a3468bfa345fbfa3468bf7efe8d1a3468bf7f45fd1a3468bfa3468d1a3468d1a345ed1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a345ed17b468d1a3468bda3468bda3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468bda3468d1a345ed1a2f68bda3468d17b468d1a3468d1a3468d177468d1a3468d1a3468d1a345dbba3468d1a3468d17745dd1a2ee8d1a3468d1a3468bba2ee8d1a3468d1a345dd1a2ee8d1a3468d1a3468d1a3468d1a2eddbba3468d1a2eddd1a345dbba3468bba2ee8d1a2ee8d1a3468d1a3468d1a345cd1a3468d1a3468d1a3468d1a3468d1a345cd1a3468d172e68d1a3468d1a3468d1a3468d172e68b9a345cd1a345cb9a3468d1a3468d1a3468d1a3468d1a2e5cd1a2e5cd1a2e68d173468d172e5cd1a345cd1a3468d1a3468d1a3468d16f468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a2ddbd1a345bd16f468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468b7a3468d16f45bb7a3468b7a3468d1a3468d1a3468d1a345ad1a3468d1a3468d1a3468d1a3468d1a3468d16b468d1a345ab5a3468d1a3468d1a3468d16b468d1a2d5ad1a2d5ab5a3468d1a3468d1a3468d1a3468d1a345ad1a2d5ad1a2d68b56b468b56ad68d16b468d1a3468d1a3468d1a3468d167468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d166ce8d1a3459d1a3468d1a3468d166ce8d166cd9b3a3468d1a3468d1a3468d1a3468d1a2ce8d1a2ce8b3a2cd9b3a2cd9b3a2ce8d1a3468d1a3468d1a3468d1a3458d1a3468d1a3468d1a3468d1a3458d162c68d1a3468b163468d1a2c68d1a3468d1a3468d1a3468d1a3468d1a3468d1a2c68d162c68d1a3468d163468b163458d1a2c68b1a3458b1a3468d1a2c58d1a3468d1a3468d1a3468d1a3468d15f468d1a3468d1a3468d1a2bd7d1a3468af5ebe8d1a3468afa3468afa3468d1a3468d1a3468d1a3468d1a3468d1a3468d15f457d1a3468af5f457d1a3468d1a2bd7d15ebe8d15f468d1a3457afa3468d1a3468d1a3468d1a3468d1a3456d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468ada3468d1a3468d1a2b68d1a3468d1a3468d1a3468d1a3468d1a3456d15b468d1a3468d1a3468d1a3468d1a3468ad5b456d1a3468ad5b468d1a3468d1a3468d1a3468d1a3468d157468d1a3468d1a3468d1a3455d1a3468d1a3468d1a3455aba3468d1a3468d1a3468d1a2ad5d157468d1a3468d1a2ae8d157455d1a3468d1a2ae8d157455d156ad5d1a3455d1a2ae8d156ae8d1a3468d1a3468d1a3468d1a3468d1a3454d1a3468d1a3468a9a3468d1a3468d1a3468d1a3468d1a3468a9a2a68d1a3468d1a3468d153454d1a3468d1a2a68a9a3454a9a3468d1a3468a953454d153468d152a68d153454d1a2a54d1a3468d1a3468d1a3468d1a3468d1a3468d14f468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3453d1a3468d1a29e8d14e9e8d1a3468d1a3468d1a3468d1a3468a7a3468a74f453a7a3468d1a3468d1a3468d1a3468d1a3468d1a3452d1a3468d1a3468d1a3468d1a3468d14b468d1a3468d1a3468d1a3468a54b452d1a3468d1a3468d14b468d14a952d1a3468a5a3468d1a3468a5a2952d14b452d14b468a5a3452a54b468d1a3468d1a3468d1a3468d1a3468d1a3468d147468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a28e8d1a3451d147468d1a3468a3a3451d1a3468d1468e8a347468d1a3468d1a3468d147451d147451a347451a3468e8d1a3468d1a3468d1a3468d1a3468d1a3468d1a3450d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468a1a3468d143468d1a3468a1a2868d1a3468d1a3468d1a3468d1a3468d1a2850d142850d19f468d1a3468d1a345dd1a3468d1a3468d1a3468d13eee8d19f467cfa345dd177468bba3468d1a3468d1a2ee8bba3468d1a3468d177468bba3468d1a3468d1a3468d1a3468bb3eee8d1a34689f773e7d176ee8d1a2ee8bba34689fa3466d1a3468d1a2fe8bba3468d1a3468d1a3468d1a2ecebfa2fe6d19b368bba2ee8d177468d17efe8bfa345dd17745fd17f468bfa2ee8d177468d1a3468d1a3468d1a3468d13aeddbf7f468d13a75fcda2eddd17efddbf77468d13b468d1a3268d1a345fd1a3468d1a3468d1a3468d1a3468bf3745fd1a3464d1a3468c9a3268d1a2fdfd17f468d1a3468bfa2fe8d17f468d1a3468d1a3468d1a3468d1a3468d1a2fe8d136fe8d1a2fcdbf93468c9a2fdfd17f468d1a26e8d1a32e8d1a3460d1a3468d1a3468d1a3468d1a3468d1a344ccba3068c1a32e5d1a3468c1a3468d1a3468d183068c1a3460c1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c133468c1a3465c133068cba3460d183068d1a344cd19f465d1a3468d17f468d1a3468d1a3468a9a3468d19efdfcb2f467cfa3465cba3468d1a3468bf7f45fd153454d1a2fe8bfa345fd1a2a68a9a3468d1a3454d153468a953468bf9f2dfbf52a68977e5e7d196a54bf7ea5fa9a345497a3466d1a3468d1a3468d1a3468d1a2be8d1a3468d1a3466d1a344aaf9b368d15ebd7d1a3468d15f468d15f468d1a3468d1a3468d1a3468d1a3468d1a3468d1a2be8afa3468d12abe8afa3468d19b35795a2bd7d1a2be8d1a3468af2b467d1a3468d1a3068d1a3468d1a3457d1a3468d1a3467d1a3067af273e0d1a2bd7afa3460d1a2be8d1a2be8c183460d1a3060d1a3468d1a3468d1a3468d1a3457d15f468d1a2bc9c15f460d1a33e09327457afa3057c183468d15e4e8cf9b468d1a3468d1a345cd1a3458d1a3468d1a3468cf9b468cf9b3c8cd62c68d172e68b163468d1a2c68d1a3468d172e68b9a345cd1a345cb9a3468d1a2c68d162c68d1a3466cf62e5cb162e48cd9e468b173458b172e5cd1a2c48d1a3368c9a3468c1a3468d1a3468d1a3455d1a3468d1a3364c1a3360cd1f468d1a3268c983468d156ae8d1a3060d183468c183468ab57455d1a3468d1a3468aba3455d157468cd83064ab83455cd1f047ab57268c157060aba34558fa3468d1a3462d1a3468d1a3468d163468d1a3468d1a3468d1a3468d163446b18b468d1a2c58d1a3468b1a3468c58b468d1a3468d1a3468d1a3468d1a3468b1a3458b1a3468d1a3458d1a2358d163462b1a2368d162c62d1a3468b11b468d197468d1a3468d177468d1a2c68d1a3468d1a345dbba32e5d1a2c68b1172ddd1a2ed8b1a3468d163468bba2ee8d1a3468d1a345dd1a2ee8d1a3468d163468b163468d1a2edd8ba3458b1a22ddcb63445bba2c58bba2ee8d1622e8d1a32e8d18b468d1a3468d16b468afa3468d1a3468d1a3465cb5ebe8d18b2c4af5f468d16ad57d1a3457d1a3162d1a345ad1a3468b56b468b56ad68d1a3468afa2be8d1a3457af96be8c56b465b512be8895ed5aaf8ad5ab5a2bc4d1a3468d1a3468d1a345dd1a3468d15f468d1a3468d176ee8d1a2bd7d1a345daf0ebe8bba3468afa3468afa2ee8bba3468d1a3468d177468bba3468d1a3468d15f457d1a3468870eed7d1a3468bb76bd7d10e1e8d15eee8bba345787a3468d193468d1a3468d173468d1a2be8d1a3468d1a3468c9a3457af73268d15ebc2b993468d15f468d15f468d1a345cb9a2e68d173468d172e68d1a3468d1a2be8afa3468d15ebe88573468b97325785a2bc2d1a2bdcb973468af0b468d1a3463d1a3468d1a2e68d1a3468d1a3468d1a3468d1a3468d1a2e68d1a3468b9071e8d1a3463d1a31e8d1a3468b97345cd1a2e68d1a2e5cd1a3468d1a3468d1a3468d1a3468d1720e8d172e63d17346883a3463b972e68d1a20e8d1a3464c7a3468d1a2ee8d1a3468d1a3468d14b468bb77268d1a3468c9a2ee8bb931c0d1a3468c7a3463d17745dd1a2952d14b468bba345dd1a3452d1a3452a54b468d1a295dbb77263d1a295d814b252bb03452c77695dd14a940d1a3468d1a3468c1a3468d1a3468b1a3468d1a3468d1a3468c1a3460b182c58d1a3468d0fec68d1a3458d1a3060d183468c183468d1a3468d1a3468d1a3458d1a2c58d1a3468d181fe8d0fec68b18303fd1634687f63060d1a34587fa3468d1a3468c3a3468d1a345ad163468d1a3468d1a3468d1a3468d163458b16b468d1a2c3eb5a3468b1a30e8d1870e8d16b468d1a2d5ad1a2d5ab5a3468b1a3458b1a3468d1a3458d1a2c3ed162d5ab1a1f68b4fac61b56ad68b0fb468d1a3468d1a3468d1a3468b5a3468ada3468d1a3468d1a3468d1a3468d1a2d68d1a3468b4f7468d1a3468d1a3456d1a2d68d1a345ab5a345ab56b468d1a3468ada2b68d1a3468d1a3468b5a345ab5a345ad0f5ee8ad6ad5ad159ee8d1a3468d1a3468bfa3468d1a3468afa3468d1a3468d17efe8bf5ebe8d1a3457af5f468d1a343cbfa2fd7d1a3468d17f45fd1a2fe8d1a3468d1a3468d1a3468afa2be8d1a343cafa1e5fd1a345fbef2be8af5f45f79a2fe8d1a2bbcd1a3468d18f468d17f468d1a3468d1a3455d1a3468d1a2fdfd17f468d157468d1a3463c7a3468beeeadfc7a3468d1a2fe8bfa345fab57455d1a3468d1a3468aba3455d157468bfa345f77a3455beeefd5ab571e8beef45faba345577a3468d1a3468d1a345ed1a3468d1a3468aba3468d1a3468d1a3468d1a2ae8d1a3468d1a3468d1a2abad17b468d1a3468bda3468bd56ae8aba3468d1a3468d157468aba2ae8d1a3468d15746875a2ae8ab56aded1a1d68bd57468aaeb468d1a3468d1a345fd1a3468d166c68d1a3468d1a3468bf7f45fd1a2c68b163468d1a3458b1a2fdfd0e6ce8d1a3459bfa2fe8d17f468d166ce8d166cd9b363468b163468d1a2fe8b17efd8b1a1cdfbf62cd8b3a1cb9b37ecd9b361ce8d1a3468c7a3468d17b468d1a2ce8afa3468d1a3468d1a3468d15ebe8d1a3457af5f1e3d1a3457c77acb8d1a3468b3a2f68d1a2f68d1a2cd9d1a2cd9b367468afa2be8d1a3457afa2be3d1a2f59c75ebd9aee34597166f59b366bb8d1a3468d1a3461d1a3468d1a3468d1a3468a9a3468d1a3468d153468d1a3468d1a3468d1a30e8d1a3468d0df454c387468d1a3468d1a2a68a9a3468d1a3454d153468a953468d1a3468d151be8a9a2a68d186a54c3a1be8a9a34546fa3468d1a3468d183468bba3468d1a3468d1a3468d1a2eddd183468c1a3068bba2ee8d177068d1a3468d1a3436c177068d183068d1a2ee8d177468d1a3468d1a3468d1a3468d175b36d1a3068d175b60c1a2eddd183436c177468d0db468d1a3468c5a3068d1a3468d1a3468d1a2a68d1a3468d1a3054d183460c5a3168d1a3460d1a3468d1a3454c0d7160d1a3060d1a3468a9a2a68d1a3468d153454d1a2a54d1a3460c1a3435a9a2a606b83462a9530686b82a68d151ae8d1a3468d18b0e8d1a2ee8d1a3468d1a3468d1a28e8bb77468d1a3468d18aee2bba345dd187468d1a3468c377134c3a3468a3a28e8bba345dd147468a3a3468d1a28d1d1468ddbb77468c58745dbb8a8e869768e1a2d28dda3468b4d1a3468d1a3461c1a3468d1a3459d1a2b68d1a3468d1a3468c1a3460d183468d1a3468d1830d6d1a3459b387060c2cf468c183468d1a3459b3a3459b366ce8d1a2b68ada3468d183068d1830e8b383060b386cd667659e0b366cd667a3468d1a3468d1a2fe8d173468d1a3468d1a3468d1a345fbfa2fe8d173468d1a345cb9a3468d17efe8bfa3468d1a3432b97ee68bf73468d172e68d1a3468d1a3468d1a3468d17f46864cb468b8cafdfb9a345cd17efdc6573468d0cb468d1a3468d1a3468bda2e68d1a3468d1a3468a5a3468d1a3468d1a2e68d1a3468b972968d1a3468bda2f68d1a3468b8c695ca57ae68d1a2e5cd1a2968d1a2952a5a3468d14b468d172e68d0c6e52a57296863a295eb8c6e68a5498e8d1a3468d1a3460bfa3468d16b468d1a3468d14b468d17efe0bfa3068c1a345ad1a3452c16ad5fbfa2fe8d183068c17e930c14afe8b56b468b56ad52d1a3452a54b468d1a295fc182fdfc16a95f60c3052b54ad30bf8185ab54a930d1a3468d1a3468c1a3468b9a3468d1a3468d1a3451d1a3468c1a3460b983468d1a2e5cd183468d1a3468d1a3060a382e5cc0bf451b9a3468b9728e8d147468d1a3451a3a28d1d18305cb98345cb98302fd146e51c1457afb9468d15fa3468d1a3468d1a3468d1a2de8d1a3468d1a3452d1a3468d1a3468d1a3468d1a3468d14b468d1a3468d1a3468d1a3468a54b42eb7a3468b7a2de8d14b468d14a952d1a3468a5a3468d1a3468a5a2952d0bb452d14ade85d6f452a4bb468d1a3468d1a345fbda345bd1a3468d1a3468d147468bf7f45fd1a3468d1a3468d1a3468d1a2fdfbd7ef68d1a28e8bf7afd1b6b7468d16f45ba3a3451d1a3468d1468e8a346fe8d17efe8d17afdfbf46dd1bd46fada2b6dd1a3456e8d1a3468d1a3468d1a345cd1a3468d1a2ae8d1a3468d1a3468d1a345caba3468d172e68d1a3468ab57468d1a3468d172e68b9a342caba2adcb9a3468d1a3455d1a2ae8aba3468d1a2e2cd1a165caba1655ab73468ab72e2cd1a2aacd1a3468d1a3468d1a345dd1a2d68d1a3455d1a3468d176ee8d1a3468d15745db577468bba2d5ad156ae8d1a2ee8bba3468b5a3468aaaed55bb6ad5ad1a3468aba3455d157468bb76ee8aba2d55baaed55aaaeedab556eda576b45557a3468d1a3468d1a3468d1a345ad1a3468d153468d1a3468d1a2a68d1a3468d16b468d1a345ab5a3468d1a2a68a9a3468d16b468d1a2d2ad152d5ab5a3468a9a2a68d152a68d1a3468d1a2a2ad152d2ad1a2d54556b454b4aad68a8ab468d1a3468d1a3468d1a345bd167468d157468d1a3468d1a3468d1a3455d1a3468d1a3468d1a3455ab66ce8d1a3459d1a3468b76ead5d0a6cdbd166cd9b3a2ae8d157455d1a3468d1a2ae8d156cd5d1554d5b3a2ca9b36d4d9b3554e8d1a3468d1a3468d1a2edcd1a2ce8d1a3454d1a3468bb77468a9a345cd1a2ee8bb72e5dd1a3468d1a2cd9a976a5db372e68b9a345cbb52ca8b9a2cd9b366a68a9a3454a9a345dbb76e5ca952e28bb52e59baa2a59b2a2e28b366a28d1a3468d1a3468d1a3468b96ed68d1a3468d1a3468a1a3468d1a3468b9a3468b5a2e5cd1a2d5ad1a3468d1a3468d1a2e5cb572ddbb96ad5bb89ed5ad1a2868d1a3468d143450d1a345cb9a2d5cb96ad5cb76ae5ab56ee274f6a8504fa3468d1a3468d1a3468d1a345ad1a3468d1a3468a3a3468d1a3468d1a3468d16b468d1a345ab5a3468d1a3468d147468d16a8e8a3a2d5ad1a2d26b5a28e8d1a3468a347451a3a3468d1a345ad1a2d5aa3a13684d6a8d14d69351a29b468d1a3468d1a3468d1a3468b567468d1a3453d1a3468d1a3468d1a3468d1a2d68d1a3468b56b468d166ce8d1a3459d1a2d68d1a345ab566cdab496cd9b3a3468a7a3453a7a3468d1a3468b5a2cdab5a2cdab3692d9b3692a5b34d2e8d1a3468d1a3468d1a3468d1a2ce8d1a3468d14b468d1a3468d1a3468d1a3468d1a3452d1a3468d1a2cd9d1a3468b3a2952d14b468d1a2cd9d1a2ca4b367452a54b468d1a2968d1a3468d1a2959a54b424d093424b366959b292924d1a3468d1a3468d1a3468d1a3459d1a3468d1a3451d1a3468d1a3468d1a3468d1a3468d1a3468d1a3459b3a3468a367468d147451d1a3459b3a28d9b28ece8d1a3451a3a28d1d1a3468d1a3468b3a3451b346cd1b28d1d1b28d1d147a3468d1a3468d1a3468d1a3468b3a3468d1a3468d143468d1a3468d1a3468d1a3468d1a3468d1a3468b367468d1a2ce8d1a3468d1a3468b366868b366ca2d1a3468d1a2868a1a3468d1a3468d167468d167459d166cd9a08aca2a08b468d1a3468d1a3468d1a3468d1a2c68d1a2a68d1a3468d1a3454d1a2c68b163468d1a3458b1a3468d163454d153468d1a3468d1a3468a9a2a68d1a3468d087454b162a54d1a3468b1a342143a10e8a963458a952c58a9a2a68d0850e8d1a3468d1a3468d1a3468d1a3468d1a2ae8d14b468d1a3468d1a3468aba3468d1a3452d1a3468ab57468d1a3468d1a2952d14b455aba2ae8d1a3452d1a3420a54aae8aba2968d1a3455d1a1068414aaa0ab4b452aba2955d149020d1a3468d1a3468d1a3468d1a3468d15f468a9a2968d1a3468d152bd7d1a3468af5ebe8a5a3468afa3468af53454d1a3452a5a2968d1a2a68a9a3468a5a3454a47e957a953452af5f457d152a52a948fd7a55cfd4a55ea52a9a291f3fa3468d1a3468d1a3468d1a3468d163456d1a29d2d1a3468d1a3468d163458b1a3468d14ac58ada3468b1a3468d1a2b68a54b452d1a3468d1a3468a74b468b14a91eb15a9d3a5a3458d1a2c58a562952b14ac52ac7ac56a54e9d23c7b468d1a3468d1a3468d1a3468d1a2c57d157468d147468d1a3468af5ec55b162bd7afa3458b1a2bd5ab62be8d1a28e8d1a3451d146ad5d157468a3a3451d162ad7b0768d5a346bd7b15ead8b156c55ae76a9daf46c1da346ad1a274ee8d1a3468d1a3468d1a3468d1a3468d15b454d1a28e8d1a3468a9a3468d1a3468d1a3468d1a2b68d1a3468a9a2a51ada3468a3a28e8d153454d147468a3a2a68a95a89ca9468e8d1a3468a953454d1528e8a350e56a2728d4a344e1cd1a3468d1a3468d1a3468d1a3468d1a3455a94f468a1a3468d153468d157468d1a3468d1a3468d156ae8d153454d1a3468d1a3468ab56a55a943453d1a2854ab529d5a86e9d0d1a3468ab52a55a956a55ab56a54a756a50374e81b37a3468d1a3468d1a3468d1a3468d1a3468d1a29e8a3a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d147468d1a28e8a3a3468d1a3451a7a28e8d1a3453a34699aa3a3468d1a3468d1a3468a3a28e8a34e8d1a34cd51346b468d1a3468d1a3468d1a3468d1a3468d1a3468a546868d1a3468d1a3468d1a3468d1a2968d1a3468d1a3468d1a28e8d14a951a547468d1a3450a3a2951a1a2952a5468d0a267468d1a3468d14b452a546951a546951a2668513264ce8d19b468d1a3468bfa2ee8d1a3468afa3468d1a3468bb3afe8bf2abe6cda2ed7875f45dd1a343cbfa2fd7d17745dd17f45fd1a2fe8bba345dd1a3468d1a3468afa2be8d1a34188775e5fd1a344e9cf2568870f45f7976fddd1a2b98d19f468d1a3468c1a345dd1a3468d15f468d1a3468d13eee8c19ebc9cf8345daf0ebe8bb83468afa3468afa1b60bb83468c183468d177468bba3468d1a3468d15f457d1a3468865db57d1834689eda4c9d10e1e8c15db60bba34572fa3468cba3468d183468bba3468d163468d1a3468d1a2eddd1332e8c1630588b96ee8d175fd8d1a3468b1a3436c177068d183068d1a2ee8d177468d1a3468b1a3458b1a3468d175b16d1a1fd8d115b4c7fa22ddd0fec36c177468b05b468d1a3268d1a345fd1a2e68d1a3457d1a3468d1a3468bf3745faf5ee64d1a2bd78573268d1a1e5fd17ebe8d1a34686572fdcd17ee68d1a2e5cd1a3468d1a3457d15f468d1a1e57d055968d17194d790b45785a2fbcb8cae68d15cae8d1a3468c7a3468bfa345cd1a3468d1a2ae8d1a3468d17efe8bfa345caba3468d1720e3d1a345f7756fe3d1a3468d0cae5fb9a2facaba2adcb9a3468d1a3455d1a2ae8aba345fd1a1914d1a1632777d655ab0745f777192cd1a2a94d1a3468d1a3168c1a3468d1a3468b1a3468a9a3468d1a3468c153460b182358c5a3468d0fec68d1a3458d153035c583468c183468d1a2a68a9a3468d1a3421d152c58a953468d181fe8d04d0e84381abfd11aa547f61ae0a9a342127a3468d1a3468c3a3468d1a345ad163468d153468d1a3468d1a2a68d163458b16b468d1a2c3eb5a3468b1a1be8a9870e8d16b468d1a2d2ad152d5ab5a346843a2a58b152a68d1a3458d1a1092d086d2ab1a1f5454fac37b4aad68424b468d1a3468d1a3468bda2e68d1a3468d157468a5a3468d1a3468d1a2e55d1a3468b972968d1a345575a2f68d1a3468b8c695ca579655d156e5cd1a2968d1a1052a557455d14b468d171668d046e20a4b105563a293ab8c5668a4808e8cf9b2e8d1a3468bfa2edcd1a2cd8d1a3454d1a34689f3afe5979b3c8cd622e5bb72e5db16345fbfa1cd9a976a5db2cae5fb9a2fdcbb52ca8b9a2cd9b3650e8a962c54a9a344e9f159324286e109d2e4598aa2a3972a1928b365090d1a3368c98f468c17f45dd1a2d68d1a3455d1a2968d17674dc17f360cd1f45db5772638182d5abeeeadfc7a1b60bb82fd2618295faaaed55bb6ad5aa5a3468414a955d1574529cd9b4d7782d209c3d84740ae05a60edb30576a9201fa33e8cba3462d182fe8d1a345ad1a2be8d153452d1a33dfbf325d7939f062cb12bd7d14b05ab4f2fe8bf5ea606b8b05fa4c3052bfa2d2ad152d5ab54b468a948fd2af52a68a4f24cc797daaaa52d80e934a21f54c1e3560aad523e3b467cda3268d1a3068d1a2e68d1a2c57d157468d147467cd930679526447b162bd7857323fb1a2bd5ab62be8c1828e0b97302fd145655d156e5ca3a3451d162ad7b0768d5a3465497f0963fb0b24479236a9d8545f9d5ebd651a2746e8d1a3468d1a3468d1a3468b7a2ce8d1a2ae8d14b468d1a3468d1a3468aba3468d1a3452d1a3468ab56cd9d1a3468b3a2952d0badd5aba14d9b7a2ca4b367420a54aae8aba2968d1a3455d1a1059414aa8caa934245365729b29100cd1a3465d1a3161d1a345dd1a2d68b15f455d1a3451d176ee8cb96bd7b156345890ebe8bb61f5aaf56ad8af86ee26987468b547451aaaed55bb6935ad147458ab5ec1da3568d1870e2d7ab19f558aae21daa2e1a67c75a26569a89d17a3468d1931e8d1a345ebb73468b3a2be8d153452d1a2eddc9a2a57af73268bb5e1c28303468d15f1deb2e2a5da976cdc634ae52bd72ed4b2a2e68b292cd9a948fd2af52a68a50e1dd8506a5462a201f849218aa891c2862a2ca43e2b468d1a3468d1a3468d1a3468b5a3468ada2a68d147468d1a3454d1a3468d1a2d68d1a3468b4f7468d1a3454d1528d6d1a2d51d14745a55a2a5a4d6b451d153454ad44e54a347468d1a345455a2a5a5547426a825ed13899526a2704e8d1a3468d1a30e0bfa3468d16acd8d15b468a74b468d17efe0bfa3058c162c5ad1a34527ef9edfbfa1cd9c383061677e930c14afe8b56acd9b5692a4b366c52a47ac56a74e95fc0fefdf7efa93960c1fa47c91e8872cd8254a90f08d1a3468d18f468d17ef68d16f459b15f455d1a3451d1a2fdfd17ebd7b156c58af5ebe3c762c6878edd3971a3468a366fdebf46dadab57429b36e8d9b28ecd8ab5ec1da3568d1795ec3c7762c3a72ede1d5275c51721d1ad528d19d0fa3468d1a3462c383468bb73468b3a3456d153468a3a2eddd182a68c173062bb8aedcb977061ada3468b365bb66ad19dcb9817e8a372ed4b2a2e51b3651d9a9a2a56a272a51a375b36b971ab7b8a1b355f65a2838cd1865ea11a3381b468d1a3468d1a305fbda2e5bb5a3468d1a3468a546868bf7f05fd182e60d1a2d68b972960b56afdfbd7ef68c1828e064c582f5cb6e5ab56ee274d6a951a1a2952a5468d0a266fe0c0c9960b4c593060bd726629982d5e153a632642e8d1a3468d1a3468d1a2edcb76ace8d1a2ad4a7a3450bb77468a9a345caba2edabb72e5dd16ad68ab56cd9a976a5db372e5ab96edac56a94a84f692d9b28aa55a94ead4374e85dbb76e2ca8a962856a962956a152552a13844a88d84d1a3468d1a3468d1a3468d1a2d59d1a3468d14f451d1a3468d1a3468d1a3468b5a3468d1a2d5ad1a3459b3a3468a367468b547451d16ad59b369325b28ece8d1a29d1a34cd51d1a3468d1a2d68b36ad51b29aca64a8d1a64a0d19a07a3468d1a3468d1a3468d1a3468b3a3468d1a3452a343468d1a3468d1a3468d1a3468d14b468d1a3468b367468d146ce8a54a8d2a3a3468b366851b2911a2d14a952a34685133a3468d1a3468a566952a2928a4a2911a33289182320b468d1a3468d1a3468d1a3468d1a2c57ad56a53a546868d1a3454af5ec55b162bd7afa2958b15abd5ab62bd4d1528d6d14a951a546ad5a956a50a34e951a08501f3c74e1b3466bd7b15eaa142810a03e7501d3e70f1d3864d9a32040e8cf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 7 (x.val*105+y.val))

def cut (x y : S) := wrap (col 0x2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098380000000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012400d000000000007002e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250000006800000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046000058000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e340160000000002000000000000000000260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c0100000000000000000000000000b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229000000000000b000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000362e3c00000000000000006000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008600c0014000002e000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc00000000060000000000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a80003800000000000018000000098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000800004c000000000000480000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000960000000000000000010000000000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138000003c000000000000400000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002680000000f00000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00000150e000000000c0000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680000000000000c0000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000c00000000000900040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000600000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000000000000200000000000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000002800000540000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000000000000000a0000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017800000000000000500000000018680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200000002800000001400000008002a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a000000000008000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000038000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000160040000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000389000000200000000000000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c00000000000b0a0000000000030000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c00000000000000780003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d80000000000000000e00a00000000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0000000000000d0e00000002c0000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000560000000000001e0000008000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8000000000000000000000380000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000001422000040000000000000000340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000a000000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e000000000000000000a00007000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007800000000000000000000000800000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880000000000000000000005002800000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000007850000400000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000022307800000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c00000000000000000000000400000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c800000000000000000000000a08000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000000000038000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e00000000000000000000000004000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b80000000000000000000000001800000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198000000000000000000000000004000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000003800028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007200000000000000000000000000001c000200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c000000000000000000000000001c0060000182000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000080a0010000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000200040000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000000000000000000000000000000c14200000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000880000000000000000000000000000000000020004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148000000000000000000000000000000000000181c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670120000000000096027800000000920000000000000040000003400000000002e00000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb2c000000000098000450000000011000000000000040000000000e0000000002c000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188000880000000d40006800000011800000000000000000003800000000001600000000098000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033000002380000004e0002400000004a00000000000000003c000000000000000001a000000000c00000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064000000080000009a00042000000000023800000000000000000000000000000000050000000001e0000000000000054000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000c2000000001a00660000000000007c000006e0000000000000000000000058000000000020000000000000000060000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000015800000000006600000000003d00780000070000000000000000000000000000000000000080000000000030000000000000000000000900000000000000020000000000000000000000000000000000000000000000000000000003180000000000000007002080000000000ec0008000000000000000000000000000000000000000000e00000000000000280000000a0000000000000000000078000000000000000000000000000000000000000000000000000000060931e60000000006001b2f00019bf000003500000002e3c0001c0000d0000b0000000000000000000040000000000014000000000000000060000000000098000000000000000000000000000000000000000000000000000000000ae0250084e000092f00430002200000001d0000f800000c150000000003400000000001400000001c0000000b8000000001c00000002c000000000000000000200000000000000000000000000000000000000000000000000000001624008a0004600fdc80000003e0000e80008401e000000000588001a00000002c0000000000001c000000000026000000020000000001200000000000000000008000000000000000000000000000000000000000000000000000002ecf9c020000001b00000140000022c300ac00000d00000000000305c80f0000000140001600000000000000000000000000060000200000000000000000000000002c000000000000000000000000000000000000000000000000005e0000000000000000000005a01c000001d0000c40000000000000000000000000000000000000000000000000000000000000140000000380000000a000001100000000000000000000000000000000000000000000000000000000a80004b0001ab700000280001500427c01b000001c0000000000000000009901c280000000900000000000000000c00000000000000100000000480000000000000010000000000000000000000000000000000000000000000000017c0000135d80000002d9cc80007201e00012c0300000000000000000000000000c15283c0000000000001c00000000000a000000000000004000000200000000700000000000000000000000000000000000000000000000000000029800000000000000000000004a000003c00d8000680000000000000000000000000000000002000000000000000000000000000000000800000060000000000000000080000000000000000000000000000000000000000000000005100000000001a2f5a00000009919d0070000346400000000000000000000000000000001a2c480000038000000000c00005000000000000000000182000000000040000000000000000000000000000000000000000000000000000b800000010400000c9880009c028910802c000002f000000000000000000000000000000000002a50890140000000000000000005000000400000000018000000000d0000000000000000000000000000000000000000000000000016800000000447cc0000569c0004a0003d00a80004c0000000000000000000000000000000000000000000090f1c2c4000000280000000000100000000180000000000240000000000000000000000000000000000000000000000002a80000000000023bb7401629560000000000004074d800000000000000000000000000000000000000000000000000284478d181c000000000416000000000000000000000040000000000000000000000000000000000000000000520000000000000000020315cc1200000101f3c000190000000000000000000000000000000000000000000000000000000000000111e3860a0a00400000800000000000200000000000000000000000000000000000000000000000a0000000000000000000000013a20000000006c01900000000000000000000000000000000000000000000000000000000000000000000000000284000800000000000000080000000000000000000000000000000000000000000016c0000000000000000000000005200000000002e5a9c00000000000000000000000000000000000000000000000000000000000000000000000000030384000000000000000a00000000000000000000000000000000000000000002c800000000000000000000000001cb866a5425488d10000000000000000000000000000000000000000000000000000000000000000000000000000000004060a101c3040608000000000000000000000000000000000000000000068cf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 7 (x.val*105+y.val))

def upper (x : S) : List S :=
  (readCols (col 0x6800000000000000000000000000000003467000000000000000000000000000000034660000000000000000000000000000000346500000000000000000000000000000003464000000000000000000000000000000034630000000000000000000000000000000346200000000000000000000000000000003461000000000000000000000000000000034600000000000000000000000000000000345f0000000000000000000000000000000345e0000000000000000000000000000000345d0000000000000000000000000000000345c0000000000000000000000000000000345b0000000000000000000000000000000345a000000000000000000000000000000034590000000000000000000000000000000345800000000000000000000000000000003457000000000000000000000000000000034560000000000000000000000000000000345500000000000000000000000000000003454000000000000000000000000000000034530000000000000000000000000000000345200000000000000000000000000000003451000000000000000000000000000000034500000000000000000000000000000d19eecf0000000000000000000000000068cd7eece0000000000000000000000000000d192fcd0000000000000000000000000000d19704c0000000000000000000000003467cb7ea4b0000000000000000000000000000d19abca0000000000000000000000000068cf82bc90000000000000000000000003467cd72c480000000000000000000000003466c982ac70000000000000000000000000000d18ac460000000000000000000000000068cb76c450000000000000000000000003465c56abc40000000000000000000000000000d176bc30000000000000000000000000068c972bc20000000000000000000000000000d18ee410000000000000000000000003464c7769400000000000000000000000000000d182c3f0000000000000000000000000068c36ac3e0000000000000000000000000000d16ab3d0000000000000000000000000000d17ebbc0000000000000000000000000068c77eabb0000000000000000000000000000d17aaba0000000000000000000000000068bf66c390000000000000000000000003463bd66bb80000000000000000000000000000d186a370000000000000000000000000000d182eb60000000000000000000000000068c582a350000000000000000000000003462c3768b40000000000000000000000003461c166b330000000000000000000000000000d17ee320000000000000000000000000068bd729310000000000000000000000003460bf6a9300000000000000000000000000068c1728af0000000000000000000000000000d16e92e000000000000000000000000345fbd6e8ad0000000000000000000000000000d172aac0000000000000000000000000068bb6aaab0000000000000000000000000000d16aa2a0000000000000000000000000068b766aa9000000000000000000000000345db966a28000000000000000000000000345cb76a8270000000000000000000000000000d16a8a60000000000000000000000000068b5669a50000000000000000000000000000d1669240000000000000000000000000000d1668a30000000000000000000000000000d1668220000000000000000000000000000d162a210000000000000000000000000000d1569200000000000000000000000000068af5291f0000000000000000000000003458ad4e91e0000000000000000000000003458af5689d0000000000000000000000000068ad5289c0000000000000000000000003455a94e81b0000000000000000000000000000d14e89a0000000000000000000000000068a546819000000000000000003466bf76bce950de18000000000000000003467c176bcf930db17000000000000000003465c176c4c8afdb16000000000000000003464bf72bcd84f1915000000000000000003463bf72ac176c9614000000000000000003462c162a467ed5093000000000000000003461b562a3e6ea909200000000000000000345eb95693a62b1011d19f365bf76e59b1527ce97222b964a1090d19b263c17eedaab4a74d8f01db660ad00fd19f2e2c17ed57a94a64b9311e3560a8f8ed19f364c172c57ab46549911e13f5eb0e8d00000000000000000345bb35692e529100cd197161bb6ac57ab46345890df345698e8bd1931debb72cd7a94a1c28301c315090f8a00000000000000000345aad528bd5498e09d18705fb566c56a749fbe7ae59b04a90f08d18efdeb766c57ab45e3b74e5c2d528ce87d18b0e0bb72cd6a945bb66ad19af508ce06d182fdeb96ed52a34193160bd72d4e98c85d176e5bb566ad4a74162b54a54274a88d8400000000000000000345ab34e8a64a8cd03000000000000000003459a5468244688c82d162bd6ab529d2a3410a03e78e9c3668c8100000000000000000000000000000000000 140 x.val) 7 (col 0x110842108421084210842108421084221484310a6310a62148621484290a6210a6310a6290c4290a6310a421084298c5310aa5294a52954a528aa5154a529452a80 5 x.val)).map wrap

def rel (x y : S) := join x y = y

theorem tables : finTest (fun x : S => finTest (fun y : S =>
    (up (join x y) == (up x &&& up y)) && ((up x == up y) == (x == y)))) = true := by
  decide +kernel

end Kourovka21128.Dual

end

/-! ## DualTiles -/

section

namespace Kourovka21128.Dual

/-- Semilattice laws via intersections of packed upper sets. -/
theorem encode (x y : S) : up (join x y) = (up x &&& up y) ∧ (up x = up y ↔ x=y) := by
  have h := finTest_iff.mp (finTest_iff.mp tables x) y
  simpa using h

theorem inject_up : Function.Injective up := fun x y => (encode x y).2.mp

theorem assoc (x y z : S) : join (join x y) z = join x (join y z) := by
  apply inject_up; simp only [(encode _ _).1,Nat.and_assoc]

theorem comm (x y : S) : join x y = join y x := by
  apply inject_up; simp only [(encode _ _).1,Nat.and_comm]

theorem idem (x : S) : join x x = x := by
  apply inject_up; rw [(encode _ _).1,Nat.and_self]

theorem first (x y : S) : rel x (join x y) := by rw [rel,← assoc,idem]
theorem second (x y : S) : rel y (join x y) := by rw [comm]; exact first _ _

theorem beyond {x y z : S} (a : rel x y) (b : rel y z) : rel x z := by
  unfold rel at *
  conv => lhs; arg 2; rw [← b]
  rw [← assoc,a,b]

def comp (x : S) := cut x last
def twist (x : S) := comp (comp x)

def rem (x y : S) := cut x (join x y)

theorem unary : finTest (fun x : S => (join 0 x == x) && (join x last == last) &&
    (cut 0 x == x) && (cut x x == 0) && (twist^[6] x == x)) = true := by decide +kernel

theorem basic (x : S) : rel 0 x ∧ rel x last ∧ cut 0 x = x ∧ cut x x = 0 ∧ twist^[6] x = x := by
  have h := finTest_iff.mp unary x
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem upper_full : finTest (fun x : S => finTest (fun y : S =>
    (x == 0) || !(join x y == y) || (upper x).contains y)) = true := by decide +kernel

theorem mem_upper {x y : S} (n : x ≠ 0) (r : rel x y) : y ∈ upper x := by
  unfold rel at r
  have h := finTest_iff.mp (finTest_iff.mp upper_full x) y
  simpa [n,r] using h

/-- The interval [x, last] maps to the simple interval by left division
preserving joins and all subsequent left quotients. -/
theorem quotient_check : finTest (fun x : S => (upper x).all (fun y => (upper x).all (fun z =>
    (join (cut x y) (cut x z) == cut x (join y z)) &&
    (!(join y z == z) || (cut (cut x y) (cut x z) == cut y z))))) = true := by decide +kernel

theorem quotient {x y z : S} (a : rel x y) (b : rel x z) :
    join (cut x y) (cut x z) = cut x (join y z) ∧
    (rel y z → cut (cut x y) (cut x z) = cut y z) := by
  by_cases n : x = 0
  · subst x; simp only [(basic _).2.2.1]; exact ⟨trivial,fun _ => trivial⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp (finTest_iff.mp quotient_check x) y
    (mem_upper n a)) z (mem_upper n b)
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  exact ⟨h.1,fun r => h.2.resolve_left (fun e => e r)⟩

theorem chain {x y z : S} (a : rel x y) (b : rel y z) :
    rel (cut x y) (cut x z) ∧ cut (cut x y) (cut x z) = cut y z := by
  have h := quotient a (beyond a b)
  exact ⟨by rw [rel,h.1,show join y z = z from b],h.2 b⟩

theorem face (x y z : S) : rem (rem x y) (rem x z) = cut (join x y) (join (join x y) z) := by
  have h : join (join x y) (join x z) = join (join x y) z := by
    rw [← assoc,comm (join x y) x,← assoc,idem]
  unfold rem
  rw [(quotient (first x y) (first x z)).1,h,(chain (first x y) (first _ z)).2]

theorem full (x : S) : rel x last := (basic x).2.1

theorem left0 (x : S) : rem 0 x = x := by
  rw [rem,show join 0 x = x from (basic x).1,(basic x).2.2.1]

theorem right0 (x : S) : rem x 0 = 0 := by
  rw [rem,comm,show join 0 x = x from (basic x).1,(basic x).2.2.2.1]

theorem cap (x : S) : rem x last = comp x := by
  rw [rem,show join x last = last from full _]; rfl

theorem restrict {x y : S} (h : rel x y) : rem x y = cut x y := by rw [rem,h]

theorem remove {x y : S} (h : rel x y) : rem y x = 0 := by
  rw [rem,comm,show join x y = y from h,(basic y).2.2.2.1]

def tiles : Tiles S where
  c := rem
  right := right0
  left := left0
  same x := remove (idem x)
  cube x y z := by rw [face,face,comm x y]
  full := last
  cap x := remove (full _)
  turn x := by
    rw [show (fun b => rem (rem b last) last) = twist by funext b; rw [cap,cap]; rfl]
    exact (basic _).2.2.2.2

end Kourovka21128.Dual

end

/-! ## DualCode -/

section

namespace Kourovka21128.Dual
variable {G : Type} [Group G]

structure PathF (a b c d : G) : Prop where
  ab : a*b*a = b*a*b
  bc : b*c*b*c = c*b*c*b
  cd : c*d*c = d*c*d
  ac : a*c = c*a
  ad : a*d = d*a
  bd : b*d = d*b

/-- A triangular system determining all labels from the four generators.
Each new reflection is solved for using one dual relation. -/
structure Code (g : S → G) : Prop where
  unit : g 0 = 1
  t5 : g 1 * g 2 = g 2 * g 5
  t8 : g 3 * g 4 = g 4 * g 8
  t7 : g 3 * g 2 = g 2 * g 7
  t6 : g 2 * g 7 = g 7 * g 6
  t9 : g 1 * g 6 = g 6 * g 9
  t13 : g 1 * g 7 = g 7 * g 13
  t11 : g 1 * g 7 = g 11 * g 1
  t12 : g 8 * g 2 = g 2 * g 12
  t10 : g 8 * g 2 = g 10 * g 8
  t16 : g 4 * g 10 = g 10 * g 16
  t14 : g 9 * g 4 = g 4 * g 14
  t18 : g 9 * g 4 = g 14 * g 18
  t15 : g 11 * g 4 = g 4 * g 15
  t17 : g 13 * g 4 = g 4 * g 17
  t20 : g 13 * g 4 = g 17 * g 20
  t21 : g 5 * g 20 = g 20 * g 21
  t19 : g 6 * g 14 = g 14 * g 19
  t23 : g 6 * g 15 = g 15 * g 23
  t22 : g 6 * g 15 = g 22 * g 6
  t24 : g 7 * g 21 = g 21 * g 24
  s25 : g 1 * g 2 = g 25
  s26 : g 1 * g 3 = g 26
  s27 : g 1 * g 4 = g 27
  s28 : g 1 * g 6 = g 28
  s29 : g 1 * g 7 = g 29
  s30 : g 1 * g 8 = g 30
  s31 : g 1 * g 10 = g 31
  s32 : g 1 * g 12 = g 32
  s33 : g 1 * g 16 = g 33
  s34 : g 2 * g 4 = g 34
  s35 : g 2 * g 7 = g 35
  s36 : g 2 * g 12 = g 36
  s37 : g 3 * g 4 = g 37
  s38 : g 3 * g 5 = g 38
  s39 : g 4 * g 5 = g 39
  s40 : g 4 * g 10 = g 40
  s41 : g 4 * g 12 = g 41
  s42 : g 4 * g 14 = g 42
  s43 : g 4 * g 15 = g 43
  s44 : g 4 * g 17 = g 44
  s45 : g 5 * g 7 = g 45
  s46 : g 5 * g 12 = g 46
  s47 : g 5 * g 13 = g 47
  s48 : g 5 * g 15 = g 48
  s49 : g 5 * g 17 = g 49
  s50 : g 5 * g 20 = g 50
  s51 : g 6 * g 8 = g 51
  s52 : g 6 * g 11 = g 52
  s53 : g 6 * g 14 = g 53
  s54 : g 6 * g 15 = g 54
  s55 : g 6 * g 18 = g 55
  s56 : g 7 * g 10 = g 56
  s57 : g 7 * g 16 = g 57
  s58 : g 7 * g 17 = g 58
  s59 : g 7 * g 20 = g 59
  s60 : g 7 * g 21 = g 60
  s61 : g 8 * g 9 = g 61
  s62 : g 8 * g 11 = g 62
  s63 : g 8 * g 13 = g 63
  s64 : g 10 * g 15 = g 64
  s65 : g 10 * g 20 = g 65
  s66 : g 10 * g 21 = g 66
  s67 : g 10 * g 24 = g 67
  s68 : g 11 * g 14 = g 68
  s69 : g 11 * g 16 = g 69
  s70 : g 11 * g 19 = g 70
  s71 : g 13 * g 15 = g 71
  s72 : g 13 * g 16 = g 72
  s73 : g 13 * g 23 = g 73
  s74 : g 13 * g 24 = g 74
  s75 : g 14 * g 16 = g 75
  s76 : g 14 * g 22 = g 76
  s77 : g 15 * g 21 = g 77
  s78 : g 15 * g 24 = g 78
  s79 : g 16 * g 23 = g 79
  s80 : g 1 * g 34 = g 80
  s81 : g 1 * g 35 = g 81
  s82 : g 1 * g 36 = g 82
  s83 : g 1 * g 37 = g 83
  s84 : g 1 * g 40 = g 84
  s85 : g 1 * g 41 = g 85
  s86 : g 1 * g 51 = g 86
  s87 : g 1 * g 56 = g 87
  s88 : g 1 * g 57 = g 88
  s89 : g 2 * g 41 = g 89
  s90 : g 3 * g 39 = g 90
  s91 : g 4 * g 46 = g 91
  s92 : g 4 * g 49 = g 92
  s93 : g 4 * g 64 = g 93
  s94 : g 5 * g 58 = g 94
  s95 : g 5 * g 59 = g 95
  s96 : g 5 * g 71 = g 96
  s97 : g 6 * g 62 = g 97
  s98 : g 6 * g 68 = g 98
  s99 : g 7 * g 65 = g 99
  s100 : g 10 * g 77 = g 100
  s101 : g 11 * g 75 = g 101
  s102 : g 13 * g 78 = g 102
  s103 : g 13 * g 79 = g 103
  s104 : g 1 * g 89 = g 104

theorem make_code (x1 x2 x3 x4 : G) :
    ∃ g : S → G, g 1 = x1 ∧ g 2 = x2 ∧ g 3 = x3 ∧ g 4 = x4 ∧ Code g := by
  let x5 := x2⁻¹ * (x1 * x2)
  let x8 := x4⁻¹ * (x3 * x4)
  let x7 := x2⁻¹ * (x3 * x2)
  let x6 := x7⁻¹ * (x2 * x7)
  let x9 := x6⁻¹ * (x1 * x6)
  let x13 := x7⁻¹ * (x1 * x7)
  let x11 := x1 * x7 * x1⁻¹
  let x12 := x2⁻¹ * (x8 * x2)
  let x10 := x8 * x2 * x8⁻¹
  let x16 := x10⁻¹ * (x4 * x10)
  let x14 := x4⁻¹ * (x9 * x4)
  let x18 := x14⁻¹ * (x9 * x4)
  let x15 := x4⁻¹ * (x11 * x4)
  let x17 := x4⁻¹ * (x13 * x4)
  let x20 := x17⁻¹ * (x13 * x4)
  let x21 := x20⁻¹ * (x5 * x20)
  let x19 := x14⁻¹ * (x6 * x14)
  let x23 := x15⁻¹ * (x6 * x15)
  let x22 := x6 * x15 * x6⁻¹
  let x24 := x21⁻¹ * (x7 * x21)
  let x25 := x1 * x2
  let x26 := x1 * x3
  let x27 := x1 * x4
  let x28 := x1 * x6
  let x29 := x1 * x7
  let x30 := x1 * x8
  let x31 := x1 * x10
  let x32 := x1 * x12
  let x33 := x1 * x16
  let x34 := x2 * x4
  let x35 := x2 * x7
  let x36 := x2 * x12
  let x37 := x3 * x4
  let x38 := x3 * x5
  let x39 := x4 * x5
  let x40 := x4 * x10
  let x41 := x4 * x12
  let x42 := x4 * x14
  let x43 := x4 * x15
  let x44 := x4 * x17
  let x45 := x5 * x7
  let x46 := x5 * x12
  let x47 := x5 * x13
  let x48 := x5 * x15
  let x49 := x5 * x17
  let x50 := x5 * x20
  let x51 := x6 * x8
  let x52 := x6 * x11
  let x53 := x6 * x14
  let x54 := x6 * x15
  let x55 := x6 * x18
  let x56 := x7 * x10
  let x57 := x7 * x16
  let x58 := x7 * x17
  let x59 := x7 * x20
  let x60 := x7 * x21
  let x61 := x8 * x9
  let x62 := x8 * x11
  let x63 := x8 * x13
  let x64 := x10 * x15
  let x65 := x10 * x20
  let x66 := x10 * x21
  let x67 := x10 * x24
  let x68 := x11 * x14
  let x69 := x11 * x16
  let x70 := x11 * x19
  let x71 := x13 * x15
  let x72 := x13 * x16
  let x73 := x13 * x23
  let x74 := x13 * x24
  let x75 := x14 * x16
  let x76 := x14 * x22
  let x77 := x15 * x21
  let x78 := x15 * x24
  let x79 := x16 * x23
  let x80 := x1 * x34
  let x81 := x1 * x35
  let x82 := x1 * x36
  let x83 := x1 * x37
  let x84 := x1 * x40
  let x85 := x1 * x41
  let x86 := x1 * x51
  let x87 := x1 * x56
  let x88 := x1 * x57
  let x89 := x2 * x41
  let x90 := x3 * x39
  let x91 := x4 * x46
  let x92 := x4 * x49
  let x93 := x4 * x64
  let x94 := x5 * x58
  let x95 := x5 * x59
  let x96 := x5 * x71
  let x97 := x6 * x62
  let x98 := x6 * x68
  let x99 := x7 * x65
  let x100 := x10 * x77
  let x101 := x11 * x75
  let x102 := x13 * x78
  let x103 := x13 * x79
  let x104 := x1 * x89
  let g := fun i : S => ([1,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29,x30,x31,x32,x33,x34,x35,x36,x37,x38,x39,x40,x41,x42,x43,x44,x45,x46,x47,x48,x49,x50,x51,x52,x53,x54,x55,x56,x57,x58,x59,x60,x61,x62,x63,x64,x65,x66,x67,x68,x69,x70,x71,x72,x73,x74,x75,x76,x77,x78,x79,x80,x81,x82,x83,x84,x85,x86,x87,x88,x89,x90,x91,x92,x93,x94,x95,x96,x97,x98,x99,x100,x101,x102,x103,x104] : List G).getD i.val 1
  refine ⟨g,rfl,rfl,rfl,rfl,⟨rfl,
    (mul_inv_cancel_left x2 (x1 * x2)).symm,
    (mul_inv_cancel_left x4 (x3 * x4)).symm,
    (mul_inv_cancel_left x2 (x3 * x2)).symm,
    (mul_inv_cancel_left x7 (x2 * x7)).symm,
    (mul_inv_cancel_left x6 (x1 * x6)).symm,
    (mul_inv_cancel_left x7 (x1 * x7)).symm,
    (inv_mul_cancel_right (x1 * x7) x1).symm,
    (mul_inv_cancel_left x2 (x8 * x2)).symm,
    (inv_mul_cancel_right (x8 * x2) x8).symm,
    (mul_inv_cancel_left x10 (x4 * x10)).symm,
    (mul_inv_cancel_left x4 (x9 * x4)).symm,
    (mul_inv_cancel_left x14 (x9 * x4)).symm,
    (mul_inv_cancel_left x4 (x11 * x4)).symm,
    (mul_inv_cancel_left x4 (x13 * x4)).symm,
    (mul_inv_cancel_left x17 (x13 * x4)).symm,
    (mul_inv_cancel_left x20 (x5 * x20)).symm,
    (mul_inv_cancel_left x14 (x6 * x14)).symm,
    (mul_inv_cancel_left x15 (x6 * x15)).symm,
    (inv_mul_cancel_right (x6 * x15) x6).symm,
    (mul_inv_cancel_left x21 (x7 * x21)).symm,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- All products of simples that are simple, expressed using the quotient table. -/
def Splits (g : S → G) := ∀ x y, rel x y → g x * g (cut x y) = g y

variable {g h : S → G}

theorem Splits.map {W : Type} [Group W] (k : Splits g) (f : G →* W) : Splits (f ∘ g) := by
  intro x y e
  simp only [Function.comp_apply,← map_mul,k x y e]

theorem Splits.pair (k : Splits g) {a b c : S} (u : join a c = c) (v : cut a c = b) :
    g a * g b = g c := v ▸ k a c u

theorem Splits.eq (k : Splits g) (c : S) {x y z t : S} (a : join x c = c) (b : cut x c = y)
    (d : join z c = c) (e : cut z c = t) : g x * g y = g z * g t :=
  (k.pair a b).trans (k.pair d e).symm

theorem Splits.unit (k : Splits g) : g 0 = 1 := by
  have e := k 0 0 (idem 0)
  rw [(basic 0).2.2.2.1] at e
  exact mul_left_cancel (e.trans (mul_one _).symm)

theorem Splits.code (k : Splits g) : Code g where
  unit := k.unit
  t5 := k.eq 25 rfl rfl rfl rfl
  t8 := k.eq 37 rfl rfl rfl rfl
  t7 := k.eq 35 rfl rfl rfl rfl
  t6 := k.eq 35 rfl rfl rfl rfl
  t9 := k.eq 28 rfl rfl rfl rfl
  t13 := k.eq 29 rfl rfl rfl rfl
  t11 := k.eq 29 rfl rfl rfl rfl
  t12 := k.eq 36 rfl rfl rfl rfl
  t10 := k.eq 36 rfl rfl rfl rfl
  t16 := k.eq 40 rfl rfl rfl rfl
  t14 := k.eq 42 rfl rfl rfl rfl
  t18 := k.eq 42 rfl rfl rfl rfl
  t15 := k.eq 43 rfl rfl rfl rfl
  t17 := k.eq 44 rfl rfl rfl rfl
  t20 := k.eq 44 rfl rfl rfl rfl
  t21 := k.eq 50 rfl rfl rfl rfl
  t19 := k.eq 53 rfl rfl rfl rfl
  t23 := k.eq 54 rfl rfl rfl rfl
  t22 := k.eq 54 rfl rfl rfl rfl
  t24 := k.eq 60 rfl rfl rfl rfl
  s25 := k.pair rfl rfl
  s26 := k.pair rfl rfl
  s27 := k.pair rfl rfl
  s28 := k.pair rfl rfl
  s29 := k.pair rfl rfl
  s30 := k.pair rfl rfl
  s31 := k.pair rfl rfl
  s32 := k.pair rfl rfl
  s33 := k.pair rfl rfl
  s34 := k.pair rfl rfl
  s35 := k.pair rfl rfl
  s36 := k.pair rfl rfl
  s37 := k.pair rfl rfl
  s38 := k.pair rfl rfl
  s39 := k.pair rfl rfl
  s40 := k.pair rfl rfl
  s41 := k.pair rfl rfl
  s42 := k.pair rfl rfl
  s43 := k.pair rfl rfl
  s44 := k.pair rfl rfl
  s45 := k.pair rfl rfl
  s46 := k.pair rfl rfl
  s47 := k.pair rfl rfl
  s48 := k.pair rfl rfl
  s49 := k.pair rfl rfl
  s50 := k.pair rfl rfl
  s51 := k.pair rfl rfl
  s52 := k.pair rfl rfl
  s53 := k.pair rfl rfl
  s54 := k.pair rfl rfl
  s55 := k.pair rfl rfl
  s56 := k.pair rfl rfl
  s57 := k.pair rfl rfl
  s58 := k.pair rfl rfl
  s59 := k.pair rfl rfl
  s60 := k.pair rfl rfl
  s61 := k.pair rfl rfl
  s62 := k.pair rfl rfl
  s63 := k.pair rfl rfl
  s64 := k.pair rfl rfl
  s65 := k.pair rfl rfl
  s66 := k.pair rfl rfl
  s67 := k.pair rfl rfl
  s68 := k.pair rfl rfl
  s69 := k.pair rfl rfl
  s70 := k.pair rfl rfl
  s71 := k.pair rfl rfl
  s72 := k.pair rfl rfl
  s73 := k.pair rfl rfl
  s74 := k.pair rfl rfl
  s75 := k.pair rfl rfl
  s76 := k.pair rfl rfl
  s77 := k.pair rfl rfl
  s78 := k.pair rfl rfl
  s79 := k.pair rfl rfl
  s80 := k.pair rfl rfl
  s81 := k.pair rfl rfl
  s82 := k.pair rfl rfl
  s83 := k.pair rfl rfl
  s84 := k.pair rfl rfl
  s85 := k.pair rfl rfl
  s86 := k.pair rfl rfl
  s87 := k.pair rfl rfl
  s88 := k.pair rfl rfl
  s89 := k.pair rfl rfl
  s90 := k.pair rfl rfl
  s91 := k.pair rfl rfl
  s92 := k.pair rfl rfl
  s93 := k.pair rfl rfl
  s94 := k.pair rfl rfl
  s95 := k.pair rfl rfl
  s96 := k.pair rfl rfl
  s97 := k.pair rfl rfl
  s98 := k.pair rfl rfl
  s99 := k.pair rfl rfl
  s100 := k.pair rfl rfl
  s101 := k.pair rfl rfl
  s102 := k.pair rfl rfl
  s103 := k.pair rfl rfl
  s104 := k.pair rfl rfl

theorem Splits.path (k : Splits g) : PathF (g 1) (g 2) (g 3) (g 4) := by
  refine ⟨?_,?_,?_,k.eq 26 rfl rfl rfl rfl,k.eq 27 rfl rfl rfl rfl,k.eq 34 rfl rfl rfl rfl⟩
  · have e : g 5*g 1 = g 1*g 2 := k.eq 25 rfl rfl rfl rfl
    rw [k.code.t5,mul_assoc,e,mul_assoc]
  · have e : g 6*g 3 = g 3*g 2 := k.eq 35 rfl rfl rfl rfl
    symm
    calc
      _ = g 2 * (g 7 * g 3 * g 2) := by rw [k.code.t7]; simp only [mul_assoc]
      _ = g 2 * (g 7 * (g 6*g 3)) := by rw [e,mul_assoc (g 7)]
      _ = _ := by rw [← mul_assoc (g 7),← k.code.t6,← k.code.t7]; simp only [mul_assoc]
  · have e : g 8*g 3 = g 3*g 4 := k.eq 37 rfl rfl rfl rfl
    rw [k.code.t8,mul_assoc,e,mul_assoc]

theorem code_comp {x y z u v w : G} (e : x*y=z) (f : u*v=w) (p : x=u) (q : y=v) : z=w := by
  rw [← e,← f,p,q]

theorem code_r {x y z t u v w s : G} (e : x*y=z*t) (f : u*v=w*s) (p : x=u) (q : y=v) (r : z=w) : t=s := by
  apply mul_left_cancel (a := z); rw [← e,p,q,r,f]

theorem code_l {x y z t u v w s : G} (e : x*y=z*t) (f : u*v=w*s) (p : x=u) (q : y=v) (r : t=s) : z=w := by
  apply mul_right_cancel (b := t); rw [← e,p,q,r,f]

theorem Code.unique (e : Code g) (f : Code h) (u1 : g 1 = h 1) (u2 : g 2 = h 2)
    (u3 : g 3 = h 3) (u4 : g 4 = h 4) : g = h := by
  have u0 := e.unit.trans f.unit.symm
  have u5 := code_r e.t5 f.t5 u1 u2 u2
  have u8 := code_r e.t8 f.t8 u3 u4 u4
  have u7 := code_r e.t7 f.t7 u3 u2 u2
  have u6 := code_r e.t6 f.t6 u2 u7 u7
  have u9 := code_r e.t9 f.t9 u1 u6 u6
  have u13 := code_r e.t13 f.t13 u1 u7 u7
  have u11 := code_l e.t11 f.t11 u1 u7 u1
  have u12 := code_r e.t12 f.t12 u8 u2 u2
  have u10 := code_l e.t10 f.t10 u8 u2 u8
  have u16 := code_r e.t16 f.t16 u4 u10 u10
  have u14 := code_r e.t14 f.t14 u9 u4 u4
  have u18 := code_r e.t18 f.t18 u9 u4 u14
  have u15 := code_r e.t15 f.t15 u11 u4 u4
  have u17 := code_r e.t17 f.t17 u13 u4 u4
  have u20 := code_r e.t20 f.t20 u13 u4 u17
  have u21 := code_r e.t21 f.t21 u5 u20 u20
  have u19 := code_r e.t19 f.t19 u6 u14 u14
  have u23 := code_r e.t23 f.t23 u6 u15 u15
  have u22 := code_l e.t22 f.t22 u6 u15 u6
  have u24 := code_r e.t24 f.t24 u7 u21 u21
  have u25 := code_comp e.s25 f.s25 u1 u2
  have u26 := code_comp e.s26 f.s26 u1 u3
  have u27 := code_comp e.s27 f.s27 u1 u4
  have u28 := code_comp e.s28 f.s28 u1 u6
  have u29 := code_comp e.s29 f.s29 u1 u7
  have u30 := code_comp e.s30 f.s30 u1 u8
  have u31 := code_comp e.s31 f.s31 u1 u10
  have u32 := code_comp e.s32 f.s32 u1 u12
  have u33 := code_comp e.s33 f.s33 u1 u16
  have u34 := code_comp e.s34 f.s34 u2 u4
  have u35 := code_comp e.s35 f.s35 u2 u7
  have u36 := code_comp e.s36 f.s36 u2 u12
  have u37 := code_comp e.s37 f.s37 u3 u4
  have u38 := code_comp e.s38 f.s38 u3 u5
  have u39 := code_comp e.s39 f.s39 u4 u5
  have u40 := code_comp e.s40 f.s40 u4 u10
  have u41 := code_comp e.s41 f.s41 u4 u12
  have u42 := code_comp e.s42 f.s42 u4 u14
  have u43 := code_comp e.s43 f.s43 u4 u15
  have u44 := code_comp e.s44 f.s44 u4 u17
  have u45 := code_comp e.s45 f.s45 u5 u7
  have u46 := code_comp e.s46 f.s46 u5 u12
  have u47 := code_comp e.s47 f.s47 u5 u13
  have u48 := code_comp e.s48 f.s48 u5 u15
  have u49 := code_comp e.s49 f.s49 u5 u17
  have u50 := code_comp e.s50 f.s50 u5 u20
  have u51 := code_comp e.s51 f.s51 u6 u8
  have u52 := code_comp e.s52 f.s52 u6 u11
  have u53 := code_comp e.s53 f.s53 u6 u14
  have u54 := code_comp e.s54 f.s54 u6 u15
  have u55 := code_comp e.s55 f.s55 u6 u18
  have u56 := code_comp e.s56 f.s56 u7 u10
  have u57 := code_comp e.s57 f.s57 u7 u16
  have u58 := code_comp e.s58 f.s58 u7 u17
  have u59 := code_comp e.s59 f.s59 u7 u20
  have u60 := code_comp e.s60 f.s60 u7 u21
  have u61 := code_comp e.s61 f.s61 u8 u9
  have u62 := code_comp e.s62 f.s62 u8 u11
  have u63 := code_comp e.s63 f.s63 u8 u13
  have u64 := code_comp e.s64 f.s64 u10 u15
  have u65 := code_comp e.s65 f.s65 u10 u20
  have u66 := code_comp e.s66 f.s66 u10 u21
  have u67 := code_comp e.s67 f.s67 u10 u24
  have u68 := code_comp e.s68 f.s68 u11 u14
  have u69 := code_comp e.s69 f.s69 u11 u16
  have u70 := code_comp e.s70 f.s70 u11 u19
  have u71 := code_comp e.s71 f.s71 u13 u15
  have u72 := code_comp e.s72 f.s72 u13 u16
  have u73 := code_comp e.s73 f.s73 u13 u23
  have u74 := code_comp e.s74 f.s74 u13 u24
  have u75 := code_comp e.s75 f.s75 u14 u16
  have u76 := code_comp e.s76 f.s76 u14 u22
  have u77 := code_comp e.s77 f.s77 u15 u21
  have u78 := code_comp e.s78 f.s78 u15 u24
  have u79 := code_comp e.s79 f.s79 u16 u23
  have u80 := code_comp e.s80 f.s80 u1 u34
  have u81 := code_comp e.s81 f.s81 u1 u35
  have u82 := code_comp e.s82 f.s82 u1 u36
  have u83 := code_comp e.s83 f.s83 u1 u37
  have u84 := code_comp e.s84 f.s84 u1 u40
  have u85 := code_comp e.s85 f.s85 u1 u41
  have u86 := code_comp e.s86 f.s86 u1 u51
  have u87 := code_comp e.s87 f.s87 u1 u56
  have u88 := code_comp e.s88 f.s88 u1 u57
  have u89 := code_comp e.s89 f.s89 u2 u41
  have u90 := code_comp e.s90 f.s90 u3 u39
  have u91 := code_comp e.s91 f.s91 u4 u46
  have u92 := code_comp e.s92 f.s92 u4 u49
  have u93 := code_comp e.s93 f.s93 u4 u64
  have u94 := code_comp e.s94 f.s94 u5 u58
  have u95 := code_comp e.s95 f.s95 u5 u59
  have u96 := code_comp e.s96 f.s96 u5 u71
  have u97 := code_comp e.s97 f.s97 u6 u62
  have u98 := code_comp e.s98 f.s98 u6 u68
  have u99 := code_comp e.s99 f.s99 u7 u65
  have u100 := code_comp e.s100 f.s100 u10 u77
  have u101 := code_comp e.s101 f.s101 u11 u75
  have u102 := code_comp e.s102 f.s102 u13 u78
  have u103 := code_comp e.s103 f.s103 u13 u79
  have u104 := code_comp e.s104 f.s104 u1 u89
  funext i
  fin_cases i
  · exact u0
  · exact u1
  · exact u2
  · exact u3
  · exact u4
  · exact u5
  · exact u6
  · exact u7
  · exact u8
  · exact u9
  · exact u10
  · exact u11
  · exact u12
  · exact u13
  · exact u14
  · exact u15
  · exact u16
  · exact u17
  · exact u18
  · exact u19
  · exact u20
  · exact u21
  · exact u22
  · exact u23
  · exact u24
  · exact u25
  · exact u26
  · exact u27
  · exact u28
  · exact u29
  · exact u30
  · exact u31
  · exact u32
  · exact u33
  · exact u34
  · exact u35
  · exact u36
  · exact u37
  · exact u38
  · exact u39
  · exact u40
  · exact u41
  · exact u42
  · exact u43
  · exact u44
  · exact u45
  · exact u46
  · exact u47
  · exact u48
  · exact u49
  · exact u50
  · exact u51
  · exact u52
  · exact u53
  · exact u54
  · exact u55
  · exact u56
  · exact u57
  · exact u58
  · exact u59
  · exact u60
  · exact u61
  · exact u62
  · exact u63
  · exact u64
  · exact u65
  · exact u66
  · exact u67
  · exact u68
  · exact u69
  · exact u70
  · exact u71
  · exact u72
  · exact u73
  · exact u74
  · exact u75
  · exact u76
  · exact u77
  · exact u78
  · exact u79
  · exact u80
  · exact u81
  · exact u82
  · exact u83
  · exact u84
  · exact u85
  · exact u86
  · exact u87
  · exact u88
  · exact u89
  · exact u90
  · exact u91
  · exact u92
  · exact u93
  · exact u94
  · exact u95
  · exact u96
  · exact u97
  · exact u98
  · exact u99
  · exact u100
  · exact u101
  · exact u102
  · exact u103
  · exact u104

end Kourovka21128.Dual

end

/-! ## DualProofs -/

section

namespace Kourovka21128.Dual
variable {G : Type} [Group G] {g : S → G}

structure Proofs (g : S → G) : Prop extends Code g where
  path : PathF (g 1) (g 2) (g 3) (g 4)

/-- Transport pair equalities through a common letter and cancel it. -/
theorem lead {a b c d : G} (x : G) (p : a*b=c*d) : x*a*b=x*c*d := by
  rw [mul_assoc,mul_assoc,p]

theorem tailEq {a b c d : G} (x : G) (p : a*b=c*d) : a*b*x=c*d*x := by rw [p]

theorem peel {a b c d x : G} (e : x*a*b=x*c*d) : a*b=c*d := by
  rw [mul_assoc,mul_assoc] at e; exact mul_left_cancel e

theorem three {a b e : G} (h : a*b=e*b) : a=e := mul_right_cancel h

theorem braid3 {x y u : G} (h : x*y*x=y*x*y) (e : x*y=y*u) : x*y=u*x := by
  apply mul_left_cancel (a := y)
  rw [← mul_assoc,← mul_assoc,← e,h]

theorem braid4 {x y u v : G} (h : y*x*y*x=x*y*x*y) (e : x*y=y*u) (f : y*u=u*v) :
    x*y=v*x := by
  apply mul_left_cancel (a := y*u)
  calc
    _ = x*y*x*y := by rw [← e,mul_assoc (x*y)]
    _ = y*x*y*x := h.symm
    _ = _ := by rw [mul_assoc y u,← mul_assoc u,← f,← e]; simp only [mul_assoc]

namespace Proofs
variable (h : Proofs g)
include h

theorem r1_3_3_1 : g 1 * g 3 = g 3 * g 1 := h.path.ac

theorem r1_4_4_1 : g 1 * g 4 = g 4 * g 1 := h.path.ad

theorem r2_4_4_2 : g 2 * g 4 = g 4 * g 2 := h.path.bd

theorem r1_2_5_1 : g 1 * g 2 = g 5 * g 1 := braid3 h.path.ab h.t5

theorem r3_4_8_3 : g 3 * g 4 = g 8 * g 3 := braid3 h.path.cd h.t8

theorem r3_2_7_6 : g 3 * g 2 = g 7 * g 6 := h.t7.trans h.t6

theorem r3_2_6_3 : g 3 * g 2 = g 6 * g 3 := braid4 h.path.bc h.t7 h.t6

theorem r2_5_5_1 : g 2 * g 5 = g 5 * g 1 := h.t5.symm.trans h.r1_2_5_1

theorem r7_13_11_1 : g 7 * g 13 = g 11 * g 1 := h.t13.symm.trans h.t11

theorem r2_7_6_3 : g 2 * g 7 = g 6 * g 3 := h.t7.symm.trans h.r3_2_6_3

theorem r6_3_7_6 : g 6 * g 3 = g 7 * g 6 := h.r2_7_6_3.symm.trans h.t6

theorem r2_12_10_8 : g 2 * g 12 = g 10 * g 8 := h.t12.symm.trans h.t10

theorem r4_8_8_3 : g 4 * g 8 = g 8 * g 3 := h.t8.symm.trans h.r3_4_8_3

theorem r4_14_14_18 : g 4 * g 14 = g 14 * g 18 := h.t14.symm.trans h.t18

theorem r4_17_17_20 : g 4 * g 17 = g 17 * g 20 := h.t17.symm.trans h.t20

theorem r15_23_22_6 : g 15 * g 23 = g 22 * g 6 := h.t23.symm.trans h.t22

theorem r4_5_5_4 : g 4 * g 5 = g 5 * g 4 := 
  peel (x := g 2) (by
    calc
      _ = g 4 * g 2 * g 5 := tailEq (g 5) h.r2_4_4_2
      _ = g 4 * g 1 * g 2 := lead (g 4) h.t5.symm
      _ = g 1 * g 4 * g 2 := tailEq (g 2) h.r1_4_4_1.symm
      _ = g 1 * g 2 * g 4 := lead (g 1) h.r2_4_4_2.symm
      _ = g 2 * g 5 * g 4 := tailEq (g 4) h.t5)

theorem r5_7_7_5 : g 5 * g 7 = g 7 * g 5 := 
  peel (x := g 2) (by
    calc
      _ = g 1 * g 2 * g 7 := tailEq (g 7) h.t5.symm
      _ = g 1 * g 3 * g 2 := lead (g 1) h.t7.symm
      _ = g 3 * g 1 * g 2 := tailEq (g 2) h.r1_3_3_1
      _ = g 3 * g 2 * g 5 := lead (g 3) h.t5
      _ = g 2 * g 7 * g 5 := tailEq (g 5) h.t7)

theorem r3_5_9_3 : g 3 * g 5 = g 9 * g 3 := 
  peel (x := g 6) (by
    calc
      _ = g 2 * g 7 * g 5 := tailEq (g 5) h.r2_7_6_3.symm
      _ = g 2 * g 5 * g 7 := lead (g 2) h.r5_7_7_5.symm
      _ = g 1 * g 2 * g 7 := tailEq (g 7) h.t5.symm
      _ = g 1 * g 6 * g 3 := lead (g 1) h.r2_7_6_3
      _ = g 6 * g 9 * g 3 := tailEq (g 3) h.t9)

theorem r6_5_13_6 : g 6 * g 5 = g 13 * g 6 := 
  peel (x := g 7) (by
    calc
      _ = g 2 * g 7 * g 5 := tailEq (g 5) h.t6.symm
      _ = g 2 * g 5 * g 7 := lead (g 2) h.r5_7_7_5.symm
      _ = g 1 * g 2 * g 7 := tailEq (g 7) h.t5.symm
      _ = g 1 * g 7 * g 6 := lead (g 1) h.t6
      _ = g 7 * g 13 * g 6 := tailEq (g 6) h.t13)

theorem r5_13_13_6 : g 5 * g 13 = g 13 * g 6 := 
  peel (x := g 7) (by
    calc
      _ = g 5 * g 7 * g 13 := tailEq (g 13) h.r5_7_7_5.symm
      _ = g 5 * g 1 * g 7 := lead (g 5) h.t13.symm
      _ = g 1 * g 2 * g 7 := tailEq (g 7) h.r1_2_5_1.symm
      _ = g 1 * g 7 * g 6 := lead (g 1) h.t6
      _ = g 7 * g 13 * g 6 := tailEq (g 6) h.t13)

theorem r5_13_6_5 : g 5 * g 13 = g 6 * g 5 := 
  peel (x := g 7) (by
    calc
      _ = g 7 * g 13 * g 6 := lead (g 7) h.r5_13_13_6
      _ = g 7 * g 6 * g 5 := lead (g 7) h.r6_5_13_6.symm)

theorem r3_5_5_11 : g 3 * g 5 = g 5 * g 11 := 
  three (b := g 1) (by
    calc
      _ = g 3 * g 1 * g 2 := lead (g 3) h.r1_2_5_1.symm
      _ = g 1 * g 3 * g 2 := tailEq (g 2) h.r1_3_3_1.symm
      _ = g 1 * g 2 * g 7 := lead (g 1) h.t7
      _ = g 5 * g 1 * g 7 := tailEq (g 7) h.r1_2_5_1
      _ = g 5 * g 11 * g 1 := lead (g 5) h.t11)

theorem r5_11_9_3 : g 5 * g 11 = g 9 * g 3 := 
  three (b := g 1) (by
    calc
      _ = g 3 * g 5 * g 1 := tailEq (g 1) h.r3_5_5_11.symm
      _ = g 9 * g 3 * g 1 := tailEq (g 1) h.r3_5_9_3)

theorem r1_8_8_1 : g 1 * g 8 = g 8 * g 1 := 
  peel (x := g 4) (by
    calc
      _ = g 1 * g 4 * g 8 := tailEq (g 8) h.r1_4_4_1.symm
      _ = g 1 * g 3 * g 4 := lead (g 1) h.t8.symm
      _ = g 3 * g 1 * g 4 := tailEq (g 4) h.r1_3_3_1
      _ = g 3 * g 4 * g 1 := lead (g 3) h.r1_4_4_1
      _ = g 4 * g 8 * g 1 := tailEq (g 1) h.t8)

theorem r4_12_7_4 : g 4 * g 12 = g 7 * g 4 := 
  peel (x := g 2) (by
    calc
      _ = g 4 * g 2 * g 12 := tailEq (g 12) h.r2_4_4_2
      _ = g 4 * g 8 * g 2 := lead (g 4) h.t12.symm
      _ = g 3 * g 4 * g 2 := tailEq (g 2) h.t8.symm
      _ = g 3 * g 2 * g 4 := lead (g 3) h.r2_4_4_2.symm
      _ = g 2 * g 7 * g 4 := tailEq (g 4) h.t7)

theorem r4_12_12_7 : g 4 * g 12 = g 12 * g 7 := 
  peel (x := g 2) (by
    calc
      _ = g 4 * g 2 * g 12 := tailEq (g 12) h.r2_4_4_2
      _ = g 4 * g 8 * g 2 := lead (g 4) h.t12.symm
      _ = g 8 * g 3 * g 2 := tailEq (g 2) h.r4_8_8_3
      _ = g 8 * g 2 * g 7 := lead (g 8) h.t7
      _ = g 2 * g 12 * g 7 := tailEq (g 7) h.t12)

theorem r7_4_12_7 : g 7 * g 4 = g 12 * g 7 := 
  peel (x := g 2) (by
    calc
      _ = g 2 * g 4 * g 12 := lead (g 2) h.r4_12_7_4.symm
      _ = g 2 * g 12 * g 7 := lead (g 2) h.r4_12_12_7)

theorem r8_7_16_8 : g 8 * g 7 = g 16 * g 8 := 
  peel (x := g 10) (by
    calc
      _ = g 2 * g 12 * g 7 := tailEq (g 7) h.r2_12_10_8.symm
      _ = g 2 * g 4 * g 12 := lead (g 2) h.r4_12_12_7.symm
      _ = g 4 * g 2 * g 12 := tailEq (g 12) h.r2_4_4_2
      _ = g 4 * g 10 * g 8 := lead (g 4) h.r2_12_10_8
      _ = g 10 * g 16 * g 8 := tailEq (g 8) h.t16)

theorem r4_10_6_4 : g 4 * g 10 = g 6 * g 4 := 
  three (b := g 8) (by
    calc
      _ = g 4 * g 2 * g 12 := lead (g 4) h.r2_12_10_8.symm
      _ = g 2 * g 4 * g 12 := tailEq (g 12) h.r2_4_4_2.symm
      _ = g 2 * g 7 * g 4 := lead (g 2) h.r4_12_7_4
      _ = g 6 * g 3 * g 4 := tailEq (g 4) h.r2_7_6_3
      _ = g 6 * g 4 * g 8 := lead (g 6) h.t8)

theorem r6_4_10_16 : g 6 * g 4 = g 10 * g 16 := 
  three (b := g 8) (by
    calc
      _ = g 4 * g 10 * g 8 := tailEq (g 8) h.r4_10_6_4.symm
      _ = g 10 * g 16 * g 8 := tailEq (g 8) h.t16)

theorem r6_8_8_6 : g 6 * g 8 = g 8 * g 6 := 
  three (b := g 3) (by
    calc
      _ = g 6 * g 3 * g 4 := lead (g 6) h.r3_4_8_3.symm
      _ = g 2 * g 7 * g 4 := tailEq (g 4) h.r2_7_6_3.symm
      _ = g 2 * g 12 * g 7 := lead (g 2) h.r7_4_12_7
      _ = g 8 * g 2 * g 7 := tailEq (g 7) h.t12.symm
      _ = g 8 * g 6 * g 3 := lead (g 8) h.r2_7_6_3)

theorem r8_5_14_8 : g 8 * g 5 = g 14 * g 8 := 
  peel (x := g 4) (by
    calc
      _ = g 3 * g 4 * g 5 := tailEq (g 5) h.t8.symm
      _ = g 3 * g 5 * g 4 := lead (g 3) h.r4_5_5_4
      _ = g 9 * g 3 * g 4 := tailEq (g 4) h.r3_5_9_3
      _ = g 9 * g 4 * g 8 := lead (g 9) h.t8
      _ = g 4 * g 14 * g 8 := tailEq (g 8) h.t14)

theorem r5_15_8_5 : g 5 * g 15 = g 8 * g 5 := 
  peel (x := g 4) (by
    calc
      _ = g 5 * g 4 * g 15 := tailEq (g 15) h.r4_5_5_4
      _ = g 5 * g 11 * g 4 := lead (g 5) h.t15.symm
      _ = g 3 * g 5 * g 4 := tailEq (g 4) h.r3_5_5_11.symm
      _ = g 3 * g 4 * g 5 := lead (g 3) h.r4_5_5_4.symm
      _ = g 4 * g 8 * g 5 := tailEq (g 5) h.t8)

theorem r5_15_14_8 : g 5 * g 15 = g 14 * g 8 := 
  peel (x := g 4) (by
    calc
      _ = g 4 * g 8 * g 5 := lead (g 4) h.r5_15_8_5
      _ = g 4 * g 14 * g 8 := lead (g 4) h.r8_5_14_8)

theorem r11_4_15_11 : g 11 * g 4 = g 15 * g 11 := 
  peel (x := g 5) (by
    calc
      _ = g 3 * g 5 * g 4 := tailEq (g 4) h.r3_5_5_11.symm
      _ = g 3 * g 4 * g 5 := lead (g 3) h.r4_5_5_4.symm
      _ = g 8 * g 3 * g 5 := tailEq (g 5) h.r3_4_8_3
      _ = g 8 * g 5 * g 11 := lead (g 8) h.r3_5_5_11
      _ = g 5 * g 15 * g 11 := tailEq (g 11) h.r5_15_8_5.symm)

theorem r4_15_15_11 : g 4 * g 15 = g 15 * g 11 := 
  peel (x := g 5) (by
    calc
      _ = g 5 * g 11 * g 4 := lead (g 5) h.t15.symm
      _ = g 5 * g 15 * g 11 := lead (g 5) h.r11_4_15_11)

theorem r8_11_18_8 : g 8 * g 11 = g 18 * g 8 := 
  peel (x := g 14) (by
    calc
      _ = g 5 * g 15 * g 11 := tailEq (g 11) h.r5_15_14_8.symm
      _ = g 5 * g 4 * g 15 := lead (g 5) h.r4_15_15_11.symm
      _ = g 4 * g 5 * g 15 := tailEq (g 15) h.r4_5_5_4.symm
      _ = g 4 * g 14 * g 8 := lead (g 4) h.r5_15_14_8
      _ = g 14 * g 18 * g 8 := tailEq (g 8) h.r4_14_14_18)

theorem r8_9_9_8 : g 8 * g 9 = g 9 * g 8 := 
  three (b := g 3) (by
    calc
      _ = g 8 * g 3 * g 5 := lead (g 8) h.r3_5_9_3.symm
      _ = g 3 * g 4 * g 5 := tailEq (g 5) h.r3_4_8_3.symm
      _ = g 3 * g 5 * g 4 := lead (g 3) h.r4_5_5_4
      _ = g 9 * g 3 * g 4 := tailEq (g 4) h.r3_5_9_3
      _ = g 9 * g 8 * g 3 := lead (g 9) h.r3_4_8_3)

theorem r5_12_12_5 : g 5 * g 12 = g 12 * g 5 := 
  peel (x := g 4) (by
    calc
      _ = g 5 * g 4 * g 12 := tailEq (g 12) h.r4_5_5_4
      _ = g 5 * g 7 * g 4 := lead (g 5) h.r4_12_7_4
      _ = g 7 * g 5 * g 4 := tailEq (g 4) h.r5_7_7_5
      _ = g 7 * g 4 * g 5 := lead (g 7) h.r4_5_5_4.symm
      _ = g 4 * g 12 * g 5 := tailEq (g 5) h.r4_12_7_4.symm)

theorem r5_17_10_5 : g 5 * g 17 = g 10 * g 5 := 
  peel (x := g 4) (by
    calc
      _ = g 5 * g 4 * g 17 := tailEq (g 17) h.r4_5_5_4
      _ = g 5 * g 13 * g 4 := lead (g 5) h.t17.symm
      _ = g 6 * g 5 * g 4 := tailEq (g 4) h.r5_13_6_5
      _ = g 6 * g 4 * g 5 := lead (g 6) h.r4_5_5_4.symm
      _ = g 4 * g 10 * g 5 := tailEq (g 5) h.r4_10_6_4.symm)

theorem r5_17_17_10 : g 5 * g 17 = g 17 * g 10 := 
  peel (x := g 4) (by
    calc
      _ = g 5 * g 4 * g 17 := tailEq (g 17) h.r4_5_5_4
      _ = g 5 * g 13 * g 4 := lead (g 5) h.t17.symm
      _ = g 13 * g 6 * g 4 := tailEq (g 4) h.r5_13_13_6
      _ = g 13 * g 4 * g 10 := lead (g 13) h.r4_10_6_4.symm
      _ = g 4 * g 17 * g 10 := tailEq (g 10) h.t17)

theorem r10_5_17_10 : g 10 * g 5 = g 17 * g 10 := 
  peel (x := g 4) (by
    calc
      _ = g 4 * g 5 * g 17 := lead (g 4) h.r5_17_10_5.symm
      _ = g 4 * g 17 * g 10 := lead (g 4) h.r5_17_17_10)

theorem r16_5_20_21 : g 16 * g 5 = g 20 * g 21 := 
  peel (x := g 10) (by
    calc
      _ = g 4 * g 10 * g 5 := tailEq (g 5) h.t16.symm
      _ = g 4 * g 5 * g 17 := lead (g 4) h.r5_17_10_5.symm
      _ = g 5 * g 4 * g 17 := tailEq (g 17) h.r4_5_5_4
      _ = g 5 * g 17 * g 20 := lead (g 5) h.r4_17_17_20
      _ = g 10 * g 5 * g 20 := tailEq (g 20) h.r5_17_10_5
      _ = g 10 * g 20 * g 21 := lead (g 10) h.t21)

theorem r5_20_16_5 : g 5 * g 20 = g 16 * g 5 := 
  peel (x := g 10) (by
    calc
      _ = g 10 * g 20 * g 21 := lead (g 10) h.t21
      _ = g 10 * g 16 * g 5 := lead (g 10) h.r16_5_20_21.symm)

theorem r10_20_20_10 : g 10 * g 20 = g 20 * g 10 := 
  peel (x := g 17) (by
    calc
      _ = g 5 * g 17 * g 20 := tailEq (g 20) h.r5_17_17_10.symm
      _ = g 5 * g 4 * g 17 := lead (g 5) h.r4_17_17_20.symm
      _ = g 4 * g 5 * g 17 := tailEq (g 17) h.r4_5_5_4.symm
      _ = g 4 * g 17 * g 10 := lead (g 4) h.r5_17_17_10
      _ = g 17 * g 20 * g 10 := tailEq (g 10) h.r4_17_17_20)

theorem r15_7_20_15 : g 15 * g 7 = g 20 * g 15 := 
  peel (x := g 5) (by
    calc
      _ = g 8 * g 5 * g 7 := tailEq (g 7) h.r5_15_8_5
      _ = g 8 * g 7 * g 5 := lead (g 8) h.r5_7_7_5
      _ = g 16 * g 8 * g 5 := tailEq (g 5) h.r8_7_16_8
      _ = g 16 * g 5 * g 15 := lead (g 16) h.r5_15_8_5.symm
      _ = g 5 * g 20 * g 15 := tailEq (g 15) h.r5_20_16_5.symm)

theorem r14_16_16_14 : g 14 * g 16 = g 16 * g 14 := 
  three (b := g 8) (by
    calc
      _ = g 14 * g 8 * g 7 := lead (g 14) h.r8_7_16_8.symm
      _ = g 5 * g 15 * g 7 := tailEq (g 7) h.r5_15_14_8.symm
      _ = g 5 * g 20 * g 15 := lead (g 5) h.r15_7_20_15
      _ = g 16 * g 5 * g 15 := tailEq (g 15) h.r5_20_16_5
      _ = g 16 * g 14 * g 8 := lead (g 16) h.r5_15_14_8)

theorem r13_15_15_13 : g 13 * g 15 = g 15 * g 13 := 
  peel (x := g 5) (by
    calc
      _ = g 6 * g 5 * g 15 := tailEq (g 15) h.r5_13_6_5
      _ = g 6 * g 8 * g 5 := lead (g 6) h.r5_15_8_5
      _ = g 8 * g 6 * g 5 := tailEq (g 5) h.r6_8_8_6
      _ = g 8 * g 5 * g 13 := lead (g 8) h.r5_13_6_5.symm
      _ = g 5 * g 15 * g 13 := tailEq (g 13) h.r5_15_8_5.symm)

theorem r8_13_19_8 : g 8 * g 13 = g 19 * g 8 := 
  peel (x := g 14) (by
    calc
      _ = g 5 * g 15 * g 13 := tailEq (g 13) h.r5_15_14_8.symm
      _ = g 5 * g 13 * g 15 := lead (g 5) h.r13_15_15_13.symm
      _ = g 6 * g 5 * g 15 := tailEq (g 15) h.r5_13_6_5
      _ = g 6 * g 14 * g 8 := lead (g 6) h.r5_15_14_8
      _ = g 14 * g 19 * g 8 := tailEq (g 8) h.t19)

theorem r6_14_19_6 : g 6 * g 14 = g 19 * g 6 := 
  three (b := g 8) (by
    calc
      _ = g 6 * g 8 * g 5 := lead (g 6) h.r8_5_14_8.symm
      _ = g 8 * g 6 * g 5 := tailEq (g 5) h.r6_8_8_6
      _ = g 8 * g 13 * g 6 := lead (g 8) h.r6_5_13_6
      _ = g 19 * g 8 * g 6 := tailEq (g 6) h.r8_13_19_8
      _ = g 19 * g 6 * g 8 := lead (g 19) h.r6_8_8_6.symm)

theorem r14_19_19_6 : g 14 * g 19 = g 19 * g 6 := 
  three (b := g 8) (by
    calc
      _ = g 6 * g 14 * g 8 := tailEq (g 8) h.t19.symm
      _ = g 19 * g 6 * g 8 := tailEq (g 8) h.r6_14_19_6)

theorem r8_13_13_22 : g 8 * g 13 = g 13 * g 22 := 
  three (b := g 6) (by
    calc
      _ = g 8 * g 5 * g 13 := lead (g 8) h.r5_13_13_6.symm
      _ = g 5 * g 15 * g 13 := tailEq (g 13) h.r5_15_8_5.symm
      _ = g 5 * g 13 * g 15 := lead (g 5) h.r13_15_15_13.symm
      _ = g 13 * g 6 * g 15 := tailEq (g 15) h.r5_13_13_6
      _ = g 13 * g 22 * g 6 := lead (g 13) h.t22)

theorem r13_22_19_8 : g 13 * g 22 = g 19 * g 8 := 
  three (b := g 6) (by
    calc
      _ = g 8 * g 13 * g 6 := tailEq (g 6) h.r8_13_13_22.symm
      _ = g 19 * g 8 * g 6 := tailEq (g 6) h.r8_13_19_8)

theorem r1_7_13_11 : g 1 * g 7 = g 13 * g 11 := 
  peel (x := g 5) (by
    calc
      _ = g 1 * g 2 * g 7 := tailEq (g 7) h.r1_2_5_1.symm
      _ = g 1 * g 6 * g 3 := lead (g 1) h.r2_7_6_3
      _ = g 6 * g 9 * g 3 := tailEq (g 3) h.t9
      _ = g 6 * g 5 * g 11 := lead (g 6) h.r5_11_9_3.symm
      _ = g 5 * g 13 * g 11 := tailEq (g 11) h.r5_13_6_5.symm)

theorem r11_1_13_11 : g 11 * g 1 = g 13 * g 11 := 
  peel (x := g 5) (by
    calc
      _ = g 5 * g 1 * g 7 := lead (g 5) h.t11.symm
      _ = g 5 * g 13 * g 11 := lead (g 5) h.r1_7_13_11)

theorem r7_13_13_11 : g 7 * g 13 = g 13 * g 11 := 
  peel (x := g 5) (by
    calc
      _ = g 5 * g 1 * g 7 := lead (g 5) h.t13.symm
      _ = g 5 * g 13 * g 11 := lead (g 5) h.r1_7_13_11)

theorem r1_6_9_1 : g 1 * g 6 = g 9 * g 1 := 
  three (b := g 3) (by
    calc
      _ = g 1 * g 2 * g 7 := lead (g 1) h.r2_7_6_3.symm
      _ = g 5 * g 1 * g 7 := tailEq (g 7) h.r1_2_5_1
      _ = g 5 * g 11 * g 1 := lead (g 5) h.t11
      _ = g 9 * g 3 * g 1 := tailEq (g 1) h.r5_11_9_3
      _ = g 9 * g 1 * g 3 := lead (g 9) h.r1_3_3_1.symm)

theorem r6_9_9_1 : g 6 * g 9 = g 9 * g 1 := 
  three (b := g 3) (by
    calc
      _ = g 1 * g 6 * g 3 := tailEq (g 3) h.t9.symm
      _ = g 9 * g 1 * g 3 := tailEq (g 3) h.r1_6_9_1)

theorem r6_11_11_6 : g 6 * g 11 = g 11 * g 6 := 
  peel (x := g 13) (by
    calc
      _ = g 5 * g 13 * g 11 := tailEq (g 11) h.r5_13_13_6.symm
      _ = g 5 * g 1 * g 7 := lead (g 5) h.r1_7_13_11.symm
      _ = g 1 * g 2 * g 7 := tailEq (g 7) h.r1_2_5_1.symm
      _ = g 1 * g 7 * g 6 := lead (g 1) h.t6
      _ = g 13 * g 11 * g 6 := tailEq (g 6) h.r1_7_13_11)

theorem r3_5_11_9 : g 3 * g 5 = g 11 * g 9 := 
  three (b := g 1) (by
    calc
      _ = g 3 * g 1 * g 2 := lead (g 3) h.r1_2_5_1.symm
      _ = g 1 * g 3 * g 2 := tailEq (g 2) h.r1_3_3_1.symm
      _ = g 1 * g 7 * g 6 := lead (g 1) h.r3_2_7_6
      _ = g 11 * g 1 * g 6 := tailEq (g 6) h.t11
      _ = g 11 * g 9 * g 1 := lead (g 11) h.r1_6_9_1)

theorem r5_11_11_9 : g 5 * g 11 = g 11 * g 9 := 
  three (b := g 1) (by
    calc
      _ = g 3 * g 5 * g 1 := tailEq (g 1) h.r3_5_5_11.symm
      _ = g 11 * g 9 * g 1 := tailEq (g 1) h.r3_5_11_9)

theorem r9_3_11_9 : g 9 * g 3 = g 11 * g 9 := 
  three (b := g 1) (by
    calc
      _ = g 3 * g 5 * g 1 := tailEq (g 1) h.r3_5_9_3.symm
      _ = g 11 * g 9 * g 1 := tailEq (g 1) h.r3_5_11_9)

theorem r1_12_15_1 : g 1 * g 12 = g 15 * g 1 := 
  peel (x := g 5) (by
    calc
      _ = g 1 * g 2 * g 12 := tailEq (g 12) h.r1_2_5_1.symm
      _ = g 1 * g 8 * g 2 := lead (g 1) h.t12.symm
      _ = g 8 * g 1 * g 2 := tailEq (g 2) h.r1_8_8_1
      _ = g 8 * g 5 * g 1 := lead (g 8) h.r1_2_5_1
      _ = g 5 * g 15 * g 1 := tailEq (g 1) h.r5_15_8_5.symm)

theorem r1_12_17_15 : g 1 * g 12 = g 17 * g 15 := 
  peel (x := g 5) (by
    calc
      _ = g 2 * g 5 * g 12 := tailEq (g 12) h.r2_5_5_1.symm
      _ = g 2 * g 12 * g 5 := lead (g 2) h.r5_12_12_5
      _ = g 10 * g 8 * g 5 := tailEq (g 5) h.r2_12_10_8
      _ = g 10 * g 5 * g 15 := lead (g 10) h.r5_15_8_5.symm
      _ = g 5 * g 17 * g 15 := tailEq (g 15) h.r5_17_10_5.symm)

theorem r15_1_17_15 : g 15 * g 1 = g 17 * g 15 := 
  peel (x := g 5) (by
    calc
      _ = g 5 * g 1 * g 12 := lead (g 5) h.r1_12_15_1.symm
      _ = g 5 * g 17 * g 15 := lead (g 5) h.r1_12_17_15)

theorem r1_10_10_14 : g 1 * g 10 = g 10 * g 14 := 
  three (b := g 8) (by
    calc
      _ = g 1 * g 2 * g 12 := lead (g 1) h.r2_12_10_8.symm
      _ = g 2 * g 5 * g 12 := tailEq (g 12) h.t5
      _ = g 2 * g 12 * g 5 := lead (g 2) h.r5_12_12_5
      _ = g 10 * g 8 * g 5 := tailEq (g 5) h.r2_12_10_8
      _ = g 10 * g 14 * g 8 := lead (g 10) h.r8_5_14_8)

theorem r1_10_14_1 : g 1 * g 10 = g 14 * g 1 := 
  three (b := g 8) (by
    calc
      _ = g 1 * g 2 * g 12 := lead (g 1) h.r2_12_10_8.symm
      _ = g 5 * g 1 * g 12 := tailEq (g 12) h.r1_2_5_1
      _ = g 5 * g 15 * g 1 := lead (g 5) h.r1_12_15_1
      _ = g 14 * g 8 * g 1 := tailEq (g 1) h.r5_15_14_8
      _ = g 14 * g 1 * g 8 := lead (g 14) h.r1_8_8_1.symm)

theorem r10_14_14_1 : g 10 * g 14 = g 14 * g 1 := 
  three (b := g 8) (by
    calc
      _ = g 1 * g 10 * g 8 := tailEq (g 8) h.r1_10_10_14.symm
      _ = g 14 * g 1 * g 8 := tailEq (g 8) h.r1_10_14_1)

theorem r1_16_18_1 : g 1 * g 16 = g 18 * g 1 := 
  peel (x := g 14) (by
    calc
      _ = g 1 * g 10 * g 16 := tailEq (g 16) h.r1_10_14_1.symm
      _ = g 1 * g 4 * g 10 := lead (g 1) h.t16.symm
      _ = g 4 * g 1 * g 10 := tailEq (g 10) h.r1_4_4_1
      _ = g 4 * g 14 * g 1 := lead (g 4) h.r1_10_14_1
      _ = g 14 * g 18 * g 1 := tailEq (g 1) h.r4_14_14_18)

theorem r1_16_19_18 : g 1 * g 16 = g 19 * g 18 := 
  peel (x := g 14) (by
    calc
      _ = g 1 * g 10 * g 16 := tailEq (g 16) h.r1_10_14_1.symm
      _ = g 1 * g 6 * g 4 := lead (g 1) h.r6_4_10_16.symm
      _ = g 6 * g 9 * g 4 := tailEq (g 4) h.t9
      _ = g 6 * g 14 * g 18 := lead (g 6) h.t18
      _ = g 14 * g 19 * g 18 := tailEq (g 18) h.t19)

theorem r18_1_19_18 : g 18 * g 1 = g 19 * g 18 := 
  peel (x := g 14) (by
    calc
      _ = g 14 * g 1 * g 16 := lead (g 14) h.r1_16_18_1.symm
      _ = g 14 * g 19 * g 18 := lead (g 14) h.r1_16_19_18)

theorem r1_12_12_17 : g 1 * g 12 = g 12 * g 17 := 
  peel (x := g 4) (by
    calc
      _ = g 1 * g 4 * g 12 := tailEq (g 12) h.r1_4_4_1.symm
      _ = g 1 * g 7 * g 4 := lead (g 1) h.r4_12_7_4
      _ = g 7 * g 13 * g 4 := tailEq (g 4) h.t13
      _ = g 7 * g 4 * g 17 := lead (g 7) h.t17
      _ = g 4 * g 12 * g 17 := tailEq (g 17) h.r4_12_7_4.symm)

theorem r12_17_15_1 : g 12 * g 17 = g 15 * g 1 := 
  peel (x := g 4) (by
    calc
      _ = g 4 * g 1 * g 12 := lead (g 4) h.r1_12_12_17.symm
      _ = g 4 * g 15 * g 1 := lead (g 4) h.r1_12_15_1)

theorem r12_17_17_15 : g 12 * g 17 = g 17 * g 15 := 
  peel (x := g 4) (by
    calc
      _ = g 4 * g 1 * g 12 := lead (g 4) h.r1_12_12_17.symm
      _ = g 4 * g 17 * g 15 := lead (g 4) h.r1_12_17_15)

theorem r7_17_17_7 : g 7 * g 17 = g 17 * g 7 := 
  peel (x := g 12) (by
    calc
      _ = g 4 * g 12 * g 17 := tailEq (g 17) h.r4_12_12_7.symm
      _ = g 4 * g 1 * g 12 := lead (g 4) h.r1_12_12_17.symm
      _ = g 1 * g 4 * g 12 := tailEq (g 12) h.r1_4_4_1.symm
      _ = g 1 * g 12 * g 7 := lead (g 1) h.r4_12_12_7
      _ = g 12 * g 17 * g 7 := tailEq (g 7) h.r1_12_12_17)

theorem r7_20_15_7 : g 7 * g 20 = g 15 * g 7 := 
  peel (x := g 17) (by
    calc
      _ = g 7 * g 17 * g 20 := tailEq (g 20) h.r7_17_17_7.symm
      _ = g 7 * g 4 * g 17 := lead (g 7) h.r4_17_17_20.symm
      _ = g 12 * g 7 * g 17 := tailEq (g 17) h.r7_4_12_7
      _ = g 12 * g 17 * g 7 := lead (g 12) h.r7_17_17_7
      _ = g 17 * g 15 * g 7 := tailEq (g 7) h.r12_17_17_15)

theorem r7_20_20_15 : g 7 * g 20 = g 20 * g 15 := 
  peel (x := g 17) (by
    calc
      _ = g 17 * g 15 * g 7 := lead (g 17) h.r7_20_15_7
      _ = g 17 * g 20 * g 15 := lead (g 17) h.r15_7_20_15)

theorem r4_17_20_13 : g 4 * g 17 = g 20 * g 13 := 
  three (b := g 15) (by
    calc
      _ = g 4 * g 15 * g 1 := lead (g 4) h.r15_1_17_15.symm
      _ = g 15 * g 11 * g 1 := tailEq (g 1) h.r4_15_15_11
      _ = g 15 * g 7 * g 13 := lead (g 15) h.r7_13_11_1.symm
      _ = g 20 * g 15 * g 13 := tailEq (g 13) h.r15_7_20_15
      _ = g 20 * g 13 * g 15 := lead (g 20) h.r13_15_15_13.symm)

theorem r13_4_20_13 : g 13 * g 4 = g 20 * g 13 := 
  three (b := g 15) (by
    calc
      _ = g 4 * g 17 * g 15 := tailEq (g 15) h.t17
      _ = g 20 * g 13 * g 15 := tailEq (g 15) h.r4_17_20_13)

theorem r17_20_20_13 : g 17 * g 20 = g 20 * g 13 := 
  three (b := g 15) (by
    calc
      _ = g 4 * g 17 * g 15 := tailEq (g 15) h.r4_17_17_20.symm
      _ = g 20 * g 13 * g 15 := tailEq (g 15) h.r4_17_20_13)

theorem r1_16_16_19 : g 1 * g 16 = g 16 * g 19 := 
  three (b := g 8) (by
    calc
      _ = g 1 * g 8 * g 7 := lead (g 1) h.r8_7_16_8.symm
      _ = g 8 * g 1 * g 7 := tailEq (g 7) h.r1_8_8_1
      _ = g 8 * g 7 * g 13 := lead (g 8) h.t13
      _ = g 16 * g 8 * g 13 := tailEq (g 13) h.r8_7_16_8
      _ = g 16 * g 19 * g 8 := lead (g 16) h.r8_13_19_8)

theorem r16_19_18_1 : g 16 * g 19 = g 18 * g 1 := 
  three (b := g 8) (by
    calc
      _ = g 1 * g 16 * g 8 := tailEq (g 8) h.r1_16_16_19.symm
      _ = g 18 * g 1 * g 8 := tailEq (g 8) h.r1_16_18_1)

theorem r16_19_19_18 : g 16 * g 19 = g 19 * g 18 := 
  three (b := g 8) (by
    calc
      _ = g 1 * g 16 * g 8 := tailEq (g 8) h.r1_16_16_19.symm
      _ = g 19 * g 18 * g 8 := tailEq (g 8) h.r1_16_19_18)

theorem r2_12_12_10 : g 2 * g 12 = g 12 * g 10 := 
  peel (x := g 4) (by
    calc
      _ = g 2 * g 4 * g 12 := tailEq (g 12) h.r2_4_4_2.symm
      _ = g 2 * g 7 * g 4 := lead (g 2) h.r4_12_7_4
      _ = g 7 * g 6 * g 4 := tailEq (g 4) h.t6
      _ = g 7 * g 4 * g 10 := lead (g 7) h.r4_10_6_4.symm
      _ = g 4 * g 12 * g 10 := tailEq (g 10) h.r4_12_7_4.symm)

theorem r8_2_12_10 : g 8 * g 2 = g 12 * g 10 := 
  peel (x := g 4) (by
    calc
      _ = g 4 * g 2 * g 12 := lead (g 4) h.t12
      _ = g 4 * g 12 * g 10 := lead (g 4) h.r2_12_12_10)

theorem r10_8_12_10 : g 10 * g 8 = g 12 * g 10 := 
  peel (x := g 4) (by
    calc
      _ = g 4 * g 2 * g 12 := lead (g 4) h.r2_12_10_8.symm
      _ = g 4 * g 12 * g 10 := lead (g 4) h.r2_12_12_10)

theorem r7_10_10_7 : g 7 * g 10 = g 10 * g 7 := 
  peel (x := g 12) (by
    calc
      _ = g 4 * g 12 * g 10 := tailEq (g 10) h.r4_12_12_7.symm
      _ = g 4 * g 2 * g 12 := lead (g 4) h.r2_12_12_10.symm
      _ = g 2 * g 4 * g 12 := tailEq (g 12) h.r2_4_4_2.symm
      _ = g 2 * g 12 * g 7 := lead (g 2) h.r4_12_12_7
      _ = g 12 * g 10 * g 7 := tailEq (g 7) h.r2_12_12_10)

theorem r4_10_16_6 : g 4 * g 10 = g 16 * g 6 := 
  three (b := g 8) (by
    calc
      _ = g 4 * g 8 * g 2 := lead (g 4) h.t10.symm
      _ = g 8 * g 3 * g 2 := tailEq (g 2) h.r4_8_8_3
      _ = g 8 * g 7 * g 6 := lead (g 8) h.r3_2_7_6
      _ = g 16 * g 8 * g 6 := tailEq (g 6) h.r8_7_16_8
      _ = g 16 * g 6 * g 8 := lead (g 16) h.r6_8_8_6.symm)

theorem r6_4_16_6 : g 6 * g 4 = g 16 * g 6 := 
  three (b := g 8) (by
    calc
      _ = g 4 * g 10 * g 8 := tailEq (g 8) h.r4_10_6_4.symm
      _ = g 16 * g 6 * g 8 := tailEq (g 8) h.r4_10_16_6)

theorem r10_16_16_6 : g 10 * g 16 = g 16 * g 6 := 
  three (b := g 8) (by
    calc
      _ = g 4 * g 10 * g 8 := tailEq (g 8) h.t16.symm
      _ = g 16 * g 6 * g 8 := tailEq (g 8) h.r4_10_16_6)

theorem r7_16_8_7 : g 7 * g 16 = g 8 * g 7 := 
  three (b := g 6) (by
    calc
      _ = g 7 * g 4 * g 10 := lead (g 7) h.r4_10_16_6.symm
      _ = g 4 * g 12 * g 10 := tailEq (g 10) h.r4_12_7_4.symm
      _ = g 4 * g 8 * g 2 := lead (g 4) h.r8_2_12_10.symm
      _ = g 8 * g 3 * g 2 := tailEq (g 2) h.r4_8_8_3
      _ = g 8 * g 7 * g 6 := lead (g 8) h.r3_2_7_6)

theorem r7_16_16_8 : g 7 * g 16 = g 16 * g 8 := 
  three (b := g 6) (by
    calc
      _ = g 8 * g 7 * g 6 := tailEq (g 6) h.r7_16_8_7
      _ = g 16 * g 8 * g 6 := tailEq (g 6) h.r8_7_16_8)

theorem r8_5_15_14 : g 8 * g 5 = g 15 * g 14 := 
  peel (x := g 4) (by
    calc
      _ = g 3 * g 4 * g 5 := tailEq (g 5) h.t8.symm
      _ = g 3 * g 5 * g 4 := lead (g 3) h.r4_5_5_4
      _ = g 11 * g 9 * g 4 := tailEq (g 4) h.r3_5_11_9
      _ = g 11 * g 4 * g 14 := lead (g 11) h.t14
      _ = g 4 * g 15 * g 14 := tailEq (g 14) h.t15)

theorem r5_15_15_14 : g 5 * g 15 = g 15 * g 14 := 
  peel (x := g 4) (by
    calc
      _ = g 4 * g 8 * g 5 := lead (g 4) h.r5_15_8_5
      _ = g 4 * g 15 * g 14 := lead (g 4) h.r8_5_15_14)

theorem r14_8_15_14 : g 14 * g 8 = g 15 * g 14 := 
  peel (x := g 4) (by
    calc
      _ = g 4 * g 5 * g 15 := lead (g 4) h.r5_15_14_8.symm
      _ = g 4 * g 15 * g 14 := lead (g 4) h.r5_15_15_14)

theorem r4_14_18_9 : g 4 * g 14 = g 18 * g 9 := 
  three (b := g 8) (by
    calc
      _ = g 4 * g 8 * g 5 := lead (g 4) h.r8_5_14_8.symm
      _ = g 8 * g 3 * g 5 := tailEq (g 5) h.r4_8_8_3
      _ = g 8 * g 11 * g 9 := lead (g 8) h.r3_5_11_9
      _ = g 18 * g 8 * g 9 := tailEq (g 9) h.r8_11_18_8
      _ = g 18 * g 9 * g 8 := lead (g 18) h.r8_9_9_8)

theorem r9_4_18_9 : g 9 * g 4 = g 18 * g 9 := 
  three (b := g 8) (by
    calc
      _ = g 4 * g 14 * g 8 := tailEq (g 8) h.t14
      _ = g 18 * g 9 * g 8 := tailEq (g 8) h.r4_14_18_9)

theorem r14_18_18_9 : g 14 * g 18 = g 18 * g 9 := 
  three (b := g 8) (by
    calc
      _ = g 4 * g 14 * g 8 := tailEq (g 8) h.r4_14_14_18.symm
      _ = g 18 * g 9 * g 8 := tailEq (g 8) h.r4_14_18_9)

theorem r11_14_14_11 : g 11 * g 14 = g 14 * g 11 := 
  peel (x := g 15) (by
    calc
      _ = g 4 * g 15 * g 14 := tailEq (g 14) h.r4_15_15_11.symm
      _ = g 4 * g 5 * g 15 := lead (g 4) h.r5_15_15_14.symm
      _ = g 5 * g 4 * g 15 := tailEq (g 15) h.r4_5_5_4
      _ = g 5 * g 15 * g 11 := lead (g 5) h.r4_15_15_11
      _ = g 15 * g 14 * g 11 := tailEq (g 11) h.r5_15_15_14)

theorem r8_11_11_18 : g 8 * g 11 = g 11 * g 18 := 
  three (b := g 9) (by
    calc
      _ = g 8 * g 3 * g 5 := lead (g 8) h.r3_5_11_9.symm
      _ = g 3 * g 4 * g 5 := tailEq (g 5) h.r3_4_8_3.symm
      _ = g 3 * g 5 * g 4 := lead (g 3) h.r4_5_5_4
      _ = g 11 * g 9 * g 4 := tailEq (g 4) h.r3_5_11_9
      _ = g 11 * g 18 * g 9 := lead (g 11) h.r9_4_18_9)

theorem r11_18_18_8 : g 11 * g 18 = g 18 * g 8 := 
  three (b := g 9) (by
    calc
      _ = g 8 * g 11 * g 9 := tailEq (g 9) h.r8_11_11_18.symm
      _ = g 18 * g 8 * g 9 := tailEq (g 9) h.r8_11_18_8)

theorem r13_10_21_13 : g 13 * g 10 = g 21 * g 13 := 
  peel (x := g 20) (by
    calc
      _ = g 4 * g 17 * g 10 := tailEq (g 10) h.r4_17_20_13.symm
      _ = g 4 * g 5 * g 17 := lead (g 4) h.r5_17_17_10.symm
      _ = g 5 * g 4 * g 17 := tailEq (g 17) h.r4_5_5_4
      _ = g 5 * g 20 * g 13 := lead (g 5) h.r4_17_20_13
      _ = g 20 * g 21 * g 13 := tailEq (g 13) h.t21)

theorem r10_21_13_10 : g 10 * g 21 = g 13 * g 10 := 
  peel (x := g 20) (by
    calc
      _ = g 10 * g 20 * g 21 := tailEq (g 21) h.r10_20_20_10.symm
      _ = g 10 * g 5 * g 20 := lead (g 10) h.t21.symm
      _ = g 17 * g 10 * g 20 := tailEq (g 20) h.r10_5_17_10
      _ = g 17 * g 20 * g 10 := lead (g 17) h.r10_20_20_10
      _ = g 20 * g 13 * g 10 := tailEq (g 10) h.r17_20_20_13)

theorem r10_21_21_13 : g 10 * g 21 = g 21 * g 13 := 
  peel (x := g 20) (by
    calc
      _ = g 20 * g 13 * g 10 := lead (g 20) h.r10_21_13_10
      _ = g 20 * g 21 * g 13 := lead (g 20) h.r13_10_21_13)

theorem r13_16_16_13 : g 13 * g 16 = g 16 * g 13 := 
  three (b := g 6) (by
    calc
      _ = g 13 * g 4 * g 10 := lead (g 13) h.r4_10_16_6.symm
      _ = g 4 * g 17 * g 10 := tailEq (g 10) h.t17
      _ = g 4 * g 10 * g 5 := lead (g 4) h.r10_5_17_10.symm
      _ = g 16 * g 6 * g 5 := tailEq (g 5) h.r4_10_16_6
      _ = g 16 * g 13 * g 6 := lead (g 16) h.r6_5_13_6)

theorem r10_15_15_10 : g 10 * g 15 = g 15 * g 10 := 
  peel (x := g 4) (by
    calc
      _ = g 6 * g 4 * g 15 := tailEq (g 15) h.r4_10_6_4
      _ = g 6 * g 11 * g 4 := lead (g 6) h.t15.symm
      _ = g 11 * g 6 * g 4 := tailEq (g 4) h.r6_11_11_6
      _ = g 11 * g 4 * g 10 := lead (g 11) h.r4_10_6_4.symm
      _ = g 4 * g 15 * g 10 := tailEq (g 10) h.t15)

theorem r11_10_23_11 : g 11 * g 10 = g 23 * g 11 := 
  peel (x := g 15) (by
    calc
      _ = g 4 * g 15 * g 10 := tailEq (g 10) h.r4_15_15_11.symm
      _ = g 4 * g 10 * g 15 := lead (g 4) h.r10_15_15_10.symm
      _ = g 6 * g 4 * g 15 := tailEq (g 15) h.r4_10_6_4
      _ = g 6 * g 15 * g 11 := lead (g 6) h.r4_15_15_11
      _ = g 15 * g 23 * g 11 := tailEq (g 11) h.t23)

theorem r11_16_16_22 : g 11 * g 16 = g 16 * g 22 := 
  three (b := g 6) (by
    calc
      _ = g 11 * g 4 * g 10 := lead (g 11) h.r4_10_16_6.symm
      _ = g 4 * g 15 * g 10 := tailEq (g 10) h.t15
      _ = g 4 * g 10 * g 15 := lead (g 4) h.r10_15_15_10.symm
      _ = g 16 * g 6 * g 15 := tailEq (g 15) h.r4_10_16_6
      _ = g 16 * g 22 * g 6 := lead (g 16) h.t22)

theorem r11_16_22_11 : g 11 * g 16 = g 22 * g 11 := 
  three (b := g 6) (by
    calc
      _ = g 11 * g 4 * g 10 := lead (g 11) h.r4_10_16_6.symm
      _ = g 15 * g 11 * g 10 := tailEq (g 10) h.r11_4_15_11
      _ = g 15 * g 23 * g 11 := lead (g 15) h.r11_10_23_11
      _ = g 22 * g 6 * g 11 := tailEq (g 11) h.r15_23_22_6
      _ = g 22 * g 11 * g 6 := lead (g 22) h.r6_11_11_6)

theorem r16_22_22_11 : g 16 * g 22 = g 22 * g 11 := 
  three (b := g 6) (by
    calc
      _ = g 11 * g 16 * g 6 := tailEq (g 6) h.r11_16_16_22.symm
      _ = g 22 * g 11 * g 6 := tailEq (g 6) h.r11_16_22_11)

theorem r14_7_21_24 : g 14 * g 7 = g 21 * g 24 := 
  peel (x := g 15) (by
    calc
      _ = g 5 * g 15 * g 7 := tailEq (g 7) h.r5_15_15_14.symm
      _ = g 5 * g 7 * g 20 := lead (g 5) h.r7_20_15_7.symm
      _ = g 7 * g 5 * g 20 := tailEq (g 20) h.r5_7_7_5
      _ = g 7 * g 20 * g 21 := lead (g 7) h.t21
      _ = g 15 * g 7 * g 21 := tailEq (g 21) h.r7_20_15_7
      _ = g 15 * g 21 * g 24 := lead (g 15) h.t24)

theorem r7_21_14_7 : g 7 * g 21 = g 14 * g 7 := 
  peel (x := g 15) (by
    calc
      _ = g 15 * g 21 * g 24 := lead (g 15) h.t24
      _ = g 15 * g 14 * g 7 := lead (g 15) h.r14_7_21_24.symm)

theorem r15_21_21_15 : g 15 * g 21 = g 21 * g 15 := 
  peel (x := g 20) (by
    calc
      _ = g 7 * g 20 * g 21 := tailEq (g 21) h.r7_20_20_15.symm
      _ = g 7 * g 5 * g 20 := lead (g 7) h.t21.symm
      _ = g 5 * g 7 * g 20 := tailEq (g 20) h.r5_7_7_5.symm
      _ = g 5 * g 20 * g 15 := lead (g 5) h.r7_20_20_15
      _ = g 20 * g 21 * g 15 := tailEq (g 15) h.t21)

theorem r15_24_24_16 : g 15 * g 24 = g 24 * g 16 := 
  peel (x := g 21) (by
    calc
      _ = g 15 * g 21 * g 24 := tailEq (g 24) h.r15_21_21_15.symm
      _ = g 15 * g 14 * g 7 := lead (g 15) h.r14_7_21_24.symm
      _ = g 14 * g 8 * g 7 := tailEq (g 7) h.r14_8_15_14.symm
      _ = g 14 * g 7 * g 16 := lead (g 14) h.r7_16_8_7.symm
      _ = g 21 * g 24 * g 16 := tailEq (g 16) h.r14_7_21_24)

theorem r14_13_23_14 : g 14 * g 13 = g 23 * g 14 := 
  peel (x := g 15) (by
    calc
      _ = g 5 * g 15 * g 13 := tailEq (g 13) h.r5_15_15_14.symm
      _ = g 5 * g 13 * g 15 := lead (g 5) h.r13_15_15_13.symm
      _ = g 6 * g 5 * g 15 := tailEq (g 15) h.r5_13_6_5
      _ = g 6 * g 15 * g 14 := lead (g 6) h.r5_15_15_14
      _ = g 15 * g 23 * g 14 := tailEq (g 14) h.t23)

theorem r13_23_14_13 : g 13 * g 23 = g 14 * g 13 := 
  peel (x := g 15) (by
    calc
      _ = g 13 * g 15 * g 23 := tailEq (g 23) h.r13_15_15_13.symm
      _ = g 13 * g 6 * g 15 := lead (g 13) h.t23.symm
      _ = g 5 * g 13 * g 15 := tailEq (g 15) h.r5_13_13_6.symm
      _ = g 5 * g 15 * g 13 := lead (g 5) h.r13_15_15_13
      _ = g 15 * g 14 * g 13 := tailEq (g 13) h.r5_15_15_14)

theorem r13_23_23_14 : g 13 * g 23 = g 23 * g 14 := 
  peel (x := g 15) (by
    calc
      _ = g 15 * g 14 * g 13 := lead (g 15) h.r13_23_14_13
      _ = g 15 * g 23 * g 14 := lead (g 15) h.r14_13_23_14)

theorem r8_13_22_19 : g 8 * g 13 = g 22 * g 19 := 
  three (b := g 6) (by
    calc
      _ = g 8 * g 5 * g 13 := lead (g 8) h.r5_13_13_6.symm
      _ = g 15 * g 14 * g 13 := tailEq (g 13) h.r8_5_15_14
      _ = g 15 * g 23 * g 14 := lead (g 15) h.r14_13_23_14
      _ = g 22 * g 6 * g 14 := tailEq (g 14) h.r15_23_22_6
      _ = g 22 * g 19 * g 6 := lead (g 22) h.r6_14_19_6)

theorem r13_22_22_19 : g 13 * g 22 = g 22 * g 19 := 
  three (b := g 6) (by
    calc
      _ = g 8 * g 13 * g 6 := tailEq (g 6) h.r8_13_13_22.symm
      _ = g 22 * g 19 * g 6 := tailEq (g 6) h.r8_13_22_19)

theorem r19_8_22_19 : g 19 * g 8 = g 22 * g 19 := 
  three (b := g 6) (by
    calc
      _ = g 8 * g 13 * g 6 := tailEq (g 6) h.r8_13_19_8.symm
      _ = g 22 * g 19 * g 6 := tailEq (g 6) h.r8_13_22_19)

theorem r14_22_22_14 : g 14 * g 22 = g 22 * g 14 := 
  three (b := g 19) (by
    calc
      _ = g 14 * g 8 * g 13 := lead (g 14) h.r8_13_22_19.symm
      _ = g 8 * g 5 * g 13 := tailEq (g 13) h.r8_5_14_8.symm
      _ = g 8 * g 13 * g 6 := lead (g 8) h.r5_13_13_6
      _ = g 22 * g 19 * g 6 := tailEq (g 6) h.r8_13_22_19
      _ = g 22 * g 14 * g 19 := lead (g 22) h.r14_19_19_6.symm)

theorem r6_18_18_6 : g 6 * g 18 = g 18 * g 6 := 
  peel (x := g 11) (by
    calc
      _ = g 6 * g 11 * g 18 := tailEq (g 18) h.r6_11_11_6.symm
      _ = g 6 * g 8 * g 11 := lead (g 6) h.r8_11_11_18.symm
      _ = g 8 * g 6 * g 11 := tailEq (g 11) h.r6_8_8_6
      _ = g 8 * g 11 * g 6 := lead (g 8) h.r6_11_11_6
      _ = g 11 * g 18 * g 6 := tailEq (g 6) h.r8_11_11_18)

theorem r11_19_19_11 : g 11 * g 19 = g 19 * g 11 := 
  peel (x := g 14) (by
    calc
      _ = g 11 * g 14 * g 19 := tailEq (g 19) h.r11_14_14_11.symm
      _ = g 11 * g 6 * g 14 := lead (g 11) h.t19.symm
      _ = g 6 * g 11 * g 14 := tailEq (g 14) h.r6_11_11_6.symm
      _ = g 6 * g 14 * g 11 := lead (g 6) h.r11_14_14_11
      _ = g 14 * g 19 * g 11 := tailEq (g 11) h.t19)

theorem r16_23_23_16 : g 16 * g 23 = g 23 * g 16 := 
  peel (x := g 13) (by
    calc
      _ = g 16 * g 13 * g 23 := tailEq (g 23) h.r13_16_16_13
      _ = g 16 * g 14 * g 13 := lead (g 16) h.r13_23_14_13
      _ = g 14 * g 16 * g 13 := tailEq (g 13) h.r14_16_16_14.symm
      _ = g 14 * g 13 * g 16 := lead (g 14) h.r13_16_16_13.symm
      _ = g 13 * g 23 * g 16 := tailEq (g 16) h.r13_23_14_13.symm)

theorem r10_24_11_10 : g 10 * g 24 = g 11 * g 10 := 
  peel (x := g 13) (by
    calc
      _ = g 10 * g 21 * g 24 := tailEq (g 24) h.r10_21_13_10.symm
      _ = g 10 * g 7 * g 21 := lead (g 10) h.t24.symm
      _ = g 7 * g 10 * g 21 := tailEq (g 21) h.r7_10_10_7.symm
      _ = g 7 * g 13 * g 10 := lead (g 7) h.r10_21_13_10
      _ = g 13 * g 11 * g 10 := tailEq (g 10) h.r7_13_13_11)

theorem r10_24_23_11 : g 10 * g 24 = g 23 * g 11 := 
  peel (x := g 13) (by
    calc
      _ = g 13 * g 11 * g 10 := lead (g 13) h.r10_24_11_10
      _ = g 13 * g 23 * g 11 := lead (g 13) h.r11_10_23_11)

theorem r14_7_24_14 : g 14 * g 7 = g 24 * g 14 := 
  peel (x := g 10) (by
    calc
      _ = g 1 * g 10 * g 7 := tailEq (g 7) h.r1_10_10_14.symm
      _ = g 1 * g 7 * g 10 := lead (g 1) h.r7_10_10_7.symm
      _ = g 11 * g 1 * g 10 := tailEq (g 10) h.t11
      _ = g 11 * g 10 * g 14 := lead (g 11) h.r1_10_10_14
      _ = g 10 * g 24 * g 14 := tailEq (g 14) h.r10_24_11_10.symm)

theorem r7_21_24_14 : g 7 * g 21 = g 24 * g 14 := 
  peel (x := g 10) (by
    calc
      _ = g 10 * g 14 * g 7 := lead (g 10) h.r7_21_14_7
      _ = g 10 * g 24 * g 14 := lead (g 10) h.r14_7_24_14)

theorem r21_24_24_14 : g 21 * g 24 = g 24 * g 14 := 
  peel (x := g 10) (by
    calc
      _ = g 10 * g 7 * g 21 := lead (g 10) h.t24.symm
      _ = g 10 * g 24 * g 14 := lead (g 10) h.r7_21_24_14)

theorem r13_24_24_13 : g 13 * g 24 = g 24 * g 13 := 
  peel (x := g 21) (by
    calc
      _ = g 10 * g 21 * g 24 := tailEq (g 24) h.r10_21_21_13.symm
      _ = g 10 * g 7 * g 21 := lead (g 10) h.t24.symm
      _ = g 7 * g 10 * g 21 := tailEq (g 21) h.r7_10_10_7.symm
      _ = g 7 * g 21 * g 13 := lead (g 7) h.r10_21_21_13
      _ = g 21 * g 24 * g 13 := tailEq (g 13) h.t24)

theorem r10_24_24_23 : g 10 * g 24 = g 24 * g 23 := 
  three (b := g 14) (by
    calc
      _ = g 10 * g 7 * g 21 := lead (g 10) h.r7_21_24_14.symm
      _ = g 7 * g 10 * g 21 := tailEq (g 21) h.r7_10_10_7.symm
      _ = g 7 * g 21 * g 13 := lead (g 7) h.r10_21_21_13
      _ = g 24 * g 14 * g 13 := tailEq (g 13) h.r7_21_24_14
      _ = g 24 * g 23 * g 14 := lead (g 24) h.r14_13_23_14)

theorem r11_10_24_23 : g 11 * g 10 = g 24 * g 23 := 
  three (b := g 14) (by
    calc
      _ = g 10 * g 24 * g 14 := tailEq (g 14) h.r10_24_11_10.symm
      _ = g 24 * g 23 * g 14 := tailEq (g 14) h.r10_24_24_23)

theorem r23_11_24_23 : g 23 * g 11 = g 24 * g 23 := 
  three (b := g 14) (by
    calc
      _ = g 10 * g 24 * g 14 := tailEq (g 14) h.r10_24_23_11.symm
      _ = g 24 * g 23 * g 14 := tailEq (g 14) h.r10_24_24_23)

theorem r16_5_21_16 : g 16 * g 5 = g 21 * g 16 := 
  peel (x := g 10) (by
    calc
      _ = g 4 * g 10 * g 5 := tailEq (g 5) h.t16.symm
      _ = g 4 * g 17 * g 10 := lead (g 4) h.r10_5_17_10
      _ = g 13 * g 4 * g 10 := tailEq (g 10) h.t17.symm
      _ = g 13 * g 10 * g 16 := lead (g 13) h.t16
      _ = g 10 * g 21 * g 16 := tailEq (g 16) h.r10_21_13_10.symm)

theorem r5_20_21_16 : g 5 * g 20 = g 21 * g 16 := 
  peel (x := g 10) (by
    calc
      _ = g 10 * g 16 * g 5 := lead (g 10) h.r5_20_16_5
      _ = g 10 * g 21 * g 16 := lead (g 10) h.r16_5_21_16)

theorem r20_21_21_16 : g 20 * g 21 = g 21 * g 16 := 
  peel (x := g 10) (by
    calc
      _ = g 10 * g 5 * g 20 := lead (g 10) h.t21.symm
      _ = g 10 * g 21 * g 16 := lead (g 10) h.r5_20_21_16)

theorem r16_15_24_16 : g 16 * g 15 = g 24 * g 16 := 
  peel (x := g 10) (by
    calc
      _ = g 4 * g 10 * g 15 := tailEq (g 15) h.t16.symm
      _ = g 4 * g 15 * g 10 := lead (g 4) h.r10_15_15_10
      _ = g 11 * g 4 * g 10 := tailEq (g 10) h.t15.symm
      _ = g 11 * g 10 * g 16 := lead (g 11) h.t16
      _ = g 10 * g 24 * g 16 := tailEq (g 16) h.r10_24_11_10.symm)

theorem r15_24_16_15 : g 15 * g 24 = g 16 * g 15 := 
  peel (x := g 10) (by
    calc
      _ = g 10 * g 24 * g 16 := lead (g 10) h.r15_24_24_16
      _ = g 10 * g 16 * g 15 := lead (g 10) h.r16_15_24_16.symm)

theorem r6_15_23_22 : g 6 * g 15 = g 23 * g 22 := 
  peel (x := g 16) (by
    calc
      _ = g 10 * g 16 * g 15 := tailEq (g 15) h.r10_16_16_6.symm
      _ = g 10 * g 24 * g 16 := lead (g 10) h.r16_15_24_16
      _ = g 23 * g 11 * g 16 := tailEq (g 16) h.r10_24_23_11
      _ = g 23 * g 16 * g 22 := lead (g 23) h.r11_16_16_22
      _ = g 16 * g 23 * g 22 := tailEq (g 22) h.r16_23_23_16.symm)

theorem r22_6_23_22 : g 22 * g 6 = g 23 * g 22 := 
  peel (x := g 16) (by
    calc
      _ = g 16 * g 6 * g 15 := lead (g 16) h.t22.symm
      _ = g 16 * g 23 * g 22 := lead (g 16) h.r6_15_23_22)

theorem r15_23_23_22 : g 15 * g 23 = g 23 * g 22 := 
  peel (x := g 16) (by
    calc
      _ = g 16 * g 6 * g 15 := lead (g 16) h.t23.symm
      _ = g 16 * g 23 * g 22 := lead (g 16) h.r6_15_23_22)

end Proofs

theorem fuseL {a b c i j d : G} (ab : a*b=i) (bc : b*c=j) (k : a*j=d) : i*c=d := by
  rw [← ab,mul_assoc,bc,k]

theorem fuseR {a b c i j d : G} (ab : a*b=i) (bc : b*c=j) (k : i*c=d) : a*j=d := by
  rw [← bc,← mul_assoc,ab,k]

namespace Proofs
variable (h : Proofs g)
include h

theorem p2_5 : g 2 * g 5 = g 25 := h.t5.symm.trans h.s25
theorem p5_1 : g 5 * g 1 = g 25 := h.r1_2_5_1.symm.trans h.s25
theorem p3_1 : g 3 * g 1 = g 26 := h.r1_3_3_1.symm.trans h.s26
theorem p4_1 : g 4 * g 1 = g 27 := h.r1_4_4_1.symm.trans h.s27
theorem p6_9 : g 6 * g 9 = g 28 := h.t9.symm.trans h.s28
theorem p9_1 : g 9 * g 1 = g 28 := h.r1_6_9_1.symm.trans h.s28
theorem p7_13 : g 7 * g 13 = g 29 := h.t13.symm.trans h.s29
theorem p11_1 : g 11 * g 1 = g 29 := h.t11.symm.trans h.s29
theorem p13_11 : g 13 * g 11 = g 29 := h.r1_7_13_11.symm.trans h.s29
theorem p8_1 : g 8 * g 1 = g 30 := h.r1_8_8_1.symm.trans h.s30
theorem p10_14 : g 10 * g 14 = g 31 := h.r1_10_10_14.symm.trans h.s31
theorem p14_1 : g 14 * g 1 = g 31 := h.r1_10_14_1.symm.trans h.s31
theorem p12_17 : g 12 * g 17 = g 32 := h.r1_12_12_17.symm.trans h.s32
theorem p15_1 : g 15 * g 1 = g 32 := h.r1_12_15_1.symm.trans h.s32
theorem p17_15 : g 17 * g 15 = g 32 := h.r1_12_17_15.symm.trans h.s32
theorem p16_19 : g 16 * g 19 = g 33 := h.r1_16_16_19.symm.trans h.s33
theorem p18_1 : g 18 * g 1 = g 33 := h.r1_16_18_1.symm.trans h.s33
theorem p19_18 : g 19 * g 18 = g 33 := h.r1_16_19_18.symm.trans h.s33
theorem p4_2 : g 4 * g 2 = g 34 := h.r2_4_4_2.symm.trans h.s34
theorem p3_2 : g 3 * g 2 = g 35 := h.t7.trans h.s35
theorem p6_3 : g 6 * g 3 = g 35 := h.r2_7_6_3.symm.trans h.s35
theorem p7_6 : g 7 * g 6 = g 35 := h.t6.symm.trans h.s35
theorem p8_2 : g 8 * g 2 = g 36 := h.t12.trans h.s36
theorem p10_8 : g 10 * g 8 = g 36 := h.r2_12_10_8.symm.trans h.s36
theorem p12_10 : g 12 * g 10 = g 36 := h.r2_12_12_10.symm.trans h.s36
theorem p4_8 : g 4 * g 8 = g 37 := h.t8.symm.trans h.s37
theorem p8_3 : g 8 * g 3 = g 37 := h.r3_4_8_3.symm.trans h.s37
theorem p5_11 : g 5 * g 11 = g 38 := h.r3_5_5_11.symm.trans h.s38
theorem p9_3 : g 9 * g 3 = g 38 := h.r3_5_9_3.symm.trans h.s38
theorem p11_9 : g 11 * g 9 = g 38 := h.r3_5_11_9.symm.trans h.s38
theorem p5_4 : g 5 * g 4 = g 39 := h.r4_5_5_4.symm.trans h.s39
theorem p6_4 : g 6 * g 4 = g 40 := h.r4_10_6_4.symm.trans h.s40
theorem p10_16 : g 10 * g 16 = g 40 := h.t16.symm.trans h.s40
theorem p16_6 : g 16 * g 6 = g 40 := h.r4_10_16_6.symm.trans h.s40
theorem p7_4 : g 7 * g 4 = g 41 := h.r4_12_7_4.symm.trans h.s41
theorem p12_7 : g 12 * g 7 = g 41 := h.r4_12_12_7.symm.trans h.s41
theorem p9_4 : g 9 * g 4 = g 42 := h.t14.trans h.s42
theorem p14_18 : g 14 * g 18 = g 42 := h.r4_14_14_18.symm.trans h.s42
theorem p18_9 : g 18 * g 9 = g 42 := h.r4_14_18_9.symm.trans h.s42
theorem p11_4 : g 11 * g 4 = g 43 := h.t15.trans h.s43
theorem p15_11 : g 15 * g 11 = g 43 := h.r4_15_15_11.symm.trans h.s43
theorem p13_4 : g 13 * g 4 = g 44 := h.t17.trans h.s44
theorem p17_20 : g 17 * g 20 = g 44 := h.r4_17_17_20.symm.trans h.s44
theorem p20_13 : g 20 * g 13 = g 44 := h.r4_17_20_13.symm.trans h.s44
theorem p7_5 : g 7 * g 5 = g 45 := h.r5_7_7_5.symm.trans h.s45
theorem p12_5 : g 12 * g 5 = g 46 := h.r5_12_12_5.symm.trans h.s46
theorem p6_5 : g 6 * g 5 = g 47 := h.r5_13_6_5.symm.trans h.s47
theorem p13_6 : g 13 * g 6 = g 47 := h.r5_13_13_6.symm.trans h.s47
theorem p8_5 : g 8 * g 5 = g 48 := h.r5_15_8_5.symm.trans h.s48
theorem p14_8 : g 14 * g 8 = g 48 := h.r5_15_14_8.symm.trans h.s48
theorem p15_14 : g 15 * g 14 = g 48 := h.r5_15_15_14.symm.trans h.s48
theorem p10_5 : g 10 * g 5 = g 49 := h.r5_17_10_5.symm.trans h.s49
theorem p17_10 : g 17 * g 10 = g 49 := h.r5_17_17_10.symm.trans h.s49
theorem p16_5 : g 16 * g 5 = g 50 := h.r5_20_16_5.symm.trans h.s50
theorem p20_21 : g 20 * g 21 = g 50 := h.t21.symm.trans h.s50
theorem p21_16 : g 21 * g 16 = g 50 := h.r5_20_21_16.symm.trans h.s50
theorem p8_6 : g 8 * g 6 = g 51 := h.r6_8_8_6.symm.trans h.s51
theorem p11_6 : g 11 * g 6 = g 52 := h.r6_11_11_6.symm.trans h.s52
theorem p14_19 : g 14 * g 19 = g 53 := h.t19.symm.trans h.s53
theorem p19_6 : g 19 * g 6 = g 53 := h.r6_14_19_6.symm.trans h.s53
theorem p15_23 : g 15 * g 23 = g 54 := h.t23.symm.trans h.s54
theorem p22_6 : g 22 * g 6 = g 54 := h.t22.symm.trans h.s54
theorem p23_22 : g 23 * g 22 = g 54 := h.r6_15_23_22.symm.trans h.s54
theorem p18_6 : g 18 * g 6 = g 55 := h.r6_18_18_6.symm.trans h.s55
theorem p10_7 : g 10 * g 7 = g 56 := h.r7_10_10_7.symm.trans h.s56
theorem p8_7 : g 8 * g 7 = g 57 := h.r7_16_8_7.symm.trans h.s57
theorem p16_8 : g 16 * g 8 = g 57 := h.r7_16_16_8.symm.trans h.s57
theorem p17_7 : g 17 * g 7 = g 58 := h.r7_17_17_7.symm.trans h.s58
theorem p15_7 : g 15 * g 7 = g 59 := h.r7_20_15_7.symm.trans h.s59
theorem p20_15 : g 20 * g 15 = g 59 := h.r7_20_20_15.symm.trans h.s59
theorem p14_7 : g 14 * g 7 = g 60 := h.r7_21_14_7.symm.trans h.s60
theorem p21_24 : g 21 * g 24 = g 60 := h.t24.symm.trans h.s60
theorem p24_14 : g 24 * g 14 = g 60 := h.r7_21_24_14.symm.trans h.s60
theorem p9_8 : g 9 * g 8 = g 61 := h.r8_9_9_8.symm.trans h.s61
theorem p11_18 : g 11 * g 18 = g 62 := h.r8_11_11_18.symm.trans h.s62
theorem p18_8 : g 18 * g 8 = g 62 := h.r8_11_18_8.symm.trans h.s62
theorem p13_22 : g 13 * g 22 = g 63 := h.r8_13_13_22.symm.trans h.s63
theorem p19_8 : g 19 * g 8 = g 63 := h.r8_13_19_8.symm.trans h.s63
theorem p22_19 : g 22 * g 19 = g 63 := h.r8_13_22_19.symm.trans h.s63
theorem p15_10 : g 15 * g 10 = g 64 := h.r10_15_15_10.symm.trans h.s64
theorem p20_10 : g 20 * g 10 = g 65 := h.r10_20_20_10.symm.trans h.s65
theorem p13_10 : g 13 * g 10 = g 66 := h.r10_21_13_10.symm.trans h.s66
theorem p21_13 : g 21 * g 13 = g 66 := h.r10_21_21_13.symm.trans h.s66
theorem p11_10 : g 11 * g 10 = g 67 := h.r10_24_11_10.symm.trans h.s67
theorem p23_11 : g 23 * g 11 = g 67 := h.r10_24_23_11.symm.trans h.s67
theorem p24_23 : g 24 * g 23 = g 67 := h.r10_24_24_23.symm.trans h.s67
theorem p14_11 : g 14 * g 11 = g 68 := h.r11_14_14_11.symm.trans h.s68
theorem p16_22 : g 16 * g 22 = g 69 := h.r11_16_16_22.symm.trans h.s69
theorem p22_11 : g 22 * g 11 = g 69 := h.r11_16_22_11.symm.trans h.s69
theorem p19_11 : g 19 * g 11 = g 70 := h.r11_19_19_11.symm.trans h.s70
theorem p15_13 : g 15 * g 13 = g 71 := h.r13_15_15_13.symm.trans h.s71
theorem p16_13 : g 16 * g 13 = g 72 := h.r13_16_16_13.symm.trans h.s72
theorem p14_13 : g 14 * g 13 = g 73 := h.r13_23_14_13.symm.trans h.s73
theorem p23_14 : g 23 * g 14 = g 73 := h.r13_23_23_14.symm.trans h.s73
theorem p24_13 : g 24 * g 13 = g 74 := h.r13_24_24_13.symm.trans h.s74
theorem p16_14 : g 16 * g 14 = g 75 := h.r14_16_16_14.symm.trans h.s75
theorem p22_14 : g 22 * g 14 = g 76 := h.r14_22_22_14.symm.trans h.s76
theorem p21_15 : g 21 * g 15 = g 77 := h.r15_21_21_15.symm.trans h.s77
theorem p16_15 : g 16 * g 15 = g 78 := h.r15_24_16_15.symm.trans h.s78
theorem p24_16 : g 24 * g 16 = g 78 := h.r15_24_24_16.symm.trans h.s78
theorem p23_16 : g 23 * g 16 = g 79 := h.r16_23_23_16.symm.trans h.s79
theorem p25_4 : g 25 * g 4 = g 80 := fuseL h.s25 h.s34 h.s80
theorem p2_39 : g 2 * g 39 = g 80 := fuseR h.p2_5 h.p5_4 h.p25_4
theorem p5_27 : g 5 * g 27 = g 80 := fuseR h.p5_1 h.s27 h.p25_4
theorem p27_2 : g 27 * g 2 = g 80 := fuseL h.s27 h.p4_2 h.s80
theorem p4_25 : g 4 * g 25 = g 80 := fuseR h.p4_1 h.s25 h.p27_2
theorem p34_5 : g 34 * g 5 = g 80 := fuseL h.s34 h.s39 h.p2_39
theorem p39_1 : g 39 * g 1 = g 80 := fuseL h.s39 h.p5_1 h.p4_25
theorem p25_7 : g 25 * g 7 = g 81 := fuseL h.s25 h.s35 h.s81
theorem p2_45 : g 2 * g 45 = g 81 := fuseR h.p2_5 h.s45 h.p25_7
theorem p5_29 : g 5 * g 29 = g 81 := fuseR h.p5_1 h.s29 h.p25_7
theorem p26_2 : g 26 * g 2 = g 81 := fuseL h.s26 h.p3_2 h.s81
theorem p3_25 : g 3 * g 25 = g 81 := fuseR h.p3_1 h.s25 h.p26_2
theorem p28_3 : g 28 * g 3 = g 81 := fuseL h.s28 h.p6_3 h.s81
theorem p6_38 : g 6 * g 38 = g 81 := fuseR h.p6_9 h.p9_3 h.p28_3
theorem p9_26 : g 9 * g 26 = g 81 := fuseR h.p9_1 h.s26 h.p28_3
theorem p29_6 : g 29 * g 6 = g 81 := fuseL h.s29 h.p7_6 h.s81
theorem p7_47 : g 7 * g 47 = g 81 := fuseR h.p7_13 h.p13_6 h.p29_6
theorem p11_28 : g 11 * g 28 = g 81 := fuseR h.p11_1 h.s28 h.p29_6
theorem p13_52 : g 13 * g 52 = g 81 := fuseR h.p13_11 h.p11_6 h.p29_6
theorem p35_5 : g 35 * g 5 = g 81 := fuseL h.s35 h.p7_5 h.p2_45
theorem p38_1 : g 38 * g 1 = g 81 := fuseL h.s38 h.p5_1 h.p3_25
theorem p45_13 : g 45 * g 13 = g 81 := fuseL h.s45 h.p7_13 h.p5_29
theorem p47_11 : g 47 * g 11 = g 81 := fuseL h.s47 h.p13_11 h.p5_29
theorem p52_9 : g 52 * g 9 = g 81 := fuseL h.s52 h.p11_9 h.p6_38
theorem p25_12 : g 25 * g 12 = g 82 := fuseL h.s25 h.s36 h.s82
theorem p2_46 : g 2 * g 46 = g 82 := fuseR h.p2_5 h.s46 h.p25_12
theorem p5_32 : g 5 * g 32 = g 82 := fuseR h.p5_1 h.s32 h.p25_12
theorem p30_2 : g 30 * g 2 = g 82 := fuseL h.s30 h.p8_2 h.s82
theorem p8_25 : g 8 * g 25 = g 82 := fuseR h.p8_1 h.s25 h.p30_2
theorem p31_8 : g 31 * g 8 = g 82 := fuseL h.s31 h.p10_8 h.s82
theorem p10_48 : g 10 * g 48 = g 82 := fuseR h.p10_14 h.p14_8 h.p31_8
theorem p14_30 : g 14 * g 30 = g 82 := fuseR h.p14_1 h.s30 h.p31_8
theorem p32_10 : g 32 * g 10 = g 82 := fuseL h.s32 h.p12_10 h.s82
theorem p12_49 : g 12 * g 49 = g 82 := fuseR h.p12_17 h.p17_10 h.p32_10
theorem p15_31 : g 15 * g 31 = g 82 := fuseR h.p15_1 h.s31 h.p32_10
theorem p17_64 : g 17 * g 64 = g 82 := fuseR h.p17_15 h.p15_10 h.p32_10
theorem p36_5 : g 36 * g 5 = g 82 := fuseL h.s36 h.p12_5 h.p2_46
theorem p46_17 : g 46 * g 17 = g 82 := fuseL h.s46 h.p12_17 h.p5_32
theorem p48_1 : g 48 * g 1 = g 82 := fuseL h.s48 h.p15_1 h.p5_32
theorem p49_15 : g 49 * g 15 = g 82 := fuseL h.s49 h.p17_15 h.p5_32
theorem p64_14 : g 64 * g 14 = g 82 := fuseL h.s64 h.p15_14 h.p10_48
theorem p26_4 : g 26 * g 4 = g 83 := fuseL h.s26 h.s37 h.s83
theorem p3_27 : g 3 * g 27 = g 83 := fuseR h.p3_1 h.s27 h.p26_4
theorem p27_8 : g 27 * g 8 = g 83 := fuseL h.s27 h.p4_8 h.s83
theorem p4_30 : g 4 * g 30 = g 83 := fuseR h.p4_1 h.s30 h.p27_8
theorem p30_3 : g 30 * g 3 = g 83 := fuseL h.s30 h.p8_3 h.s83
theorem p8_26 : g 8 * g 26 = g 83 := fuseR h.p8_1 h.s26 h.p30_3
theorem p37_1 : g 37 * g 1 = g 83 := fuseL h.s37 h.p4_1 h.p3_27
theorem p27_10 : g 27 * g 10 = g 84 := fuseL h.s27 h.s40 h.s84
theorem p4_31 : g 4 * g 31 = g 84 := fuseR h.p4_1 h.s31 h.p27_10
theorem p28_4 : g 28 * g 4 = g 84 := fuseL h.s28 h.p6_4 h.s84
theorem p6_42 : g 6 * g 42 = g 84 := fuseR h.p6_9 h.p9_4 h.p28_4
theorem p9_27 : g 9 * g 27 = g 84 := fuseR h.p9_1 h.s27 h.p28_4
theorem p31_16 : g 31 * g 16 = g 84 := fuseL h.s31 h.p10_16 h.s84
theorem p10_75 : g 10 * g 75 = g 84 := fuseR h.p10_14 h.s75 h.p31_16
theorem p14_33 : g 14 * g 33 = g 84 := fuseR h.p14_1 h.s33 h.p31_16
theorem p33_6 : g 33 * g 6 = g 84 := fuseL h.s33 h.p16_6 h.s84
theorem p16_53 : g 16 * g 53 = g 84 := fuseR h.p16_19 h.p19_6 h.p33_6
theorem p18_28 : g 18 * g 28 = g 84 := fuseR h.p18_1 h.s28 h.p33_6
theorem p19_55 : g 19 * g 55 = g 84 := fuseR h.p19_18 h.p18_6 h.p33_6
theorem p40_14 : g 40 * g 14 = g 84 := fuseL h.s40 h.p10_14 h.p4_31
theorem p42_1 : g 42 * g 1 = g 84 := fuseL h.s42 h.p14_1 h.p4_31
theorem p53_18 : g 53 * g 18 = g 84 := fuseL h.s53 h.p14_18 h.p6_42
theorem p55_9 : g 55 * g 9 = g 84 := fuseL h.s55 h.p18_9 h.p6_42
theorem p75_19 : g 75 * g 19 = g 84 := fuseL h.s75 h.p16_19 h.p14_33
theorem p27_12 : g 27 * g 12 = g 85 := fuseL h.s27 h.s41 h.s85
theorem p4_32 : g 4 * g 32 = g 85 := fuseR h.p4_1 h.s32 h.p27_12
theorem p29_4 : g 29 * g 4 = g 85 := fuseL h.s29 h.p7_4 h.s85
theorem p7_44 : g 7 * g 44 = g 85 := fuseR h.p7_13 h.p13_4 h.p29_4
theorem p11_27 : g 11 * g 27 = g 85 := fuseR h.p11_1 h.s27 h.p29_4
theorem p13_43 : g 13 * g 43 = g 85 := fuseR h.p13_11 h.p11_4 h.p29_4
theorem p32_7 : g 32 * g 7 = g 85 := fuseL h.s32 h.p12_7 h.s85
theorem p12_58 : g 12 * g 58 = g 85 := fuseR h.p12_17 h.p17_7 h.p32_7
theorem p15_29 : g 15 * g 29 = g 85 := fuseR h.p15_1 h.s29 h.p32_7
theorem p17_59 : g 17 * g 59 = g 85 := fuseR h.p17_15 h.p15_7 h.p32_7
theorem p41_17 : g 41 * g 17 = g 85 := fuseL h.s41 h.p12_17 h.p4_32
theorem p43_1 : g 43 * g 1 = g 85 := fuseL h.s43 h.p15_1 h.p4_32
theorem p44_15 : g 44 * g 15 = g 85 := fuseL h.s44 h.p17_15 h.p4_32
theorem p20_71 : g 20 * g 71 = g 85 := fuseR h.p20_13 h.s71 h.p44_15
theorem p58_20 : g 58 * g 20 = g 85 := fuseL h.s58 h.p17_20 h.p7_44
theorem p59_13 : g 59 * g 13 = g 85 := fuseL h.s59 h.p20_13 h.p7_44
theorem p71_11 : g 71 * g 11 = g 85 := fuseL h.s71 h.p15_11 h.p13_43
theorem p28_8 : g 28 * g 8 = g 86 := fuseL h.s28 h.s51 h.s86
theorem p6_61 : g 6 * g 61 = g 86 := fuseR h.p6_9 h.p9_8 h.p28_8
theorem p9_30 : g 9 * g 30 = g 86 := fuseR h.p9_1 h.s30 h.p28_8
theorem p30_6 : g 30 * g 6 = g 86 := fuseL h.s30 h.p8_6 h.s86
theorem p8_28 : g 8 * g 28 = g 86 := fuseR h.p8_1 h.s28 h.p30_6
theorem p51_9 : g 51 * g 9 = g 86 := fuseL h.s51 h.s61 h.p6_61
theorem p61_1 : g 61 * g 1 = g 86 := fuseL h.s61 h.p9_1 h.p8_28
theorem p29_10 : g 29 * g 10 = g 87 := fuseL h.s29 h.s56 h.s87
theorem p7_66 : g 7 * g 66 = g 87 := fuseR h.p7_13 h.p13_10 h.p29_10
theorem p11_31 : g 11 * g 31 = g 87 := fuseR h.p11_1 h.s31 h.p29_10
theorem p13_67 : g 13 * g 67 = g 87 := fuseR h.p13_11 h.p11_10 h.p29_10
theorem p31_7 : g 31 * g 7 = g 87 := fuseL h.s31 h.p10_7 h.s87
theorem p10_60 : g 10 * g 60 = g 87 := fuseR h.p10_14 h.p14_7 h.p31_7
theorem p14_29 : g 14 * g 29 = g 87 := fuseR h.p14_1 h.s29 h.p31_7
theorem p56_21 : g 56 * g 21 = g 87 := fuseL h.s56 h.s66 h.p7_66
theorem p60_13 : g 60 * g 13 = g 87 := fuseL h.s60 h.p21_13 h.p7_66
theorem p21_74 : g 21 * g 74 = g 87 := fuseR h.p21_24 h.p24_13 h.p60_13
theorem p24_73 : g 24 * g 73 = g 87 := fuseR h.p24_14 h.p14_13 h.p60_13
theorem p66_24 : g 66 * g 24 = g 87 := fuseL h.s66 h.p21_24 h.p10_60
theorem p67_14 : g 67 * g 14 = g 87 := fuseL h.s67 h.p24_14 h.p10_60
theorem p23_68 : g 23 * g 68 = g 87 := fuseR h.p23_11 h.s68 h.p67_14
theorem p68_1 : g 68 * g 1 = g 87 := fuseL h.s68 h.p14_1 h.p11_31
theorem p73_11 : g 73 * g 11 = g 87 := fuseL h.s73 h.p23_11 h.p13_67
theorem p74_23 : g 74 * g 23 = g 87 := fuseL h.s74 h.p24_23 h.p13_67
theorem p29_16 : g 29 * g 16 = g 88 := fuseL h.s29 h.s57 h.s88
theorem p7_72 : g 7 * g 72 = g 88 := fuseR h.p7_13 h.s72 h.p29_16
theorem p11_33 : g 11 * g 33 = g 88 := fuseR h.p11_1 h.s33 h.p29_16
theorem p13_69 : g 13 * g 69 = g 88 := fuseR h.p13_11 h.s69 h.p29_16
theorem p30_7 : g 30 * g 7 = g 88 := fuseL h.s30 h.p8_7 h.s88
theorem p8_29 : g 8 * g 29 = g 88 := fuseR h.p8_1 h.s29 h.p30_7
theorem p33_8 : g 33 * g 8 = g 88 := fuseL h.s33 h.p16_8 h.s88
theorem p16_63 : g 16 * g 63 = g 88 := fuseR h.p16_19 h.p19_8 h.p33_8
theorem p18_30 : g 18 * g 30 = g 88 := fuseR h.p18_1 h.s30 h.p33_8
theorem p19_62 : g 19 * g 62 = g 88 := fuseR h.p19_18 h.p18_8 h.p33_8
theorem p57_13 : g 57 * g 13 = g 88 := fuseL h.s57 h.p16_13 h.p7_72
theorem p62_1 : g 62 * g 1 = g 88 := fuseL h.s62 h.p11_1 h.p8_29
theorem p63_11 : g 63 * g 11 = g 88 := fuseL h.s63 h.p13_11 h.p8_29
theorem p22_70 : g 22 * g 70 = g 88 := fuseR h.p22_19 h.p19_11 h.p63_11
theorem p69_19 : g 69 * g 19 = g 88 := fuseL h.s69 h.p16_19 h.p11_33
theorem p70_18 : g 70 * g 18 = g 88 := fuseL h.s70 h.p19_18 h.p11_33
theorem p72_22 : g 72 * g 22 = g 88 := fuseL h.s72 h.p16_22 h.p13_69
theorem p34_12 : g 34 * g 12 = g 89 := fuseL h.s34 h.s41 h.s89
theorem p4_36 : g 4 * g 36 = g 89 := fuseR h.p4_2 h.s36 h.p34_12
theorem p35_4 : g 35 * g 4 = g 89 := fuseL h.s35 h.p7_4 h.s89
theorem p3_34 : g 3 * g 34 = g 89 := fuseR h.p3_2 h.s34 h.p35_4
theorem p6_37 : g 6 * g 37 = g 89 := fuseR h.p6_3 h.s37 h.p35_4
theorem p7_40 : g 7 * g 40 = g 89 := fuseR h.p7_6 h.p6_4 h.p35_4
theorem p36_7 : g 36 * g 7 = g 89 := fuseL h.s36 h.p12_7 h.s89
theorem p8_35 : g 8 * g 35 = g 89 := fuseR h.p8_2 h.s35 h.p36_7
theorem p10_57 : g 10 * g 57 = g 89 := fuseR h.p10_8 h.p8_7 h.p36_7
theorem p12_56 : g 12 * g 56 = g 89 := fuseR h.p12_10 h.p10_7 h.p36_7
theorem p37_2 : g 37 * g 2 = g 89 := fuseL h.s37 h.p4_2 h.p3_34
theorem p40_8 : g 40 * g 8 = g 89 := fuseL h.s40 h.p10_8 h.p4_36
theorem p16_51 : g 16 * g 51 = g 89 := fuseR h.p16_6 h.s51 h.p40_8
theorem p41_10 : g 41 * g 10 = g 89 := fuseL h.s41 h.p12_10 h.p4_36
theorem p51_3 : g 51 * g 3 = g 89 := fuseL h.s51 h.p8_3 h.p6_37
theorem p56_16 : g 56 * g 16 = g 89 := fuseL h.s56 h.p10_16 h.p7_40
theorem p57_6 : g 57 * g 6 = g 89 := fuseL h.s57 h.p16_6 h.p7_40
theorem p37_5 : g 37 * g 5 = g 90 := fuseL h.s37 h.s39 h.s90
theorem p4_48 : g 4 * g 48 = g 90 := fuseR h.p4_8 h.p8_5 h.p37_5
theorem p8_38 : g 8 * g 38 = g 90 := fuseR h.p8_3 h.s38 h.p37_5
theorem p38_4 : g 38 * g 4 = g 90 := fuseL h.s38 h.p5_4 h.s90
theorem p5_43 : g 5 * g 43 = g 90 := fuseR h.p5_11 h.p11_4 h.p38_4
theorem p9_37 : g 9 * g 37 = g 90 := fuseR h.p9_3 h.s37 h.p38_4
theorem p11_42 : g 11 * g 42 = g 90 := fuseR h.p11_9 h.p9_4 h.p38_4
theorem p39_15 : g 39 * g 15 = g 90 := fuseL h.s39 h.s48 h.p4_48
theorem p42_8 : g 42 * g 8 = g 90 := fuseL h.s42 h.p14_8 h.p4_48
theorem p14_62 : g 14 * g 62 = g 90 := fuseR h.p14_18 h.p18_8 h.p42_8
theorem p18_61 : g 18 * g 61 = g 90 := fuseR h.p18_9 h.p9_8 h.p42_8
theorem p43_14 : g 43 * g 14 = g 90 := fuseL h.s43 h.p15_14 h.p4_48
theorem p15_68 : g 15 * g 68 = g 90 := fuseR h.p15_11 h.s68 h.p43_14
theorem p48_11 : g 48 * g 11 = g 90 := fuseL h.s48 h.p15_11 h.p5_43
theorem p61_3 : g 61 * g 3 = g 90 := fuseL h.s61 h.p9_3 h.p8_38
theorem p62_9 : g 62 * g 9 = g 90 := fuseL h.s62 h.p11_9 h.p8_38
theorem p68_18 : g 68 * g 18 = g 90 := fuseL h.s68 h.p14_18 h.p11_42
theorem p39_12 : g 39 * g 12 = g 91 := fuseL h.s39 h.s46 h.s91
theorem p5_41 : g 5 * g 41 = g 91 := fuseR h.p5_4 h.s41 h.p39_12
theorem p41_5 : g 41 * g 5 = g 91 := fuseL h.s41 h.p12_5 h.s91
theorem p7_39 : g 7 * g 39 = g 91 := fuseR h.p7_4 h.s39 h.p41_5
theorem p12_45 : g 12 * g 45 = g 91 := fuseR h.p12_7 h.p7_5 h.p41_5
theorem p45_4 : g 45 * g 4 = g 91 := fuseL h.s45 h.p7_4 h.p5_41
theorem p46_7 : g 46 * g 7 = g 91 := fuseL h.s46 h.p12_7 h.p5_41
theorem p39_17 : g 39 * g 17 = g 92 := fuseL h.s39 h.s49 h.s92
theorem p5_44 : g 5 * g 44 = g 92 := fuseR h.p5_4 h.s44 h.p39_17
theorem p40_5 : g 40 * g 5 = g 92 := fuseL h.s40 h.p10_5 h.s92
theorem p6_39 : g 6 * g 39 = g 92 := fuseR h.p6_4 h.s39 h.p40_5
theorem p10_50 : g 10 * g 50 = g 92 := fuseR h.p10_16 h.p16_5 h.p40_5
theorem p16_47 : g 16 * g 47 = g 92 := fuseR h.p16_6 h.p6_5 h.p40_5
theorem p44_10 : g 44 * g 10 = g 92 := fuseL h.s44 h.p17_10 h.s92
theorem p13_40 : g 13 * g 40 = g 92 := fuseR h.p13_4 h.s40 h.p44_10
theorem p17_65 : g 17 * g 65 = g 92 := fuseR h.p17_20 h.p20_10 h.p44_10
theorem p20_66 : g 20 * g 66 = g 92 := fuseR h.p20_13 h.p13_10 h.p44_10
theorem p47_4 : g 47 * g 4 = g 92 := fuseL h.s47 h.p13_4 h.p5_44
theorem p49_20 : g 49 * g 20 = g 92 := fuseL h.s49 h.p17_20 h.p5_44
theorem p50_13 : g 50 * g 13 = g 92 := fuseL h.s50 h.p20_13 h.p5_44
theorem p21_72 : g 21 * g 72 = g 92 := fuseR h.p21_16 h.p16_13 h.p50_13
theorem p65_21 : g 65 * g 21 = g 92 := fuseL h.s65 h.p20_21 h.p10_50
theorem p66_16 : g 66 * g 16 = g 92 := fuseL h.s66 h.p21_16 h.p10_50
theorem p72_6 : g 72 * g 6 = g 92 := fuseL h.s72 h.p16_6 h.p13_40
theorem p40_15 : g 40 * g 15 = g 93 := fuseL h.s40 h.s64 h.s93
theorem p6_43 : g 6 * g 43 = g 93 := fuseR h.p6_4 h.s43 h.p40_15
theorem p10_78 : g 10 * g 78 = g 93 := fuseR h.p10_16 h.p16_15 h.p40_15
theorem p16_54 : g 16 * g 54 = g 93 := fuseR h.p16_6 h.s54 h.p40_15
theorem p43_10 : g 43 * g 10 = g 93 := fuseL h.s43 h.p15_10 h.s93
theorem p11_40 : g 11 * g 40 = g 93 := fuseR h.p11_4 h.s40 h.p43_10
theorem p15_67 : g 15 * g 67 = g 93 := fuseR h.p15_11 h.p11_10 h.p43_10
theorem p52_4 : g 52 * g 4 = g 93 := fuseL h.s52 h.p11_4 h.p6_43
theorem p54_11 : g 54 * g 11 = g 93 := fuseL h.s54 h.p15_11 h.p6_43
theorem p22_52 : g 22 * g 52 = g 93 := fuseR h.p22_6 h.s52 h.p54_11
theorem p23_69 : g 23 * g 69 = g 93 := fuseR h.p23_22 h.p22_11 h.p54_11
theorem p64_24 : g 64 * g 24 = g 93 := fuseL h.s64 h.s78 h.p10_78
theorem p67_16 : g 67 * g 16 = g 93 := fuseL h.s67 h.p24_16 h.p10_78
theorem p24_79 : g 24 * g 79 = g 93 := fuseR h.p24_23 h.p23_16 h.p67_16
theorem p69_6 : g 69 * g 6 = g 93 := fuseL h.s69 h.p16_6 h.p11_40
theorem p78_23 : g 78 * g 23 = g 93 := fuseL h.s78 h.p24_23 h.p15_67
theorem p79_22 : g 79 * g 22 = g 93 := fuseL h.s79 h.p23_22 h.p16_54
theorem p45_17 : g 45 * g 17 = g 94 := fuseL h.s45 h.s58 h.s94
theorem p7_49 : g 7 * g 49 = g 94 := fuseR h.p7_5 h.s49 h.p45_17
theorem p49_7 : g 49 * g 7 = g 94 := fuseL h.s49 h.p17_7 h.s94
theorem p10_45 : g 10 * g 45 = g 94 := fuseR h.p10_5 h.s45 h.p49_7
theorem p17_56 : g 17 * g 56 = g 94 := fuseR h.p17_10 h.p10_7 h.p49_7
theorem p56_5 : g 56 * g 5 = g 94 := fuseL h.s56 h.p10_5 h.p7_49
theorem p58_10 : g 58 * g 10 = g 94 := fuseL h.s58 h.p17_10 h.p7_49
theorem p45_20 : g 45 * g 20 = g 95 := fuseL h.s45 h.s59 h.s95
theorem p7_50 : g 7 * g 50 = g 95 := fuseR h.p7_5 h.s50 h.p45_20
theorem p48_7 : g 48 * g 7 = g 95 := fuseL h.s48 h.p15_7 h.s95
theorem p8_45 : g 8 * g 45 = g 95 := fuseR h.p8_5 h.s45 h.p48_7
theorem p14_57 : g 14 * g 57 = g 95 := fuseR h.p14_8 h.p8_7 h.p48_7
theorem p15_60 : g 15 * g 60 = g 95 := fuseR h.p15_14 h.p14_7 h.p48_7
theorem p50_15 : g 50 * g 15 = g 95 := fuseL h.s50 h.p20_15 h.s95
theorem p16_48 : g 16 * g 48 = g 95 := fuseR h.p16_5 h.s48 h.p50_15
theorem p20_77 : g 20 * g 77 = g 95 := fuseR h.p20_21 h.p21_15 h.p50_15
theorem p21_78 : g 21 * g 78 = g 95 := fuseR h.p21_16 h.p16_15 h.p50_15
theorem p57_5 : g 57 * g 5 = g 95 := fuseL h.s57 h.p16_5 h.p7_50
theorem p59_21 : g 59 * g 21 = g 95 := fuseL h.s59 h.p20_21 h.p7_50
theorem p60_16 : g 60 * g 16 = g 95 := fuseL h.s60 h.p21_16 h.p7_50
theorem p24_75 : g 24 * g 75 = g 95 := fuseR h.p24_14 h.s75 h.p60_16
theorem p75_8 : g 75 * g 8 = g 95 := fuseL h.s75 h.p16_8 h.p14_57
theorem p77_24 : g 77 * g 24 = g 95 := fuseL h.s77 h.p21_24 h.p15_60
theorem p78_14 : g 78 * g 14 = g 95 := fuseL h.s78 h.p24_14 h.p15_60
theorem p47_15 : g 47 * g 15 = g 96 := fuseL h.s47 h.s71 h.s96
theorem p6_48 : g 6 * g 48 = g 96 := fuseR h.p6_5 h.s48 h.p47_15
theorem p13_54 : g 13 * g 54 = g 96 := fuseR h.p13_6 h.s54 h.p47_15
theorem p48_13 : g 48 * g 13 = g 96 := fuseL h.s48 h.p15_13 h.s96
theorem p8_47 : g 8 * g 47 = g 96 := fuseR h.p8_5 h.s47 h.p48_13
theorem p14_63 : g 14 * g 63 = g 96 := fuseR h.p14_8 h.s63 h.p48_13
theorem p15_73 : g 15 * g 73 = g 96 := fuseR h.p15_14 h.p14_13 h.p48_13
theorem p51_5 : g 51 * g 5 = g 96 := fuseL h.s51 h.p8_5 h.p6_48
theorem p53_8 : g 53 * g 8 = g 96 := fuseL h.s53 h.p14_8 h.p6_48
theorem p19_51 : g 19 * g 51 = g 96 := fuseR h.p19_6 h.s51 h.p53_8
theorem p54_14 : g 54 * g 14 = g 96 := fuseL h.s54 h.p15_14 h.p6_48
theorem p22_53 : g 22 * g 53 = g 96 := fuseR h.p22_6 h.s53 h.p54_14
theorem p23_76 : g 23 * g 76 = g 96 := fuseR h.p23_22 h.p22_14 h.p54_14
theorem p63_6 : g 63 * g 6 = g 96 := fuseL h.s63 h.p13_6 h.p8_47
theorem p71_23 : g 71 * g 23 = g 96 := fuseL h.s71 h.p15_23 h.p13_54
theorem p73_22 : g 73 * g 22 = g 96 := fuseL h.s73 h.p23_22 h.p13_54
theorem p76_19 : g 76 * g 19 = g 96 := fuseL h.s76 h.p22_19 h.p14_63
theorem p51_11 : g 51 * g 11 = g 97 := fuseL h.s51 h.s62 h.s97
theorem p8_52 : g 8 * g 52 = g 97 := fuseR h.p8_6 h.s52 h.p51_11
theorem p52_18 : g 52 * g 18 = g 97 := fuseL h.s52 h.p11_18 h.s97
theorem p11_55 : g 11 * g 55 = g 97 := fuseR h.p11_6 h.s55 h.p52_18
theorem p55_8 : g 55 * g 8 = g 97 := fuseL h.s55 h.p18_8 h.s97
theorem p18_51 : g 18 * g 51 = g 97 := fuseR h.p18_6 h.s51 h.p55_8
theorem p62_6 : g 62 * g 6 = g 97 := fuseL h.s62 h.p11_6 h.p8_52
theorem p52_14 : g 52 * g 14 = g 98 := fuseL h.s52 h.s68 h.s98
theorem p11_53 : g 11 * g 53 = g 98 := fuseR h.p11_6 h.s53 h.p52_14
theorem p53_11 : g 53 * g 11 = g 98 := fuseL h.s53 h.p14_11 h.s98
theorem p14_70 : g 14 * g 70 = g 98 := fuseR h.p14_19 h.p19_11 h.p53_11
theorem p19_52 : g 19 * g 52 = g 98 := fuseR h.p19_6 h.s52 h.p53_11
theorem p68_19 : g 68 * g 19 = g 98 := fuseL h.s68 h.p14_19 h.p11_53
theorem p70_6 : g 70 * g 6 = g 98 := fuseL h.s70 h.p19_6 h.p11_53
theorem p56_20 : g 56 * g 20 = g 99 := fuseL h.s56 h.s65 h.s99
theorem p10_59 : g 10 * g 59 = g 99 := fuseR h.p10_7 h.s59 h.p56_20
theorem p59_10 : g 59 * g 10 = g 99 := fuseL h.s59 h.p20_10 h.s99
theorem p15_56 : g 15 * g 56 = g 99 := fuseR h.p15_7 h.s56 h.p59_10
theorem p20_64 : g 20 * g 64 = g 99 := fuseR h.p20_15 h.p15_10 h.p59_10
theorem p64_7 : g 64 * g 7 = g 99 := fuseL h.s64 h.p15_7 h.p10_59
theorem p65_15 : g 65 * g 15 = g 99 := fuseL h.s65 h.p20_15 h.p10_59
theorem p64_21 : g 64 * g 21 = g 100 := fuseL h.s64 h.s77 h.s100
theorem p15_66 : g 15 * g 66 = g 100 := fuseR h.p15_10 h.s66 h.p64_21
theorem p66_15 : g 66 * g 15 = g 100 := fuseL h.s66 h.p21_15 h.s100
theorem p13_64 : g 13 * g 64 = g 100 := fuseR h.p13_10 h.s64 h.p66_15
theorem p21_71 : g 21 * g 71 = g 100 := fuseR h.p21_13 h.s71 h.p66_15
theorem p71_10 : g 71 * g 10 = g 100 := fuseL h.s71 h.p15_10 h.p13_64
theorem p77_13 : g 77 * g 13 = g 100 := fuseL h.s77 h.p21_13 h.p15_66
theorem p68_16 : g 68 * g 16 = g 101 := fuseL h.s68 h.s75 h.s101
theorem p14_69 : g 14 * g 69 = g 101 := fuseR h.p14_11 h.s69 h.p68_16
theorem p69_14 : g 69 * g 14 = g 101 := fuseL h.s69 h.p16_14 h.s101
theorem p16_76 : g 16 * g 76 = g 101 := fuseR h.p16_22 h.p22_14 h.p69_14
theorem p22_68 : g 22 * g 68 = g 101 := fuseR h.p22_11 h.s68 h.p69_14
theorem p75_22 : g 75 * g 22 = g 101 := fuseL h.s75 h.p16_22 h.p14_69
theorem p76_11 : g 76 * g 11 = g 101 := fuseL h.s76 h.p22_11 h.p14_69
theorem p71_24 : g 71 * g 24 = g 102 := fuseL h.s71 h.s78 h.s102
theorem p15_74 : g 15 * g 74 = g 102 := fuseR h.p15_13 h.s74 h.p71_24
theorem p72_15 : g 72 * g 15 = g 102 := fuseL h.s72 h.p16_15 h.s102
theorem p16_71 : g 16 * g 71 = g 102 := fuseR h.p16_13 h.s71 h.p72_15
theorem p74_16 : g 74 * g 16 = g 102 := fuseL h.s74 h.p24_16 h.s102
theorem p24_72 : g 24 * g 72 = g 102 := fuseR h.p24_13 h.s72 h.p74_16
theorem p78_13 : g 78 * g 13 = g 102 := fuseL h.s78 h.p24_13 h.p15_74
theorem p72_23 : g 72 * g 23 = g 103 := fuseL h.s72 h.s79 h.s103
theorem p16_73 : g 16 * g 73 = g 103 := fuseR h.p16_13 h.s73 h.p72_23
theorem p73_16 : g 73 * g 16 = g 103 := fuseL h.s73 h.p23_16 h.s103
theorem p14_72 : g 14 * g 72 = g 103 := fuseR h.p14_13 h.s72 h.p73_16
theorem p23_75 : g 23 * g 75 = g 103 := fuseR h.p23_14 h.s75 h.p73_16
theorem p75_13 : g 75 * g 13 = g 103 := fuseL h.s75 h.p16_13 h.p14_72
theorem p79_14 : g 79 * g 14 = g 103 := fuseL h.s79 h.p23_14 h.p16_73
theorem p25_41 : g 25 * g 41 = g 104 := fuseL h.s25 h.s89 h.s104
theorem p2_91 : g 2 * g 91 = g 104 := fuseR h.p2_5 h.p5_41 h.p25_41
theorem p5_85 : g 5 * g 85 = g 104 := fuseR h.p5_1 h.s85 h.p25_41
theorem p26_34 : g 26 * g 34 = g 104 := fuseL h.s26 h.p3_34 h.s104
theorem p3_80 : g 3 * g 80 = g 104 := fuseR h.p3_1 h.s80 h.p26_34
theorem p27_36 : g 27 * g 36 = g 104 := fuseL h.s27 h.p4_36 h.s104
theorem p4_82 : g 4 * g 82 = g 104 := fuseR h.p4_1 h.s82 h.p27_36
theorem p28_37 : g 28 * g 37 = g 104 := fuseL h.s28 h.p6_37 h.s104
theorem p6_90 : g 6 * g 90 = g 104 := fuseR h.p6_9 h.p9_37 h.p28_37
theorem p9_83 : g 9 * g 83 = g 104 := fuseR h.p9_1 h.s83 h.p28_37
theorem p29_40 : g 29 * g 40 = g 104 := fuseL h.s29 h.p7_40 h.s104
theorem p7_92 : g 7 * g 92 = g 104 := fuseR h.p7_13 h.p13_40 h.p29_40
theorem p11_84 : g 11 * g 84 = g 104 := fuseR h.p11_1 h.s84 h.p29_40
theorem p13_93 : g 13 * g 93 = g 104 := fuseR h.p13_11 h.p11_40 h.p29_40
theorem p30_35 : g 30 * g 35 = g 104 := fuseL h.s30 h.p8_35 h.s104
theorem p8_81 : g 8 * g 81 = g 104 := fuseR h.p8_1 h.s81 h.p30_35
theorem p31_57 : g 31 * g 57 = g 104 := fuseL h.s31 h.p10_57 h.s104
theorem p10_95 : g 10 * g 95 = g 104 := fuseR h.p10_14 h.p14_57 h.p31_57
theorem p14_88 : g 14 * g 88 = g 104 := fuseR h.p14_1 h.s88 h.p31_57
theorem p32_56 : g 32 * g 56 = g 104 := fuseL h.s32 h.p12_56 h.s104
theorem p12_94 : g 12 * g 94 = g 104 := fuseR h.p12_17 h.p17_56 h.p32_56
theorem p15_87 : g 15 * g 87 = g 104 := fuseR h.p15_1 h.s87 h.p32_56
theorem p17_99 : g 17 * g 99 = g 104 := fuseR h.p17_15 h.p15_56 h.p32_56
theorem p33_51 : g 33 * g 51 = g 104 := fuseL h.s33 h.p16_51 h.s104
theorem p16_96 : g 16 * g 96 = g 104 := fuseR h.p16_19 h.p19_51 h.p33_51
theorem p18_86 : g 18 * g 86 = g 104 := fuseR h.p18_1 h.s86 h.p33_51
theorem p19_97 : g 19 * g 97 = g 104 := fuseR h.p19_18 h.p18_51 h.p33_51
theorem p34_46 : g 34 * g 46 = g 104 := fuseL h.s34 h.s91 h.p2_91
theorem p35_39 : g 35 * g 39 = g 104 := fuseL h.s35 h.p7_39 h.p2_91
theorem p36_45 : g 36 * g 45 = g 104 := fuseL h.s36 h.p12_45 h.p2_91
theorem p37_25 : g 37 * g 25 = g 104 := fuseL h.s37 h.p4_25 h.p3_80
theorem p38_27 : g 38 * g 27 = g 104 := fuseL h.s38 h.p5_27 h.p3_80
theorem p39_32 : g 39 * g 32 = g 104 := fuseL h.s39 h.p5_32 h.p4_82
theorem p40_48 : g 40 * g 48 = g 104 := fuseL h.s40 h.p10_48 h.p4_82
theorem p41_49 : g 41 * g 49 = g 104 := fuseL h.s41 h.p12_49 h.p4_82
theorem p42_30 : g 42 * g 30 = g 104 := fuseL h.s42 h.p14_30 h.p4_82
theorem p43_31 : g 43 * g 31 = g 104 := fuseL h.s43 h.p15_31 h.p4_82
theorem p44_64 : g 44 * g 64 = g 104 := fuseL h.s44 h.p17_64 h.p4_82
theorem p20_100 : g 20 * g 100 = g 104 := fuseR h.p20_13 h.p13_64 h.p44_64
theorem p45_44 : g 45 * g 44 = g 104 := fuseL h.s45 h.p7_44 h.p5_85
theorem p46_58 : g 46 * g 58 = g 104 := fuseL h.s46 h.p12_58 h.p5_85
theorem p47_43 : g 47 * g 43 = g 104 := fuseL h.s47 h.p13_43 h.p5_85
theorem p48_29 : g 48 * g 29 = g 104 := fuseL h.s48 h.p15_29 h.p5_85
theorem p49_59 : g 49 * g 59 = g 104 := fuseL h.s49 h.p17_59 h.p5_85
theorem p50_71 : g 50 * g 71 = g 104 := fuseL h.s50 h.p20_71 h.p5_85
theorem p21_102 : g 21 * g 102 = g 104 := fuseR h.p21_16 h.p16_71 h.p50_71
theorem p51_38 : g 51 * g 38 = g 104 := fuseL h.s51 h.p8_38 h.p6_90
theorem p52_42 : g 52 * g 42 = g 104 := fuseL h.s52 h.p11_42 h.p6_90
theorem p53_62 : g 53 * g 62 = g 104 := fuseL h.s53 h.p14_62 h.p6_90
theorem p54_68 : g 54 * g 68 = g 104 := fuseL h.s54 h.p15_68 h.p6_90
theorem p22_98 : g 22 * g 98 = g 104 := fuseR h.p22_6 h.s98 h.p54_68
theorem p23_101 : g 23 * g 101 = g 104 := fuseR h.p23_22 h.p22_68 h.p54_68
theorem p55_61 : g 55 * g 61 = g 104 := fuseL h.s55 h.p18_61 h.p6_90
theorem p56_50 : g 56 * g 50 = g 104 := fuseL h.s56 h.p10_50 h.p7_92
theorem p57_47 : g 57 * g 47 = g 104 := fuseL h.s57 h.p16_47 h.p7_92
theorem p58_65 : g 58 * g 65 = g 104 := fuseL h.s58 h.p17_65 h.p7_92
theorem p59_66 : g 59 * g 66 = g 104 := fuseL h.s59 h.p20_66 h.p7_92
theorem p60_72 : g 60 * g 72 = g 104 := fuseL h.s60 h.p21_72 h.p7_92
theorem p24_103 : g 24 * g 103 = g 104 := fuseR h.p24_14 h.p14_72 h.p60_72
theorem p61_26 : g 61 * g 26 = g 104 := fuseL h.s61 h.p9_26 h.p8_81
theorem p62_28 : g 62 * g 28 = g 104 := fuseL h.s62 h.p11_28 h.p8_81
theorem p63_52 : g 63 * g 52 = g 104 := fuseL h.s63 h.p13_52 h.p8_81
theorem p64_60 : g 64 * g 60 = g 104 := fuseL h.s64 h.p15_60 h.p10_95
theorem p65_77 : g 65 * g 77 = g 104 := fuseL h.s65 h.p20_77 h.p10_95
theorem p66_78 : g 66 * g 78 = g 104 := fuseL h.s66 h.p21_78 h.p10_95
theorem p67_75 : g 67 * g 75 = g 104 := fuseL h.s67 h.p24_75 h.p10_95
theorem p68_33 : g 68 * g 33 = g 104 := fuseL h.s68 h.p14_33 h.p11_84
theorem p69_53 : g 69 * g 53 = g 104 := fuseL h.s69 h.p16_53 h.p11_84
theorem p70_55 : g 70 * g 55 = g 104 := fuseL h.s70 h.p19_55 h.p11_84
theorem p71_67 : g 71 * g 67 = g 104 := fuseL h.s71 h.p15_67 h.p13_93
theorem p72_54 : g 72 * g 54 = g 104 := fuseL h.s72 h.p16_54 h.p13_93
theorem p73_69 : g 73 * g 69 = g 104 := fuseL h.s73 h.p23_69 h.p13_93
theorem p74_79 : g 74 * g 79 = g 104 := fuseL h.s74 h.p24_79 h.p13_93
theorem p75_63 : g 75 * g 63 = g 104 := fuseL h.s75 h.p16_63 h.p14_88
theorem p76_70 : g 76 * g 70 = g 104 := fuseL h.s76 h.p22_70 h.p14_88
theorem p77_74 : g 77 * g 74 = g 104 := fuseL h.s77 h.p21_74 h.p15_87
theorem p78_73 : g 78 * g 73 = g 104 := fuseL h.s78 h.p24_73 h.p15_87
theorem p79_76 : g 79 * g 76 = g 104 := fuseL h.s79 h.p23_76 h.p16_96
theorem p80_12 : g 80 * g 12 = g 104 := fuseL h.s80 h.p34_12 h.s104
theorem p81_4 : g 81 * g 4 = g 104 := fuseL h.s81 h.p35_4 h.s104
theorem p82_7 : g 82 * g 7 = g 104 := fuseL h.s82 h.p36_7 h.s104
theorem p83_2 : g 83 * g 2 = g 104 := fuseL h.s83 h.p37_2 h.s104
theorem p84_8 : g 84 * g 8 = g 104 := fuseL h.s84 h.p40_8 h.s104
theorem p85_10 : g 85 * g 10 = g 104 := fuseL h.s85 h.p41_10 h.s104
theorem p86_3 : g 86 * g 3 = g 104 := fuseL h.s86 h.p51_3 h.s104
theorem p87_16 : g 87 * g 16 = g 104 := fuseL h.s87 h.p56_16 h.s104
theorem p88_6 : g 88 * g 6 = g 104 := fuseL h.s88 h.p57_6 h.s104
theorem p89_5 : g 89 * g 5 = g 104 := fuseL h.s89 h.p41_5 h.p2_91
theorem p90_1 : g 90 * g 1 = g 104 := fuseL h.s90 h.p39_1 h.p3_80
theorem p91_17 : g 91 * g 17 = g 104 := fuseL h.s91 h.p46_17 h.p4_82
theorem p92_15 : g 92 * g 15 = g 104 := fuseL h.s92 h.p49_15 h.p4_82
theorem p93_14 : g 93 * g 14 = g 104 := fuseL h.s93 h.p64_14 h.p4_82
theorem p94_20 : g 94 * g 20 = g 104 := fuseL h.s94 h.p58_20 h.p5_85
theorem p95_13 : g 95 * g 13 = g 104 := fuseL h.s95 h.p59_13 h.p5_85
theorem p96_11 : g 96 * g 11 = g 104 := fuseL h.s96 h.p71_11 h.p5_85
theorem p97_9 : g 97 * g 9 = g 104 := fuseL h.s97 h.p62_9 h.p6_90
theorem p98_18 : g 98 * g 18 = g 104 := fuseL h.s98 h.p68_18 h.p6_90
theorem p99_21 : g 99 * g 21 = g 104 := fuseL h.s99 h.p65_21 h.p7_92
theorem p100_24 : g 100 * g 24 = g 104 := fuseL h.s100 h.p77_24 h.p10_95
theorem p101_19 : g 101 * g 19 = g 104 := fuseL h.s101 h.p75_19 h.p11_84
theorem p102_23 : g 102 * g 23 = g 104 := fuseL h.s102 h.p78_23 h.p13_93
theorem p103_22 : g 103 * g 22 = g 104 := fuseL h.s103 h.p79_22 h.p13_93

end Proofs

/-- Package the equalities row by row, in the same order as the quotient table. -/
def RowEq (g : S → G) (x : S) : List S → Prop
  | [] => True
  | y::ys => g x * g (cut x y) = g y ∧ RowEq g x ys

theorem RowEq.get {x y : S} {l : List S} (e : RowEq g x l) (k : y ∈ l) :
    g x * g (cut x y) = g y := by
  induction l with
  | nil => simp at k
  | cons z l ih =>
    rw [RowEq] at e
    rcases List.mem_cons.mp k with rfl|w
    · exact e.1
    · exact ih e.2 w

namespace Proofs
variable (h : Proofs g)
include h

theorem each (x : S) : g x * g (cut x x) = g x := by
  rw [(basic x).2.2.2.1,h.unit,mul_one]

theorem row1 : RowEq g 1 (upper 1) :=
  ⟨h.s104, h.s88, h.s87, h.s86, h.s85, h.s84, h.s83, h.s82, h.s81, h.s80, h.s33, h.s32, h.s31, h.s30, h.s29, h.s28, h.s27, h.s26, h.s25, h.each 1, trivial⟩
theorem row2 : RowEq g 2 (upper 2) :=
  ⟨h.p2_91, h.s89, h.p2_46, h.p2_45, h.p2_39, h.s36, h.s35, h.s34, h.p2_5, h.each 2, trivial⟩
theorem row3 : RowEq g 3 (upper 3) :=
  ⟨h.p3_80, h.s90, h.p3_34, h.p3_27, h.p3_25, h.s38, h.s37, h.p3_2, h.p3_1, h.each 3, trivial⟩
theorem row4 : RowEq g 4 (upper 4) :=
  ⟨h.p4_82, h.s93, h.s92, h.s91, h.p4_48, h.p4_36, h.p4_32, h.p4_31, h.p4_30, h.p4_25, h.s44, h.s43, h.s42, h.s41, h.s40, h.s39, h.p4_8, h.p4_2, h.p4_1, h.each 4, trivial⟩
theorem row5 : RowEq g 5 (upper 5) :=
  ⟨h.p5_85, h.s96, h.s95, h.s94, h.p5_44, h.p5_41, h.p5_43, h.p5_32, h.p5_29, h.p5_27, h.s50, h.s49, h.s48, h.s47, h.s46, h.s45, h.p5_4, h.p5_11, h.p5_1, h.each 5, trivial⟩
theorem row6 : RowEq g 6 (upper 6) :=
  ⟨h.p6_90, h.s98, h.s97, h.p6_48, h.p6_43, h.p6_39, h.p6_37, h.p6_61, h.p6_42, h.p6_38, h.s55, h.s54, h.s53, h.s52, h.s51, h.p6_5, h.p6_4, h.p6_3, h.p6_9, h.each 6, trivial⟩
theorem row7 : RowEq g 7 (upper 7) :=
  ⟨h.p7_92, h.s99, h.p7_50, h.p7_49, h.p7_39, h.p7_40, h.p7_72, h.p7_66, h.p7_44, h.p7_47, h.s60, h.s59, h.s58, h.s57, h.s56, h.p7_5, h.p7_4, h.p7_6, h.p7_13, h.each 7, trivial⟩
theorem row8 : RowEq g 8 (upper 8) :=
  ⟨h.p8_81, h.p8_52, h.p8_47, h.p8_45, h.p8_38, h.p8_35, h.p8_29, h.p8_28, h.p8_26, h.p8_25, h.s63, h.s62, h.s61, h.p8_7, h.p8_6, h.p8_5, h.p8_3, h.p8_2, h.p8_1, h.each 8, trivial⟩
theorem row9 : RowEq g 9 (upper 9) :=
  ⟨h.p9_83, h.p9_37, h.p9_30, h.p9_27, h.p9_26, h.p9_8, h.p9_4, h.p9_3, h.p9_1, h.each 9, trivial⟩
theorem row10 : RowEq g 10 (upper 10) :=
  ⟨h.p10_95, h.s100, h.p10_59, h.p10_45, h.p10_78, h.p10_50, h.p10_57, h.p10_60, h.p10_75, h.p10_48, h.s67, h.s66, h.s65, h.s64, h.p10_7, h.p10_5, h.p10_16, h.p10_8, h.p10_14, h.each 10, trivial⟩
theorem row11 : RowEq g 11 (upper 11) :=
  ⟨h.p11_84, h.s101, h.p11_53, h.p11_55, h.p11_40, h.p11_42, h.p11_33, h.p11_31, h.p11_27, h.p11_28, h.s70, h.s69, h.s68, h.p11_10, h.p11_18, h.p11_6, h.p11_4, h.p11_9, h.p11_1, h.each 11, trivial⟩
theorem row12 : RowEq g 12 (upper 12) :=
  ⟨h.p12_94, h.p12_45, h.p12_56, h.p12_58, h.p12_49, h.p12_5, h.p12_7, h.p12_10, h.p12_17, h.each 12, trivial⟩
theorem row13 : RowEq g 13 (upper 13) :=
  ⟨h.p13_93, h.s103, h.s102, h.p13_64, h.p13_54, h.p13_40, h.p13_69, h.p13_67, h.p13_43, h.p13_52, h.s74, h.s73, h.s72, h.s71, h.p13_10, h.p13_22, h.p13_6, h.p13_4, h.p13_11, h.each 13, trivial⟩
theorem row14 : RowEq g 14 (upper 14) :=
  ⟨h.p14_88, h.p14_72, h.p14_69, h.p14_70, h.p14_63, h.p14_57, h.p14_62, h.p14_29, h.p14_33, h.p14_30, h.s76, h.s75, h.p14_13, h.p14_11, h.p14_7, h.p14_19, h.p14_8, h.p14_18, h.p14_1, h.each 14, trivial⟩
theorem row15 : RowEq g 15 (upper 15) :=
  ⟨h.p15_87, h.p15_74, h.p15_66, h.p15_56, h.p15_73, h.p15_60, h.p15_67, h.p15_68, h.p15_29, h.p15_31, h.s78, h.s77, h.p15_13, h.p15_10, h.p15_7, h.p15_23, h.p15_14, h.p15_11, h.p15_1, h.each 15, trivial⟩
theorem row16 : RowEq g 16 (upper 16) :=
  ⟨h.p16_96, h.p16_73, h.p16_71, h.p16_76, h.p16_48, h.p16_54, h.p16_47, h.p16_51, h.p16_63, h.p16_53, h.s79, h.p16_15, h.p16_14, h.p16_13, h.p16_22, h.p16_8, h.p16_5, h.p16_6, h.p16_19, h.each 16, trivial⟩
theorem row17 : RowEq g 17 (upper 17) :=
  ⟨h.p17_99, h.p17_56, h.p17_65, h.p17_59, h.p17_64, h.p17_7, h.p17_10, h.p17_20, h.p17_15, h.each 17, trivial⟩
theorem row18 : RowEq g 18 (upper 18) :=
  ⟨h.p18_86, h.p18_51, h.p18_61, h.p18_30, h.p18_28, h.p18_8, h.p18_6, h.p18_9, h.p18_1, h.each 18, trivial⟩
theorem row19 : RowEq g 19 (upper 19) :=
  ⟨h.p19_97, h.p19_52, h.p19_51, h.p19_62, h.p19_55, h.p19_11, h.p19_8, h.p19_6, h.p19_18, h.each 19, trivial⟩
theorem row20 : RowEq g 20 (upper 20) :=
  ⟨h.p20_100, h.p20_64, h.p20_77, h.p20_66, h.p20_71, h.p20_10, h.p20_15, h.p20_21, h.p20_13, h.each 20, trivial⟩
theorem row21 : RowEq g 21 (upper 21) :=
  ⟨h.p21_102, h.p21_71, h.p21_78, h.p21_72, h.p21_74, h.p21_15, h.p21_13, h.p21_24, h.p21_16, h.each 21, trivial⟩
theorem row22 : RowEq g 22 (upper 22) :=
  ⟨h.p22_98, h.p22_68, h.p22_53, h.p22_52, h.p22_70, h.p22_14, h.p22_11, h.p22_19, h.p22_6, h.each 22, trivial⟩
theorem row23 : RowEq g 23 (upper 23) :=
  ⟨h.p23_101, h.p23_75, h.p23_76, h.p23_69, h.p23_68, h.p23_16, h.p23_14, h.p23_11, h.p23_22, h.each 23, trivial⟩
theorem row24 : RowEq g 24 (upper 24) :=
  ⟨h.p24_103, h.p24_72, h.p24_75, h.p24_79, h.p24_73, h.p24_16, h.p24_13, h.p24_23, h.p24_14, h.each 24, trivial⟩
theorem row25 : RowEq g 25 (upper 25) :=
  ⟨h.p25_41, h.p25_12, h.p25_7, h.p25_4, h.each 25, trivial⟩
theorem row26 : RowEq g 26 (upper 26) :=
  ⟨h.p26_34, h.p26_4, h.p26_2, h.each 26, trivial⟩
theorem row27 : RowEq g 27 (upper 27) :=
  ⟨h.p27_36, h.p27_12, h.p27_10, h.p27_8, h.p27_2, h.each 27, trivial⟩
theorem row28 : RowEq g 28 (upper 28) :=
  ⟨h.p28_37, h.p28_8, h.p28_4, h.p28_3, h.each 28, trivial⟩
theorem row29 : RowEq g 29 (upper 29) :=
  ⟨h.p29_40, h.p29_16, h.p29_10, h.p29_4, h.p29_6, h.each 29, trivial⟩
theorem row30 : RowEq g 30 (upper 30) :=
  ⟨h.p30_35, h.p30_7, h.p30_6, h.p30_3, h.p30_2, h.each 30, trivial⟩
theorem row31 : RowEq g 31 (upper 31) :=
  ⟨h.p31_57, h.p31_7, h.p31_16, h.p31_8, h.each 31, trivial⟩
theorem row32 : RowEq g 32 (upper 32) :=
  ⟨h.p32_56, h.p32_7, h.p32_10, h.each 32, trivial⟩
theorem row33 : RowEq g 33 (upper 33) :=
  ⟨h.p33_51, h.p33_8, h.p33_6, h.each 33, trivial⟩
theorem row34 : RowEq g 34 (upper 34) :=
  ⟨h.p34_46, h.p34_12, h.p34_5, h.each 34, trivial⟩
theorem row35 : RowEq g 35 (upper 35) :=
  ⟨h.p35_39, h.p35_4, h.p35_5, h.each 35, trivial⟩
theorem row36 : RowEq g 36 (upper 36) :=
  ⟨h.p36_45, h.p36_7, h.p36_5, h.each 36, trivial⟩
theorem row37 : RowEq g 37 (upper 37) :=
  ⟨h.p37_25, h.p37_5, h.p37_2, h.p37_1, h.each 37, trivial⟩
theorem row38 : RowEq g 38 (upper 38) :=
  ⟨h.p38_27, h.p38_4, h.p38_1, h.each 38, trivial⟩
theorem row39 : RowEq g 39 (upper 39) :=
  ⟨h.p39_32, h.p39_17, h.p39_12, h.p39_15, h.p39_1, h.each 39, trivial⟩
theorem row40 : RowEq g 40 (upper 40) :=
  ⟨h.p40_48, h.p40_15, h.p40_5, h.p40_8, h.p40_14, h.each 40, trivial⟩
theorem row41 : RowEq g 41 (upper 41) :=
  ⟨h.p41_49, h.p41_5, h.p41_10, h.p41_17, h.each 41, trivial⟩
theorem row42 : RowEq g 42 (upper 42) :=
  ⟨h.p42_30, h.p42_8, h.p42_1, h.each 42, trivial⟩
theorem row43 : RowEq g 43 (upper 43) :=
  ⟨h.p43_31, h.p43_10, h.p43_14, h.p43_1, h.each 43, trivial⟩
theorem row44 : RowEq g 44 (upper 44) :=
  ⟨h.p44_64, h.p44_10, h.p44_15, h.each 44, trivial⟩
theorem row45 : RowEq g 45 (upper 45) :=
  ⟨h.p45_44, h.p45_20, h.p45_17, h.p45_4, h.p45_13, h.each 45, trivial⟩
theorem row46 : RowEq g 46 (upper 46) :=
  ⟨h.p46_58, h.p46_7, h.p46_17, h.each 46, trivial⟩
theorem row47 : RowEq g 47 (upper 47) :=
  ⟨h.p47_43, h.p47_15, h.p47_4, h.p47_11, h.each 47, trivial⟩
theorem row48 : RowEq g 48 (upper 48) :=
  ⟨h.p48_29, h.p48_13, h.p48_7, h.p48_11, h.p48_1, h.each 48, trivial⟩
theorem row49 : RowEq g 49 (upper 49) :=
  ⟨h.p49_59, h.p49_7, h.p49_20, h.p49_15, h.each 49, trivial⟩
theorem row50 : RowEq g 50 (upper 50) :=
  ⟨h.p50_71, h.p50_15, h.p50_13, h.each 50, trivial⟩
theorem row51 : RowEq g 51 (upper 51) :=
  ⟨h.p51_38, h.p51_11, h.p51_5, h.p51_3, h.p51_9, h.each 51, trivial⟩
theorem row52 : RowEq g 52 (upper 52) :=
  ⟨h.p52_42, h.p52_14, h.p52_18, h.p52_4, h.p52_9, h.each 52, trivial⟩
theorem row53 : RowEq g 53 (upper 53) :=
  ⟨h.p53_62, h.p53_11, h.p53_8, h.p53_18, h.each 53, trivial⟩
theorem row54 : RowEq g 54 (upper 54) :=
  ⟨h.p54_68, h.p54_14, h.p54_11, h.each 54, trivial⟩
theorem row55 : RowEq g 55 (upper 55) :=
  ⟨h.p55_61, h.p55_8, h.p55_9, h.each 55, trivial⟩
theorem row56 : RowEq g 56 (upper 56) :=
  ⟨h.p56_50, h.p56_20, h.p56_5, h.p56_16, h.p56_21, h.each 56, trivial⟩
theorem row57 : RowEq g 57 (upper 57) :=
  ⟨h.p57_47, h.p57_5, h.p57_6, h.p57_13, h.each 57, trivial⟩
theorem row58 : RowEq g 58 (upper 58) :=
  ⟨h.p58_65, h.p58_10, h.p58_20, h.each 58, trivial⟩
theorem row59 : RowEq g 59 (upper 59) :=
  ⟨h.p59_66, h.p59_10, h.p59_21, h.p59_13, h.each 59, trivial⟩
theorem row60 : RowEq g 60 (upper 60) :=
  ⟨h.p60_72, h.p60_16, h.p60_13, h.each 60, trivial⟩
theorem row61 : RowEq g 61 (upper 61) :=
  ⟨h.p61_26, h.p61_3, h.p61_1, h.each 61, trivial⟩
theorem row62 : RowEq g 62 (upper 62) :=
  ⟨h.p62_28, h.p62_6, h.p62_9, h.p62_1, h.each 62, trivial⟩
theorem row63 : RowEq g 63 (upper 63) :=
  ⟨h.p63_52, h.p63_6, h.p63_11, h.each 63, trivial⟩
theorem row64 : RowEq g 64 (upper 64) :=
  ⟨h.p64_60, h.p64_21, h.p64_7, h.p64_24, h.p64_14, h.each 64, trivial⟩
theorem row65 : RowEq g 65 (upper 65) :=
  ⟨h.p65_77, h.p65_15, h.p65_21, h.each 65, trivial⟩
theorem row66 : RowEq g 66 (upper 66) :=
  ⟨h.p66_78, h.p66_15, h.p66_16, h.p66_24, h.each 66, trivial⟩
theorem row67 : RowEq g 67 (upper 67) :=
  ⟨h.p67_75, h.p67_16, h.p67_14, h.each 67, trivial⟩
theorem row68 : RowEq g 68 (upper 68) :=
  ⟨h.p68_33, h.p68_16, h.p68_19, h.p68_18, h.p68_1, h.each 68, trivial⟩
theorem row69 : RowEq g 69 (upper 69) :=
  ⟨h.p69_53, h.p69_14, h.p69_6, h.p69_19, h.each 69, trivial⟩
theorem row70 : RowEq g 70 (upper 70) :=
  ⟨h.p70_55, h.p70_6, h.p70_18, h.each 70, trivial⟩
theorem row71 : RowEq g 71 (upper 71) :=
  ⟨h.p71_67, h.p71_24, h.p71_10, h.p71_23, h.p71_11, h.each 71, trivial⟩
theorem row72 : RowEq g 72 (upper 72) :=
  ⟨h.p72_54, h.p72_23, h.p72_15, h.p72_6, h.p72_22, h.each 72, trivial⟩
theorem row73 : RowEq g 73 (upper 73) :=
  ⟨h.p73_69, h.p73_16, h.p73_22, h.p73_11, h.each 73, trivial⟩
theorem row74 : RowEq g 74 (upper 74) :=
  ⟨h.p74_79, h.p74_16, h.p74_23, h.each 74, trivial⟩
theorem row75 : RowEq g 75 (upper 75) :=
  ⟨h.p75_63, h.p75_13, h.p75_22, h.p75_8, h.p75_19, h.each 75, trivial⟩
theorem row76 : RowEq g 76 (upper 76) :=
  ⟨h.p76_70, h.p76_11, h.p76_19, h.each 76, trivial⟩
theorem row77 : RowEq g 77 (upper 77) :=
  ⟨h.p77_74, h.p77_13, h.p77_24, h.each 77, trivial⟩
theorem row78 : RowEq g 78 (upper 78) :=
  ⟨h.p78_73, h.p78_13, h.p78_14, h.p78_23, h.each 78, trivial⟩
theorem row79 : RowEq g 79 (upper 79) :=
  ⟨h.p79_76, h.p79_14, h.p79_22, h.each 79, trivial⟩
theorem row80 : RowEq g 80 (upper 80) :=
  ⟨h.p80_12, h.each 80, trivial⟩
theorem row81 : RowEq g 81 (upper 81) :=
  ⟨h.p81_4, h.each 81, trivial⟩
theorem row82 : RowEq g 82 (upper 82) :=
  ⟨h.p82_7, h.each 82, trivial⟩
theorem row83 : RowEq g 83 (upper 83) :=
  ⟨h.p83_2, h.each 83, trivial⟩
theorem row84 : RowEq g 84 (upper 84) :=
  ⟨h.p84_8, h.each 84, trivial⟩
theorem row85 : RowEq g 85 (upper 85) :=
  ⟨h.p85_10, h.each 85, trivial⟩
theorem row86 : RowEq g 86 (upper 86) :=
  ⟨h.p86_3, h.each 86, trivial⟩
theorem row87 : RowEq g 87 (upper 87) :=
  ⟨h.p87_16, h.each 87, trivial⟩
theorem row88 : RowEq g 88 (upper 88) :=
  ⟨h.p88_6, h.each 88, trivial⟩
theorem row89 : RowEq g 89 (upper 89) :=
  ⟨h.p89_5, h.each 89, trivial⟩
theorem row90 : RowEq g 90 (upper 90) :=
  ⟨h.p90_1, h.each 90, trivial⟩
theorem row91 : RowEq g 91 (upper 91) :=
  ⟨h.p91_17, h.each 91, trivial⟩
theorem row92 : RowEq g 92 (upper 92) :=
  ⟨h.p92_15, h.each 92, trivial⟩
theorem row93 : RowEq g 93 (upper 93) :=
  ⟨h.p93_14, h.each 93, trivial⟩
theorem row94 : RowEq g 94 (upper 94) :=
  ⟨h.p94_20, h.each 94, trivial⟩
theorem row95 : RowEq g 95 (upper 95) :=
  ⟨h.p95_13, h.each 95, trivial⟩
theorem row96 : RowEq g 96 (upper 96) :=
  ⟨h.p96_11, h.each 96, trivial⟩
theorem row97 : RowEq g 97 (upper 97) :=
  ⟨h.p97_9, h.each 97, trivial⟩
theorem row98 : RowEq g 98 (upper 98) :=
  ⟨h.p98_18, h.each 98, trivial⟩
theorem row99 : RowEq g 99 (upper 99) :=
  ⟨h.p99_21, h.each 99, trivial⟩
theorem row100 : RowEq g 100 (upper 100) :=
  ⟨h.p100_24, h.each 100, trivial⟩
theorem row101 : RowEq g 101 (upper 101) :=
  ⟨h.p101_19, h.each 101, trivial⟩
theorem row102 : RowEq g 102 (upper 102) :=
  ⟨h.p102_23, h.each 102, trivial⟩
theorem row103 : RowEq g 103 (upper 103) :=
  ⟨h.p103_22, h.each 103, trivial⟩
theorem row104 : RowEq g 104 (upper 104) :=
  ⟨h.each 104, trivial⟩

theorem rows (x : S) : RowEq g x (upper x) := by
  fin_cases x
  · exact True.intro
  · exact h.row1
  · exact h.row2
  · exact h.row3
  · exact h.row4
  · exact h.row5
  · exact h.row6
  · exact h.row7
  · exact h.row8
  · exact h.row9
  · exact h.row10
  · exact h.row11
  · exact h.row12
  · exact h.row13
  · exact h.row14
  · exact h.row15
  · exact h.row16
  · exact h.row17
  · exact h.row18
  · exact h.row19
  · exact h.row20
  · exact h.row21
  · exact h.row22
  · exact h.row23
  · exact h.row24
  · exact h.row25
  · exact h.row26
  · exact h.row27
  · exact h.row28
  · exact h.row29
  · exact h.row30
  · exact h.row31
  · exact h.row32
  · exact h.row33
  · exact h.row34
  · exact h.row35
  · exact h.row36
  · exact h.row37
  · exact h.row38
  · exact h.row39
  · exact h.row40
  · exact h.row41
  · exact h.row42
  · exact h.row43
  · exact h.row44
  · exact h.row45
  · exact h.row46
  · exact h.row47
  · exact h.row48
  · exact h.row49
  · exact h.row50
  · exact h.row51
  · exact h.row52
  · exact h.row53
  · exact h.row54
  · exact h.row55
  · exact h.row56
  · exact h.row57
  · exact h.row58
  · exact h.row59
  · exact h.row60
  · exact h.row61
  · exact h.row62
  · exact h.row63
  · exact h.row64
  · exact h.row65
  · exact h.row66
  · exact h.row67
  · exact h.row68
  · exact h.row69
  · exact h.row70
  · exact h.row71
  · exact h.row72
  · exact h.row73
  · exact h.row74
  · exact h.row75
  · exact h.row76
  · exact h.row77
  · exact h.row78
  · exact h.row79
  · exact h.row80
  · exact h.row81
  · exact h.row82
  · exact h.row83
  · exact h.row84
  · exact h.row85
  · exact h.row86
  · exact h.row87
  · exact h.row88
  · exact h.row89
  · exact h.row90
  · exact h.row91
  · exact h.row92
  · exact h.row93
  · exact h.row94
  · exact h.row95
  · exact h.row96
  · exact h.row97
  · exact h.row98
  · exact h.row99
  · exact h.row100
  · exact h.row101
  · exact h.row102
  · exact h.row103
  · exact h.row104

theorem splits : Splits g := by
  intro x y e
  by_cases n : x = 0
  · subst x; rw [(basic y).2.2.1,h.unit,one_mul]
  exact (h.rows x).get (mem_upper n e)

end Proofs
end Kourovka21128.Dual

end

/-! ## Scale -/

section

namespace Kourovka21128
variable {V : Type} [Lattice V] {R : Room V} {P : Period R}

def Period.scale (P : Period R) {k : ℤ} (hk : 0 < k) : Period R where
  N := P.N*k
  inc := mul_pos P.inc hk
  move p := P.move (k • p)
  zero v := by rw [smul_zero,P.zero]
  add p q v := by rw [smul_add,P.add]
  diag := P.alone _
  sh p := P.sh _
  lower := by
    intro n p v h i
    have t := P.lower h i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using t
  height p := P.height _
  base := by
    obtain ⟨v,h⟩ := P.base
    exact ⟨v,fun i => P.zmove (h i) hk.le⟩

def Grid.scale (D : Grid P) {k : ℤ} (hk : 0 < k) : Grid (P.scale hk) where
  F := D.F
  order := D.order
  trans := by
    intro p n a
    change D.F (p + n • (1:Vec) + (P.N*k) • a) = P.act n (k • a) (D.F p)
    rw [mul_smul,D.trans]

namespace Travel.Chart
variable {L : Type} [AddCommGroup L] [Nonempty V] {A : Travel R L} (C : A.Chart)

omit [Nonempty V] in
theorem tr_scale (p : Vec) (n : ℤ) : C.tr (n • p) = n • C.tr p := by
  apply C.inj
  rw [map_smul,C.periodic,C.periodic,smul_comm]

theorem transport {m : ∀ x v w, R.ht (A.mov x v) - R.ht v = R.ht (A.mov x w) - R.ht w}
    (D : Grid (C.toPeriod m)) (x : L) : ∃ p, (∀ q, A.mov x (D.F q) = D.F (p+q)) ∧
      C.f x = (12:ℤ) • p := by
  obtain ⟨p,hp⟩ := D.translated (A.mov x) (fun v => A.commute _ _ v)
    (fun i v => A.swap x (C.tr (axis i)) v)
  have nh (n : ℕ) (q : Vec) : A.mov ((n:ℤ) • x) (D.F q) = D.F (q + (n:ℤ) • p) := by
    induction n with
    | zero => simp [A.zero]
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,add_comm _ x,A.add,ih,hp,add_smul,one_smul]
      congr 1; abel
  refine ⟨p,hp,?_⟩
  have k := C.inc
  have e := nh (12*C.N).toNat 0
  have f : C.tr (C.f x) = (12*C.N) • x := by
    apply C.inj; rw [map_smul,C.periodic]
  rw [Int.toNat_of_nonneg (by omega), ← f] at e
  have g : D.F (0 + C.N • C.f x) = D.F (0 + (12*C.N) • p) :=
    (D.period _ (C.f x)).trans e
  have l : C.N • C.f x = C.N • ((12:ℤ) • p) := by
    rw [← mul_smul,mul_comm]; exact add_left_cancel (D.inj g)
  exact smul_right_injective Vec k.ne' l
end Travel.Chart

variable {G : Type} [Group G] [Lattice G]

structure Flat {G : Type} [Group G] [Lattice G] (H : House G) where
  P : Period H.toRoom
  D : Grid P
  realizes : ∀ p, ∃ g : G, ∀ v, P.move p v = g*v

namespace Flat
variable {H : House G} (T : Flat H)

abbrev F := T.D.F
noncomputable def act (p : Vec) := (T.realizes p).choose

theorem action (p : Vec) (v : G) : T.P.move p v = T.act p * v := (T.realizes p).choose_spec v

theorem act_add (p q : Vec) : T.act (p+q) = T.act p * T.act q := by
  apply mul_right_cancel (b := (1:G))
  rw [← T.action,T.P.add, T.action, T.action, mul_assoc]

theorem powers (p : Vec) (n : ℕ) : T.act ((n:ℤ) • p) = T.act p ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_smul, pow_zero]
    have e := T.action 0 1
    simpa [T.P.zero] using e.symm
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, T.act_add, ih, pow_succ]

def By (g : G) (v : Vec) := ∀ q, g*T.F q = T.F (v+q)

theorem axial (p : Vec) : T.By (T.act p) (T.P.N • p) := by
  intro q
  rw [← T.action,add_comm]
  exact (T.D.period _ _).symm

theorem shift (p : Vec) (n : ℤ) : H.shift n (T.F p) = T.F (n • (1:Vec) + p) := by
  rw [add_comm]; exact (T.D.diag p n).symm

def scale {k : ℤ} (hk : 0 < k) : Flat H where
  P := T.P.scale hk
  D := T.D.scale hk
  realizes p := T.realizes (k • p)

theorem scale_act {k : ℤ} (hk : 0 < k) (p : Vec) : (T.scale hk).act p = T.act (k • p) := by
  have e := (T.scale hk).action p 1
  rw [mul_one] at e
  calc
    _ = T.P.move (k • p) 1 := e.symm
    _ = _ := by rw [T.action, mul_one]

variable {T} {g h : G} {v w : Vec}

theorem By.mul (e : T.By g v) (f : T.By h w) : T.By (g*h) (v+w) := by
  intro q; rw [mul_assoc, f q, e, add_assoc]

theorem By.inv (e : T.By g v) : T.By g⁻¹ (-v) := by
  intro q; apply mul_left_cancel (a := g); rw [mul_inv_cancel_left,e,add_neg_cancel_left]

theorem By.pow (e : T.By g v) (n : ℕ) : T.By (g ^ n) ((n:ℤ) • v) := by
  induction n with
  | zero => intro q; simp
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_smul,one_smul]; exact ih.mul e

theorem By.zpow (e : T.By g v) (n : ℤ) : T.By (g ^ n) (n • v) := by
  cases n with
  | ofNat n => simpa using e.pow n
  | negSucc n =>
    rw [zpow_negSucc, show Int.negSucc n = -((n+1:ℕ):ℤ) by omega, neg_smul]
    exact (e.pow (n+1)).inv

theorem By.unique (e : T.By g v) (f : T.By h v) : g = h :=
  mul_right_cancel ((e 0).trans (f 0).symm)

theorem By.comm (e : T.By g v) (f : T.By h w) : Commute g h :=
  (e.mul f).unique (by rw [add_comm]; exact f.mul e)

end Flat
end Kourovka21128

end

/-! ## Criterion -/

section

namespace Kourovka21128

/-- The indicator of the equivalence class of `i` for the two translations. -/
def block (x y : Vec) (i : Fin 4) : Vec := fun j =>
  if x j = x i ∧ y j = y i then 1 else 0

def peak (x : Vec) (i : Fin 4) : Vec :=
  (x + (1-x i) • (1:Vec)) ⊓ (-x + (1+x i) • (1:Vec))

theorem peak_eq (x y : Vec) (i : Fin 4) : block x y i = (0 : Vec) ⊔ (peak x i ⊓ peak y i) := by
  ext j
  simp only [block, peak, Pi.sup_apply, Pi.inf_apply, Pi.zero_apply,Pi.one_apply,
    Pi.smul_apply,smul_eq_mul, mul_one, Pi.add_apply, Pi.neg_apply]
  split <;> omega

namespace Flat
variable {G : Type} [Group G] [Lattice G] {H : House G} {T : Flat H}
variable {g h a b : G} {x y : Vec}

/-- A vector obtained on the grid by equivariant monotone operations. -/
def Built (T : Flat H) (g : G) (x : Vec) : Prop :=
  ∀ n : ℕ, ∃ f : G → G, Monotone f ∧ (∀ k v, f (H.shift k v) = H.shift k (f v)) ∧
    (∀ v, f (g*v) = g*f v) ∧ f (T.F 0) = T.F ((T.P.N*(n:ℤ)) • x)

namespace Built

theorem zero (T : Flat H) (g : G) : T.Built g 0 :=
  fun _ => ⟨id, monotone_id, fun _ _ => rfl, fun _ => rfl, by simp⟩

theorem inf (u : T.Built g x) (v : T.Built g y) : T.Built g (x ⊓ y) := by
  intro n
  obtain ⟨f,m,r,s,e⟩ := u n
  obtain ⟨l,m',r',s',e'⟩ := v n
  refine ⟨fun t => f t ⊓ l t,fun _ _ h => inf_le_inf (m h) (m' h),
    fun k t => by dsimp only; rw [r,r',map_inf],fun t => by dsimp only; rw [s,s',H.left_inf],?_⟩
  dsimp only; rw [e,e']
  have eq : (T.P.N*(n:ℤ)) • (x⊓y) = (T.P.N*(n:ℤ)) • x ⊓ (T.P.N*(n:ℤ)) • y := by
    ext i; simp only [Pi.inf_apply,Pi.smul_apply,smul_eq_mul]
    exact mul_min_of_nonneg _ _ (mul_nonneg T.P.inc.le (Int.natCast_nonneg n))
  rw [eq]; exact (T.D.preserves_inf _ _).symm

theorem sup (u : T.Built g x) (v : T.Built g y) : T.Built g (x ⊔ y) := by
  intro n
  obtain ⟨f,m,r,s,e⟩ := u n
  obtain ⟨l,m',r',s',e'⟩ := v n
  refine ⟨fun t => f t ⊔ l t,fun _ _ h => sup_le_sup (m h) (m' h),
    fun k t => by dsimp only; rw [r,r',map_sup],fun t => by dsimp only; rw [s,s',H.left_sup],?_⟩
  dsimp only; rw [e,e']
  have eq : (T.P.N*(n:ℤ)) • (x⊔y) = (T.P.N*(n:ℤ)) • x ⊔ (T.P.N*(n:ℤ)) • y := by
    ext i; simp only [Pi.sup_apply,Pi.smul_apply,smul_eq_mul]
    exact mul_max_of_nonneg _ _ (mul_nonneg T.P.inc.le (Int.natCast_nonneg n))
  rw [eq]; exact (T.D.preserves_sup _ _).symm

theorem linear (h : T.By a x) (e : Commute g a) (d : ℤ) : T.Built g (x + d • (1:Vec)) := by
  intro n
  let m := T.P.N*n
  refine ⟨fun t => a^m * H.shift (m*d) t,
    fun _ _ p => (H.left _ _ _).mpr ((H.shift _).monotone p),?_,?_,?_⟩
  · intro k t; dsimp only; rw [H.sh_mul, ← H.add, ← H.add, add_comm k]
  · intro t; dsimp only; rw [H.sh_mul,← mul_assoc, ← (e.zpow_right _).eq, mul_assoc]
  · dsimp only; rw [T.shift, add_zero, h.zpow, smul_add, mul_smul]
    rw [mul_smul m]

theorem one_peak (h : T.By a x) (e : Commute g a) (i : Fin 4) : T.Built g (peak x i) :=
  (linear h e _).inf (linear h.inv e.inv_right _)

theorem cut (ha : T.By a x) (hb : T.By b y) (ea : Commute g a) (eb : Commute g b) (i : Fin 4) :
    T.Built g (block x y i) := by
  rw [peak_eq]; exact (zero _ _).sup ((one_peak ha ea _).inf (one_peak hb eb _))

/-- Bounded conjugates give commutation with some power, by properness. -/
theorem commutes (h : T.Built g x) : ∃ n : ℕ, 0 < n ∧ Commute g (T.act x ^ n) := by
  let w := T.F 0
  let d := T.act x
  obtain ⟨l,hl⟩ := H.cofinal w (g*w)
  obtain ⟨u,hu⟩ := H.cofinal (g*w) w
  rw [H.toRoom.sh_back] at hl
  let S := Set.Icc (H.shift (-l) w) (H.shift u w)
  have f (n : ℕ) : (d^n)⁻¹*(g*(d^n*w)) ∈ S := by
    obtain ⟨L,m,r,s,e⟩ := h n
    have ew : L w = d^n * w := by
      have v := ((T.axial x).pow n) 0
      rw [add_zero,← mul_smul,mul_comm (n:ℤ)] at v
      exact e.trans v.symm
    have li := m hl; have hi := m hu
    rw [r,s,ew, H.sh_mul] at li
    rw [r,s,ew, H.sh_mul] at hi
    constructor
    · rw [← H.left (d^n),mul_inv_cancel_left]; exact li
    · rw [← H.left (d^n),mul_inv_cancel_left]; exact hi
  let _ : Finite S := (H.finite _ _).to_subtype
  obtain ⟨n,m,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨_,f n⟩ : S))
  have p (a b : ℕ) (hab : a < b)
      (eq : (d^a)⁻¹*(g*(d^a*w)) = (d^b)⁻¹*(g*(d^b*w))) :
      ∃ n : ℕ, 0 < n ∧ Commute g (d^n) := by
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hab.le
    subst b
    refine ⟨k,by omega, ?_⟩
    rw [add_comm a, pow_add,mul_inv_rev] at eq
    rw [mul_assoc (d^a)⁻¹ (d^k)⁻¹] at eq
    have e' := mul_left_cancel eq
    have e'' := congrArg (fun t => d^k*t) e'
    change d^k*(g*(d^a*w)) = d^k*((d^k)⁻¹ * (g*(d^k*d^a*w))) at e''
    rw [mul_inv_cancel_left, ← mul_assoc, ← mul_assoc, ← mul_assoc] at e''
    rw [← mul_assoc g] at e''
    exact mul_right_cancel (mul_right_cancel e''.symm)
  rcases lt_or_gt_of_ne ne with l|l
  · exact p _ _ l (congrArg Subtype.val eq)
  · exact p _ _ l (congrArg Subtype.val eq.symm)
end Built

/-- The partition into blocks the centralizer must respect. -/
theorem byBlocks (ha : T.By a x) (hb : T.By b y) (eg : Commute g a) (fg : Commute g b)
    (eh : Commute h a) (fh : Commute h b) :
    ∃ n : ℕ, ∃ _e : 0 < n, ∀ i, Commute g ((T.scale (show (0:ℤ)<n by omega)).act (block x y i)) ∧
        Commute h ((T.scale (show (0:ℤ)<n by omega)).act (block x y i)) := by
  choose u hu pu using fun i => (Built.cut ha hb eg fg i).commutes
  choose v hv pv using fun i => (Built.cut ha hb eh fh i).commutes
  let n := (∏ i, u i) * (∏ i, v i)
  have e : 0 < n := Nat.mul_pos (Finset.prod_pos fun i _ => hu i)
    (Finset.prod_pos fun i _ => hv i)
  refine ⟨n,e,fun i => ?_⟩
  rw [T.scale_act,T.powers]
  constructor
  · obtain ⟨k,ek⟩ : u i ∣ n := dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    rw [ek,pow_mul]; exact (pu i).pow_right k
  · obtain ⟨k,ek⟩ : v i ∣ n := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    rw [ek,pow_mul]; exact (pv i).pow_right k

end Flat
end Kourovka21128

end

/-! ## Folds -/

section

namespace Kourovka21128
namespace Flat

variable {G : Type} [Group G] [Lattice G] {H : House G} {T : Flat H}
  {g h a b : G} {x y : Vec} {i j k l : Fin 4}

theorem interior (hg : ∀ n : ℕ, ∃ p, g^n * T.F 0 = T.F p) :
    ∃ n : ℕ, 0 < n ∧ ∃ p, g^n = T.act p := by
  choose p hp using hg
  let r (n : ℕ) (i : Fin 4) : Fin T.P.N.toNat :=
    ⟨(p n i % T.P.N).toNat, by
      have := Int.emod_lt_of_pos (p n i) T.P.inc
      have := T.P.inc; omega⟩
  let q (n : ℕ) : Vec := fun i => p n i / T.P.N
  have aux (n m : ℕ) (l : n < m) (e : r n = r m) :
      ∃ k : ℕ, 0 < k ∧ ∃ p, g^k = T.act p := by
    have f : p m = p n + T.P.N • (q m-q n) := by
      ext i
      have t := congrArg Fin.val (congrFun e i)
      change (p n i % T.P.N).toNat = (p m i % T.P.N).toNat at t
      have u := Int.emod_nonneg (p n i) T.P.inc.ne'
      have v := Int.emod_nonneg (p m i) T.P.inc.ne'
      have u' := Int.emod_add_mul_ediv (p n i) T.P.N
      have v' := Int.emod_add_mul_ediv (p m i) T.P.N
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,q,mul_sub]; omega
    have d := hp m
    rw [f] at d
    change _ = T.D.F (p n + T.P.N • _) at d
    rw [T.D.period,T.action] at d
    change _ = T.act _ * T.F (p n) at d
    rw [← hp n, ← mul_assoc] at d
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le l.le
    refine ⟨s,by omega, q m-q n, ?_⟩
    have t := mul_right_cancel d
    nth_rw 1 [hs,add_comm,pow_add] at t
    exact mul_right_cancel t
  obtain ⟨n,m,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite r
  rcases lt_or_gt_of_ne ne with f|f
  · exact aux _ _ f e
  · exact aux _ _ f e.symm

theorem leave (T : Flat H) (e : Apart g h) :
    ∃ n : ℕ, (∀ p, g^n*T.F 0 ≠ T.F p) ∨ (∀ p, h^n*T.F 0 ≠ T.F p) := by
  by_contra! f
  obtain ⟨n,hn,p,hp⟩ := interior (fun n => (f n).1)
  obtain ⟨m,hm,q,hq⟩ := interior (fun n => (f n).2)
  apply e _ (Nat.mul_pos hn hm)
  rw [pow_mul, mul_comm n, pow_mul, hp, hq]
  exact ((T.axial p).comm (T.axial q)).pow_pow _ _

theorem all_axes (hg : ∀ i, Commute g (T.act (axis i))) : ∃ p, T.By g p := by
  obtain ⟨p,hp⟩ := T.D.translated (H.deck g) (fun _ => (H.sh_mul ..).symm) (by
    intro i v
    rw [H.deck_eval, H.deck_eval,T.action,T.action,← mul_assoc,← mul_assoc,(hg i).eq])
  exact ⟨p,hp⟩

/-- Two centralizing elements which never commute up to powers force a
shared equality of coordinates. -/
theorem fold (ha : T.By a x) (hb : T.By b y) (eg : Commute g a) (fg : Commute g b)
    (eh : Commute h a) (fh : Commute h b) (e : Apart g h) :
    ∃ i j, i ≠ j ∧ x i = x j ∧ y i = y j := by
  by_contra! n
  have q (i : Fin 4) : block x y i = axis i := by
    ext j
    by_cases m : i = j
    · subst j; simp [block]
    · unfold block; rw [axis_other m,ite_eq_right]; exact fun u => n j i (Ne.symm m) u.1 u.2
  obtain ⟨k,hk,p⟩ := byBlocks ha hb eg fg eh fh
  simp only [q] at p
  obtain ⟨_,u⟩ := all_axes fun i => (p i).1
  obtain ⟨_,v⟩ := all_axes fun i => (p i).2
  exact e 1 (by decide) ((u.comm v).pow_pow _ _)

theorem moveComm (h : Commute g (T.act x)) (u : G) :
    T.P.move x (g*u) = g*(T.P.move x u) := by
  rw [T.action,T.action,← mul_assoc,← mul_assoc,h.eq]

theorem backComm (h : Commute g (T.act (axis i))) (u : G) : T.P.B i (g*u) = g*(T.P.B i u) := by
  have n : Commute g (T.act (-axis i)) := by
    have k := T.act_add (-axis i) (axis i)
    rw [neg_add_cancel, show T.act 0 = 1 by simpa using T.powers 0 0] at k
    rw [eq_inv_of_mul_eq_one_left k.symm]; exact h.inv_right
  unfold Period.B
  rw [H.left_inf,T.P.act_def,T.P.act_def,moveComm n,H.sh_mul]

theorem out (f : Four i j k l) (a : Commute g (T.act (axis i))) (b : Commute g (T.act (axis j)))
    (n : ∀ p, g*T.F 0 ≠ T.F p) : T.D.Excursion i j := by
  have c : Commute g (T.act (1-axis i-axis j)) := by
    have t : Commute g (T.act 1) := by
      unfold Commute SemiconjBy
      have m (x : G) : T.act 1 * x = H.shift T.P.N x := by rw [← T.action,T.P.diag]
      have k := H.sh_mul T.P.N g 1
      rw [mul_one,← m,← m,mul_one] at k
      exact k.symm
    have m (x : Vec) : T.act (-x) = (T.act x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← T.act_add,neg_add_cancel]; simpa using T.powers 0 0
    rw [sub_eq_add_neg,sub_eq_add_neg,T.act_add,T.act_add,m,m]
    exact (t.mul_right a.inv_right).mul_right b.inv_right
  have mem (p : Vec) : T.P.goodPair i j (g*T.F p) := by
    have h := T.D.block f.ij p
    exact ⟨by rw [moveComm a]; exact (H.left ..).mpr h.1,
      by rw [moveComm b]; exact (H.left ..).mpr h.2.1,
      by rw [moveComm c]; exact (H.left ..).mpr h.2.2⟩
  have aft : T.P.S i j (g*T.F 0) = g*T.P.S i j (T.F 0) := by
    unfold Period.S; rw [backComm a,backComm b,H.sh_mul]
  have ul := T.D.ray f 0
  have vl := T.D.ray f.rev 0
  refine ⟨_,mem 0,n,_,_,mem (0+axis k),mem (0+axis l),?_,
    (H.deck g).strictMono ul.a, ?_,(H.deck g).strictMono vl.a, ?_⟩
  · intro u
    have e := congrFun (T.D.inj (mul_left_cancel u)) k
    simp [axis,f.kl.symm] at e
  · rw [aft]; exact (H.deck g).strictMono ul.b
  · rw [aft]; exact (H.deck g).strictMono vl.b

/-- An isolated coordinate for a pair has a unit equivalence block. -/
def Isolated (x y : Vec) (i : Fin 4) := ∀ j, x j = x i → y j = y i → j = i

theorem Isolated.eq (e : Isolated x y i) : block x y i = axis i := by
  ext j
  by_cases m : i = j
  · subst j; simp [block]
  · unfold block; rw [axis_other m,ite_eq_right]; exact fun u => m (e _ u.1 u.2).symm

theorem branched (ha : T.By a x) (hb : T.By b y) (eg : Commute g a) (fg : Commute g b)
    (eh : Commute h a) (fh : Commute h b) (e : Apart g h)
    (f : Four i j k l) (u : Isolated x y i) (v : Isolated x y j) :
    ∃ (n : ℕ) (hn : 0 < n), ∀ (s : ℕ) (hs : 0 < s),
      (T.scale (show (0:ℤ) < ↑(n*s) by positivity)).D.Excursion i j := by
  obtain ⟨n,hn,p⟩ := byBlocks ha hb eg fg eh fh
  refine ⟨n,hn,fun s hs => ?_⟩
  have z : (0:ℤ) < ↑(n*s) := by positivity
  have q (x : Vec) : (T.scale z).act x =
      ((T.scale (show 0 < (n:ℤ) by omega)).act x)^s := by
    rw [T.scale_act,T.scale_act,T.powers,T.powers,pow_mul]
  obtain ⟨m,hm⟩ := leave (T.scale z) e
  have pi := p i
  have pj := p j
  rw [u.eq] at pi
  rw [v.eq] at pj
  rcases hm with w|w
  · apply out f _ _ w
    · rw [q]; exact pi.1.pow_pow _ _
    · rw [q]; exact pj.1.pow_pow _ _
  · apply out f _ _ w
    · rw [q]; exact pi.2.pow_pow _ _
    · rw [q]; exact pj.2.pow_pow _ _

end Flat
end Kourovka21128

end

/-! ## Triangle -/

section

namespace Kourovka21128

variable {G : Type} [Group G] {a b c g : G}

/-- The two incompatible third vertices across each edge are witnesses. -/
def Across (a b c : G) := ∃ d, Commute d a ∧ Commute d b ∧ Apart c d

structure Triangle (a b c : G) : Prop where
  ab : Commute a b
  ac : Commute a c
  bc : Commute b c
  x : Across b c a
  y : Across a c b
  z : Across a b c

theorem Across.swap (h : Across a b c) : Across b a c := by
  obtain ⟨d,f,g,k⟩ := h; exact ⟨d,g,f,k⟩

theorem Triangle.flip (h : Triangle a b c) : Triangle b a c :=
  ⟨h.ab.symm,h.bc,h.ac,h.y,h.x,h.z.swap⟩

theorem Triangle.rev (h : Triangle a b c) : Triangle a c b :=
  ⟨h.ac,h.ab,h.bc.symm,h.x.swap,h.z,h.y⟩

theorem Apart.symm (e : Apart a b) : Apart b a := fun n h m => e n h m.symm

theorem Apart.zpow_eq {n : ℤ} (e : Apart a b) (h : Commute (a^n) b) : n = 0 := by
  rcases lt_trichotomy n 0 with l|l|l
  · have m := h.inv_left
    rw [← zpow_neg, ← Int.toNat_of_nonneg (show 0 ≤ -n by omega),zpow_natCast] at m
    exact (e _ (by omega : 0 < (-n).toNat) (m.pow_right _)).elim
  · exact l
  rw [← Int.toNat_of_nonneg l.le,zpow_natCast] at h
  exact (e _ (by omega : 0 < n.toNat) (h.pow_right _)).elim

variable [Lattice G] {H : House G}

namespace Triangle

variable (u : Triangle a b c)
include u

omit [Lattice G] in
theorem divide {x y z : ℤ} (h : ∀ g, Commute (a^x*b^y*c^z) g) : z = 0 := by
  obtain ⟨d,ad,bd,e⟩ := u.z
  apply e.zpow_eq
  have p := ((ad.symm.zpow_left x).mul_left (bd.symm.zpow_left y)).inv_left.mul_left (h d)
  simpa only [inv_mul_cancel_left] using p

omit [Lattice G] in
theorem independent {x y z : ℤ} (h : ∀ g, Commute (a^x*b^y*c^z) g) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 := u.divide h
  have h2 := u.rev.divide (z := y) (y := z) (x := x) (by
    intro g; rw [mul_assoc, ((u.bc.zpow_right z).zpow_left y).eq.symm, ← mul_assoc]; exact h _)
  have h3 := u.flip.rev.divide (z := x) (y := z) (x := y) (by
    intro g; rw [mul_assoc, ((u.ac.zpow_right z).zpow_left x).eq.symm, ← mul_assoc,
      ((u.ab.zpow_left x).zpow_right y).eq.symm]; exact h _)
  exact ⟨h3,h2,h1⟩

def travel (H : House G) (u : Triangle a b c) : Travel H.toRoom Vec where
  diag := axis 3
  mov p := (H.shift (p 3)).trans (H.deck (a^(p 0)*b^(p 1)*c^(p 2)))
  zero v := by simp [H.deck_eval,H.zero]
  add p q v := by
    simp only [Pi.add_apply,OrderIso.trans_apply,H.deck_eval,H.sh_mul,H.add,zpow_add]
    have ab := ((u.ab.zpow_left (q 0)).zpow_right (p 1)).eq
    have ac := ((u.ac.zpow_left (q 0)).zpow_right (p 2)).eq
    have bc := ((u.bc.zpow_left (q 1)).zpow_right (p 2)).eq
    simp only [mul_assoc]; rw [← mul_assoc (a^q 0), ab]
    simp only [mul_assoc]; rw [← mul_assoc (b^q 1), bc]
    simp only [mul_assoc]; rw [← mul_assoc (a^q 0), ac]
    simp only [mul_assoc]
  along n := by
    ext v
    simp [axis,H.deck_eval]

variable (H)

theorem free : (u.travel H).Free := by
  intro p v h
  let m := a^(p 0)*b^(p 1)*c^(p 2)
  change m * H.shift (p 3) v = v at h
  have e (n : ℕ) : H.shift ((n:ℤ)*p 3) v = (m^n)⁻¹*v := by
    induction n with
    | zero => simp [H.zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, H.add, ih, H.sh_mul, pow_succ',
        mul_inv_rev,mul_assoc,← eq_inv_mul_iff_mul_eq.mpr h]
  have z (g : G) : Commute (m^6) g := by
    have k := H.central (p 3) v g
    have e6 := e 6
    norm_num at e6
    rw [e6,mul_inv_cancel_right] at k
    simpa using k.inv_left
  have r := u.independent (x := p 0 * 6) (y := p 1 * 6) (z := p 2 * 6) (by
    intro g
    have f := z g
    unfold m at f
    rw [((u.ac.zpow_left _).mul_left (u.bc.zpow_left _) |>.zpow_right _).mul_pow,
      ((u.ab.zpow_left _).zpow_right _).mul_pow] at f
    simpa [zpow_mul] using f)
  have xa : p 0 = 0 := by omega
  have xb : p 1 = 0 := by omega
  have xc : p 2 = 0 := by omega
  have e' : H.shift (p 3) v = v := by simpa [m,xa,xb,xc] using h
  have f := congrArg H.ht e'
  rw [H.grade] at f
  ext i; fin_cases i <;> change p _ = 0 <;> simp <;> omega

theorem homogeneous (p : Vec) (v w : G) :
    H.ht ((u.travel H).mov p v) - H.ht v = H.ht ((u.travel H).mov p w) - H.ht w := by
  simp only [travel,OrderIso.trans_apply,H.deck_eval,H.grade_mul,H.grade]; omega

theorem makesFlat : ∃ (T : Flat H) (x y z : Vec), T.By a x ∧ T.By b y ∧ T.By c z ∧
    ∀ i j, x i = x j → y i = y j → z i = z j → i = j := by
  let A := u.travel H
  obtain ⟨C⟩ := A.hasChart (u.free H) (by simp [Vec])
  let P := C.toPeriod (u.homogeneous H)
  obtain ⟨v,hv⟩ := P.base
  obtain ⟨D,_⟩ := Period.Full.grid (P := P) hv
  have r (p : Vec) : ∃ g, ∀ v, (P.scale (show (0:ℤ)<6 by decide)).move p v = g*v := by
    let q := C.tr ((6:ℤ) • p)
    refine ⟨(a^q 0*b^q 1*c^q 2)*H.shift (q 3) 1, fun w => ?_⟩
    change (a^q 0*b^q 1*c^q 2)*H.shift (q 3) w = _
    rw [mul_assoc _ (H.shift _ 1) w]; congr 1
    have e : q 3 = 6 * C.tr p 3 := by simp [q, C.tr_scale]
    rw [e, ← H.right_six, one_mul]
  let T : Flat H := ⟨_, D.scale (show (0:ℤ)<6 by decide), r⟩
  obtain ⟨x,hx,ex⟩ := C.transport D (axis 0)
  obtain ⟨y,hy,ey⟩ := C.transport D (axis 1)
  obtain ⟨z,hz,ez⟩ := C.transport D (axis 2)
  refine ⟨T,x,y,z,?_,?_,?_,?_⟩
  · intro p
    simpa [A,travel,H.deck_eval,H.zero,axis] using! hx p
  · intro p
    simpa [A,travel,H.deck_eval,H.zero,axis] using! hy p
  · intro p
    simpa [A,travel,H.deck_eval,H.zero,axis] using! hz p
  intro i j he hf hg
  by_contra ne
  have s (k : Fin 4) : C.f (axis k) i = C.f (axis k) j := by
    have ed : C.f (axis 3) = _ := C.diag
    fin_cases k <;> simp [ex,ey,ez,ed,he,hf,hg]
  have s' (p : Vec) : C.f p i = C.f p j := by
    rw [← vec_sum p]
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,s]
  have e := s' (C.tr (axis i))
  rw [C.periodic] at e
  have := C.inc
  simp [axis,ne] at e; omega

end Triangle
end Kourovka21128

end

/-! ## Geometry -/

section

namespace Kourovka21128

variable {G : Type} [Group G] [Lattice G] {H : House G}
  {a b c : G} {x y z : Vec} {i j k l : Fin 4}

/-- A coordinate equality shared by two vectors. -/
def Fold (x y : Vec) := ∃ i j, i ≠ j ∧ x i = x j ∧ y i = y j

structure Layout (x y z : Vec) : Prop where
  joint : ∀ i j, x i = x j → y i = y j → z i = z j → i = j
  xy : Fold x y
  xz : Fold x z
  yz : Fold y z

structure Corner (x y z : Vec) (i j k l : Fin 4) : Prop where
  four : Four i j k l
  one : x i ≠ x l
  jl : x j = x l
  kl : x k = x l
  second : y k = y l
  third : z j = z l
  next : y j ≠ y l
  other : z k ≠ z l

structure Middle (x y z : Vec) (i j k l : Fin 4) : Prop where
  four : Four i j k l
  two : x i ≠ x k
  ij : x i = x j
  kl : x k = x l
  second : y i = y j
  third : z k = z l
  next : y k ≠ y l
  other : z i ≠ z j

theorem Fold.symm (f : Fold x y) : Fold y x := by
  obtain ⟨i,j,e,h,g⟩ := f; exact ⟨i,j,e,g,h⟩

theorem Layout.flip (f : Layout x y z) : Layout y x z :=
  ⟨fun p q a b => f.joint p q b a,f.xy.symm,f.yz,f.xz⟩

theorem Layout.vary (f : Layout x y z) (m : ℤ) : ¬∀ i, x i = m := by
  obtain ⟨i,j,e,g,h⟩ := f.yz
  exact fun k => e (f.joint _ _ ((k i).trans (k j).symm) g h)

theorem Layout.at_corner (f : Layout x y z) (b : k ≠ l) (d : j ≠ l)
    (u : x k = x l) (v : x j = x l) (q : y k = y l) (r : z j = z l) :
    ∃ i, Corner x y z i j k l := by
  have e : y j ≠ y l := fun t => d (f.joint _ _ v t r)
  have g : z k ≠ z l := fun t => b (f.joint _ _ u q t)
  have jk : j ≠ k := fun eq => e ((congrArg y eq).trans q)
  obtain ⟨i,hi⟩ := not_forall.mp (f.vary (x l))
  exact ⟨i,⟨⟨fun eq => hi ((congrArg x eq).trans v),fun eq => hi ((congrArg x eq).trans u),
    fun eq => hi (congrArg x eq),jk,d,b⟩,hi,v,u,q,r,e,g⟩⟩

theorem Layout.cases (f : Layout x y z) :
    (∃ i j k l, Corner x y z i j k l) ∨ ∃ i j k l, Middle x y z i j k l := by
  obtain ⟨i,j,a,b,c⟩ := f.xy
  obtain ⟨k,l,d,e,g⟩ := f.xz
  by_cases ik : i=k
  · subst k; obtain ⟨p,h⟩ := f.at_corner a.symm d.symm b.symm e.symm c.symm g.symm; exact .inl ⟨_,_,_,_,h⟩
  by_cases il : i=l
  · subst l; obtain ⟨p,h⟩ := f.at_corner a.symm d b.symm e c.symm g; exact .inl ⟨_,_,_,_,h⟩
  by_cases jk : j=k
  · subst k; obtain ⟨p,h⟩ := f.at_corner a d.symm b e.symm c g.symm; exact .inl ⟨_,_,_,_,h⟩
  by_cases jl : j=l
  · subst l; obtain ⟨p,h⟩ := f.at_corner a d b e c g; exact .inl ⟨_,_,_,_,h⟩
  have h : Four i j k l := ⟨a,ik,il,jk,jl,d⟩
  refine .inr ⟨i,j,k,l,h,?_,b,e,c,g,fun u => d (f.joint _ _ e u g),fun u => a (f.joint _ _ b c u)⟩
  intro he
  apply f.vary (x i)
  intro s
  rcases h.cases s with rfl|rfl|rfl|rfl <;> omega

theorem Corner.isolated (h : Corner x y z i j k l) :
    Flat.Isolated x y i ∧ Flat.Isolated x y j ∧ Flat.Isolated x z i ∧ Flat.Isolated x z k := by
  have f := h.four
  obtain ⟨_,a,b,c,d,e,m,n⟩ := h
  constructor
  · intro p u v; rcases f.cases p with rfl|rfl|rfl|rfl <;> omega
  refine ⟨?_,?_,?_⟩ <;> intro p u v <;> rcases f.cases p with rfl|rfl|rfl|rfl <;> omega

namespace Triangle

variable (H)

theorem coordinates (u : Triangle a b c) :
    ∃ (T : Flat H) (x y z : Vec), T.By a x ∧ T.By b y ∧ T.By c z ∧ Layout x y z := by
  obtain ⟨T,x,y,z,ha,hb,hc,e⟩ := u.makesFlat H
  refine ⟨T,x,y,z,ha,hb,hc,e,?_,?_,?_⟩
  · obtain ⟨d,da,db,h⟩ := u.z
    exact Flat.fold ha hb u.ac.symm u.bc.symm da db h
  · obtain ⟨d,da,dc,h⟩ := u.y
    exact Flat.fold ha hc u.ab.symm u.bc da dc h
  · obtain ⟨d,db,dc,h⟩ := u.x
    exact Flat.fold hb hc u.ab u.ac db dc h

variable {H} {T : Flat H}

theorem intersect (u : Triangle a b c) (ha : T.By a x) (hb : T.By b y)
    (hc : T.By c z) (h : Corner x y z i j k l) :
    ∃ (n : ℤ) (hn : 0 < n) (p : Vec),
    (T.scale hn).D.Branch i j p ∧ (T.scale hn).D.Branch i k p := by
  obtain ⟨d,da,db,dc⟩ := u.z
  obtain ⟨v,va,vc,vb⟩ := u.y
  obtain ⟨wi,wj,ui,uk⟩ := h.isolated
  obtain ⟨n,hn,f⟩ := Flat.branched ha hb u.ac.symm u.bc.symm da db dc h.four wi wj
  obtain ⟨m,hm,g⟩ := Flat.branched ha hc u.ab.symm u.bc va vc vb h.four.swap ui uk
  have gg := g n hn
  have tr (r s : ℤ) (eq : r=s) (hr : 0<r) (hs : 0<s) (e : (T.scale hr).D.Excursion i k) :
      (T.scale hs).D.Excursion i k := by subst s; exact e
  refine ⟨↑(n*m),by positivity,Grid.crossing h.four (f m hm) ?_⟩
  exact tr _ _ (congrArg Nat.cast (mul_comm m n)) _ _ gg
end Triangle

end Kourovka21128

end

/-! ## Spectrum -/

section

namespace Kourovka21128
variable {G : Type} [Group G] [Lattice G] {H : House G}
  {a b c : G} {x y z : Vec} {i j k l : Fin 4} {T : Flat H}

/-- A displacement bound, the same for all flats meeting the axis. -/
def House.Positive (H : House G) (g : G) (n : ℤ) := ∃ v, v ≤ H.shift n (g*v)

noncomputable def House.low (H : House G) (g : G) : ℤ :=
  Classical.epsilon fun m => ∀ n, H.Positive g n ↔ 0 ≤ n+m

noncomputable def House.high (H : House G) (g : G) : ℤ := -H.low g⁻¹

namespace Flat.By

theorem sum (h : T.By a x) : H.ht a = ∑ i, x i := by
  have f (p : Vec) (i : Fin 4) (n : ℤ) :
      H.ht (T.F (p+n • axis i)) = H.ht (T.F p) + n := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_smul,one_smul, ← add_assoc]
      change H.ht (T.D.F _) = _
      rw [T.D.grade, ih]; omega
    | pred n ih =>
      have t := T.D.grade (p+(-↑n-1:ℤ) • axis i) i
      rw [add_assoc,sub_smul,one_smul,sub_add_cancel] at t
      change H.ht (T.F _) = H.ht (T.F _) + 1 at t
      rw [sub_smul,one_smul]
      omega
  have g (s : Finset (Fin 4)) : H.ht (T.F (∑ i ∈ s, x i • axis i)) =
      H.ht (T.F 0) + ∑ i ∈ s, x i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (x i • _),f,ih]; omega
  have m := g Finset.univ
  rw [vec_sum] at m
  have e := congrArg H.ht (h 0)
  rw [H.grade_mul,add_zero] at e; omega

theorem positive (h : T.By a x) (n : ℤ) : H.Positive a n ↔ ∀ i, 0 ≤ n + x i := by
  constructor
  · rintro ⟨v,hv⟩ i
    have e (k : ℕ) : v ≤ H.shift ((k:ℤ)*n) (a^k*v) := by
      induction k with
      | zero => simp [H.zero]
      | succ k ih =>
        rw [Nat.cast_succ,add_mul,one_mul,add_comm,H.add,pow_succ',mul_assoc,H.sh_mul ((k:ℤ)*n)]
        exact hv.trans ((H.shift _).monotone ((H.left ..).mpr ih))
    have p := T.P.inc
    have eq : a^T.P.N.toNat = T.act x := (h.pow _).unique (by
      rw [Int.toNat_of_nonneg p.le]; exact T.axial x)
    have f := e T.P.N.toNat
    rw [Int.toNat_of_nonneg p.le,eq,← T.action] at f
    have r := T.P.lower f i
    rw [← mul_add] at r
    exact nonneg_of_mul_nonneg_right r p
  · intro e
    refine ⟨T.F 0, ?_⟩
    rw [h 0,T.shift]
    apply T.D.mono
    intro i; simpa using e i

theorem low (h : T.By a x) {m : ℤ} (p : ∀ i, m ≤ x i) (e : ∃ i, x i = m) :
    H.low a = m := by
  obtain ⟨i,hi⟩ := e
  let P := fun m => ∀ n, H.Positive a n ↔ 0 ≤ n+m
  have k : P m := by
    intro n
    rw [h.positive]
    exact ⟨fun f => by have := f i; omega,fun g j => by have := p j; omega⟩
  have u : P (H.low a) := Classical.epsilon_spec (p := P) ⟨_,k⟩
  have r := (u (-m)).mp ((k _).mpr (by omega))
  have l := (k (-(H.low a))).mp ((u _).mpr (by omega))
  omega

theorem high (h : T.By a x) {m : ℤ} (p : ∀ i, x i ≤ m) (e : ∃ i, x i = m) :
    H.high a = m := by
  obtain ⟨i,hi⟩ := e
  unfold House.high
  rw [h.inv.low (m := -m) (fun j => neg_le_neg (p j)) ⟨i,by simp [hi]⟩,neg_neg]
end Flat.By

namespace House

def Split (H : House G) (a : G) : Prop := H.ht a = 2*(H.low a + H.high a)

/-- Which of the two blocks does a commuting partner leave unseparated? -/
def LowBlock (H : House G) (a b : G) : Prop :=
  ∃ m t : ℤ, H.Positive (a^m*b) (-(m*H.low a)-t) ∧ H.Positive (a^m*b⁻¹) (-(m*H.low a)+t)

end House

theorem lowBlock_iff (ha : T.By a x) (hb : T.By b y) {i j k l : Fin 4} (f : Four i j k l)
    (e : x i = x j) (p : x i < x k) (q : x i < x l) : H.LowBlock a b ↔ y i = y j := by
  have lo := ha.low (m := x i) (fun t => by rcases f.cases t with rfl|rfl|rfl|rfl <;> omega) ⟨i,rfl⟩
  have equival (m t : ℤ) : (H.Positive (a^m*b) (-(m*H.low a)-t) ∧
      H.Positive (a^m*b⁻¹) (-(m*H.low a)+t)) ↔
      ∀ r, |y r - t| ≤ m*(x r-x i) := by
    rw [((ha.zpow m).mul hb).positive,((ha.zpow m).mul hb.inv).positive,lo,← forall_and]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,abs_le,mul_sub]
    exact forall_congr' fun r => by omega
  constructor
  · rintro ⟨m,t,h⟩
    have v := (equival m t).mp h
    have r := v i; have s := v j
    rw [sub_self,mul_zero] at r
    rw [← e,sub_self,mul_zero] at s
    rw [abs_le] at r s
    omega
  intro h
  let m := max |y k - y i| |y l - y i|
  refine ⟨m,y i,(equival _ _).mpr ?_⟩
  have pm : 0 ≤ m := (abs_nonneg _).trans (le_max_left ..)
  intro r
  rcases f.cases r with rfl|rfl|rfl|rfl
  · simp
  · simp [e,h]
  · exact (show |y r-y i| ≤ m from le_max_left ..).trans (le_mul_of_one_le_right pm (by omega))
  · exact (show |y r-y i| ≤ m from le_max_right ..).trans (le_mul_of_one_le_right pm (by omega))

theorem Four.sum (f : Four i j k l) (x : Vec) : ∑ t, x t = x i + x j + x k + x l := by
  have e : ({i,j,k,l} : Finset (Fin 4)) = Finset.univ := by
    ext p; simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_univ,iff_true]; exact f.cases p
  rw [← e,Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
  · abel
  · simp [f.kl]
  · simp [f.jk,f.jl]
  · simp [f.ij,f.ik,f.il]

theorem Four.rot (f : Four i j k l) : Four k l i j :=
  ⟨f.kl,f.ik.symm,f.jk.symm,f.il.symm,f.jl.symm,f.ij⟩

theorem Middle.block (e : Middle x y z i j k l) (ha : T.By a x) (hb : T.By b y)
    (hc : T.By c z) : H.Split a ∧ (H.LowBlock a b ↔ ¬H.LowBlock a c) := by
  have f := e.four
  obtain ⟨_,ne,ij,kl,s,t,u,v⟩ := e
  have l : ∀ r, min (x i) (x k) ≤ x r := fun r => by rcases f.cases r with rfl|rfl|rfl|rfl <;> omega
  have h : ∀ r, x r ≤ max (x i) (x k) := fun r => by rcases f.cases r with rfl|rfl|rfl|rfl <;> omega
  constructor
  · unfold House.Split
    rw [ha.sum,f.sum,ha.low l (by rcases le_total (x i) (x k) with d|d;
                                  exact ⟨i,by omega⟩; exact ⟨k,by omega⟩),
      ha.high h (by rcases le_total (x i) (x k) with d|d; exact ⟨k,by omega⟩; exact ⟨i,by omega⟩)]
    omega
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [lowBlock_iff ha hb f ij lt (by omega),lowBlock_iff ha hc f ij lt (by omega)]
    exact iff_of_true s v
  rw [lowBlock_iff ha hb f.rot kl lt (by omega),lowBlock_iff ha hc f.rot kl lt (by omega)]
  exact iff_of_false u (not_not.mpr t)

end Kourovka21128

end

/-! ## Direction -/

section

namespace Kourovka21128
variable {G : Type} [Group G] [Lattice G] {H : House G}
  {a b c : G} {x y z : Vec} {i j k l : Fin 4} {T : Flat H}

namespace House

def FaceUp (H : House G) (a : G) := H.ht a < 2*(H.low a + H.high a)

noncomputable def orient (H : House G) (a : G) : G := by
  classical
  exact if H.FaceUp a then a else a⁻¹

noncomputable def gap (H : House G) (a : G) := H.high a - H.low a

noncomputable def run (H : House G) (a : G) : G ≃o G :=
  (H.deck (H.orient a)).trans (H.shift (-(H.low (H.orient a))))

theorem run_eq (a v : G) : H.run a v = H.shift (-H.low (H.orient a)) (H.orient a * v) := rfl

theorem run_sh (a v : G) (n : ℤ) : H.run a (H.shift n v) = H.shift n (H.run a v) := by
  rw [run_eq,run_eq,← H.sh_mul, ← H.add,← H.add, add_comm]

end House

namespace Flat

structure Single (T : Flat H) (a : G) (i : Fin 4) : Prop where
  pos : 0 < H.gap a
  move : T.By (H.orient a) (H.gap a • axis i + H.low (H.orient a) • (1:Vec))

theorem Single.run (s : T.Single a i) (p : Vec) : H.run a (T.F p) = T.F (p+H.gap a • axis i) := by
  rw [H.run_eq,s.move,T.shift,neg_smul]
  congr 1; abel

theorem Single.gain (s : T.Single a i) (v : G) : H.ht (H.run a v) = H.ht v + H.gap a := by
  rw [H.run_eq,H.grade,H.grade_mul,s.move.sum]
  simp [Finset.sum_add_distrib,axis]
  ring

theorem Single.bound (s : T.Single a i) (v : G) {m : ℤ} (h : H.run a v ≤ H.shift m v) :
    H.gap a ≤ m := by
  have mv := s.move.inv
  have p : H.Positive (H.orient a)⁻¹ (m+H.low (H.orient a)) := by
    rw [H.run_eq, H.toRoom.sh_move, neg_neg, ← H.add, add_comm] at h
    have q := (H.left (H.orient a)⁻¹ _ _).mpr h
    rw [inv_mul_cancel_left,← H.sh_mul] at q
    exact ⟨v,q⟩
  have e := (mv.positive _).mp p i
  simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis_self,Pi.one_apply,mul_one] at e
  omega
end Flat

theorem Corner.classify (e : Corner x y z i j k l) (ha : T.By a x) :
    ¬ H.Split a ∧ T.Single a i := by
  classical
  have f := e.four
  obtain ⟨_,ne,jl,kl,_,_,_,_⟩ := e
  have u : ∀ r, min (x i) (x l) ≤ x r := fun r => by rcases f.cases r with rfl|rfl|rfl|rfl <;> omega
  have w : ∀ r, x r ≤ max (x i) (x l) := fun r => by rcases f.cases r with rfl|rfl|rfl|rfl <;> omega
  have low := ha.low u (by rcases le_total (x i) (x l) with d|d; exact ⟨i,by omega⟩; exact ⟨l,by omega⟩)
  have high := ha.high w (by rcases le_total (x i) (x l) with d|d; exact ⟨l,by omega⟩; exact ⟨i,by omega⟩)
  have ht := ha.sum.trans (f.sum x)
  refine ⟨by unfold House.Split; omega,by unfold House.gap; omega,?_⟩
  rcases lt_or_gt_of_ne ne with r|r
  · have h : ¬ H.FaceUp a := by unfold House.FaceUp; omega
    rw [House.orient,ite_eq_right h]
    have t : H.low a⁻¹ = -H.high a := by rw [House.high,neg_neg]
    rw [t]
    convert ha.inv using 1
    ext p
    simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,House.gap,axis]
    have ij := f.ij; have ik := f.ik; have il := f.il
    rcases f.cases p with rfl|rfl|rfl|rfl <;> split <;> simp <;> omega
  · have h : H.FaceUp a := by unfold House.FaceUp; omega
    rw [House.orient,ite_eq_left h]
    convert ha using 1
    ext p
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,House.gap,axis]
    have ij := f.ij; have ik := f.ik; have il := f.il
    rcases f.cases p with rfl|rfl|rfl|rfl <;> split <;> simp <;> omega

theorem Triangle.low_or (u : Triangle a b c) (s : H.Split a) :
    H.LowBlock a b ↔ ¬H.LowBlock a c := by
  obtain ⟨_,_,_,_,f,g,h,d⟩ := u.coordinates H
  rcases d.cases with ⟨_,_,_,_,e⟩|⟨_,_,_,_,e⟩
  · exact ((e.classify f).1 s).elim
  · exact (e.block f g h).2

end Kourovka21128

end

/-! ## Rows -/

section

namespace Kourovka21128
variable {G : Type} [Group G] [Lattice G] {H : House G}
  {a b c : G} {i j k l : Fin 4} {T : Flat H}

/-- Integer rows. Only monotonicity and equivariance are imposed. -/
structure Row (H : House G) (a : G) (u : ℤ → G) : Prop where
  mono : Monotone u
  cheap : ∀ t, u (t+1) ≤ H.shift 1 (u t)
  move : ∀ t, u (t+H.gap a) = H.run a (u t)

structure UnitStep (H : House G) (v w : G) : Prop where
  lt : v < w
  grade : H.ht w = H.ht v + 1

def RowFit (H : House G) (u v : ℤ → G) := ∀ t, u t ≤ v t ∧ v t ≤ H.shift 1 (u (t-1))

def Flat.line (T : Flat H) (p : Vec) (i : Fin 4) (t : ℤ) := T.F (p+t • axis i)

theorem Flat.Single.row (s : T.Single a i) (p : Vec) : Row H a (T.line p i) := by
  refine ⟨fun x y h => T.D.mono (add_le_add le_rfl (smul_le_smul_of_nonneg_right h
    (axis_nonneg i))), ?_, ?_⟩
  · intro t; unfold line; rw [T.shift,add_smul,one_smul,← add_assoc,add_comm (1 • _),one_smul]
    exact T.D.mono (add_le_add le_rfl (axis_le i))
  intro t
  unfold line; rw [s.run, add_smul, add_assoc]

namespace Row
variable {u v : ℤ → G}

theorem inf (e : Row H a u) (f : Row H a v) : Row H a (fun t => u t ⊓ v t) :=
  ⟨fun _ _ h => inf_le_inf (e.mono h) (f.mono h),
    by intro t; rw [map_inf]; exact inf_le_inf (e.cheap _) (f.cheap _), by intro t; rw [map_inf,e.move,f.move]⟩

theorem shift (e : Row H a u) (d n : ℤ) : Row H a (fun t => H.shift n (u (t+d))) := by
  refine ⟨fun _ _ h => (H.shift _).monotone (e.mono (add_le_add h le_rfl)), ?_, ?_⟩
  · intro t; rw [add_right_comm, ← H.add, add_comm (1:ℤ), H.add]
    exact (H.shift n).monotone (e.cheap _)
  intro t
  rw [H.run_sh,← e.move,add_right_comm]

theorem forward (e : Row H a u) (n : ℕ) (t : ℤ) :
    u (t + (n:ℤ)*H.gap a) = (H.run a)^[n] (u t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,e.move,ih,Function.iterate_succ_apply']

theorem translate (e : Row H a u) (f : Row H a v) (k t : ℤ) :
    u (t+k*H.gap a) ≤ v (t+k*H.gap a) ↔ u t ≤ v t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_mul,one_mul,← add_assoc,e.move,f.move,OrderIso.le_iff_le,ih]
  | pred k ih =>
    rw [← (H.run a).le_iff_le,← e.move,← f.move,sub_mul,one_mul,← add_sub_assoc,
      sub_add_cancel,ih]

variable (s : T.Single a i)
include s

theorem above (e : Row H a u) (f : Row H a v) : ∃ n, ∀ t, u t ≤ H.shift n (v t) := by
  obtain ⟨n,hn⟩ := H.cofinal (u (H.gap a)) (v 0)
  have m : Row H a (fun t => H.shift n (v t)) := by simpa using f.shift 0 n
  refine ⟨n,fun t => ?_⟩
  have eq := e.translate m (t/H.gap a) (t%H.gap a)
  rw [mul_comm (t / _),Int.emod_add_mul_ediv] at eq
  exact eq.mpr ((e.mono (Int.emod_lt_of_pos t s.pos).le).trans (hn.trans
    ((H.shift _).monotone (f.mono (Int.emod_nonneg t s.pos.ne')))))

omit s in
theorem cap (e : Row H a u) (t : ℤ) (n : ℕ) : u (t+n) ≤ H.shift n (u t) := by
  induction n with
  | zero => simp [H.zero]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, add_comm (n:ℤ), H.add]
    exact (e.cheap _).trans ((H.shift _).monotone ih)

omit s in
theorem cap' (e : Row H a u) (t : ℤ) {n : ℤ} (hn : 0 ≤ n) : u (t+n) ≤ H.shift n (u t) := by
  simpa only [Int.toNat_of_nonneg hn] using e.cap t n.toNat

theorem strict (e : Row H a u) (t : ℤ) : u t < u (t+1) := by
  have h := s.pos
  refine lt_of_le_not_ge (e.mono (by omega)) fun bad => ?_
  have p := e.cap' (t+1) (n := H.gap a-1) (by omega)
  rw [show t+1+(H.gap a-1) = t+H.gap a by omega,e.move] at p
  have := s.bound _ (p.trans ((H.shift _).monotone bad))
  omega

theorem growth (e : Row H a u) (t : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    H.ht (u t)+n ≤ H.ht (u (t+n)) := by
  lift n to ℕ using hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc, ← add_assoc t]
    have := H.strict (strict s e (t+n)); omega

theorem step (e : Row H a u) (t : ℤ) : UnitStep H (u t) (u (t+1)) := by
  have h := s.pos
  have m := growth s e (t+1) (n := H.gap a-1) (by omega)
  rw [show t+1+(H.gap a-1) = t+H.gap a by omega,e.move,s.gain] at m
  have := H.strict (strict s e t)
  exact ⟨strict s e t,by omega⟩

theorem nonsimple (e : Row H a u) (t : ℤ) : ¬ u (t+1) ≤ H.shift 1 (u (t-1)) := by
  intro h
  have p := s.pos
  have f := e.cap' (t+1) (n := 2*H.gap a-2) (by omega)
  have g := f.trans ((H.shift _).monotone h)
  rw [show t+1+(2*H.gap a-2) = t-1+H.gap a+H.gap a by omega, e.move, e.move, ← H.add,
      H.run_eq, H.run_eq, ← H.sh_mul, ← H.add, ← mul_assoc, H.toRoom.sh_move, ← H.add] at g
  have k : H.Positive ((H.orient a)⁻¹*(H.orient a)⁻¹) (-(-H.low (H.orient a) + -H.low (H.orient a)) + (2*H.gap a-2+1)) := by
    use u (t-1)
    rw [← mul_inv_rev]
    have r := (H.left ((H.orient a * H.orient a)⁻¹) _ _).mpr g
    rw [inv_mul_cancel_left, ← H.sh_mul] at r
    exact r
  have b := ((s.move.inv.mul s.move.inv).positive _).mp k i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,axis_self,mul_one] at b
  omega

theorem square (e : Row H a u) (f : Row H a v) (h : RowFit H u v) (t : ℤ) :
    u (t+1) ⊔ v t = v (t+1) := by
  have l : v t < u (t+1) ⊔ v t := lt_of_le_not_ge le_sup_right (fun m =>
    nonsimple s e t ((le_sup_left.trans m).trans (h t).2))
  exact H.toRoom.unit l (sup_le (h _).1 (step s f t).lt.le) (step s f t).grade

omit s in
theorem sup (e : Row H a u) (f : Row H a v) : Row H a (fun t => u t ⊔ v t) :=
  ⟨fun _ _ h => sup_le_sup (e.mono h) (f.mono h),
    by intro t; rw [map_sup]; exact sup_le_sup (e.cheap _) (f.cheap _), by intro t; rw [map_sup,e.move,f.move]⟩

theorem same (e : Row H a u) (f : Row H a v) (h : u ≤ v) (k : H.ht (v 0) ≤ H.ht (u 0)) : u = v := by
  funext t
  apply H.toRoom.rigid (h t)
  induction t using Int.induction_on with
  | zero => exact k
  | succ n ih => rw [(step s f _).grade, (step s e _).grade]; omega
  | pred n ih =>
    have l := (step s e (-↑n-1)).grade
    have m := (step s f (-↑n-1)).grade
    rw [sub_add_cancel] at l m; omega

/-- Transfer across one diagonal step. If a step in the row direction
is available, take it. Otherwise the join with the preceding target
row gives a shorter transverse move or already equals the target. -/
theorem across (Q : (ℤ → G) → Prop)
    (forward : ∀ w, Row H a w → Q w → Q (fun t => w (t+1)))
    (go : ∀ w z, Row H a w → Row H a z → Q w → RowFit H w z → Q z)
    (n : ℕ) (u v : ℤ → G) (e : Row H a u) (f : Row H a v) (q : Q u)
    (h : u ≤ v) (hi : ∀ t, v t ≤ H.shift 1 (u t)) (hn : H.ht (v 0) ≤ H.ht (u 0)+n) : Q v := by
  induction n generalizing u v with
  | zero => rwa [← same s e f h (by simpa using hn)]
  | succ n ih =>
    let w := fun t => u t ⊔ v (t-1)
    have g : Row H a w := e.sup (by simpa [H.zero,sub_eq_add_neg] using f.shift (-1) 0)
    have l : u ≤ w := fun _ => le_sup_left
    have r : w ≤ v := fun t => sup_le (h t) (f.mono (by omega))
    by_cases left : H.ht (w 0) ≤ H.ht (u 0)
    · have eq := same s e g l left
      let y := fun t => u (t+1)
      have k : Row H a y := by simpa [H.zero,y] using e.shift 1 0
      have m : v ≤ y := by
        intro t; unfold y; rw [eq]; unfold w; rw [add_sub_cancel_right]; exact le_sup_right
      by_cases b : H.ht (v 0) ≤ H.ht (u 0)
      · rwa [← same s e f h b]
      have d : v = y := same s f k m (by
        unfold y; rw [(step s e _).grade]; omega)
      rw [d]; exact forward _ e q
    by_cases right : H.ht (v 0) ≤ H.ht (w 0)
    · have eq := same s g f r right
      apply go _ _ e f q
      intro t
      refine ⟨h t,?_⟩
      have m := congrFun eq t
      rw [← m]
      exact sup_le (by simpa using e.cheap (t-1)) (hi _)
    have qw := ih u w e g q l (fun t => (r t).trans (hi t)) (by omega)
    exact ih w v g f qw r (fun t => (hi t).trans ((H.shift _).monotone (l t))) (by omega)

/-- Propagate a row property from one point of the transverse lattice to
all other rows in the same direction. -/
theorem propagate (e : Row H a u) (f : Row H a v) (Q : (ℤ → G) → Prop) (q : Q u)
    (diag : ∀ w, Row H a w → Q w → ∀ k, Q (fun t => H.shift k (w t)))
    (forward : ∀ w, Row H a w → Q w → Q (fun t => w (t+1)))
    (go : ∀ w z, Row H a w → Row H a z → Q w → RowFit H w z → Q z) : Q v := by
  have m (n : ℕ) (w : ℤ → G) (rw : Row H a w) (qw : Q w)
      (le : w ≤ v) (hi : ∀ t, v t ≤ H.shift n (w t)) : Q v := by
    induction n generalizing w with
    | zero =>
      have h : w = v := funext fun t => le_antisymm (le t) (by simpa [H.zero] using hi t)
      exact h ▸ qw
    | succ n ih =>
      let z := fun t => v t ⊓ H.shift 1 (w t)
      have rz : Row H a z := f.inf (by simpa using rw.shift 0 1)
      have l : w ≤ z := fun t => le_inf (le t) (H.inc _)
      have qz := across s Q forward go 4 _ _ rw rz qw l (fun _ => inf_le_right)
        (by have hh := H.strict.monotone (show z 0 ≤ H.shift 1 (w 0) from inf_le_right)
            rw [H.grade] at hh; omega)
      refine ih z rz qz (fun _ => inf_le_left) (fun t => ?_)
      unfold z; rw [map_inf]
      refine le_inf ?_ ?_
      · simpa only [H.zero] using H.toRoom.sh_le (Int.natCast_nonneg n) (v t)
      · simpa only [Nat.cast_succ, H.add] using hi t
  obtain ⟨l,hl⟩ := above s e f
  let w := fun t => H.shift (-l) (u t)
  have g : Row H a w := by simpa [w] using e.shift 0 (-l)
  obtain ⟨r,hr⟩ := above s f g
  exact m r.toNat w g (diag _ e q _) (fun t => H.toRoom.sh_back.mp (hl t))
    (fun t => (hr t).trans (H.toRoom.sh_le (by omega) _))

end Row
end Kourovka21128

end

/-! ## Paint -/

section

namespace Kourovka21128
variable {G : Type} [Group G] [Lattice G] {H : House G}
  {a b c : G} {i j k l : Fin 4} {T : Flat H} {u v : ℤ → G}

def lab {A : Type} [Group A] (x y : A) := x⁻¹ * y

theorem lab_mul {A : Type} [Group A] (x y z : A) : lab x y * lab y z = lab x z := by
  unfold lab; rw [mul_assoc,mul_inv_cancel_left]

theorem lab_sup (H : House G) (x y z : G) : lab x (y ⊔ z) = lab x y ⊔ lab x z := H.left_sup _ _ _

theorem lab_le (H : House G) (x y z : G) : lab x y ≤ lab x z ↔ y ≤ z := H.left _ _ _

namespace House
def delta (H : House G) := H.shift 1 1
def spin (H : House G) (x : G) := H.delta⁻¹*x*H.delta
def Atom (H : House G) (x : G) := 1 ≤ x ∧ x ≤ H.delta ∧ H.ht x = 1

theorem rel (H : House G) (x : G) : lab x (H.shift 1 x) = H.delta := by
  rw [H.shift_value]; exact inv_mul_cancel_left _ _

theorem lab_pos (H : House G) (x y : G) : 1 ≤ lab x y ↔ x ≤ y := by
  simpa [lab] using H.left x⁻¹ x y

theorem lab_cap (H : House G) (x y : G) : lab x y ≤ H.delta ↔ y ≤ H.shift 1 x := by
  rw [← H.rel x]; exact lab_le H _ _ _

theorem lab_grade (H : House G) (x y : G) : H.ht (lab x y) + H.ht x = H.ht y := by
  rw [add_comm,← H.grade_mul]; simp [lab]
end House

theorem UnitStep.atom {x y : G} (e : UnitStep H x y) (h : y ≤ H.shift 1 x) : H.Atom (lab x y) :=
  ⟨(H.lab_pos _ _).mpr e.lt.le,(H.lab_cap _ _).mpr h,by
    have := H.lab_grade x y; have := e.grade; omega⟩

def edge {A : Type} [Group A] (u : ℤ → A) (t : ℤ) := lab (u t) (u (t+1))
def Steady {A : Type} [Group A] (u : ℤ → A) := ∀ t, edge u t = edge u (t-1)
def Cycle (H : House G) (u : ℤ → G) := ∀ t, edge u t = H.spin (edge u (t-1))

def Bond (H : House G) (x y : G) := x * y = y * x ∧ x * y ≤ H.delta

/-- Local tests on the simple interval. -/
structure Rules (H : House G) where
  tag : G → Fin 3
  untwisted : ∀ (x y : G), tag (y⁻¹*x*y) = tag x
  basic : ∀ x, H.Atom x → tag x ≠ 2
  apart : ∀ x y, H.Atom x → H.Atom y → Bond H x y → tag x ≠ tag y
  separated : ∀ x y, H.Atom x → H.Atom y → Bond H x y → Bond H (H.spin x) y →
    Bond H x (H.spin y) → False
  transport : ∀ x y, H.Atom x → 1 ≤ y → x*y ≤ H.delta →
    x ⊔ y = x*y ∧ H.spin x ⊔ y = y*(H.spin x)

def Pattern (H : House G) := ∀ (T : Flat H) (i j k l : Fin 4) (p : Vec), Four i j k l →
    T.D.Branch i j p → T.D.Branch i k p → Steady (T.line p i) ∨ Cycle H (T.line p i)

theorem Row.atom (s : T.Single a i) (e : Row H a u) (t : ℤ) : H.Atom (edge u t) :=
  (e.step s t).atom (e.cheap t)

theorem Row.around (s : T.Single a i) (e : Row H a u)
    (f : Row H a v) (h : RowFit H u v) (t : ℤ) :
    edge u t ⊔ lab (u t) (v t) = lab (u t) (v (t+1)) ∧
    edge u (t-1) * lab (u t) (v t) ≤ H.delta := by
  constructor
  · rw [← e.square s f h t, lab_sup H]; rfl
  · unfold edge; rw [sub_add_cancel,lab_mul,H.lab_cap]; exact (h t).2

namespace Rules
variable (R : Rules H) {d : Fin 3}

def Dye (u : ℤ → G) (d : Fin 3) :=
  (Steady u ∧ ∀ t, R.tag (edge u t) = d) ∨ (Cycle H u ∧ d = 2)

theorem diag (q : R.Dye u d) (k : ℤ) : R.Dye (fun t => H.shift k (u t)) d := by
  let y := H.delta^k
  have r (t : ℤ) : edge (fun t => H.shift k (u t)) t = y⁻¹ * edge u t * y := by
    dsimp only [edge, lab]; rw [H.shift_pow,H.shift_pow (u (t+1))]; unfold y House.delta; group
  rcases q with ⟨e,m⟩|⟨e,m⟩
  · exact .inl ⟨fun t => by rw [r,r,e t], fun t => by rw [r,R.untwisted,m]⟩
  refine .inr ⟨fun t => ?_,m⟩
  rw [r,r,e t]
  unfold House.spin
  have c : Commute y H.delta := (Commute.refl _).zpow_left _
  simp only [mul_assoc]
  rw [c.eq, ← mul_assoc, c.inv_left.inv_right.eq]
  simp only [mul_assoc]

theorem ahead (q : R.Dye u d) : R.Dye (fun t => u (t+1)) d := by
  have r (t : ℤ) : edge (fun t => u (t+1)) t = edge u (t+1) := rfl
  rcases q with ⟨e,m⟩|⟨e,m⟩
  · exact .inl ⟨fun t => by rw [r,r,e,add_sub_cancel_right,sub_add_cancel], fun t => m _⟩
  exact .inr ⟨fun t => by rw [r,r,e,add_sub_cancel_right,sub_add_cancel],m⟩

include R in
theorem rectangle (s : T.Single a i) (e : Row H a u) (f : Row H a v)
    (h : RowFit H u v) (st : Steady u) (t : ℤ) :
    lab (u (t+1)) (v (t+1)) = lab (u t) (v t) := by
  obtain ⟨eq,cp⟩ := e.around s f h t
  have k := (R.transport _ _ (e.atom s _) ((H.lab_pos _ _).mpr (h t).1) cp).1
  rw [← st t,eq] at k
  apply mul_left_cancel (a := edge u t)
  exact (lab_mul _ _ _).trans k

include R in
theorem parallel (s : T.Single a i) (e : Row H a u) (f : Row H a v)
    (h : RowFit H u v) (cy : Cycle H u) (t : ℤ) : edge v t = edge u t := by
  obtain ⟨eq,cp⟩ := e.around s f h t
  have k := (R.transport _ _ (e.atom s _) ((H.lab_pos _ _).mpr (h t).1) cp).2
  rw [← cy t,eq] at k
  apply mul_left_cancel (a := lab (u t) (v t))
  exact (lab_mul _ _ _).trans k

theorem carry (s : T.Single a i) (e : Row H a u) (f : Row H a v)
    (q : R.Dye u d) (h : RowFit H u v) : R.Dye v d := by
  rcases q with ⟨st,m⟩|⟨cy,m⟩
  · have r := R.rectangle s e f h st
    have g (t : ℤ) : edge v t = (lab (u t) (v t))⁻¹ * edge u t * lab (u t) (v t) := by
      conv => rhs; arg 2; rw [← r t]
      unfold edge lab; group
    refine .inl ⟨fun t => ?_,fun t => by rw [g,R.untwisted,m]⟩
    have b := r (t-1); rw [sub_add_cancel] at b
    rw [g,g,st t,b]
  have r := R.parallel s e f h cy
  exact .inr ⟨fun t => by rw [r,r,cy t],m⟩

def Color (a : G) (d : Fin 3) := ∀ w, Row H a w → R.Dye w d

include R in
theorem color_of (s : T.Single a i) (e : Row H a u) (q : Steady u ∨ Cycle H u) :
    ∃ d, R.Color a d := by
  have ex : ∃ d, R.Dye u d := by
    rcases q with st|cy
    · refine ⟨R.tag (edge u 0), .inl ⟨st,fun t => ?_⟩⟩
      induction t using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [st,add_sub_cancel_right,ih]
      | pred n ih => rw [← st,ih]
    exact ⟨_,.inr ⟨cy,rfl⟩⟩
  obtain ⟨d,r⟩ := ex
  exact ⟨d,fun w f => e.propagate s f (fun v => R.Dye v d) r (fun _ _ => R.diag)
    (fun _ _ => R.ahead) (fun _ _ => R.carry s)⟩

end Rules
end Kourovka21128

end

/-! ## DualModel -/

section

namespace Kourovka21128.Dual
variable {G : Type} [Group G]

theorem factors : Splits tiles.sym := by
  intro x y e
  have q : tiles.c x y = cut x y := restrict e
  rw [← q,tiles.product x y (remove e)]

abbrev Count := Multiplicative (ℤ × ℤ)

def tint (x : S) := col 0x296666655a66a4559516545115959951151559658444414141414 2 x.val

def count (x : S) : Count := Multiplicative.ofAdd (↑(weight x),↑(tint x))

theorem counted : Splits count := by
  have h : finTest (fun x : S => finTest (fun y : S => !(join x y == y) ||
      ((weight x + weight (cut x y) == weight y) &&
      (tint x + tint (cut x y) == tint y)))) = true := by decide +kernel
  intro x y r
  have e := finTest_iff.mp (finTest_iff.mp h x) y
  unfold rel at r
  simp only [r,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at e
  change Multiplicative.ofAdd ((weight x : ℤ) + weight (cut x y), (tint x : ℤ) + tint (cut x y)) = _
  rw [← Nat.cast_add,← Nat.cast_add,e.1,e.2]; rfl

theorem weight_pos (x : S) (n : x ≠ 0) : 0 < weight x := by
  have h : finTest (fun x : S => (x == 0) || (0 < weight x)) = true := by decide +kernel
  simpa [n] using finTest_iff.mp h x

def lengthOf (χ : G →* Count) (g : G) : ℤ := (χ g).toAdd.1

theorem split_rem (x y : S) {g : S → G} (h : Splits g) :
    g x * g (tiles.c x y) = g (join x y) := h x _ (first x y)

def model {g : S → G} (k : Splits g) (gen : Subgroup.closure (Set.range g) = ⊤)
    (π : G →* tiles.GroupOf) (m : ∀ x, π (g x) = tiles.sym x)
    (χ : G →* Count) (l : ∀ x, χ (g x) = count x) : Model tiles G where
  g := g
  empty := k.unit
  square x y := by rw [split_rem _ _ k,split_rem _ _ k,comm]
  generate := gen
  π := π
  match_g := m
  ht := lengthOf χ
  add a b := by rw [lengthOf,map_mul]; rfl
  pos x n := by rw [lengthOf,l]; change (0 : ℤ) < ↑(weight x); exact_mod_cast weight_pos _ n
  four := by rw [lengthOf,l]; rfl

/-- The exact interface of the simple interval with the ordered group. -/
structure Atlas [Lattice G] (H : House G) where
  g : S → G
  zero : g 0 = 1
  top : g last = H.delta
  bij : ∀ v, 1 ≤ v → v ≤ H.delta → ∃ x, g x = v
  order : ∀ x y, g x ≤ g y ↔ rel x y
  sup : ∀ x y, g (join x y) = g x ⊔ g y
  cut_mul : Splits g
  rank : ∀ x, H.ht (g x) = ↑(weight x)
  χ : G →* Count
  color : ∀ x, χ (g x) = count x

namespace Construction
variable (A : Model tiles G)

theorem splits : Splits A.g := by
  intro x y e
  have h := A.square x y
  rw [show tiles.c x y = cut x y from restrict e,show tiles.c y x = 0 from remove e,A.empty,mul_one] at h
  exact h

theorem lift_sup (x y : S) (v : G) :
    A.Below (A.g (join x y)) v ↔ A.Below (A.g x) v ∧ A.Below (A.g y) v := by
  have e := A.button [x] [y] v
  rw [A.app,tiles.r_one,A.single,A.single,A.single,split_rem _ _ (splits A)] at e
  exact e

theorem zero_cut (x y : S) : tiles.c y x = 0 ↔ rel x y := by
  refine ⟨?_,remove⟩
  have h : finTest (fun x : S => finTest (fun y : S =>
    !(rem y x == 0) || (join x y == y))) = true := by decide +kernel
  intro e
  change rem y x = 0 at e
  simpa [e, rel] using finTest_iff.mp (finTest_iff.mp h x) y

theorem order (x y : S) : A.Below (A.g x) (A.g y) ↔ rel x y := by
  rw [← A.single x,← A.single y,A.le_word,Tiles.Over,tiles.r_one]
  simp [zero_cut]

theorem range (v : G) (h : A.Below 1 v) (k : A.Below v A.top) : ∃ x, A.g x = v := by
  obtain ⟨w,e⟩ := h; rw [one_mul] at e; subst v
  have b := (A.le_word w [last]).mp (by rw [A.single]; exact k)
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (tiles.size w [last])
  have f := A.factor b
  rw [hz,A.single,A.single] at f
  let x := comp (twist^[5] z)
  have xx : comp x = z := (show twist (twist^[5] z) = z by
    rw [← Function.iterate_succ_apply' twist 5]; exact (basic z).2.2.2.2)
  exact ⟨x,mul_right_cancel ((show A.g x * A.g z = A.g last by
    rw [← xx]; exact splits A _ _ (full _)).trans f.symm)⟩

noncomputable def atlas (χ : G →* Count) (l : ∀ x, χ (A.g x) = count x)
    (r : ∀ x, A.ht (A.g x) = ↑(weight x)) : letI := A.lattice; Atlas A.house := by
  letI := A.lattice
  have e : A.house.delta = A.g last := by
    change 1*A.top^(1:ℤ) = A.g last
    rw [one_mul,zpow_one]; rfl
  refine ⟨A.g,A.empty,e.symm,?_,order A,?_,splits A,r,χ,l⟩
  · intro v h k; rw [e] at k; exact range A v h k
  intro x y
  have t (v : G) : A.g (join x y) ≤ v ↔ A.g x ≤ v ∧ A.g y ≤ v := lift_sup A _ _ _
  exact le_antisymm ((t _).mpr ⟨le_sup_left,le_sup_right⟩) (sup_le_iff.mpr ((t _).mp le_rfl))

end Construction
end Kourovka21128.Dual

end

/-! ## DualRules -/

section

namespace Kourovka21128.Dual

def simple (x y : S) := rel y (comp x)

def simpleB (x y : S) := join y (comp x) == comp x

theorem simple_iff (x y : S) : simpleB x y = true ↔ simple x y := beq_iff_eq

def both (x y : S) := simpleB x y && simpleB y x

def mark (x : S) : Fin 3 := if tint x = 0 then 0 else 1

theorem check_rules : finTest (fun x : S => !(weight x == 1) || finTest (fun y : S =>
    (!simpleB x y || ((rem x y == y) && (rem y (twist x) == twist x))) &&
    (!(weight y == 1) || (!both x y ||
      ((mark x != mark y) && !(both (twist x) y && both x (twist y))))))) = true := by
  decide +kernel

theorem rules (x y : S) (hx : weight x = 1) :
    (simple x y → rem x y = y ∧ rem y (twist x) = twist x) ∧
    (weight y = 1 → both x y = true → mark x ≠ mark y ∧
      ¬(both (twist x) y = true ∧ both x (twist y) = true)) := by
  have e := finTest_iff.mp check_rules x
  simp only [hx,beq_self_eq_true,Bool.not_true,Bool.false_or] at e
  have h := finTest_iff.mp e y
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    bne_iff_ne,beq_eq_false_iff_ne] at h
  refine ⟨fun p => h.1.resolve_left (by rw [(simple_iff _ _).mpr p]; decide),fun hy k => ?_⟩
  obtain ⟨r,s⟩ := (h.2.resolve_left (fun t => t hy)).resolve_left (by rw [k]; decide)
  exact ⟨r,by rintro ⟨m,n⟩; simp [m,n] at s⟩

namespace Atlas
variable {G : Type} [Group G] [Lattice G] {H : House G} (A : Atlas H)

theorem nonneg (x : S) : 1 ≤ A.g x := by rw [← A.zero,A.order]; exact (basic x).1

theorem le (x : S) : A.g x ≤ H.delta := by rw [← A.top,A.order]; exact full x

theorem inject : Function.Injective A.g := by
  intro x y e
  exact (show join x y = x from (comm x y).trans ((A.order y x).mp e.ge)).symm.trans
    ((A.order x y).mp e.le)

theorem conj (x : S) : H.spin (A.g x) = A.g (twist x) := by
  have h (y : S) : A.g y * A.g (comp y) = H.delta := (A.cut_mul _ _ (full _)).trans A.top
  rw [House.spin,mul_assoc,← h (comp x)]
  unfold twist
  rw [← mul_assoc (A.g x),h]
  rw [h,inv_mul_cancel_left]

theorem simple_iff' (x : S) (v : G) : A.g x * v ≤ H.delta ↔ v ≤ A.g (comp x) := by
  have e : A.g x * A.g (comp x) = H.delta := (A.cut_mul _ _ (full _)).trans A.top
  rw [← e,H.left]

theorem simple_iff (x y : S) : A.g x * A.g y ≤ H.delta ↔ simple x y := by
  rw [A.simple_iff',A.order]; rfl

theorem atom (x : S) : H.Atom (A.g x) ↔ weight x = 1 := by
  simp only [House.Atom,A.nonneg,A.le,true_and,A.rank]; omega

theorem find {v : G} (h : H.Atom v) : ∃ x, weight x = 1 ∧ A.g x = v := by
  obtain ⟨x,rfl⟩ := A.bij v h.1 h.2.1; exact ⟨x,(A.atom _).mp h,rfl⟩

theorem bond {x y : S} (h : Bond H (A.g x) (A.g y)) : both x y = true := by
  rw [both,Bool.and_eq_true,Dual.simple_iff,Dual.simple_iff,← A.simple_iff,← A.simple_iff,← h.1]
  exact ⟨h.2,h.2⟩

theorem formula (x y : S) : A.g x * A.g (rem x y) = A.g x ⊔ A.g y :=
  (split_rem _ _ A.cut_mul).trans (A.sup _ _)

def tag (v : G) : Fin 3 := if (A.χ v).toAdd.2 = 0 then 0 else 1

theorem marked (x : S) : A.tag (A.g x) = mark x := by
  rw [tag,A.color]; change (if (tint x : ℤ) = 0 then 0 else 1) = mark x
  simp [mark]

def ruleset : Rules H where
  tag := A.tag
  untwisted := by
    intro x y
    have e : A.χ (y⁻¹*x*y) = A.χ x := by simp [mul_comm,mul_assoc]
    rw [tag,e,tag]
  basic := by intro x _; unfold tag; split <;> decide
  apart := by
    intro x y hx hy h
    obtain ⟨a,p,rfl⟩ := A.find hx; obtain ⟨b,q,rfl⟩ := A.find hy
    rw [A.marked,A.marked]
    exact ((rules _ _ p).2 q (A.bond h)).1
  separated := by
    intro x y hx hy h m n
    obtain ⟨a,p,rfl⟩ := A.find hx; obtain ⟨b,q,rfl⟩ := A.find hy
    rw [A.conj] at m n
    exact ((rules _ _ p).2 q (A.bond h)).2 ⟨A.bond m,A.bond n⟩
  transport := by
    intro x y hx l h
    obtain ⟨a,p,rfl⟩ := A.find hx
    obtain ⟨b,rfl⟩ := A.bij _ l (((A.simple_iff' _ _).mp h).trans (A.le _))
    obtain ⟨r,s⟩ := (rules _ _ p).1 ((A.simple_iff _ _).mp h)
    rw [A.conj,← A.formula,r,sup_comm (A.g (twist a)),← A.formula,s]
    exact ⟨rfl,rfl⟩

end Atlas
end Kourovka21128.Dual

end

/-! ## Five -/

section

namespace Kourovka21128.Dual

/-- The crossing test uses five displaced atoms, and one more atom at
each displaced point. This allows a smaller certificate than tracking
all the edges of the transverse hexagons. -/
def atoms : List S := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]

def pairs (a : S) := (readCols
  (col 0x13e5c99000000000264b8b10000000004688d5a0000000009d2a447000000001363c280000000001f3768cc000000003d6678e0000000008301db899263bf6cd59b05f2a4c48709e383e764468afdf394278ecf9d161c06cd15a8000000000e9c315b2dbb554a109f386e74d96f1db964c168000000004a78d9a68bd6a64674e1a332214164c57ac509e23e7ac15aa4e992c776e962b5280e9b80c582e4880f9e320000000013a23664000000002e5aa53b970cd4a84a911a2 63 (a.val-1)) 7
  (col 0x444444449999499499999449 4 (a.val-1))).map wrap

def choices (a b : S) := atoms.filter (fun v => simpleB a v && (weight (join b v) == 2))

def branches (a : S) (X : List S) := (pairs a).filter fun q =>
  decide (3 ≤ (X.filter (fun v => join v q == q)).length)

/-- Position in the packed table. Only invariance of the index under
permutations is needed, not injectivity. -/
def bit (a v : S) : ℕ := 2 ^ (col 0x30000002010000000000000003000002010000000000000000003000020010000000000300000002100000000000000000300000201000000000000000000300000020010000000000000000000000320100000000030000200001000000000087006000543000020100000870600000054032001000000008007605004030021000000876000005400032000100000000000030000002001000000000008706050004300201000800760005430000021000000000000000000000030002100000000000008070605430210000870065004003000210000000000800760050430021000000080070605430002001000000000080760504030020010000000000000000000032010000000000000300002010000000000008000706054302100 4 ((a.val-1)*24+(v.val-1)))

def score (a : S) (X : List S) :=
  col 0x50070000000030000c0000000140000000001004028004000038000004000000000080c00000000000000000180000000000000006000000000000000000000004018080000000600a00000030000000000000000000000000000004100000080138000000000068000000c00000000001000040400060800800000010000000000800000000000002000100c000280000000000000006000006000000000000000000000002000000000000000000000000000000000000000000000030000050000000000000030000001c01400000000010001000001000b0000000128000000000e00000000000000000000002000030000004100040a00100e00000000000040000400060800800000050000000000800000000000000000000180000000000000006000000000000000000000000118000c00018000000000080000000000a00000000000000080000000000a00600000130000600000000000000000000000000000200000000000000000000000000000000000000000000005000003000000000000000038003000028000000001000020000020190000000160000e000000000000000000000000000000300000000060000000000000000000000000e00c0000000c00000000010000a00000000000000000000000002000000000180000004020020e00008a00000000000008108800000400800000088000800000000000000000000010000a000000006000001a00000000006000000000000000002000000000000000000000000000000000000000000000000000030000030000000000000050000001401c00000000000011000000001280000000b0100000000000e00000000000000180006000000000000000000000000000000000000000118c00080000000000018000000000a00000000000000000000000004040100a00002030000000100000e00000000000040400050000000000060800800000800000000000000000080000130600000000000600a000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050011000000000051c00001c0100000000000000030003000100400000000000000018a00000000000000003018000000100000000000000a000300004000000000001800001800000000000000000000000000000000000000000001200000100402000001c00108001208002000000000300808000000000000001400000000002000000000000001400002000800000000000300000000008000000000000006000000000000000000006000000000000000000000000000000000030000050000000000000000c0000038000a000000010000200000201804000050200000000380000000000000000000300000000000000001800000000000000000000030200300000c0000000000000400000000a000000000000000000000000000801800000001200282000388000000000000080100001202008000000802000000008000000000000000100000000280006000001808006000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050070000000030000180000000280000000010041400040001c0000004000000000010c000000000000000000300000000000000060000000000000000000000040c0010000000600a000001800000000000000000000000000000040200000101e0000000000148000000c00000000001000008400108800800000080000000000800000000000002000020c001400000000000000006000006000000000000000000000002000000000000000000000000000000000000000000000050000000000380000030000000000c0000a000000010000200050200380000000201804000000000000000000000000000001800000000000300000000000000000000030200c0000000400a000000300000000000000000000000000000000800001200388000000001800000282000000000000081202000802008000000100008000000000000000000000100280001808000000000000006000006000000000000000002000000000000000000000000000000000000000000000000000000000030000c0000005007000000000140000000000000180006000000000000000000000000000000000000001004028004000000000004000038000080c00000000004018080000030000000000000600a00000000000000000000000004100000000068000000080138000000c00000000002000100c000000006000000280000000006000000000000010000404000100000000000608008000008000000000000000000000000000000000002000000000000000000000000000000000050000000010200000000030000001800204000000000000380050380200000000000c0a000000000000000000000000000030c0020000000000030000030000000000000000180000000a004000000000000000000000000000000000000000800001200082000001800000000108000000000000381208000808002000000280002000000000000000000000280100000002000000000006000000000000000000001800008000000000000000006000000000000000000000000000000000000000070050000000000030180000280000000000040011400041c0000000004000000000010000c000000000000000300000000000000060000000000000000000000040100c0000000a006000001800000000000000000000000000040000200001e0010000000148000000000000c00000001008000400108800800000080000000000800000000000002020000c00140000000000000600000000600000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000005000000000000003000000038028000000000000030000000000000006000000000000000000000000001000020000020190000000160000000000e000000000000e0000c000c0000000000010000000000a00000000000000000000000002000180000004020008a00020e00000000000010000000000a006000001a0000600000000000000000000008000400108800800000088000000000800000000000000000000000200000000000000000000000000000000000 3 ((a.val-1)*512 + (X.map (bit a)).sum)

def testFive (a b : S) := simpleB a b || ((choices a b).sublistsLen 5).all fun X =>
  decide ((branches a X).length < 2) ||
  (decide (score a X ≤ score b (X.map (rem b))) &&
   ((score a X != score b (X.map (rem b))) || (a == b) || (twist a == b)))

/-- Check the first atom four values at a time to limit memory use. -/
theorem chunks (p : S → Bool)
    (e0 : [1,2,3,4].all p = true)
    (e1 : [5,6,7,8].all p = true)
    (e2 : [9,10,11,12].all p = true)
    (e3 : [13,14,15,16].all p = true)
    (e4 : [17,18,19,20].all p = true)
    (e5 : [21,22,23,24].all p = true)
    : atoms.all p = true := by
  rw [show atoms = [1,2,3,4] ++ [5,6,7,8] ++ [9,10,11,12] ++ [13,14,15,16] ++ [17,18,19,20] ++ [21,22,23,24] by rfl]
  simp only [List.all_append,e0,e1,e2,e3,e4,e5,Bool.and_true]

def primary : S → Bool := (fun a => atoms.all (testFive a))

theorem primary0 : [1,2,3,4].all primary = true := by decide +kernel
theorem primary1 : [5,6,7,8].all primary = true := by decide +kernel
theorem primary2 : [9,10,11,12].all primary = true := by decide +kernel
theorem primary3 : [13,14,15,16].all primary = true := by decide +kernel
theorem primary4 : [17,18,19,20].all primary = true := by decide +kernel
theorem primary5 : [21,22,23,24].all primary = true := by decide +kernel

theorem five_checked : atoms.all (fun a => atoms.all (testFive a)) = true :=
  chunks primary primary0 primary1 primary2 primary3 primary4 primary5

end Kourovka21128.Dual

end

/-! ## Outside -/

section

namespace Kourovka21128.Dual

/-- The third and fourth vertices of a square after stepping by b and
by v are determined using their join. The neighbouring row sees the
incoming label rem v b. Its outgoing label is near b c v. -/
def near (b c v : S) := rem (rem b v) c

def active (b c v x : S) : Bool :=
  simpleB (rem v b) x && (join x (cut (rem b v) (comp b)) != cut (rem b v) (comp b)) &&
  !simpleB (rem v b) (near b c v) && (weight (join (near b c v) x) == 2)

def level (a b v x : S) :=
  col 0x100000040000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000400040000100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000200000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000002000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000400000000000000000000000000000000000000000000000000000000000000000040010000000000000000000000000040000000000000000000000000000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000008000000000000000000000000000000000000000000000000000000000000000004010000000000000000020000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000001040000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200020000000000000000000000000000000000000000000000000000000400040000000000000000000000000008000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010000004004000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000050000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100004000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000005000000000000000000000000000000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000800000000000000000000000020000000000000000000000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000401000000000000000000000000000000000404000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000200000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000000000000000000000008000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000004000000000000000000000000500000000000000000000000000000000000000000000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808000000080000000000000000000000000000040100000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000080000080001008000000000000000000000000000000002000200000000000000000000000000000000000000188000000000000002040000200400000000000000000000000000000000000000000000000000000000008004008000000000000000000008000100000808000000000000000000000000000000000000000000000000000000000000000000200000080000080001008000000000000000000000000000000001000100000000000000000000000000000000000000004000000000000000060000200400000000000000000000000000000000000000000000000000000001c040000000000000000000000200040000010000000000000000000000000000000000000000000000000000000000081000008000002000000800000000000000200008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600002004000000000000000000000020008100200001000000000000000000000000000000180020000000000000000000000000000000000000000000000000000000000000000000000002000200081000008000001000000400000000000000200008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108000004000002000000000000000110c000002000010000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000008000080000000000000000000000000000000000202100000000000a0000000000000000800100000000000000000000000000000000408020000000000000000000000004020000000000000000000000000000020000040000020200000000000000000000000000000000000000000000000000000000000000000000018000200000000000000000000000000000800008000000000000000000000000000000000020210000000000050000000000000000800100000000000000000000000000000000004000000000000000000000000006000000000000000000000000000008010000000400000000000000000000000000000000000000000000000000000000000000000000000430004000000080000200000002400000002000800008000000000000000000000000000000000000000000000000000000000000000000800100000080040000000000000000000000000000000000000000000000000006000042002000000000000000000000000000000000000000000000002001002000000000000000080002000000000000000000000000000000000000000080000200000002400000002000400004000000000000000000000000000000000000000000000000000000000000000000000100080080040000000000000000000000000000000000000000000000000801000000001000000000000000000000000000000000000000000004301000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000000000000000000000000000000010000000000000000000010000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000002000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000800000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020002000000002024000000000000000000210020000000000000000000020400000000000000000000000000000000000000000002000800000000000208000000000000000000000000000000000009000000000000000001202000000000000000000000000000000002000100000000000000000000000000000000000000000000000000000000000000000000020002000000002024000000000000000000100000000000000000000000020400000000000000000000000000000000000000100000000000000000000104000000000000000000000000000000080001000000000000d0000010000000000000000000000000000002000100000008000020000000000000000000000000000024000000080080008000000000000000000000000000000000000000000000000010008008004000000000000008084000000000000000000000000000000000000000000000000000000000000000002000008080001000000000000000000060000008000000000000000000000000000000000000000000000000000004000010000000000000000000000000000024000000080080008000000000000000000000000000000000000000000000000000006000004000800000000044000c0000000000000000000000000000000000000000000000000000000000000000004000008000100000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000400000000000000000000000000000000000000000000010400000004010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000000000000000000000000000000000008000000000000202000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000020000000000000000008080040000000000000000000002080000000000000000240080000000000000090000080400000000000000000001208000000002000800000002000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000040000000000000000000000002080000000000000c10000040000000000000092000040000000000000000000001208000000001000400000000020001000000000000000000000000000000000000002000080000009000002000000000000000000000000000000200020000000000002020010000000000000000000000000000040000020000000000000000000000002000010000000000000000000000000000000000000000000000000800020200000400008100000020000000000000000000000000000000000000000000000000000000000000000000000000001000040000009000002000000000000000000000000000000200020000000000000010340000000000000000000000000000000200010000000000000000000000000000010008000000000000000000000000000000000000000000000000040200000400000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000800080000000000008180000000000000000000000000000000040200000000000000000004800080000008000400000000000000000000000000000400808000000800010000000008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000004000000000000000000040000000000000000000000000000000000402000000000000000000048000800002000004000000000000000000000000034000000040080004000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000080008000000000000000000000000000000042000800000000000000000000004000800000000000000000000800420000802000000000000000a000000000000000000000000000000000000000800010000000000000000000000000000000008000001000000000000000000000000000024000000200000000000000000000000000000000000000000000000000400040000000000000000000000000000000420008000000000000000000000800004000000000000000000000030110008020000000000000000010000000000000000000000000000000000000000010200000000000000000000000000000008000001000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020002000000000000000000000080000480000000000a00000000000000018080000000000000000000000001000800000000000000008100000080000000000000000000000000020000040000000000000000000000000000000200080000000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000c00010040000000010000000000000000018080000000000000000000002000000400000000000000000000000040000000000000000000000000000008040000000000000000000000000000000200080000000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000001000000000000000000100040000000100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000020000000000000000002000800000000000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000010001000000000000000000000040000004000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008000000000000000000000000000000000000000000000000000000000000020000000000000000000000008000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200080000000000000000000000000000000000000008020000000000000000000000002100002000000000000000000800040000010200000000200400002000000000000008000001000000000802000004202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000004010000000000000000000003400000001000000000000000000800040080000100000000000000001000000000000000080001000000000802000004202000000000000000000 2 ((((a.val-1)*2+(if a == b then 0 else 1))*24+(v.val-1))*24+(x.val-1))

def after (b c v x : S) := level b c (rem b v) (rem (near b c v) x)

def track (a b c : S) := (choices a b).all (fun v => atoms.all fun x =>
    !active b c v x || decide (level a b v x ≤ after b c v x))

def along (a b c : S) := (choices a b).filter (fun v => atoms.any fun x =>
    active b c v x && (level a b v x == after b c v x))

def pairTest (a b c : S) := track a b c &&
   (((a == b) == (b == c)) || decide ((along a b c).length < 5))

def secondary : S → Bool := (fun a => [a,twist a].all (fun b =>
    [b,twist b].all (pairTest a b)))

theorem secondary0 : [1,2,3,4].all secondary = true := by decide +kernel
theorem secondary1 : [5,6,7,8].all secondary = true := by decide +kernel
theorem secondary2 : [9,10,11,12].all secondary = true := by decide +kernel
theorem secondary3 : [13,14,15,16].all secondary = true := by decide +kernel
theorem secondary4 : [17,18,19,20].all secondary = true := by decide +kernel
theorem secondary5 : [21,22,23,24].all secondary = true := by decide +kernel

theorem pair_checked : atoms.all (fun a => [a,twist a].all (fun b =>
    [b,twist b].all (pairTest a b))) = true :=
  chunks secondary secondary0 secondary1 secondary2 secondary3 secondary4 secondary5

end Kourovka21128.Dual

end

/-! ## Tests -/

section

namespace Kourovka21128.Dual

variable {a b c v x q r : S} {X : List S}

theorem mem_atoms (h : weight a = 1) : a ∈ atoms := by
  have m : finTest (fun a : S => !(weight a == 1) || atoms.contains a) = true := by decide +kernel
  simpa [h] using finTest_iff.mp m a

theorem mem_pairs (h : weight a = 1) (k : weight q = 2) (s : simple a q) : q ∈ pairs a := by
  have m : atoms.all (fun a => finTest (fun q : S =>
      !(weight q == 2) || !simpleB a q || (pairs a).contains q)) = true := by decide +kernel
  simpa [k,(simple_iff _ _).mpr s] using finTest_iff.mp (List.all_eq_true.mp m a (mem_atoms h)) q

theorem mem_choices (h : weight v = 1) (k : simple a v) (j : weight (join b v) = 2) :
    v ∈ choices a b := by
  apply List.mem_filter.mpr
  exact ⟨mem_atoms h, by rw [Bool.and_eq_true]; exact ⟨(simple_iff _ _).mpr k,beq_iff_eq.mpr j⟩⟩

theorem in_branches (h : weight a = 1) (k : weight q = 2) (s : simple a q)
    {Y : List S} (d : Y.Nodup) (t : Y.length = 3) (l : Y ⊆ X) (f : ∀ v ∈ Y, rel v q) :
    q ∈ branches a X := by
  apply List.mem_filter.mpr
  refine ⟨mem_pairs h k s, decide_eq_true ?_⟩
  rw [← t]
  exact d.length_le_of_subset fun _ e => List.mem_filter.mpr ⟨l e,beq_iff_eq.mpr (f _ e)⟩

theorem crowded (m : q ∈ branches a X) (n : r ∈ branches a X) (ne : q ≠ r) :
    2 ≤ (branches a X).length := by
  have f : [q,r].Nodup := by simp [ne]
  apply f.length_le_of_subset
  intro v h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> assumption

/-- The two allowed transitions. -/
def Kind (a b : S) := a = b ∨ twist a = b

theorem five (ha : weight a = 1) (hb : weight b = 1) (ns : ¬simple a b)
    (d : X.Nodup) (t : X.length = 5) (l : X ⊆ choices a b) (n : 2 ≤ (branches a X).length) :
    score a X ≤ score b (X.map (rem b)) ∧
    (score a X = score b (X.map (rem b)) → Kind a b) := by
  have m := List.all_eq_true.mp (List.all_eq_true.mp five_checked a (mem_atoms ha)) b (mem_atoms hb)
  rw [testFive,Bool.or_eq_true] at m
  obtain ⟨Y,p,s⟩ := d.subperm l
  have h := List.all_eq_true.mp (m.resolve_left (mt (simple_iff _ _).mp ns)) Y
    (List.mem_sublistsLen.mpr ⟨s,p.length_eq.trans t⟩)
  have e : branches a Y = branches a X := List.filter_congr fun _ _ => by rw [(p.filter _).length_eq]
  have r (u v : List S) (p : u.Perm v) (a : S) : score a u = score a v := by
    unfold score; rw [(p.map _).sum_eq]
  rw [e,r _ _ p,r _ _ (p.map _)] at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨le,o⟩ := h.resolve_left (not_lt.mpr n)
  exact ⟨le,fun eq => (o.imp_left (fun u => u.resolve_left (fun k => k eq)))⟩

theorem Kind.mem (k : Kind a b) : b ∈ [a, twist a] := by
  rcases k with rfl|rfl <;> simp

theorem pair (ha : weight a = 1) (k : Kind a b) (l : Kind b c) :
    track a b c = true ∧ ((a=b ↔ b=c) ∨ (along a b c).length < 5) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pair_checked a (mem_atoms ha)) b k.mem) c l.mem
  simpa [pairTest] using h

theorem track_level (ha : weight a = 1) (k : Kind a b) (l : Kind b c)
    (m : v ∈ choices a b) (e : weight x = 1) (h : active b c v x = true) :
    level a b v x ≤ after b c v x := by
  have f := List.all_eq_true.mp (List.all_eq_true.mp (pair ha k l).1 v m) x (mem_atoms e)
  simpa [h] using f

theorem mem_along (m : v ∈ choices a b) (e : weight x = 1) (h : active b c v x = true)
    (eq : level a b v x = after b c v x) : v ∈ along a b c :=
  List.mem_filter.mpr ⟨m,List.any_eq_true.mpr ⟨x,mem_atoms e,by rw [h,eq]; simp⟩⟩

theorem stable (ha : weight a = 1) (k : Kind a b) (l : Kind b c)
    (d : X.Nodup) (t : X.length = 5) (m : X ⊆ along a b c) : a=b ↔ b=c :=
  (pair ha k l).2.resolve_right (not_lt.mpr (t ▸ d.length_le_of_subset m))

end Kourovka21128.Dual

end

/-! ## Scene -/

section

namespace Kourovka21128
variable {G : Type} [Group G] [Lattice G] {H : House G} {P : Period H.toRoom}
  {i j k l : Fin 4} {v w z q r : G} {W : List G}

namespace Period

structure Side (P : Period H.toRoom) (i : Fin 4) (v w : G) : Prop where
  base : P.Ready i v
  next : P.Ready i w
  edge : UnitStep H v w
  cap : w ≤ H.shift 1 (P.B i v)

theorem S_cap (P : Period H.toRoom) (i j : Fin 4) (v : G) :
    P.S i j v ≤ H.shift 1 (P.B i v) := (H.shift 1).monotone (P.B_lt j _).le

theorem Ray.side (e : P.Ray i j v w z) : P.Side i v w :=
  ⟨e.base.ready,e.mid.ready,⟨e.a,e.grade⟩,e.b.le.trans (P.S_cap _ _ _)⟩

theorem Ray.far (e : P.Ray i j v w z) : P.Side i w z :=
  ⟨e.mid.ready,e.tip.ready,⟨e.c,e.grade'⟩,e.d.le.trans (P.S_cap _ _ _)⟩

theorem Side.up (e : P.Side i v w) : w ≤ H.shift 1 v :=
  e.cap.trans ((H.shift _).monotone (P.B_lt i _).le)

theorem Side.square (e : P.Side i v w) : P.T i v ⊔ w = P.T i w := by
  have h : ¬P.T i v ≤ w := by
    intro m
    have n := P.nonsimple i (P.B i v)
    rw [e.base.prev] at n
    exact n (m.trans e.cap)
  exact H.toRoom.unit (lt_of_le_not_ge le_sup_right (fun k => h (le_sup_left.trans k)))
    (sup_le (P.Tmono _ e.edge.lt.le) (P.T_lt i _).le) e.next.grade

/-- A transverse pair move with three possible first steps. -/
structure Trident (P : Period H.toRoom) (i : Fin 4) (v : G) (W : List G) (q : G) : Prop where
  ready : P.Ready i q
  pos : v ≤ q
  cap : q ≤ H.shift 1 (P.B i v)
  grade : H.ht q = H.ht v + 2
  triple : ∃ Y : List G, Y.Nodup ∧ Y.length = 3 ∧ Y ⊆ W ∧ ∀ y ∈ Y, y ≤ q

/-- Three original directions and two extra branches. -/
structure Fan (P : Period H.toRoom) (i : Fin 4) (v : G) (W : List G) : Prop where
  ready : P.Ready i v
  size : W.length = 5
  distinct : W.Nodup
  ray : ∀ w ∈ W, ∃ j z, P.Ray i j v w z
  cross : ∃ q r, P.Trident i v W q ∧ P.Trident i v W r ∧ q ≠ r

namespace Fan
variable (f : P.Fan i v W)
include f

theorem mid (h : w ∈ W) : P.Ready i w := by
  obtain ⟨_,_,e⟩ := f.ray w h; exact e.mid.ready

theorem inj (hw : w ∈ W) (hz : z ∈ W) (e : P.T i w = P.T i z) : w = z := by
  simpa only [(f.mid hw).back,(f.mid hz).back] using congrArg (P.B i) e

theorem trident (t : P.Trident i v W q) : P.Trident i (P.T i v) (W.map (P.T i)) (P.T i q) := by
  refine ⟨t.ready.step i,P.Tmono i t.pos,?_,?_,?_⟩
  · have e := P.Tmono i t.cap
    rw [P.Tsh,f.ready.prev] at e
    rw [f.ready.back]; exact e
  · have h : H.ht (P.T i q) = _ := t.ready.grade
    have g : H.ht (P.T i v) = H.ht v + 1 := f.ready.grade
    rw [g]; exact h.trans (by rw [show H.toRoom.ht q = H.ht v + 2 from t.grade]; omega)
  obtain ⟨y,n,d,s,b⟩ := t.triple
  refine ⟨y.map (P.T i), n.map_on (fun _ h _ k => f.inj (s h) (s k)),by rw [List.length_map,d],?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨u,s hu,rfl⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact P.Tmono _ (b u hu)

theorem step : P.Fan i (P.T i v) (W.map (P.T i)) := by
  refine ⟨f.ready.step _,by rw [List.length_map,f.size], f.distinct.map_on (fun _ m _ n => f.inj m n),?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,z,e⟩ := f.ray u hu
    exact ⟨j,_,e.step⟩
  obtain ⟨q,r,a,b,h⟩ := f.cross
  refine ⟨_,_,f.trident a,f.trident b,fun e => h ?_⟩
  simpa only [a.ready.back,b.ready.back] using congrArg (P.B i) e

theorem iterate (n : ℕ) : P.Fan i ((P.T i)^[n] v) (W.map (P.T i)^[n]) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa only [List.map_map,Function.iterate_succ',Function.comp_apply] using ih.step

end Fan
end Period
end Kourovka21128

end

/-! ## Intersection -/

section

namespace Kourovka21128.Grid
variable {G : Type} [Group G] [Lattice G] {H : House G} {P : Period H.toRoom}
  {i j k l : Fin 4} {v w z q r : G} {W : List G} (D : Grid P) {p : Vec}

theorem distinct (e : i ≠ j) (p : Vec) : D.F (p+axis i) ≠ D.F (p+axis j) := by
  intro h
  have f := congrFun (add_left_cancel (D.inj h)) i
  rw [axis_other e.symm,axis_self] at f; omega

theorem twoBridges (f : Four i j k l) (a : P.Ray i j (D.F p) v w)
    (b : P.Ray i k (D.F p) z q) (off : ∀ t, v ≠ D.F t) : v ≠ z := by
  intro e; subst z
  have t := a.b.le; have u := b.b.le
  rw [D.double f] at t; rw [D.double f.swap] at u
  have r := le_inf t u
  rw [← D.preserves_inf,show (p+axis k+axis l) ⊓ (p+axis j+axis l) = p+axis l by
    ext s; have jk := f.jk
    simp only [Pi.inf_apply,Pi.add_apply,axis]; split_ifs <;> omega] at r
  exact off _ (H.toRoom.unit a.a r (D.grade p _))

theorem trident (f : Four i j k l) (e : P.Ray i j (D.F p) v w) (off : ∀ t, v ≠ D.F t)
    (x : v ∈ W) (y : D.F (p+axis k) ∈ W) (z : D.F (p+axis l) ∈ W) :
    P.Trident i (D.F p) W (P.S i j (D.F p)) := by
  refine ⟨e.base.s.ready,e.base.toS,P.S_cap _ _ _,e.base.gradeS,
    [v,D.F (p+axis k),D.F (p+axis l)],?_,rfl,?_,?_⟩
  · simp [off,D.distinct f.kl]
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact e.b.le
    · exact (D.ray f p).b.le
    exact (D.ray f.rev p).b.le

theorem fan (f : Four i j k l) (a : D.Branch i j p) (b : D.Branch i k p) :
    ∃ W, P.Fan i (D.F p) W := by
  obtain ⟨v,w,m,n⟩ := a
  obtain ⟨z,q,r,s⟩ := b
  refine ⟨[v,z,D.F (p+axis k),D.F (p+axis j),D.F (p+axis l)],D.ready p i,rfl,?_,?_,?_⟩
  · simp [n,s,D.distinct f.jk.symm,D.distinct f.kl,D.distinct f.jl,D.twoBridges f m r n]
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,_,m⟩
    · exact ⟨_,_,r⟩
    · exact ⟨_,_,D.ray f p⟩
    · exact ⟨_,_,D.ray f.swap p⟩
    · exact ⟨_,_,D.ray f.rev p⟩
  · refine ⟨_,_,D.trident f m n (by simp) (by simp) (by simp),
      D.trident f.swap r s (by simp) (by simp) (by simp),?_⟩
    rw [D.double f,D.double f.swap]
    intro e
    exact D.distinct f.jk.symm p (congrArg D.F (add_right_cancel (D.inj e)))

end Kourovka21128.Grid

end

/-! ## Labels -/

section

namespace Kourovka21128.Dual.Atlas
variable {G : Type} [Group G] [Lattice G] {H : House G} {P : Period H.toRoom}
  {i j k l : Fin 4} {v w z q r : G} {W : List G} (A : Atlas H)

/-- Read a table index off an edge. Used only on simple edges. -/
noncomputable def index (v w : G) := Function.invFun A.g (lab v w)

noncomputable def incoming (P : Period H.toRoom) (i : Fin 4) (v : G) := A.index (P.B i v) v
noncomputable def outgoing (P : Period H.toRoom) (i : Fin 4) (v : G) := A.incoming P i (P.T i v)

theorem index_eq (l : v ≤ w) (u : w ≤ H.shift 1 v) : A.g (A.index v w) = lab v w := by
  obtain ⟨x,h⟩ := A.bij _ ((H.lab_pos _ _).mpr l) ((H.lab_cap _ _).mpr u)
  unfold index; rw [← h,Function.leftInverse_invFun A.inject x]

theorem index_rank (l : v ≤ w) (u : w ≤ H.shift 1 v) {n : ℕ}
    (k : H.ht w = H.ht v + n) : weight (A.index v w) = n := by
  have h := A.rank (A.index v w)
  rw [A.index_eq l u] at h
  have := H.lab_grade v w; omega

theorem before (e : P.Ready i v) : P.Ready i (P.B i v) :=
  ⟨by rw [← P.Bmove]; exact P.Bmono _ e.lo,
    by rw [← P.Bmove, ← P.Bsh]; exact P.Bmono _ e.hi⟩

theorem cost (e : P.Ready i v) : v ≤ H.shift 1 (P.B i v) := by
  have h := (before e).up; rw [e.prev] at h; exact h

theorem in_eq (e : P.Ready i v) : A.g (A.incoming P i v) = lab (P.B i v) v :=
  A.index_eq (P.B_lt i v).le (cost e)

theorem out_eq (e : P.Ready i v) : A.g (A.outgoing P i v) = lab v (P.T i v) := by
  rw [outgoing,A.in_eq (e.step _),e.back]

theorem in_weight (e : P.Ready i v) : weight (A.incoming P i v) = 1 := by
  apply A.index_rank (P.B_lt i v).le (cost e)
  have h := (before e).grade; rw [e.prev] at h
  exact h

theorem gap (e : P.Ready i v) : ¬ simple (A.incoming P i v) (A.outgoing P i v) := by
  rw [← A.simple_iff,A.in_eq e,A.out_eq e,lab_mul,H.lab_cap]
  have h := P.nonsimple i (P.B i v); rw [e.prev] at h; exact h

theorem comp_eq (e : P.Ready i v) : A.g (comp (A.incoming P i v)) = lab v (H.shift 1 (P.B i v)) := by
  apply mul_left_cancel (a := A.g (A.incoming P i v))
  unfold comp
  rw [A.cut_mul _ _ (full _),A.top,A.in_eq e,lab_mul,H.rel]

theorem rel_eq (e : P.Ready i v) (l : v ≤ w) (u : w ≤ H.shift 1 (P.B i v)) :
    simple (A.incoming P i v) (A.index v w) := by
  rw [simple,← A.order,A.comp_eq e,A.index_eq l (u.trans ((H.shift _).monotone (P.B_lt _ _).le)),lab_le H]
  exact u

theorem side_eq (e : P.Side i v w) : A.g (A.index v w) = lab v w := A.index_eq e.edge.lt.le e.up

theorem side_w (e : P.Side i v w) : weight (A.index v w) = 1 :=
  A.index_rank e.edge.lt.le e.up e.edge.grade

theorem side_s (e : P.Side i v w) : simple (A.incoming P i v) (A.index v w) :=
  A.rel_eq e.base e.edge.lt.le e.cap

theorem side_join (e : P.Side i v w) :
    A.g (join (A.outgoing P i v) (A.index v w)) = lab v (P.T i w) := by
  rw [A.sup,A.out_eq e.base,A.side_eq e,← lab_sup H,e.square]

theorem side_join_w (e : P.Side i v w) : weight (join (A.outgoing P i v) (A.index v w)) = 2 := by
  have h := A.rank (join (A.outgoing P i v) (A.index v w))
  rw [A.side_join e] at h
  have k : H.ht (P.T i w) = H.ht w + 1 := e.next.grade
  have := H.lab_grade v (P.T i w); have := e.edge.grade; omega

theorem choice (e : P.Side i v w) : A.index v w ∈ choices (A.incoming P i v) (A.outgoing P i v) :=
  mem_choices (A.side_w e) (A.side_s e) (A.side_join_w e)

theorem square_move (e : P.Side i v w) :
    A.index (P.T i v) (P.T i w) = rem (A.outgoing P i v) (A.index v w) := by
  apply A.inject
  apply mul_left_cancel (a := A.g (A.outgoing P i v))
  rw [A.formula,← A.sup,A.side_join e,A.out_eq e.base,
    A.index_eq (P.Tmono _ e.edge.lt.le) ((P.Tmono _ e.up).trans_eq (P.Tsh _ _ _)),lab_mul]

theorem square_side (e : P.Side i v w) :
    A.outgoing P i w = rem (A.index v w) (A.outgoing P i v) := by
  apply A.inject
  apply mul_left_cancel (a := A.g (A.index v w))
  rw [A.formula,sup_comm,← A.sup,A.side_join e,A.out_eq e.next,A.side_eq e,lab_mul]

theorem escape (e : P.Ray i j v w z) :
    ¬ rel (A.index w z) (cut (A.index v w) (comp (A.incoming P i v))) := by
  rw [← A.order,← H.left (A.g (A.index v w)),A.cut_mul _ _ (A.side_s e.side),
    A.comp_eq e.base.ready,A.side_eq e.side,A.side_eq e.far,lab_mul,lab_le H]
  exact e.outside

theorem active_ray (e : P.Ray i j v w z) :
    active (A.outgoing P i v) (A.outgoing P i (P.T i v)) (A.index v w)
      (A.index (P.T i w) (P.T i z)) = true := by
  let h := e.step
  have first : rem (A.index v w) (A.outgoing P i v) = A.incoming P i (P.T i w) :=
    (A.square_side e.side).symm
  have m : near (A.outgoing P i v) (A.outgoing P i (P.T i v)) (A.index v w) =
      A.outgoing P i (P.T i w) := by
    rw [near,← A.square_move e.side,← A.square_side h.side]
  rw [active,first,m,← A.square_move e.side]
  simp only [Bool.and_eq_true,Dual.simple_iff,bne_iff_ne,Bool.not_eq_true',beq_iff_eq]
  exact ⟨⟨⟨A.side_s h.far,A.escape h⟩,Bool.eq_false_iff.mpr
    (mt (Dual.simple_iff _ _).mp (A.gap h.mid.ready))⟩,A.side_join_w h.far⟩

end Kourovka21128.Dual.Atlas

end

/-! ## Potentials -/

section

namespace Kourovka21128.Dual.Atlas
variable {G : Type} [Group G] [Lattice G] {H : House G} {P : Period H.toRoom}
  {i j k l : Fin 4} {v w z q r : G} {W : List G} (A : Atlas H)

theorem side_inj (e : P.Side i v w) (f : P.Side i v z) (h : A.index v w = A.index v z) : w = z := by
  have k := congrArg A.g h
  rw [A.side_eq e,A.side_eq f] at k; exact mul_left_cancel k

theorem mapped (m : P.Fan i v W) {Y : List G} (y : Y.Nodup) (h : Y ⊆ W) :
    (Y.map (A.index v)).Nodup := by
  apply y.map_on
  intro w hw z hz e
  obtain ⟨_,_,k⟩ := m.ray _ (h hw)
  obtain ⟨_,_,l⟩ := m.ray _ (h hz)
  exact A.side_inj k.side l.side e

theorem in_two (m : P.Fan i v W) (t : P.Trident i v W q) :
    A.index v q ∈ branches (A.incoming P i v) (W.map (A.index v)) := by
  have u := t.cap.trans ((H.shift _).monotone (P.B_lt i v).le)
  obtain ⟨Y,n,d,s,b⟩ := t.triple
  apply in_branches (A.in_weight m.ready) (A.index_rank t.pos u t.grade)
    (A.rel_eq m.ready t.pos t.cap) (A.mapped m n s) (by rw [List.length_map,d])
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_,s hp,rfl⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,k⟩ := m.ray p (s hp)
    rw [← A.order,A.side_eq k.side,A.index_eq t.pos u,lab_le H]; exact b p hp

theorem two (m : P.Fan i v W) :
    2 ≤ (branches (A.incoming P i v) (W.map (A.index v))).length := by
  obtain ⟨q,r,t,u,e⟩ := m.cross
  refine crowded (A.in_two m t) (A.in_two m u) fun h => e ?_
  have k := congrArg A.g h
  have cap := (H.shift 1).monotone (P.B_lt i v).le
  rw [A.index_eq t.pos (t.cap.trans cap),A.index_eq u.pos (u.cap.trans cap)] at k
  exact mul_left_cancel k

theorem moving (m : P.Fan i v W) :
    (W.map (P.T i)).map (A.index (P.T i v)) =
    (W.map (A.index v)).map (rem (A.outgoing P i v)) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro w e
  obtain ⟨_,_,r⟩ := m.ray _ e
  exact A.square_move r.side

noncomputable def value (P : Period H.toRoom) (i : Fin 4) (v : G) (W : List G) :=
  score (A.incoming P i v) (W.map (A.index v))

theorem monotone (m : P.Fan i v W) :
    A.value P i v W ≤ A.value P i (P.T i v) (W.map (P.T i)) ∧
    (A.value P i v W = A.value P i (P.T i v) (W.map (P.T i)) →
    Kind (A.incoming P i v) (A.outgoing P i v)) := by
  unfold value; rw [A.moving m]
  apply five (A.in_weight m.ready) (A.in_weight m.step.ready) (A.gap m.ready)
    (A.mapped m m.distinct (fun _ h => h)) (by rw [List.length_map,m.size]) _ (A.two m)
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,k⟩ := m.ray p hp; exact A.choice k.side

variable (T : Flat H)

theorem index_move (p : Vec) (v w : G) :
    A.index (T.P.move p v) (T.P.move p w) = A.index v w := by
  unfold index; rw [T.action,T.action,lab,lab,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem same_in (p : Vec) (i : Fin 4) (v : G) :
    A.incoming T.P i (T.P.move p v) = A.incoming T.P i v := by
  rw [incoming,incoming,T.P.Bmove,A.index_move]

theorem same_out (p : Vec) (i : Fin 4) (v : G) :
    A.outgoing T.P i (T.P.move p v) = A.outgoing T.P i v := by
  rw [outgoing,outgoing,T.P.Tmove,A.same_in]

theorem same_value (p : Vec) (i : Fin 4) (v : G) (W : List G) :
    A.value T.P i (T.P.move p v) (W.map (T.P.move p)) = A.value T.P i v W := by
  rw [value,A.same_in,List.map_map,value]
  congr 1; apply List.map_congr_left; intro a _; exact A.index_move T p v a

theorem closed {n : ℕ} {f : ℕ → ℕ} (n0 : 0 < n) (step : ∀ k, f k ≤ f (k+1)) (h : f n = f 0) :
    f 0 = f 1 := le_antisymm (step 0) ((monotone_nat_of_le_succ step n0).trans h.le)

theorem either (m : T.P.Fan i v W) : Kind (A.incoming T.P i v) (A.outgoing T.P i v) := by
  let f := fun n : ℕ => A.value T.P i ((T.P.T i)^[n] v) (W.map (T.P.T i)^[n])
  have h (n : ℕ) : f n ≤ f (n+1) := by
    simpa only [f,Function.iterate_succ',Function.comp_apply,List.map_map] using (A.monotone (m.iterate n)).1
  have p : f T.P.N.toNat = f 0 := by
    have g : W.map (T.P.T i)^[T.P.N.toNat] = W.map (T.P.move (axis i)) :=
      List.map_congr_left fun _ e => (m.mid e).travelN
    simp only [f,m.ready.travelN,g,A.same_value,Function.iterate_zero,List.map_id_fun,id_eq]
  have e := closed (n := T.P.N.toNat) (by have := T.P.inc; omega) h p
  apply (A.monotone m).2
  simpa only [f,Function.iterate_zero,Function.iterate_one,List.map_id_fun,id_eq] using e

noncomputable def altitude (P : Period H.toRoom) (i : Fin 4) (v w z : G) :=
  level (A.incoming P i v) (A.outgoing P i v) (A.index v w) (A.index (P.T i w) (P.T i z))

theorem same_alt (p : Vec) (i : Fin 4) (v w z : G) :
    A.altitude T.P i (T.P.move p v) (T.P.move p w) (T.P.move p z) = A.altitude T.P i v w z := by
  rw [altitude,A.same_in,A.same_out,A.index_move,T.P.Tmove,T.P.Tmove,A.index_move,altitude]

theorem alt_step (e : P.Ray i j v w z) :
    A.altitude P i (P.T i v) (P.T i w) (P.T i z) =
    after (A.outgoing P i v) (A.outgoing P i (P.T i v)) (A.index v w)
      (A.index (P.T i w) (P.T i z)) := by
  unfold after altitude near
  rw [← A.square_move e.side,← A.square_side e.step.side,← A.square_move e.step.far]; rfl

theorem alt_mono (m : T.P.Fan i v W) (e : T.P.Ray i j v w z) :
    A.altitude T.P i v w z ≤ A.altitude T.P i (T.P.T i v) (T.P.T i w) (T.P.T i z) := by
  rw [A.alt_step e]
  exact track_level (A.in_weight m.ready) (A.either T m) (A.either T m.step) (A.choice e.side)
    (A.side_w e.step.far) (A.active_ray e)

theorem allowed (m : T.P.Fan i v W) (e : T.P.Ray i j v w z) :
    A.index v w ∈ along (A.incoming T.P i v) (A.outgoing T.P i v) (A.outgoing T.P i (T.P.T i v)) := by
  let f := fun n : ℕ => A.altitude T.P i ((T.P.T i)^[n] v) ((T.P.T i)^[n] w) ((T.P.T i)^[n] z)
  have h (n : ℕ) : f n ≤ f (n+1) := by
    have r : T.P.Ray i j ((T.P.T i)^[n] v) ((T.P.T i)^[n] w) ((T.P.T i)^[n] z) := by
      induction n with
      | zero => exact e
      | succ n ih => simp only [Function.iterate_succ_apply']; exact ih.step
    simpa only [f,Function.iterate_succ_apply'] using A.alt_mono T (m.iterate n) r
  have p : f T.P.N.toNat = f 0 := by
    simp only [f,e.base.ready.travelN,e.mid.ready.travelN,e.tip.ready.travelN,A.same_alt,Function.iterate_zero,
      id_eq]
  apply mem_along (A.choice e.side) (A.side_w e.step.far) (A.active_ray e)
  rw [← A.alt_step e]
  exact closed (n := T.P.N.toNat) (by have := T.P.inc; omega) h p

theorem no_switch (m : T.P.Fan i v W) :
    A.incoming T.P i v = A.outgoing T.P i v ↔
    A.outgoing T.P i v = A.outgoing T.P i (T.P.T i v) := by
  apply stable (A.in_weight m.ready) (A.either T m) (A.either T m.step)
    (A.mapped m m.distinct (fun _ h => h)) (by rw [List.length_map,m.size])
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,k⟩ := m.ray p hp; exact A.allowed T m k

end Kourovka21128.Dual.Atlas

end

/-! ## Colors -/

section

namespace Kourovka21128
variable {G : Type} [Group G] [Lattice G] {H : House G}
  {a b c : G} {i j k l : Fin 4} {T : Flat H} {u v : ℤ → G} {d : Fin 3}

namespace Flat
variable (T)

def arrow (p : Vec) (i : Fin 4) := lab (T.F p) (T.F (p+axis i))

theorem out_edge (p : Vec) (i : Fin 4) (t : ℤ) :
    edge (T.line p i) t = T.arrow (p+t • axis i) i := by
  simp [edge,arrow,line,add_smul,add_assoc]

theorem out_zero (p : Vec) (i : Fin 4) : edge (T.line p i) 0 = T.arrow p i := by
  simp [out_edge]

theorem out_step {p : Vec} (h : Cycle H (T.line p i)) :
    T.arrow (p+axis i) i = H.spin (T.arrow p i) := by simpa [out_edge] using h 1

theorem tile (h : i ≠ j) (p : Vec) :
    T.arrow p i * T.arrow (p+axis i) j ≤ H.delta ∧
    T.arrow p i * T.arrow (p+axis i) j = T.arrow p j * T.arrow (p+axis j) i := by
  unfold arrow; rw [lab_mul,lab_mul,add_right_comm p,H.lab_cap, T.shift, one_smul, add_comm (1:Vec)]
  refine ⟨T.D.mono ?_,rfl⟩
  intro r; simp only [Pi.add_apply,axis,Pi.one_apply]; split_ifs <;> omega

theorem fit (h : i ≠ j) (p : Vec) : RowFit H (T.line p i) (T.line (p+axis j) i) := by
  intro t
  unfold line; rw [T.shift,one_smul,sub_smul,one_smul]
  constructor <;> apply T.D.mono <;> intro r <;>
    simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply,axis] <;> split_ifs <;> omega
end Flat

namespace Rules
variable (R : Rules H)

theorem different {e f : Fin 3} (s : T.Single a i) (r : T.Single b j) (ij : i ≠ j)
    (ca : R.Color a e) (cb : R.Color b f) : e ≠ f := by
  intro eq; subst f
  have x (p : Vec) : H.Atom (T.arrow p i) := T.out_zero p i ▸ (s.row p).atom s 0
  have y (p : Vec) : H.Atom (T.arrow p j) := T.out_zero p j ▸ (r.row p).atom r 0
  by_cases two : e = 2
  · have cy {g : G} {k : Fin 4} (t : T.Single g k) (cl : R.Color g e) (p : Vec) :
        Cycle H (T.line p k) := by
      rcases cl _ (t.row p) with ⟨_,m⟩|⟨n,_⟩
      · exact (R.basic _ ((t.row p).atom t 0) ((m _).trans two)).elim
      exact n
    have xi (p : Vec) : T.arrow (p+axis j) i = T.arrow p i := by
      simpa only [T.out_zero] using R.parallel s (s.row p) (s.row _) (T.fit ij p) (cy s ca p) 0
    have yj (p : Vec) : T.arrow (p+axis i) j = T.arrow p j := by
      simpa only [T.out_zero] using R.parallel r (r.row p) (r.row _) (T.fit ij.symm p) (cy r cb p) 0
    have bond (p : Vec) : Bond H (T.arrow p i) (T.arrow p j) := by
      have h := T.tile ij p; rw [xi,yj] at h; exact h.symm
    exact R.separated _ _ (x 0) (y 0) (bond 0)
      (by rw [← T.out_step (cy s ca 0), ← yj 0]; exact bond _)
      (by rw [← T.out_step (cy r cb 0), ← xi 0]; exact bond _)
  obtain ⟨st,m⟩ := (ca _ (s.row 0)).resolve_right (fun k => two k.2)
  obtain ⟨su,n⟩ := (cb _ (r.row 0)).resolve_right (fun k => two k.2)
  have w (p : Vec) (i j : Fin 4) (t : ℤ) :
      lab (T.line p i t) (T.line (p+axis j) i t) = T.arrow (p+t • axis i) j := by
    unfold Flat.arrow Flat.line; rw [add_right_comm p]
  have hj := R.rectangle s (s.row 0) (s.row _) (T.fit ij 0) st 0
  have hi := R.rectangle r (r.row 0) (r.row _) (T.fit ij.symm 0) su 0
  rw [w,w] at hj; rw [w,w] at hi; simp only [zero_add,one_smul,zero_smul] at hj hi
  have b := T.tile ij 0
  simp only [zero_add,hi,hj] at b
  exact R.apart _ _ (x 0) (y 0) b.symm (by rw [← T.out_zero,← T.out_zero,m,n])

noncomputable def color (a : G) := Classical.epsilon (R.Color a)

theorem good (P : Pattern H) (u : Triangle a b c) (e : ¬ H.Split a) : R.Color a (R.color a) := by
  apply Classical.epsilon_spec
  obtain ⟨T,x,y,z,ha,hb,hc,d⟩ := u.coordinates H
  rcases d.cases with ⟨i,j,k,l,h⟩|⟨_,_,_,_,h⟩
  · obtain ⟨n,hn,p,m,w⟩ := u.intersect ha hb hc h
    have s := (h.classify ha).2
    exact R.color_of s (s.row p) (P (T.scale hn) _ _ _ _ _ h.four m w)
  exact (e (h.block ha hb hc).1).elim

theorem proper (P : Pattern H) (u : Triangle a b c) (e : ¬ H.Split a) (f : ¬ H.Split b) :
    R.color a ≠ R.color b := by
  obtain ⟨T,x,y,z,ha,hb,hc,d⟩ := u.coordinates H
  obtain ⟨i,j,k,l,h⟩ := d.cases.resolve_right (by rintro ⟨_,_,_,_,m⟩; exact e (m.block ha hb hc).1)
  obtain ⟨p,q,r,s,g⟩ := d.flip.cases.resolve_right (by rintro ⟨_,_,_,_,m⟩; exact f (m.block hb ha hc).1)
  apply R.different (h.classify ha).2 (g.classify hb).2 _ (R.good P u e) (R.good P u.flip f)
  rintro rfl
  have m (t : Fin 4) (ne : i ≠ t) : y t = y s := by
    rcases g.four.cases t with rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact g.jl
    · exact g.kl
    · rfl
  exact h.next ((m j h.four.ij).trans (m l h.four.il).symm)

end Rules
end Kourovka21128

end

/-! ## Shade -/

section

namespace Kourovka21128
variable {G : Type} [Group G] [Lattice G] {H : House G}

/-- In an odd link a split direction is impossible. -/
theorem odd_link (H : House G) {a b c d e f : G} (u : Triangle a b c)
    (v : Triangle a c d) (w : Triangle a d e) (x : Triangle a e f) (y : Triangle a f b) :
    ¬ H.Split a := by
  intro h
  have z : H.LowBlock a b ↔ ¬H.LowBlock a b := by
    nth_rw 1 [u.low_or h,v.low_or h,w.low_or h,x.low_or h,y.low_or h]
    tauto
  exact iff_not_self z

theorem Rules.shadeable (R : Rules H) (P : Pattern H) : Shadeable G := by
  refine ⟨R.color,?_⟩
  intro a b c d p q r t u w
  have facr : Triangle a c r :=
    ⟨w.eac,w.ear,w.ecr,⟨u,w.ecu.symm,w.eru.symm,w.nau⟩,
      ⟨d,w.ead.symm,w.edr,w.ncd⟩,⟨t,w.eat.symm,w.ect.symm,w.nrt⟩⟩
  have fact : Triangle a c t :=
    ⟨w.eac,w.eat,w.ect,⟨q,w.ecq.symm,w.eqt,w.naq⟩,
      ⟨p,w.eap.symm,w.ept,w.ncp⟩,⟨r,w.ear.symm,w.ecr.symm,w.nrt.symm⟩⟩
  have fadp : Triangle a d p :=
    ⟨w.ead,w.eap,w.edp,⟨b,w.ebd,w.ebp,w.nab⟩,
      ⟨t,w.eat.symm,w.ept.symm,w.ndt⟩,⟨r,w.ear.symm,w.edr.symm,w.npr⟩⟩
  have fadr : Triangle a d r :=
    ⟨w.ead,w.ear,w.edr,⟨u,w.edu.symm,w.eru.symm,w.nau⟩,
      ⟨c,w.eac.symm,w.ecr,w.ncd.symm⟩,⟨p,w.eap.symm,w.edp.symm,w.npr.symm⟩⟩
  have fapt : Triangle a p t :=
    ⟨w.eap,w.eat,w.ept,⟨b,w.ebp,w.ebt,w.nab⟩,
      ⟨c,w.eac.symm,w.ect,w.ncp.symm⟩,⟨d,w.ead.symm,w.edp,w.ndt.symm⟩⟩
  have fbdp : Triangle b d p :=
    ⟨w.ebd,w.ebp,w.edp,⟨a,w.ead,w.eap,w.nab.symm⟩,
      ⟨t,w.ebt.symm,w.ept.symm,w.ndt⟩,⟨u,w.ebu.symm,w.edu.symm,w.npu⟩⟩
  have fbdu : Triangle b d u :=
    ⟨w.ebd,w.ebu,w.edu,⟨r,w.edr.symm,w.eru,w.nbr⟩,
      ⟨q,w.ebq.symm,w.equ,w.ndq⟩,⟨p,w.ebp.symm,w.edp.symm,w.npu.symm⟩⟩
  have fbpt : Triangle b p t :=
    ⟨w.ebp,w.ebt,w.ept,⟨a,w.eap,w.eat,w.nab.symm⟩,
      ⟨q,w.ebq.symm,w.eqt,w.npq⟩,⟨d,w.ebd.symm,w.edp,w.ndt.symm⟩⟩
  have fbqt : Triangle b q t :=
    ⟨w.ebq,w.ebt,w.eqt,⟨c,w.ecq,w.ect,w.nbc⟩,
      ⟨p,w.ebp.symm,w.ept,w.npq.symm⟩,⟨u,w.ebu.symm,w.equ.symm,w.ntu⟩⟩
  have fbqu : Triangle b q u :=
    ⟨w.ebq,w.ebu,w.equ,⟨c,w.ecq,w.ecu,w.nbc⟩,
      ⟨d,w.ebd.symm,w.edu,w.ndq.symm⟩,⟨t,w.ebt.symm,w.eqt.symm,w.ntu.symm⟩⟩
  have fcqt : Triangle c q t :=
    ⟨w.ecq,w.ect,w.eqt,⟨b,w.ebq,w.ebt,w.nbc.symm⟩,
      ⟨a,w.eac,w.eat,w.naq.symm⟩,⟨u,w.ecu.symm,w.equ.symm,w.ntu⟩⟩
  have fcqu : Triangle c q u :=
    ⟨w.ecq,w.ecu,w.equ,⟨b,w.ebq,w.ebu,w.nbc.symm⟩,
      ⟨r,w.ecr.symm,w.eru,w.nqr⟩,⟨t,w.ect.symm,w.eqt.symm,w.ntu.symm⟩⟩
  have fcru : Triangle c r u :=
    ⟨w.ecr,w.ecu,w.eru,⟨d,w.edr,w.edu,w.ncd⟩,
      ⟨q,w.ecq.symm,w.equ,w.nqr.symm⟩,⟨a,w.eac,w.ear,w.nau.symm⟩⟩
  have fdru : Triangle d r u :=
    ⟨w.edr,w.edu,w.eru,⟨c,w.ecr,w.ecu,w.ncd.symm⟩,
      ⟨b,w.ebd,w.ebu,w.nbr.symm⟩,⟨a,w.ead,w.ear,w.nau.symm⟩⟩
  have na := odd_link H fact.rev facr fadr.rev fadp fapt
  have nb := odd_link H fbdu.rev fbdp fbpt fbqt.rev fbqu
  have nc := odd_link H fact.flip.rev facr.flip fcru fcqu.rev fcqt
  have nd := odd_link H fadr.flip.rev fadp.flip fbdp.flip.rev fbdu.flip fdru.rev
  have nt := odd_link H fapt.flip.rev.flip fact.rev.flip fcqt.rev.flip fbqt.flip.rev.flip fbpt.rev.flip
  have nu := odd_link H fbqu.flip.rev.flip fbdu.rev.flip fdru.rev.flip fcru.flip.rev.flip fcqu.rev.flip
  exact ⟨R.proper P facr na nc,
    R.proper P fadp na nd,
    R.proper P fact.rev na nt,
    R.proper P fbdp nb nd,
    R.proper P fbpt.rev nb nt,
    R.proper P fbdu.rev nb nu,
    R.proper P fact.flip.rev nc nt,
    R.proper P fcqu.rev nc nu,
    R.proper P fbdu.flip.rev nd nu⟩

theorem Rules.quotient (R : Rules H) (P : Pattern H) (U : Subgroup G) :
    Shadeable (U ⧸ Subgroup.center U) := by
  have surj : Function.Surjective (projZ U) := QuotientGroup.mk'_surjective _
  choose s hs using surj
  refine (R.shadeable P).pull (fun x => (s x).val) ?_ ?_
  · intro x y h
    apply H.liftCommute
    rwa [hs,hs]
  intro x y e n hn comm
  have m : Commute (s x ^ n) (s y ^ n) := Subtype.ext comm.eq
  have f := m.map (projZ U)
  rw [map_pow,map_pow,hs,hs] at f
  exact e n hn f

end Kourovka21128

end

/-! ## Crossing -/

section

namespace Kourovka21128.Dual
variable {G : Type} [Group G] [Lattice G] {H : House G}
  {i j k l : Fin 4} {W : List G} {p : Vec}

namespace Atlas
variable (A : Atlas H) (T : Flat H)

theorem march (p : Vec) (n : ℕ) : (T.P.T i)^[n] (T.F p) = T.F (p+(n:ℤ) • axis i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_smul,one_smul,← add_assoc]
    exact T.D.step _ _

theorem offset (p : Vec) (t : ℤ) : ∃ n : ℕ, ∃ a : Vec,
    T.line p i t = T.P.move a ((T.P.T i)^[n] (T.F p)) := by
  refine ⟨(t%T.P.N).toNat,(t/T.P.N) • axis i,?_⟩
  rw [march,Int.toNat_of_nonneg (Int.emod_nonneg _ T.P.inc.ne')]
  unfold Flat.line Flat.F
  rw [← T.D.period,add_assoc,← mul_smul,← add_smul,Int.emod_add_mul_ediv]

theorem unchanged (m : T.P.Fan i (T.F p) W) (t : ℤ) :
    Kind (A.incoming T.P i (T.line p i t)) (A.outgoing T.P i (T.line p i t)) ∧
    ((A.incoming T.P i (T.F p) = A.outgoing T.P i (T.F p)) ↔
      A.incoming T.P i (T.line p i t) = A.outgoing T.P i (T.line p i t)) := by
  obtain ⟨n,a,h⟩ := offset T (i := i) p t
  rw [h,A.same_in,A.same_out]
  refine ⟨A.either T (m.iterate n),?_⟩
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (A.no_switch T (m.iterate n))

theorem line_in (p : Vec) (i : Fin 4) (t : ℤ) :
    A.g (A.incoming T.P i (T.line p i t)) = edge (T.line p i) (t-1) := by
  dsimp only [Flat.line,Flat.F,edge]
  rw [A.in_eq (T.D.ready _ _), T.D.back, sub_add_cancel, sub_smul,one_smul,add_sub_assoc]

theorem line_out (p : Vec) (i : Fin 4) (t : ℤ) :
    A.g (A.outgoing T.P i (T.line p i t)) = edge (T.line p i) t := by
  dsimp only [Flat.line,Flat.F,edge]
  rw [A.out_eq (T.D.ready _ _),T.D.step, add_smul,one_smul,add_assoc]

include A in
theorem pattern : Pattern H := by
  intro T i j k l p f h g
  obtain ⟨W,m⟩ := T.D.fan f h g
  by_cases same : A.incoming T.P i (T.F p) = A.outgoing T.P i (T.F p)
  · left; intro t
    rw [← A.line_in T p i t,← A.line_out T p i t,(A.unchanged T m t).2.mp same]
  right; intro t
  obtain ⟨kind,e⟩ := A.unchanged T m t
  rw [← A.line_in T p i t,← A.line_out T p i t,A.conj,kind.resolve_left (mt e.mpr same)]

include A in
theorem shadeable (U : Subgroup G) : Shadeable (U ⧸ Subgroup.center U) :=
  A.ruleset.quotient A.pattern U

end Atlas

omit [Lattice G] in
theorem result {g : S → G} (k : Splits g) (gen : Subgroup.closure (Set.range g) = ⊤)
    (π : G →* tiles.GroupOf) (m : ∀ x, π (g x) = tiles.sym x)
    (χ : G →* Count) (l : ∀ x, χ (g x) = count x) (U : Subgroup G) :
    Shadeable (U ⧸ Subgroup.center U) := by
  let A := model k gen π m χ l
  let := A.lattice
  have r (x : S) : A.ht (A.g x) = ↑(weight x) := by
    change lengthOf χ (g x) = _
    rw [lengthOf,l]; rfl
  exact (Construction.atlas A χ l r).shadeable U

end Kourovka21128.Dual

end

/-! ## Direct -/

section

/-!
The coloring criterion on the Artin groups themselves. Commutation is tested in the
group, not modulo a center, so nothing about centers is needed on either side.
-/

namespace Kourovka21128.Dual

/-- The coloring of the F side, on the whole group. -/
theorem direct {G : Type} [Group G] {g : S → G} (k : Splits g)
    (gen : Subgroup.closure (Set.range g) = ⊤)
    (π : G →* tiles.GroupOf) (m : ∀ x, π (g x) = tiles.sym x)
    (χ : G →* Count) (l : ∀ x, χ (g x) = count x) : Shadeable G := by
  let A := model k gen π m χ l
  let := A.lattice
  have r (x : S) : A.ht (A.g x) = ↑(weight x) := by
    change lengthOf χ (g x) = _
    rw [lengthOf,l]; rfl
  exact (Construction.atlas A χ l r).ruleset.shadeable (Construction.atlas A χ l r).pattern

end Kourovka21128.Dual

namespace Kourovka21128
open HMatrix

variable {G : Type} [Group G]

/-- If equal positive powers of x and y commute, then so do their matrices, which
have the special form of `Scaled`; the double bracket is then zero. -/
theorem apartOfRep (ρ : G →* RM) {x y : G} {X Y : ZM}
    (e : ρ x = liftM X) (f : ρ y = liftM Y)
    (h : Scaled (liftM X)) (j : Scaled (liftM Y))
    (k : ¬ Commute X (Y*X-X*Y)) : Apart x y := by
  intro n hn c
  have z := c.map ρ
  rw [map_pow, map_pow, e, f] at z
  have w : Commute (liftM X) (liftM Y * liftM X - liftM X * liftM Y) := by
    apply h.descent j hn
    rw [sub_eq_zero.mpr z.eq.symm]
    exact Commute.zero_right _
  apply k
  apply liftM_inj
  simpa only [map_mul, map_sub] using w.eq

/-- The argument of `obstruction`, on the group itself: conjugate the entire pattern
and follow the color of its second element. -/
theorem obstructionDirect {a b c d p q r t u : G} (w : Crown a b c d p q r t u)
    (x y z : G) (xa : a = x ^ 2) (yb : b = y ^ 2) (zc : c = z ^ 2)
    (hxy : x*y*x*y*x = y*x*y*x*y) (hyz : y*z*y = z*y*z)
    (hxc : Commute x c) (hxd : Commute x d) (hxt : Commute x t)
    (hza : Commute z a) (hzt : Commute z t) (hzu : Commute z u) :
    ¬ Shadeable G := by
  rintro ⟨k, hk⟩
  let K := fun (g v : G) => k (MulAut.conj g v)
  have step (g s : G) {v v' : G} (h : s * v = v' * s) : K (g*s) v = K g v' := by
    apply congrArg k
    change g * s * v * (g*s)⁻¹ = g * v' * g⁻¹
    rw [mul_assoc g s, h]; group
  have fix (g s v : G) (h : Commute s v) : K (g*s) v = K g v := step g s h.eq
  have pal (g : G) : Palette (K g a) (K g b) (K g c) (K g d) (K g t) (K g u) := by
    let f := MulAut.conj g
    apply hk _ _ _ _ (f p) (f q) (f r)
    exact w.transfer f (fun _ _ h => h.map f) (fun _ _ h => h.push f.toMonoidHom f.injective)
  have ax (g : G) : K (g*x) b = K g b := by
    rw [(pal (g*x)).det_d, (pal g).det_d,
      fix g x a (by rw [xa]; exact (Commute.refl x).pow_right 2),
      fix g x c hxc, fix g x d hxd, fix g x t hxt]
  have ay (g : G) : K (g*y) b = K g b :=
    fix g y b (by rw [yb]; exact (Commute.refl y).pow_right 2)
  have az (g : G) : K (g*z) b = K g b := by
    rw [(pal (g*z)).det_u, (pal g).det_u,
      fix g z c (by rw [zc]; exact (Commute.refl z).pow_right 2),
      fix g z a hza, fix g z t hzt, fix g z u hzu]
  have sw (s l : G) (h : s*y = l*s) : s * y^2 = l^2 * s := by
    rw [sq, sq, ← mul_assoc, h, mul_assoc, h, mul_assoc]
  have eq₁ : K 1 a = K 1 b := by
    have e : K (1*(y*x*y*x)) b = K 1 a := step _ _ (by
      rw [yb, xa]; apply sw; rw [← hxy]; simp only [mul_assoc])
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ax, ay, ax, ay] at e
    exact e.symm
  have eq₂ : K 1 c = K 1 b := by
    have e : K (1*(y*z)) b = K 1 c := step _ _ (by
      rw [yb, zc]; apply sw; rw [hyz, mul_assoc])
    rw [← mul_assoc, az, ay] at e
    exact e.symm
  exact (pal 1).kac (eq₁.trans eq₂.symm)

/-- A representation of the H path rules out a coloring of the group. -/
theorem noColorsDirect {a b c d : G} (h : PathH a b c d)
    (ρ : G →* RM) (e₁ : ρ a = liftM A) (e₂ : ρ b = liftM B)
    (e₃ : ρ c = liftM C) (e₄ : ρ d = liftM D) : ¬ Shadeable G := by
  have ma : ρ (a^2) = liftM twA := by
    rw [← powerA]
    simp only [map_pow, e₁]
  have sa : Scaled (liftM twA) :=
    liftScaled (n := 16) (by decide) scaleA
  have mb : ρ (b^2) = liftM twB := by
    rw [← powerB]
    simp only [map_pow, e₂]
  have sb : Scaled (liftM twB) :=
    liftScaled (n := 16) (by decide) scaleB
  have mc : ρ (c^2) = liftM twC := by
    rw [← powerC]
    simp only [map_pow, e₃]
  have sc : Scaled (liftM twC) :=
    liftScaled (n := 16) (by decide) scaleC
  have md : ρ (d^2) = liftM twD := by
    rw [← powerD]
    simp only [map_pow, e₄]
  have sd : Scaled (liftM twD) :=
    liftScaled (n := 16) (by decide) scaleD
  have mp : ρ ((a*b)^5) = liftM twP := by
    rw [← powerP]
    simp only [map_pow, map_mul, e₁, e₂]
  have sp : Scaled (liftM twP) :=
    liftScaled (n := 1024) (by decide) scaleP
  have mq : ρ ((b*c)^3) = liftM twQ := by
    rw [← powerQ]
    simp only [map_pow, map_mul, e₂, e₃]
  have sq : Scaled (liftM twQ) :=
    liftScaled (n := 64) (by decide) scaleQ
  have mr : ρ ((c*d)^3) = liftM twR := by
    rw [← powerR]
    simp only [map_pow, map_mul, e₃, e₄]
  have sr : Scaled (liftM twR) :=
    liftScaled (n := 64) (by decide) scaleR
  have mt : ρ ((a*b*c)^10) = liftM twT := by
    rw [← powerT]
    simp only [map_pow, map_mul, e₁, e₂, e₃]
  have st : Scaled (liftM twT) :=
    liftScaled (n := 1048576) (by decide) scaleT
  have mu : ρ ((b*c*d)^4) = liftM twU := by
    rw [← powerU]
    simp only [map_pow, map_mul, e₂, e₃, e₄]
  have su : Scaled (liftM twU) :=
    liftScaled (n := 256) (by decide) scaleU
  have ac : Commute a c := h.hac
  have ad : Commute a d := h.had
  have bd : Commute b d := h.hbd
  have atc := PathH.liftT h.atComm
  have btc := PathH.liftT h.btComm
  have ctc := PathH.liftT h.ctComm
  refine obstructionDirect (a := a^2) (b := b^2) (c := c^2) (d := d^2) (p := (a*b)^5)
    (q := (b*c)^3) (r := (c*d)^3) (t := (a*b*c)^10) (u := (b*c*d)^4) ?_ a b c rfl rfl rfl
    h.hab h.hbc (ac.pow_right 2) (ad.pow_right 2) atc (ac.symm.pow_right 2) ctc h.cuComm
  constructor
  · exact (ac.pow_pow 2 2)
  · exact (ad.pow_pow 2 2)
  · exact (h.apComm.pow_left 2)
  · exact ((ac.mul_right ad).pow_pow 2 3)
  · exact (atc.pow_left 2)
  · exact (bd.pow_pow 2 2)
  · exact (h.bpComm.pow_left 2)
  · exact (h.bqComm.pow_left 2)
  · exact (btc.pow_left 2)
  · exact (h.buComm.pow_left 2)
  · exact (h.cqComm.pow_left 2)
  · exact (h.crComm.pow_left 2)
  · exact (ctc.pow_left 2)
  · exact (h.cuComm.pow_left 2)
  · exact ((ad.symm.mul_right bd.symm).pow_pow 2 5)
  · exact (h.drComm.pow_left 2)
  · exact (h.duComm.pow_left 2)
  · exact ((atc.mul_left btc).pow_left 5)
  · exact ((btc.mul_left ctc).pow_left 3)
  · exact ((h.buComm.mul_left h.cuComm).pow_left 3)
  · exact ((h.cuComm.mul_left h.duComm).pow_left 3)
  · exact apartOfRep ρ ma mb sa sb lieAB
  · exact apartOfRep ρ ma mq sa sq lieAQ
  · exact apartOfRep ρ ma mu sa su lieAU
  · exact apartOfRep ρ mb mc sb sc lieBC
  · exact apartOfRep ρ mb mr sb sr lieBR
  · exact apartOfRep ρ mc md sc sd lieCD
  · exact apartOfRep ρ mc mp sc sp lieCP
  · exact apartOfRep ρ md mq sd sq lieDQ
  · exact apartOfRep ρ md mt sd st lieDT
  · exact apartOfRep ρ mp mq sp sq liePQ
  · exact apartOfRep ρ mp mr sp sr liePR
  · exact apartOfRep ρ mp mu sp su liePU
  · exact apartOfRep ρ mq mr sq sr lieQR
  · exact apartOfRep ρ mr mt sr st lieRT
  · exact apartOfRep ρ mt mu st su lieTU

end Kourovka21128

end

/-! ## Kourovka21128 -/

section

namespace Kourovka21128

/-- The alternating word of length k beginning with generator i. -/
def altWord (k : ℕ) (i j : Fin 4) : FreeGroup (Fin 4) :=
  (FreeGroup.of i * FreeGroup.of j) ^ (k / 2) * (FreeGroup.of i) ^ (k % 2)

def braidRelator (k : ℕ) (i j : Fin 4) : FreeGroup (Fin 4) :=
  altWord k i j * (altWord k j i)⁻¹

/-- Path 0–1–2–3 with successive labels p, q, r. The three nonedges
give the three commutation relations. -/
def pathRelators (p q r : ℕ) : Set (FreeGroup (Fin 4)) :=
  {braidRelator p 0 1, braidRelator q 1 2, braidRelator r 2 3,
   braidRelator 2 0 2, braidRelator 2 0 3, braidRelator 2 1 3}

/-- The Artin group of the path 0–1–2–3 with edge labels p, q, r: four generators,
one braid relation for each pair, of length the label (2 for a nonedge). -/
abbrev PathArtin (p q r : ℕ) := PresentedGroup (pathRelators p q r)

/-- Some finite-index subgroup of G is isomorphic to some finite-index subgroup of H.
The two indices are not related. -/
def AbstractlyCommensurable (G H : Type) [Group G] [Group H] : Prop :=
  ∃ (U : Subgroup G) (V : Subgroup H),
    U.FiniteIndex ∧ V.FiniteIndex ∧ Nonempty (U ≃* V)

open HMatrix

abbrev HRel := pathRelators 5 3 3

def hs (i : Fin 4) : PresentedGroup HRel := PresentedGroup.of i

theorem hPath : PathH (hs 0) (hs 1) (hs 2) (hs 3) := by
  have gen (n : ℕ) (i j : Fin 4) (h : braidRelator n i j ∈ HRel) :
      (hs i*hs j)^(n/2) * (hs i)^(n%2) = (hs j*hs i)^(n/2) * (hs j)^(n%2) := by
    have e := PresentedGroup.one_of_mem h
    simp only [braidRelator, altWord, map_mul, map_pow, map_inv, mul_inv_eq_one] at e
    exact e
  constructor
  · simpa only [show 5/2 = (2:ℕ) by decide, show 5%2 = (1:ℕ) by decide,
      sq, pow_one, mul_assoc] using gen 5 0 1 (by simp [HRel, pathRelators])
  · simpa only [show 3/2 = (1:ℕ) by decide, show 3%2 = (1:ℕ) by decide, pow_one]
      using gen 3 1 2 (by simp [HRel, pathRelators])
  · simpa only [show 3/2 = (1:ℕ) by decide, show 3%2 = (1:ℕ) by decide, pow_one]
      using gen 3 2 3 (by simp [HRel, pathRelators])
  · simpa using gen 2 0 2 (by simp [HRel, pathRelators])
  · simpa using gen 2 0 3 (by simp [HRel, pathRelators])
  · simpa using gen 2 1 3 (by simp [HRel, pathRelators])

noncomputable def hu : Fin 4 → RMˣ := ![U₁,U₂,U₃,U₄]

theorem hLiftRel (r : FreeGroup (Fin 4)) (hr : r ∈ HRel) : FreeGroup.lift hu r = 1 := by
  have gen (n : ℕ) (i j : Fin 4)
      (h : (hu i*hu j)^(n/2)*(hu i)^(n%2) = (hu j*hu i)^(n/2)*(hu j)^(n%2)) :
      FreeGroup.lift hu (braidRelator n i j) = 1 := by
    simp only [braidRelator, altWord, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
      mul_inv_eq_one, h]
  simp only [HRel, pathRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  have hh : PathH (hu 0) (hu 1) (hu 2) (hu 3) := unitPath
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · apply gen
    simpa only [show 5/2 = (2:ℕ) by decide, show 5%2 = (1:ℕ) by decide,
      sq, pow_one, mul_assoc] using hh.hab
  · apply gen
    simpa only [show 3/2 = (1:ℕ) by decide, show 3%2 = (1:ℕ) by decide, pow_one]
      using hh.hbc
  · apply gen
    simpa only [show 3/2 = (1:ℕ) by decide, show 3%2 = (1:ℕ) by decide, pow_one]
      using hh.hcd
  · apply gen; simpa using hh.hac
  · apply gen; simpa using hh.had
  · apply gen; simpa using hh.hbd

/-- The group A[H₄] itself has no such coloring. Its center plays no part. -/
theorem H4_not_shadeable : ¬ Shadeable (PresentedGroup HRel) := by
  let ρ := (Units.coeHom RM).comp (PresentedGroup.toGroup hLiftRel)
  have eval (i : Fin 4) : ρ (hs i) = (hu i).val := by
    change (PresentedGroup.toGroup hLiftRel (PresentedGroup.of i)).val = _
    rw [PresentedGroup.toGroup.of]
  exact noColorsDirect hPath ρ (eval 0) (eval 1) (eval 2) (eval 3)

open Kourovka21128.Dual

abbrev FRel := pathRelators 3 4 3

def fs (i : Fin 4) : PresentedGroup FRel := PresentedGroup.of i

theorem fPath : PathF (fs 0) (fs 1) (fs 2) (fs 3) := by
  have gen (n : ℕ) (i j : Fin 4) (h : braidRelator n i j ∈ FRel) :
      (fs i*fs j)^(n/2) * (fs i)^(n%2) = (fs j*fs i)^(n/2) * (fs j)^(n%2) := by
    have e := PresentedGroup.one_of_mem h
    simp only [braidRelator, altWord, map_mul, map_pow, map_inv, mul_inv_eq_one] at e
    exact e
  constructor
  · simpa only [show 3/2 = (1:ℕ) by decide, show 3%2 = (1:ℕ) by decide, pow_one]
      using gen 3 0 1 (by simp [FRel, pathRelators])
  · simpa only [show 4/2 = (2:ℕ) by decide, show 4%2 = (0:ℕ) by decide, pow_zero,
      mul_one, sq, mul_assoc] using gen 4 1 2 (by simp [FRel, pathRelators])
  · simpa only [show 3/2 = (1:ℕ) by decide, show 3%2 = (1:ℕ) by decide, pow_one]
      using gen 3 2 3 (by simp [FRel, pathRelators])
  · simpa using gen 2 0 2 (by simp [FRel, pathRelators])
  · simpa using gen 2 0 3 (by simp [FRel, pathRelators])
  · simpa using gen 2 1 3 (by simp [FRel, pathRelators])

theorem fLiftRel {G : Type} [Group G] (u : Fin 4 → G) (e : PathF (u 0) (u 1) (u 2) (u 3))
    (r : FreeGroup (Fin 4)) (hr : r ∈ FRel) : FreeGroup.lift u r = 1 := by
  have gen (n : ℕ) (i j : Fin 4)
      (h : (u i*u j)^(n/2)*(u i)^(n%2) = (u j*u i)^(n/2)*(u j)^(n%2)) :
      FreeGroup.lift u (braidRelator n i j) = 1 := by
    simp only [braidRelator, altWord, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
      mul_inv_eq_one, h]
  simp only [FRel, pathRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · apply gen
    simpa only [show 3/2 = (1:ℕ) by decide, show 3%2 = (1:ℕ) by decide, pow_one] using e.ab
  · apply gen
    simpa only [show 4/2 = (2:ℕ) by decide, show 4%2 = (0:ℕ) by decide, pow_zero,
      mul_one, sq, mul_assoc] using e.bc
  · apply gen
    simpa only [show 3/2 = (1:ℕ) by decide, show 3%2 = (1:ℕ) by decide, pow_one] using e.cd
  · apply gen; simpa using e.ac
  · apply gen; simpa using e.ad
  · apply gen; simpa using e.bd

theorem models {g : S → PresentedGroup FRel} (h : Splits g)
    (e₁ : g 1 = fs 0) (e₂ : g 2 = fs 1) (e₃ : g 3 = fs 2) (e₄ : g 4 = fs 3)
    {G : Type} [Group G] {l : S → G} (k : Splits l) :
    ∃ ρ : PresentedGroup FRel →* G, ∀ x, ρ (g x) = l x := by
  let u : Fin 4 → G := ![l 1,l 2,l 3,l 4]
  let ρ := PresentedGroup.toGroup (fLiftRel u k.path)
  have base (i : Fin 4) : ρ (fs i) = u i := PresentedGroup.toGroup.of _
  have eq : ρ ∘ g = l := (h.map ρ).code.unique k.code
    (by rw [Function.comp_apply,e₁,base]; rfl) (by rw [Function.comp_apply,e₂,base]; rfl)
    (by rw [Function.comp_apply,e₃,base]; rfl) (by rw [Function.comp_apply,e₄,base]; rfl)
  exact ⟨ρ,congrFun eq⟩

/-- The group A[F₄] itself has such a coloring. -/
theorem F4_shadeable : Shadeable (PresentedGroup FRel) := by
  obtain ⟨g,e₁,e₂,e₃,e₄,r⟩ := make_code (fs 0) (fs 1) (fs 2) (fs 3)
  have p : Proofs g := ⟨r,by rw [e₁,e₂,e₃,e₄]; exact fPath⟩
  obtain ⟨π,m⟩ := models p.splits e₁ e₂ e₃ e₄ factors
  obtain ⟨χ,l⟩ := models p.splits e₁ e₂ e₃ e₄ counted
  apply Dual.direct p.splits _ π m χ l
  apply top_unique
  have gen (i : Fin 4) : fs i ∈ Subgroup.closure (Set.range g) := by
    apply Subgroup.subset_closure
    fin_cases i
    · exact ⟨1,e₁⟩
    · exact ⟨2,e₂⟩
    · exact ⟨3,e₃⟩
    · exact ⟨4,e₄⟩
  exact fun x _ => PresentedGroup.generated_by FRel _ gen x

/-- Kourovka 21.128: the Artin groups A[F₄] (path labels 3, 4, 3) and A[H₄]
(path labels 5, 3, 3) are not commensurable. There are no hypotheses: a virtual
isomorphism would pull the coloring of A[F₄] back to A[H₄]. -/
theorem artin_F4_H4_not_commensurable :
    ¬ AbstractlyCommensurable (PathArtin 3 4 3) (PathArtin 5 3 3) := by
  rintro ⟨U, V, _, hV, ⟨e⟩⟩
  exact H4_not_shadeable (F4_shadeable.ofVirtualEmbedding V
    (U.subtype.comp e.symm.toMonoidHom) (Subtype.val_injective.comp e.symm.injective))

end Kourovka21128

end

end
