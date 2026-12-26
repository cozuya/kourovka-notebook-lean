module
public import Mathlib
@[expose] public section
noncomputable section

/-
Elementary root relations, expressed in an arbitrary target group. This lets us
prove injectivity statements about generated subgroups instead of introducing
another free presentation. Over a finite field of characteristic two the lifts
of scaled swaps are involutions. The reflection identity gives the power law
for the diagonal elements by a two-step induction. Cyclicity of the unit group
then gives the full diagonal multiplication law.
-/
namespace K745
open MulAut
open scoped commutatorElement
variable {G H : Type} [Group G] [Group H] {a b c d : G}

theorem cj (h : Commute a b) : conj a b = b := h.mul_inv_cancel

theorem cj_iff : conj a b = b ↔ Commute a b := by
  rw [conj_apply, mul_inv_eq_iff_eq_mul]; rfl

theorem cj_mul (x y z : G) : conj (x*y) z = conj x (conj y z) := by
  rw [map_mul]; rfl

theorem cj_comm (h : ⁅a,b⁆ = c) : conj a b = c*b := by
  rw [← h, commutatorElement_def, inv_mul_cancel_right, conj_apply]

theorem comm_cj (h : conj a b = c*b) : ⁅a,b⁆ = c := by
  rw [commutatorElement_def, ← conj_apply, h, mul_inv_cancel_right]

theorem cm_br (h : Commute a b) (k : Commute a c) : Commute a ⁅b,c⁆ := by
  rw [commutatorElement_def]; exact ((h.mul_right k).mul_right h.inv_right).mul_right k.inv_right

theorem br_mul (h : Commute a ⁅b,c⁆) : ⁅a*b,c⁆ = ⁅b,c⁆ * ⁅a,c⁆ := by
  rw [← cj h, conj_apply]; simp only [commutatorElement_def]; group

theorem mul_br (h : Commute b ⁅a,c⁆) : ⁅a,b*c⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  rw [← cj h, conj_apply]; simp only [commutatorElement_def]; group

theorem cm_cl {S : Set G} (h : ∀ x ∈ S, Commute a x) (hb : b ∈ Subgroup.closure S) : Commute a b := by
  induction hb using Subgroup.closure_induction with
  | mem _ hx => exact h _ hx
  | one => exact Commute.one_right _
  | mul _ _ _ _ hx hy => exact hx.mul_right hy
  | inv _ _ hx => exact hx.inv_right

theorem through {S : Set G} {L : Subgroup G} (f : G →* G)
    (h : ∀ x ∈ S, f x ∈ L) (hb : b ∈ Subgroup.closure S) : f b ∈ L :=
  show b ∈ L.comap f from ((Subgroup.closure_le _).mpr h : Subgroup.closure S ≤ L.comap f) hb

theorem insThrough {S : Set G} {L : Subgroup G} {x : G} (f : MulAut G)
    (h : ∀ y ∈ S, f y ∈ L) (hx : x ∈ Subgroup.closure S) : f x ∈ L :=
  through f.toMonoidHom h hx

variable {T J : Type} [Ring T]

structure ST (J T G : Type) [Ring T] [Group G] where
  x : J → J → T → G
  add : ∀ {i j}, i ≠ j → ∀ a b, x i j (a+b) = x i j a * x i j b
  cm : ∀ {i j k l}, i ≠ j → k ≠ l → j ≠ k → i ≠ l → ∀ a b, Commute (x i j a) (x k l b)
  br : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → ∀ a b, ⁅x i j a,x j k b⁆ = x i k (a*b)

namespace ST
variable (s : ST J T G) {i j k l : J}

theorem zero (ij : i ≠ j) : s.x i j 0 = 1 := by
  have h := s.add ij 0 0
  rw [zero_add] at h; exact (mul_left_cancel (show s.x i j 0 * s.x i j 0 = s.x i j 0 * 1 by rw [← h, mul_one]))

theorem neg (ij : i ≠ j) (a : T) : (s.x i j a)⁻¹ = s.x i j (-a) := by
  rw [inv_eq_iff_mul_eq_one, ← s.add ij, add_neg_cancel, s.zero ij]

def span (p : J → J → Prop) : Subgroup G :=
  Subgroup.closure {g | ∃ i j, i ≠ j ∧ p i j ∧ ∃ a, g = s.x i j a}

theorem inc {p : J → J → Prop} (ij : i ≠ j) (h : p i j) (a : T) : s.x i j a ∈ s.span p :=
  Subgroup.subset_closure ⟨i,j,ij,h,a,rfl⟩

theorem ind {p : J → J → Prop} {P : G → Prop} {g : G} (hg : g ∈ s.span p) (one : P 1)
    (step : ∀ {i j}, i ≠ j → p i j → ∀ a g, P g → P (s.x i j a * g)) : P g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left _ hx _ _ ih => obtain ⟨i,j,ij,h,a,rfl⟩ := hx; exact step ij h a _ ih
  | inv_mul_cancel _ hx _ _ ih =>
    obtain ⟨i,j,ij,h,a,rfl⟩ := hx; rw [s.neg ij]; exact step ij h _ _ ih

theorem go {p : J → J → Prop} {L : Subgroup G} {g : G} (f : MulAut G) (hg : g ∈ s.span p)
    (h : ∀ {i j}, i ≠ j → p i j → ∀ a, f (s.x i j a) ∈ L) : f g ∈ L := by
  refine insThrough f ?_ hg
  rintro _ ⟨i,j,ij,hp,a,rfl⟩; exact h ij hp a

theorem mono {p q : J → J → Prop} (h : ∀ {i j}, i ≠ j → p i j → q i j) : s.span p ≤ s.span q := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,j,ij,hp,a,rfl⟩; exact s.inc ij (h ij hp) a

variable {F : Type} [Field F] [CharP F 2] (r : ST J F G)

theorem invx (ij : i ≠ j) (a : F) : (r.x i j a)⁻¹ = r.x i j a := by
  rw [r.neg ij, CharTwo.neg_eq]

omit [CharP F 2] in
theorem act (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : F) :
    conj (r.x i j a) (r.x j k b) = r.x i k (a*b) * r.x j k b := cj_comm (r.br ij jk ik a b)

theorem act' (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : F) :
    conj (r.x j k b) (r.x i j a) = r.x i k (a*b) * r.x i j a := by
  apply cj_comm; rw [← commutatorElement_inv, r.br ij jk ik, r.invx ik]

def w (i j : J) (u : Fˣ) : G := r.x i j u * r.x j i ↑u⁻¹ * r.x i j u

theorem winv (ij : i ≠ j) (u : Fˣ) : (r.w i j u)⁻¹ = r.w i j u := by
  simp only [w, mul_inv_rev, r.invx ij, r.invx ij.symm, mul_assoc]

theorem wcan (ij : i ≠ j) (u : Fˣ) : r.w i j u * r.w i j u = 1 := by
  exact (inv_eq_iff_mul_eq_one.mp (r.winv ij u))

theorem wi (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u : Fˣ) (a : F) :
    conj (r.w i j u) (r.x i k a) = r.x j k (↑u⁻¹*a) := by
  rw [w, cj_mul, cj_mul, cj (r.cm ij ik ij.symm ik _ _), r.act ij.symm ik jk, map_mul,
    r.act ij jk ik, cj (r.cm ij ik ij.symm ik _ _), ← mul_assoc, Units.mul_inv, one_mul,
    mul_assoc (r.x _ _ _), ← (r.cm ik jk jk.symm ik _ _).eq, ← mul_assoc, ← r.add ik, CharTwo.add_self_eq_zero, r.zero ik, one_mul]

theorem wj (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u : Fˣ) (a : F) :
    conj (r.w i j u) (r.x j k a) = r.x i k (↑u*a) := by
  have h := r.wi ij ik jk u (↑u*a)
  rw [← mul_assoc, Units.inv_mul, one_mul] at h
  rw [← h, ← cj_mul, r.wcan ij, map_one, MulAut.one_apply]

theorem iw (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u : Fˣ) (a : F) :
    conj (r.w i j u) (r.x k i a) = r.x k j (a*↑u) := by
  rw [w,cj_mul,cj_mul,r.act' ik.symm ij jk.symm,map_mul,r.act' jk.symm ij.symm ik.symm,
    cj (r.cm ij.symm ik.symm ik ij.symm _ _), mul_assoc a, Units.mul_inv, mul_one,
    mul_assoc (r.x _ _ _), ← (r.cm ik.symm jk.symm ik jk.symm _ _).eq, ← mul_assoc, ← r.add ik.symm, CharTwo.add_self_eq_zero,
    r.zero ik.symm, one_mul, cj (r.cm ij jk.symm jk ij _ _)]

theorem jw (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u : Fˣ) (a : F) :
    conj (r.w i j u) (r.x k j a) = r.x k i (a*↑u⁻¹) := by
  have h := r.iw ij ik jk u (a*↑u⁻¹)
  rw [mul_assoc, Units.inv_mul, mul_one] at h
  rw [← h, ← cj_mul, r.wcan ij, map_one, MulAut.one_apply]

def Third (J : Type) := ∀ i j : J, ∃ k : J, i ≠ k ∧ j ≠ k

theorem wij (sp : Third J) (ij : i ≠ j) (u : Fˣ) (a : F) :
    conj (r.w i j u) (r.x i j a) = r.x j i (↑u⁻¹*a*↑u⁻¹) := by
  obtain ⟨k,ik,jk⟩ := sp i j
  have h := r.br ik jk.symm ij a 1
  rw [mul_one] at h
  rw [← h, map_commutatorElement, r.wi ij ik jk, r.jw ij ik jk, one_mul, r.br jk ik.symm ij.symm]

theorem wji (sp : Third J) (ij : i ≠ j) (u : Fˣ) (a : F) :
    conj (r.w i j u) (r.x j i a) = r.x i j (↑u*a*↑u) := by
  obtain ⟨k,ik,jk⟩ := sp i j
  have h := r.br jk ik.symm ij.symm a 1
  rw [mul_one] at h
  rw [← h, map_commutatorElement, r.wj ij ik jk, r.iw ij ik jk, one_mul, r.br ik jk.symm ij]

theorem wflip (sp : Third J) (ij : i ≠ j) (u : Fˣ) : r.w i j u = r.w j i u⁻¹ := by
  have h := r.wij sp ij u u
  rw [Units.inv_mul, one_mul, conj_apply, mul_inv_eq_iff_eq_mul, w, mul_assoc,
    mul_assoc, ← r.add ij, CharTwo.add_self_eq_zero, r.zero ij, mul_one] at h
  have e := congrArg (fun z => z * r.x i j u) h
  simp only [mul_assoc, ← r.add ij, CharTwo.add_self_eq_zero, r.zero ij, mul_one] at e
  simpa only [w,inv_inv,mul_assoc] using e

theorem reflect (sp : Third J) (ij : i ≠ j) (u v : Fˣ) :
    r.w i j u * r.w i j v * r.w i j u = r.w i j (u*v⁻¹*u) := by
  rw [← r.winv ij u, r.winv ij u]
  have h : conj (r.w i j u) (r.w i j v) = r.w i j (u*v⁻¹*u) := by
    rw [r.wflip sp ij v]
    conv => lhs; arg 2; unfold w
    conv => rhs; unfold w
    rw [map_mul, map_mul, inv_inv, r.wji sp ij, r.wij sp ij, mul_inv_rev, mul_inv_rev, inv_inv,
      Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc (↑u⁻¹ : F)]
  rwa [conj_apply, r.winv ij] at h

def diag (i j : J) (u : Fˣ) := r.w i j u * r.w i j 1

theorem diag_one (ij : i ≠ j) : r.diag i j 1 = 1 := r.wcan ij _

theorem diag_pow (sp : Third J) (ij : i ≠ j) (u : Fˣ) (n : ℕ) :
    r.diag i j (u^n) = r.diag i j u ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero,pow_zero,r.diag_one ij]
  | one => simp
  | more n hn hp =>
    have e : u^(n+2) = u^(n+1)*(u^n)⁻¹*u^(n+1) := by rw [pow_succ, pow_succ]; group
    have d (a : Fˣ) : r.w i j a = r.diag i j a * r.w i j 1 := by
      rw [diag,mul_assoc,r.wcan ij,mul_one]
    rw [e, diag, ← r.reflect sp ij, d (u^(n+1)), d (u^n), hn, hp]
    have k : r.w i j 1 * r.diag i j u * r.w i j 1 = (r.diag i j u)⁻¹ := by
      rw [diag,mul_inv_rev,r.winv ij,r.winv ij,mul_assoc,mul_assoc,r.wcan ij,mul_one]
    have kn : r.w i j 1 * r.diag i j u ^ n * r.w i j 1 = (r.diag i j u ^ n)⁻¹ := by
      rw [← inv_pow, ← k]
      simpa only [conj_apply,r.winv ij] using map_pow (conj (r.w i j 1)) (r.diag i j u) n
    rw [mul_assoc _ (r.w i j 1) (_ * _), ← mul_assoc (r.w i j 1), kn,
      mul_assoc _ (_ * _) (r.w i j 1),mul_assoc _ (r.w i j 1),r.wcan ij,mul_one]
    group

theorem diag_mul [Finite F] (sp : Third J) (ij : i ≠ j) (u v : Fˣ) :
    r.diag i j u * r.diag i j v = r.diag i j (u*v) := by
  obtain ⟨a,h⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (h u)
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (h v)
  rw [← pow_add, r.diag_pow sp ij, r.diag_pow sp ij, r.diag_pow sp ij, pow_add]

open Equiv

theorem sw [DecidableEq J] (sp : Third J) (ij : i ≠ j) (kl : k ≠ l) (u : Fˣ) (a : F) :
    ∃ b, conj (r.w i j u) (r.x k l a) = r.x (swap i j k) (swap i j l) b := by
  by_cases ki : k = i
  · subst k; rw [swap_apply_left]
    by_cases lj : l = j
    · subst l; rw [swap_apply_right]; exact ⟨_,r.wij sp ij u a⟩
    rw [swap_apply_of_ne_of_ne kl.symm lj]; exact ⟨_,r.wi ij kl (Ne.symm lj) u a⟩
  by_cases kj : k = j
  · subst k; rw [swap_apply_right]
    by_cases li : l = i
    · subst l; rw [swap_apply_left]; exact ⟨_,r.wji sp ij u a⟩
    rw [swap_apply_of_ne_of_ne li kl.symm]; exact ⟨_,r.wj ij (Ne.symm li) kl u a⟩
  rw [swap_apply_of_ne_of_ne ki kj]
  by_cases li : l = i
  · subst l; rw [swap_apply_left]; exact ⟨_,r.iw ij (Ne.symm ki) (Ne.symm kj) u a⟩
  by_cases lj : l = j
  · subst l; rw [swap_apply_right]; exact ⟨_,r.jw ij (Ne.symm ki) (Ne.symm kj) u a⟩
  rw [swap_apply_of_ne_of_ne li lj]
  exact ⟨a,cj (((r.cm ij kl (Ne.symm kj) (Ne.symm li) _ _).mul_left
    (r.cm ij.symm kl (Ne.symm ki) (Ne.symm lj) _ _)).mul_left (r.cm ij kl (Ne.symm kj) (Ne.symm li) _ _))⟩

theorem dact (sp : Third J) (ij : i ≠ j) (kl : k ≠ l) (u : Fˣ) (a : F) :
    ∃ b, conj (r.diag i j u) (r.x k l a) = r.x k l b := by
  classical
  obtain ⟨b,h⟩ := r.sw sp ij kl 1 a
  obtain ⟨c,e⟩ := r.sw sp ij ((swap i j).injective.ne kl) u b
  refine ⟨c,?_⟩; rw [diag,cj_mul,h,e]; simp
