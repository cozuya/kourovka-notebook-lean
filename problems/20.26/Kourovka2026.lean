module
public import Mathlib

/-
Kourovka Notebook 20.26: for every a > 0 there is a finite p-group G with |Aut(G)| < φ(|G|)^a.
So no such constant exists, for finite groups or for finite nilpotent groups. The main theorem has
no hypotheses; everything is proved here from Mathlib.

The Lie ring L is the one of the run: three copies of an algebra A with a cross-product bracket
and a central part W. In place of the Lazard correspondence, G is an explicit group: the
quaternions over the ring N = A ⊕ W, with coefficients in ℤ/p^(i+1), carry an involution, and G is
the group of unitary quaternions that are 1 modulo p. Its skew elements mod p form L, with twice
its bracket. The group is filtered by the powers of p: each layer is a copy of L mod p, p-th powers
move one layer up, and commutators give the bracket. An automorphism of G is counted layer by layer
(section Layers): the first and the last layer cost at most p^(N²) each. Every middle layer gives a
derivation of L mod p, and the record map of the run determines it (section Rigidity). That
reproduces the bound the run derived from the Lazard correspondence.
-/

@[expose] public section

open scoped commutatorElement

universe u

namespace K26

theorem fiber_bound {U V : Type} [Finite U] [Finite V] (f : U → V) (m : ℕ)
    (h : ∀ v : V, Nonempty {x // f x = v} → Nat.card {x // f x = v} ≤ m) :
    Nat.card U ≤ Nat.card V * m := by
  classical
  let := Fintype.ofFinite V
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ ≤ ∑ _v : V, m := by
      refine Finset.sum_le_sum fun v _ => ?_
      cases isEmpty_or_nonempty {x // f x = v} with
      | inl hi => simp
      | inr he => exact h v he
    _ = _ := by simp [Nat.card_eq_fintype_card]

section Coeff

abbrev Pairs (n : ℕ) := Σ i : Fin n, Fin i.val

theorem card_pairs (n : ℕ) : Fintype.card (Pairs n) = n.choose 2 := by
  rw [Fintype.card_sigma, Nat.choose_two_right, ← Finset.sum_range_id]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => i) n

variable {n : ℕ}

def lo (i : Pairs n) : Fin n := ⟨i.2.val, lt_trans i.2.isLt i.1.isLt⟩

theorem lo_lt (i : Pairs n) : lo i < i.1 := i.2.isLt

theorem pair_eq {i j : Pairs n} (h : i.1 = j.1) (h' : lo i = lo j) : i = j := by
  rcases i with ⟨k, a⟩
  rcases j with ⟨l, b⟩
  change k = l at h
  subst l
  exact congrArg (Sigma.mk k) (Fin.ext (congrArg (@Fin.val n) h'))

/-- The four slots are the scalar, vector and two product coordinates.
Use `mix` for multiplication: the vector basis has squares (1,k) in
those last two slots, with k starting at zero. -/
abbrev A (n : ℕ) (R : Type) := R × (Fin n → R) × R × R
abbrev W (n : ℕ) (R : Type) := Pairs n → R

variable {R : Type} [CommRing R]

def base : A n R := (1, 0, 0, 0)
def vec (k : Fin n) : A n R := (0, Pi.single k 1, 0, 0)

def form (d : Fin n → R) (x y : Fin n → R) : R := ∑ k, d k * x k * y k

def mix (a b : A n R) : A n R :=
  (a.1 * b.1,
   fun k => a.1 * b.2.1 k + b.1 * a.2.1 k,
   a.1 * b.2.2.1 + b.1 * a.2.2.1 + form 1 a.2.1 b.2.1,
   a.1 * b.2.2.2 + b.1 * a.2.2.2 + form (fun k => (k.val : R)) a.2.1 b.2.1)

def wedge (a b : A n R) : W n R := fun i =>
  a.2.1 i.1 * b.2.1 (lo i) - a.2.1 (lo i) * b.2.1 i.1

theorem form_comm (d x y : Fin n → R) : form d x y = form d y x := by
  unfold form
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem form_lin (d x y z : Fin n → R) (r s : R) :
    form d (fun k => r * x k + s * y k) z = r * form d x z + s * form d y z := by
  simp only [form, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem form_add (d x y z : Fin n → R) : form d (x + y) z = form d x z + form d y z := by
  simp only [form, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mix_comm (a b : A n R) : mix a b = mix b a := by
  simp only [mix, form_comm, mul_comm, add_comm]

theorem mix_assoc (a b c : A n R) : mix (mix a b) c = mix a (mix b c) := by
  apply Prod.ext
  · exact mul_assoc _ _ _
  refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_)
  · simp only [mix]; ring
  all_goals
    simp only [mix, form_lin]
    conv_rhs => rw [form_comm _ a.2.1, form_lin]
    simp only [form_comm]
    ring

theorem mix_left_comm (a b c : A n R) : mix a (mix b c) = mix b (mix a c) := by
  rw [← mix_assoc, mix_comm a b, mix_assoc]

theorem mix_add (a b c : A n R) : mix (a + b) c = mix a c + mix b c := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_))
  all_goals simp only [mix, Prod.fst_add, Prod.snd_add, Pi.add_apply, form_add]; ring

@[simp] theorem mix_zero (a : A n R) : mix 0 a = 0 := by simp [mix, form]; rfl
@[simp] theorem mix_zero' (a : A n R) : mix a 0 = 0 := by rw [mix_comm, mix_zero]
@[simp] theorem mix_base (a : A n R) : mix base a = a := by simp [mix, form, base]
@[simp] theorem mix_base' (a : A n R) : mix a base = a := by rw [mix_comm, mix_base]

theorem mix_sub (a b c : A n R) : mix (a - b) c = mix a c - mix b c := by
  rw [eq_sub_iff_add_eq, ← mix_add, sub_add_cancel]

theorem wedge_swap (a b : A n R) : wedge a b = -wedge b a := by
  funext i
  simp only [wedge, Pi.neg_apply]
  ring

theorem wedge_add (a b c : A n R) : wedge (a + b) c = wedge a c + wedge b c := by
  funext i
  simp only [wedge, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

theorem wedge_sub (a b c : A n R) : wedge (a - b) c = wedge a c - wedge b c := by
  rw [eq_sub_iff_add_eq, ← wedge_add, sub_add_cancel]

@[simp] theorem wedge_self (a : A n R) : wedge a a = 0 := by
  funext i
  simp [wedge, mul_comm]
@[simp] theorem wedge_zero (a : A n R) : wedge 0 a = 0 := by funext i; simp [wedge]
@[simp] theorem wedge_zero' (a : A n R) : wedge a 0 = 0 := by simp [wedge_swap a 0]
@[simp] theorem wedge_base (a : A n R) : wedge base a = 0 := by funext i; simp [wedge, base]
@[simp] theorem wedge_base' (a : A n R) : wedge a base = 0 := by simp [wedge_swap a base]

theorem cocycle (a b c : A n R) :
    wedge (mix a b) c + wedge (mix b c) a + wedge (mix c a) b = 0 := by
  funext i
  simp only [wedge, mix, Pi.add_apply, Pi.zero_apply]
  ring

end Coeff

section Cross

abbrev L (n : ℕ) (R : Type) := A n R × A n R × A n R × W n R

variable {n : ℕ} {R : Type} [CommRing R]

/-- Use the three-dimensional cross product in place of a matrix bracket.
For each pair of vector indices the central term is the antisymmetrized
dot product of the two triples at those indices. -/
def br (x y : L n R) : L n R :=
  (mix x.2.1 y.2.2.1 - mix x.2.2.1 y.2.1,
   mix x.2.2.1 y.1 - mix x.1 y.2.2.1,
   mix x.1 y.2.1 - mix x.2.1 y.1,
   wedge x.1 y.1 + wedge x.2.1 y.2.1 + wedge x.2.2.1 y.2.2.1)

theorem br_add (x y z : L n R) : br (x + y) z = br x z + br y z := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [br, Prod.fst_add, Prod.snd_add, mix_add, wedge_add]; abel

theorem br_self (x : L n R) : br x x = 0 := by
  simp [br, mix_comm]

theorem br_swap (x y : L n R) : br x y = -br y x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [br, Prod.fst_neg, Prod.snd_neg, mix_comm]
  · abel
  · abel
  · abel
  rw [wedge_swap x.1, wedge_swap x.2.1, wedge_swap x.2.2.1]
  abel

theorem br_add' (x y z : L n R) : br x (y + z) = br x y + br x z := by
  rw [br_swap, br_add, br_swap y, br_swap z, neg_add, neg_neg, neg_neg]

theorem br_neg (x y : L n R) : br (-x) y = -br x y := by
  rw [eq_neg_iff_add_eq_zero, ← br_add, neg_add_cancel]
  simp [br]

theorem center_jacobi (x y z : L n R) :
    (br (br x y) z).2.2.2 + (br (br y z) x).2.2.2 + (br (br z x) y).2.2.2 = 0 := by
  let t (a b c : A n R) := wedge (mix a b) c + wedge (mix b c) a + wedge (mix c a) b
  have ht (a b c : A n R) : t a b c = 0 := cocycle a b c
  calc
    _ = t x.1 y.2.1 z.2.2.1 + t x.2.1 y.2.2.1 z.1 + t x.2.2.1 y.1 z.2.1 -
        t x.1 y.2.2.1 z.2.1 - t x.2.1 y.1 z.2.2.1 - t x.2.2.1 y.2.1 z.1 := by
      simp only [br, t, wedge_sub]
      abel
    _ = 0 := by simp only [ht, add_zero, sub_zero]

theorem cyclic (x y z : L n R) :
    br (br x y) z + br (br y z) x + br (br z x) y = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (center_jacobi x y z)))
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, br, mix_sub]
    simp only [mix_comm, mix_left_comm]
    abel

theorem br_leibniz (x y z : L n R) : br x (br y z) = br (br x y) z + br y (br x z) := by
  have h := cyclic x y z
  rw [br_swap (br y z), br_swap z x, br_neg, br_swap (br x z)] at h
  rw [neg_neg] at h
  apply sub_eq_zero.mp
  rw [← neg_eq_zero]
  convert h using 1
  abel

abbrev rawLie (n : ℕ) (R : Type) [CommRing R] : LieRing (L n R) where
  bracket := br
  add_lie := br_add
  lie_add := br_add'
  lie_self := br_self
  leibniz_lie := br_leibniz

end Cross

section Generators

variable {n : ℕ} {R : Type} [CommRing R]

theorem form_single (d y : Fin n → R) (k : Fin n) :
    form d (Pi.single k 1) y = d k * y k := by
  simp [form, Pi.single_apply]

theorem mix_vec (k : Fin n) (a : A n R) :
    (mix (vec k) a).2.2 = (a.2.1 k, (k.val : R) * a.2.1 k) := by
  simp [mix, vec, form_single]

theorem vec_sq (k : Fin n) :
    mix (vec k) (vec k) = (0, 0, 1, (k.val : R)) := by
  simp [mix, vec, form_single]
  rfl

theorem vec_orth {k l : Fin n} (h : k ≠ l) :
    mix (vec k) (vec l) = (0 : A n R) := by
  simp [mix, vec, form_single, Pi.single_eq_of_ne h]
  rfl

theorem wedge_vec (i : Pairs n) :
    wedge (vec i.1) (vec (lo i)) = Pi.single i (1 : R) := by
  funext j
  have h : ¬ (lo j = i.1 ∧ j.1 = lo i) := by
    rintro ⟨a, b⟩
    have h' := lo_lt j
    rw [a, b] at h'
    exact (lo_lt i).not_ge h'.le
  by_cases e : j = i
  · subst j
    simp [wedge, vec, (lo_lt i).ne]
  have h' : ¬ (j.1 = i.1 ∧ lo j = lo i) := fun q => e (pair_eq q.1 q.2)
  simp only [wedge, vec, Pi.single_apply, ite_eq_right e]
  split_ifs <;> solve | simp | tauto

variable {m : ℕ} {B : Type} [AddCommGroup B] [Module (ZMod m) B]

theorem genPi {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod m) →+ B) (h : ∀ i, f (Pi.single i 1) = 0) (v : ι → ZMod m) :
    f v = 0 := by
  have hv : (∑ i, v i • (Pi.single i 1 : ι → ZMod m)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hv, map_sum]
  simp only [ZMod.map_smul, h, smul_zero, Finset.sum_const_zero]

theorem genA (hn : 3 ≤ n) (f : A n (ZMod m) →+ B)
    (h1 : f base = 0) (hv : ∀ k, f (vec k) = 0)
    (hs : ∀ k, f (mix (vec k) (vec k)) = 0) (a : A n (ZMod m)) : f a = 0 := by
  let u : A n (ZMod m) := (0, 0, 1, 0)
  let w : A n (ZMod m) := (0, 0, 0, 1)
  have hu : f u = 0 := by
    simpa [vec_sq, u] using hs ⟨0, by omega⟩
  have hw : f w = 0 := by
    have hw' : f (u + w) = 0 := by
      simpa [vec_sq, u, w] using hs ⟨1, by omega⟩
    simpa [hu] using hw'
  let v : (Fin n → ZMod m) →+ A n (ZMod m) :=
    AddMonoidHom.mk' (fun y => (0, y, 0, 0)) (by intros; simp)
  have h : f (v a.2.1) = 0 := genPi (f.comp v) hv a.2.1
  have ha : a = a.1 • base + v a.2.1 + a.2.2.1 • u + a.2.2.2 • w := by
    simp [v, u, w, base]
  rw [ha]
  simp only [map_add, ZMod.map_smul, h1, hu, hw, h, smul_zero, add_zero]

theorem sep_nat {p d : ℕ} (hp : p.Prime) (hd : 0 < d) {i j : ℕ} (hl : i < j) (hj : j < p) :
    IsUnit ((j : ZMod (p ^ d)) - i) := by
  rw [← Nat.cast_sub hl.le, ZMod.isUnit_natCast_iff_not_dvd_pow hp hd]
  exact fun h => (Nat.le_of_dvd (Nat.sub_pos_of_lt hl) h).not_gt (by omega)

theorem sep {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hn : n < p)
    {k l : Fin n} (h : k ≠ l) : IsUnit ((l.val : ZMod (p ^ d)) - k.val) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact sep_nat hp hd h' (lt_trans l.isLt hn)
  · simpa using (sep_nat hp hd (show l.val < k.val from h') (lt_trans k.isLt hn)).neg

/-- Infinitesimal rigidity of the off-diagonal entries from the two forms. -/
theorem off_diag {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hn : n < p)
    {k l : Fin n} (h : k ≠ l) (a b : A n (ZMod (p ^ d)))
    (he : mix a (vec l) + mix (vec k) b = 0) : a.2.1 l = 0 := by
  rw [mix_comm a] at he
  have e := congrArg (fun x : A n (ZMod (p ^ d)) => x.2.2) he
  simp only [Prod.snd_add, Prod.snd_zero, mix_vec, Prod.mk_add_mk] at e
  have e1 : a.2.1 l + b.2.1 k = 0 := congrArg Prod.fst e
  have e2 : (l.val : ZMod (p ^ d)) * a.2.1 l + k.val * b.2.1 k = 0 := congrArg Prod.snd e
  apply (sep hp hd hn h).mul_right_eq_zero.mp
  linear_combination e2 - (k.val : ZMod (p ^ d)) * e1

end Generators

section Rigidity

variable {n : ℕ} {R : Type} [CommRing R]

def X (a : A n R) : L n R := (a, 0, 0, 0)
def Y (a : A n R) : L n R := (0, a, 0, 0)
def Z (a : A n R) : L n R := (0, 0, a, 0)
def T (w : W n R) : L n R := (0, 0, 0, w)

@[simp] theorem X_zero : X (0 : A n R) = 0 := by simp [X]
@[simp] theorem Y_zero : Y (0 : A n R) = 0 := by simp [Y]
@[simp] theorem Z_zero : Z (0 : A n R) = 0 := by simp [Z]
@[simp] theorem T_zero : T (0 : W n R) = 0 := by simp [T]
@[simp] theorem br_zero (x : L n R) : br 0 x = 0 := by simp [br]
@[simp] theorem br_zero' (x : L n R) : br x 0 = 0 := by simp [br]
@[simp] theorem br_T (w : W n R) (x : L n R) : br (T w) x = 0 := by simp [br, T]
@[simp] theorem br_T' (w : W n R) (x : L n R) : br x (T w) = 0 := by simp [br, T]

theorem brXY (a b : A n R) : br (X a) (Y b) = Z (mix a b) := by simp [br, X, Y, Z]
theorem brYZ (a b : A n R) : br (Y a) (Z b) = X (mix a b) := by simp [br, X, Y, Z]
theorem brZX (a b : A n R) : br (Z a) (X b) = Y (mix a b) := by simp [br, X, Y, Z]
theorem brXX (a b : A n R) : br (X a) (X b) = T (wedge a b) := by simp [br, X, T]

def Der (D : L n R →+ L n R) : Prop :=
  ∀ x y, D (br x y) = br (D x) y + br x (D y)

abbrev DataSpace (n : ℕ) (R : Type) :=
  A n R × A n R × A n R × A n R × A n R × (Fin n → R × R × R × R)

/-- Five A-components at the first two axes, and four entries per vector. -/
def recordMap : (L n R →+ L n R) →+ DataSpace n R where
  toFun f :=
    ((f (X base)).1, (f (X base)).2.1, (f (X base)).2.2.1,
     (f (Y base)).2.1, (f (Y base)).2.2.1,
     fun k => let a := (f (X (vec k))).1
              (a.1, a.2.1 k, a.2.2))
  map_zero' := rfl
  map_add' _ _ := rfl

variable {D : L n R →+ L n R}

theorem axes (h : Der D) (e : recordMap D = 0) :
    D (X base) = 0 ∧ D (Y base) = 0 ∧ D (Z base) = 0 := by
  let w := (D (X base)).2.2.2
  let a := (D (Y base)).1
  let u := (D (Y base)).2.2.2
  have hx : D (X base) = T w := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact congrArg (fun d => d.1) e
    · exact congrArg (fun d => d.2.1) e
    · exact congrArg (fun d => d.2.2.1) e
  have hy : D (Y base) = X a + T u := by
    simp only [X, T, Prod.mk_add_mk, zero_add, add_zero]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact congrArg (fun d => d.2.2.2.1) e
    · exact congrArg (fun d => d.2.2.2.2.1) e
  have hz : D (Z base) = 0 := by
    simpa [brXY, hx, hy, br_add', brXX] using h (X base) (Y base)
  have hy' : D (Y base) = 0 := by
    simpa [brZX, hz, hx] using h (Z base) (X base)
  have hx0 : D (X base) = 0 := by
    simpa [brYZ, hy', hz] using h (Y base) (Z base)
  exact ⟨hx0, hy', hz⟩

/-- Once D vanishes on the axes with coefficient 1, it commutes with
their adjoint actions. Thus the three copies of A have the same action,
with no central error. -/
theorem axes_action (h : Der D) (e : recordMap D = 0) (a : A n R) :
    D (X a) = X (D (X a)).1 ∧ D (Y a) = Y (D (X a)).1 ∧ D (Z a) = Z (D (X a)).1 := by
  obtain ⟨hx, hy, hz⟩ := axes h e
  have q : br (X base) (D (X a)) = 0 := by
    simpa [brXX, hx] using (h (X base) (X a)).symm
  have q1 : (D (X a)).2.1 = 0 := by
    simpa [br, X] using congrArg (fun t => t.2.2.1) q
  have q2 : (D (X a)).2.2.1 = 0 := by
    simpa [br, X] using congrArg (fun t => t.2.1) q
  have ya : D (Y a) = Y (D (X a)).1 := by
    have q' := h (Z base) (X a)
    rw [brZX, mix_base, hz, br_zero, zero_add] at q'
    rw [q']
    simp only [br, Z, Y, mix_zero, mix_base, q1, sub_zero, wedge_zero, wedge_base, add_zero]
  have za : D (Z a) = Z (D (X a)).1 := by
    have q' := h (X a) (Y base)
    rw [brXY, mix_base', hy, br_zero', add_zero] at q'
    rw [q']
    simp only [br, Z, Y, mix_zero', mix_base', q2, sub_zero, wedge_zero', wedge_base', add_zero]
  refine ⟨?_, ya, za⟩
  simpa [brYZ, ya, hz] using h (Y a) (Z base)

variable {p d : ℕ}

/-- The record includes each diagonal entry. For distinct k and l,
differentiate the zero bracket of X(vec k) with Y(vec l); the two
product coordinates then determine both off-diagonal entries. -/
theorem vectors {F : L n (ZMod (p ^ d)) →+ L n (ZMod (p ^ d))}
    (hp : p.Prime) (hd : 0 < d) (hn : n < p) (h : Der F) (e : recordMap F = 0) (k : Fin n) :
    F (X (vec k)) = 0 := by
  let t := fun i : Fin n => (F (X (vec i))).1
  have hdata : ((t k).1, (t k).2.1 k, (t k).2.2) = (0 : ZMod (p ^ d) × ZMod (p ^ d) × ZMod (p ^ d) × ZMod (p ^ d)) :=
    congrArg (fun x => x.2.2.2.2.2 k) e
  have hk : t k = 0 := by
    refine Prod.ext (congrArg (fun x => x.1) hdata) (Prod.ext ?_ (congrArg (fun x => x.2.2) hdata))
    funext l
    by_cases he : k = l
    · subst l
      exact congrArg (fun x => x.2.1) hdata
    apply off_diag hp hd hn he (t k) (t l)
    have q := h (X (vec k)) (Y (vec l))
    rw [brXY, vec_orth he, Z_zero, map_zero, (axes_action h e _).1,
      (axes_action h e _).2.1, brXY, brXY] at q
    exact congrArg (fun x => x.2.2.1) q.symm
  rw [(axes_action h e _).1]
  exact (congrArg X hk).trans X_zero

theorem detects (hp : p.Prime) (hd : 0 < d) (hn : n < p) (h3 : 3 ≤ n)
    (F : L n (ZMod (p ^ d)) →+ L n (ZMod (p ^ d))) (h : Der F) (e : recordMap F = 0) :
    F = 0 := by
  have fx := vectors hp hd hn h e
  have fy (k : Fin n) : F (Y (vec k)) = 0 := by
    rw [(axes_action h e _).2.1, fx, Prod.fst_zero, Y_zero]
  have fs (k : Fin n) : F (X (mix (vec k) (vec k))) = 0 := by
    rw [(axes_action h e _).1]
    have q : F (Z (mix (vec k) (vec k))) = 0 := by
      simpa [fx, fy, brXY] using h (X (vec k)) (Y (vec k))
    rw [(axes_action h e _).2.2] at q
    exact (congrArg X (congrArg (fun x => x.2.2.1) q)).trans X_zero
  have hX (a : A n (ZMod (p ^ d))) : F (X a) = 0 := by
    let i : A n (ZMod (p ^ d)) →+ L n (ZMod (p ^ d)) :=
      AddMonoidHom.mk' X (by intros; simp [X])
    exact genA h3 (F.comp i) (axes h e).1 fx fs a
  -- Every coordinate of W is itself a bracket of two such generators.
  have hT (w : W n (ZMod (p ^ d))) : F (T w) = 0 := by
    let i : W n (ZMod (p ^ d)) →+ L n (ZMod (p ^ d)) :=
      AddMonoidHom.mk' T (by intros; simp [T])
    apply genPi (F.comp i) _ w
    intro j
    change F (T (Pi.single j 1)) = 0
    rw [← wedge_vec, ← brXX, h, hX, hX, br_zero, br_zero', add_zero]
  ext1 x
  have hx : x = X x.1 + Y x.2.1 + Z x.2.2.1 + T x.2.2.2 := by simp [X, Y, Z, T]
  change F x = 0
  rw [hx, map_add, map_add, map_add, (axes_action h e _).2.1, (axes_action h e _).2.2]
  simp only [hX, hT, Prod.fst_zero, Y_zero, Z_zero, add_zero]

end Rigidity

section Digits

variable {p j N : ℕ}

theorem digit_zmod [NeZero p] (x : ZMod (p ^ (j + 1))) (hx : p • x = 0) :
    ∃ i : Fin p, x = p ^ j • (i.val : ZMod (p ^ (j + 1))) := by
  have h : p ^ (j + 1) ∣ p * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hx
  conv at h => lhs; rw [pow_succ']
  obtain ⟨i, hi⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos p) h
  have hi' : p ^ j * i < p ^ j * p := by rw [← hi, ← pow_succ]; exact x.val_lt
  refine ⟨⟨i, Nat.lt_of_mul_lt_mul_left hi'⟩, ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul]
  exact (ZMod.natCast_zmod_val x).symm.trans (congrArg Nat.cast hi)

variable {B : Type} [AddCommGroup B] [Module (ZMod (p ^ (j + 1))) B]

theorem killed (p j : ℕ) {M : Type} [AddCommGroup M] [Module (ZMod (p ^ (j + 1))) M]
    (x : M) : p ^ (j + 1) • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ (j + 1))), ZMod.natCast_self, zero_smul]

noncomputable def expand (b : Module.Basis (Fin N) (ZMod (p ^ (j + 1))) B) (v : Fin N → Fin p) : B :=
  b.equivFun.symm (fun k => ((v k).val : ZMod (p ^ (j + 1))))

theorem digit [NeZero p] (b : Module.Basis (Fin N) (ZMod (p ^ (j + 1))) B)
    (x : B) (hx : p • x = 0) : ∃ v, x = p ^ j • expand b v := by
  have h (k : Fin N) : p • b.equivFun x k = 0 := by
    have he := congrArg b.equivFun hx
    rw [map_nsmul, map_zero] at he
    exact congrFun he k
  choose v hv using fun k => digit_zmod (b.equivFun x k) (h k)
  refine ⟨v, b.equivFun.injective ?_⟩
  rw [map_nsmul, expand, LinearEquiv.apply_symm_apply]
  exact funext hv

abbrev Last (p : ℕ) (B : Type) [AddCommGroup B] := {D : B →+ B // p • D = 0}

theorem card_last [NeZero p] (b : Module.Basis (Fin N) (ZMod (p ^ (j + 1))) B) :
    Nat.card (Last p B) ≤ p ^ (N ^ 2) := by
  have h (D : Last p B) (k : Fin N) : ∃ v, D.val (b k) = p ^ j • expand b v :=
    digit b _ (DFunLike.congr_fun D.property (b k))
  choose v hv using h
  have inj : Function.Injective v := by
    intro D E he
    apply Subtype.ext
    apply AddMonoidHom.toZModLinearMap_injective (p ^ (j + 1))
    apply b.ext
    intro k
    change D.val (b k) = E.val (b k)
    rw [hv, hv, he]
  refine (Nat.card_le_card_of_injective v inj).trans_eq ?_
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_mul, sq]

theorem card_basis (b : Module.Basis (Fin N) (ZMod (p ^ (j + 1))) B) :
    Nat.card B = p ^ ((j + 1) * N) := by
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]

end Digits

section Data

def width (n : ℕ) : ℕ := 3 * (n + 3) + n.choose 2

theorem rank_L (n : ℕ) (R : Type) [CommRing R] [Nontrivial R] :
    Module.finrank R (L n R) = width n := by
  simp only [L, A, W, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin, card_pairs, width]
  omega

noncomputable def coordinates (n m : ℕ) [Fact (1 < m)] :
    Module.Basis (Fin (width n)) (ZMod m) (L n (ZMod m)) :=
  (Module.finBasis (ZMod m) (L n (ZMod m))).reindex (finCongr (rank_L n (ZMod m)))

theorem card_data (n m : ℕ) : Nat.card (DataSpace n (ZMod m)) = m ^ (9 * n + 15) := by
  simp only [DataSpace, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  ring

end Data

theorem fiber_eq {U V : Type} [Finite U] [Finite V] (f : U → V) (m : ℕ)
    (h : ∀ v : V, Nat.card {x // f x = v} = m) : Nat.card U = Nat.card V * m := by
  classical
  let := Fintype.ofFinite V
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp [h, Nat.card_eq_fintype_card]

/- The congruence subgroup of a unitary group and the count of its automorphisms.

S is a ring with involution in which p^(i+1) = 0, and Q is its reduction mod p. The group consists
of the unitary elements of S that reduce to 1. An element 1 + p^k x of it has the class of x mod p
in degree k; x is then skew mod p, and V is the group of skew elements of Q. Products add classes,
p-th powers move a class one degree up, commutators give the commutator of Q. So an automorphism
that is trivial mod p^(r+1) gives a map V → V in degree r + 1, and for 1 ≤ r ≤ i - 2 this map is a
derivation. -/
structure Frame (p i : ℕ) (S Q V : Type) [Ring S] [StarRing S] [Ring Q] [StarRing Q]
    [AddCommGroup V] where
  red : S →+* Q
  red_star : ∀ x, red (star x) = star (red x)
  divide : ∀ x, red x = 0 → ∃ y, x = (p : ℤ) • y
  torsion : ∀ k ≤ i, ∀ x : S, (p : ℤ) ^ k • x = 0 → red x = 0
  top : ∀ x : S, (p : ℤ) ^ (i + 1) • x = 0
  bottom : ∀ x : Q, (p : ℤ) • x = 0
  odd : Odd p
  emb : V →+ Q
  emb_inj : Function.Injective emb
  br : V → V → V
  emb_br : ∀ v w, emb (br v w) = emb v * emb w - emb w * emb v
  skew : ∀ q, star q = -q → ∃ v, emb v = q
  lift : ∀ v, ∃ x : S, star x = -x ∧ red x = emb v

namespace Frame

variable {p i : ℕ} {S Q V : Type} [Ring S] [StarRing S] [Ring Q] [StarRing Q] [AddCommGroup V]
variable (F : Frame p i S Q V)

abbrev grp : Subgroup ↥(unitary S) := (F.red.toMonoidHom.comp (unitary S).subtype).ker

def val : F.grp →* S := (unitary S).subtype.comp F.grp.subtype

theorem val_inj : Function.Injective F.val := fun _ _ h => Subtype.ext (Subtype.ext h)

theorem val_red (g : F.grp) : F.red (F.val g) = 1 := g.2

theorem star_val (g : F.grp) : star (F.val g) * F.val g = 1 := g.1.2.1

theorem val_inv (g : F.grp) : F.val g * F.val g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem red_smul (k : ℕ) (x : S) : F.red ((p : ℤ) ^ (k + 1) • x) = 0 := by
  rw [pow_succ', mul_smul, map_zsmul, F.bottom]

theorem red_smul' (x : S) : F.red ((p : ℤ) • x) = 0 := by
  rw [map_zsmul, F.bottom]

/-- a and b agree mod p^m, and the class of the difference in degree m is v. -/
def Dif (m : ℕ) (a b : S) (v : V) : Prop := ∃ x, a = b + (p : ℤ) ^ m • x ∧ F.red x = F.emb v

variable {F}

theorem Dif.uniq {m : ℕ} (hm : m ≤ i) {a b : S} {v w : V} (h : F.Dif m a b v)
    (h' : F.Dif m a b w) : v = w := by
  obtain ⟨x, hx, ex⟩ := h
  obtain ⟨y, hy, ey⟩ := h'
  have h1 : (p : ℤ) ^ m • (x - y) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact add_left_cancel (hx.symm.trans hy)
  have h2 := F.torsion m hm _ h1
  rw [map_sub, ex, ey, sub_eq_zero] at h2
  exact F.emb_inj h2

theorem Dif.same {m : ℕ} {a a' b : S} {v : V} (h : F.Dif m a b v) (h' : F.Dif m a' b v) :
    ∃ x, a = a' + (p : ℤ) ^ (m + 1) • x := by
  obtain ⟨x, rfl, ex⟩ := h
  obtain ⟨y, rfl, ey⟩ := h'
  obtain ⟨z, hz⟩ := F.divide (x - y) (by rw [map_sub, ex, ey, sub_self])
  refine ⟨z, ?_⟩
  rw [pow_succ, mul_smul, ← hz, smul_sub]
  abel

theorem Dif.zero {m : ℕ} {a b x : S} (h : a = b + (p : ℤ) ^ (m + 1) • x) : F.Dif m a b 0 :=
  ⟨(p : ℤ) • x, by rw [h, pow_succ, mul_smul], by rw [F.red_smul', map_zero]⟩

theorem Dif.mul {m : ℕ} (hm : 1 ≤ m) {a b a' b' : S} {v w : V} (hb : F.red b = 1)
    (hb' : F.red b' = 1) (h : F.Dif m a b v) (h' : F.Dif m a' b' w) :
    F.Dif m (a * a') (b * b') (v + w) := by
  obtain ⟨x, rfl, ex⟩ := h
  obtain ⟨y, rfl, ey⟩ := h'
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨x * b' + b * y + (p : ℤ) ^ (k + 1) • (x * y), ?_, ?_⟩
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  · rw [map_add, map_add, map_mul, map_mul, F.red_smul, hb, hb', ex, ey, map_add, mul_one, one_mul,
      add_zero]

variable (F) in
theorem class_exists {m : ℕ} (hm : 1 ≤ m) (hi : m ≤ i) (g h : F.grp) {x : S}
    (e : F.val g = F.val h + (p : ℤ) ^ m • x) : ∃ v, F.Dif m (F.val g) (F.val h) v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 := F.star_val g
  have h3 : (p : ℤ) ^ (k + 1) • (star (F.val h) * x + star x * F.val h +
      (p : ℤ) ^ (k + 1) • (star x * x)) = 0 := by
    have h2 : (star (F.val h) + (p : ℤ) ^ (k + 1) • star x) * (F.val h + (p : ℤ) ^ (k + 1) • x) =
        star (F.val h) * F.val h + (p : ℤ) ^ (k + 1) • (star (F.val h) * x + star x * F.val h +
          (p : ℤ) ^ (k + 1) • (star x * x)) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    rw [e, star_add, star_zsmul, h2, F.star_val h] at h1
    exact add_eq_left.mp h1
  have h4 := F.torsion _ hi _ h3
  rw [map_add, map_add, map_mul, map_mul, F.red_smul, F.red_star, F.red_star, F.val_red, star_one,
    one_mul, mul_one, add_zero] at h4
  obtain ⟨v, hv⟩ := F.skew _ (eq_neg_of_add_eq_zero_right h4)
  exact ⟨v, x, e, hv.symm⟩

variable (F) in
theorem near_one (g : F.grp) : ∃ x, F.val g = 1 + (p : ℤ) ^ 1 • x := by
  obtain ⟨x, hx⟩ := F.divide (F.val g - 1) (by rw [map_sub, F.val_red, map_one, sub_self])
  exact ⟨x, by rw [pow_one, ← hx, add_sub_cancel]⟩

variable (F) in
theorem first (hi : 1 ≤ i) (g : F.grp) : ∃ v, F.Dif 1 (F.val g) 1 v := by
  obtain ⟨x, hx⟩ := F.near_one g
  have h := F.class_exists le_rfl hi g 1 (x := x) (by rw [map_one]; exact hx)
  rwa [map_one] at h

variable (F) in
/-- Every class is attained in every degree: take the Cayley transform of a skew element. -/
theorem attained {k : ℕ} (hk : 1 ≤ k) (v : V) : ∃ g : F.grp, F.Dif k (F.val g) 1 v := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  obtain ⟨x, hx, ex⟩ := F.lift v
  obtain ⟨t, ht⟩ := F.odd.pow (n := i + 1)
  have hc : (2 : ℤ) * (t + 1) = (p : ℤ) ^ (i + 1) + 1 := by
    have : ((p ^ (i + 1) : ℕ) : ℤ) = ((2 * t + 1 : ℕ) : ℤ) := congrArg _ ht
    push_cast at this
    rw [this]
    ring_nf
  let c : ℤ := t + 1
  let y : S := ((p : ℤ) ^ (l + 1) * c) • x
  have hy : star y = -y := by
    change star (((p : ℤ) ^ (l + 1) * c) • x) = _
    rw [star_zsmul, hx, smul_neg]
  have hyr : F.red y = 0 := by
    change F.red (((p : ℤ) ^ (l + 1) * c) • x) = 0
    rw [mul_smul, F.red_smul]
  have hnil : IsNilpotent y := by
    refine ⟨i + 1, ?_⟩
    change (((p : ℤ) ^ (l + 1) * c) • x) ^ (i + 1) = 0
    rw [smul_pow, show ((p : ℤ) ^ (l + 1) * c) ^ (i + 1) =
      (p : ℤ) ^ (i + 1) * ((p : ℤ) ^ l * c) ^ (i + 1) by ring_nf, mul_smul, F.top]
  obtain ⟨u, hu⟩ := hnil.isUnit_one_sub
  have hu' : ((star u : Sˣ) : S) = 1 + y := by
    rw [Units.coe_star, hu, star_sub, star_one, hy, sub_neg_eq_add]
  have hcomm : u * star u = star u * u := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hu, hu']
    noncomm_ring
  let g : Sˣ := star u * u⁻¹
  have hg1 : star g * g = 1 := by
    change star (star u * u⁻¹) * (star u * u⁻¹) = 1
    rw [star_mul, star_star, star_inv, mul_assoc, ← mul_assoc u, hcomm]
    group
  have hg2 : g * star g = 1 := mul_eq_one_comm.mp hg1
  have hval : (g : S) = 1 + (p : ℤ) ^ (l + 1) • (x * ((u⁻¹ : Sˣ) : S)) := by
    have h1 : ((star u : Sˣ) : S) = u + (p : ℤ) ^ (l + 1) • x := by
      rw [hu, hu']
      have h2 : (2 : ℤ) • y = (p : ℤ) ^ (l + 1) • x := by
        change (2 : ℤ) • (((p : ℤ) ^ (l + 1) * c) • x) = _
        rw [smul_smul, show (2 : ℤ) * ((p : ℤ) ^ (l + 1) * c) =
          (p : ℤ) ^ (i + 1) * (p : ℤ) ^ (l + 1) + (p : ℤ) ^ (l + 1) by
            rw [mul_left_comm, hc]; ring_nf, add_smul, mul_smul, F.top, zero_add]
      rw [← h2]
      module
    change ((star u * u⁻¹ : Sˣ) : S) = _
    rw [Units.val_mul, h1, add_mul, Units.mul_inv, smul_mul_assoc]
  have hinv : F.red ((u⁻¹ : Sˣ) : S) = 1 := by
    have h1 : F.red (u : S) = 1 := by rw [hu, map_sub, map_one, hyr, sub_zero]
    have h2 : F.red ((u : S) * ((u⁻¹ : Sˣ) : S)) = 1 := by rw [Units.mul_inv, map_one]
    rwa [map_mul, h1, one_mul] at h2
  have hred : F.red (g : S) = 1 := by rw [hval, map_add, map_one, F.red_smul, add_zero]
  refine ⟨⟨⟨(g : S), ?_, ?_⟩, hred⟩, x * ((u⁻¹ : Sˣ) : S), hval, by rw [map_mul, ex, hinv, mul_one]⟩
  · rw [← Units.coe_star, ← Units.val_mul, hg1, Units.val_one]
  · rw [← Units.coe_star, ← Units.val_mul, hg2, Units.val_one]

omit [StarRing S] in
/-- Powers of two elements that agree mod p^(k+1), up to two more digits. -/
theorem pow_near {A x y : S} (hA : A = 1 + (p : ℤ) • x) (k t : ℕ) :
    ∃ z z', A ^ t = 1 + ((t : ℤ) * p) • x + (p : ℤ) ^ 2 • z' ∧
      (A + (p : ℤ) ^ (k + 1) • y) ^ t = A ^ t + (p : ℤ) ^ (k + 1) • ((t : ℤ) • y +
        ((p : ℤ) * (t.choose 2 : ℕ)) • (x * y + y * x + (p : ℤ) ^ k • (y * y)) +
        (p : ℤ) ^ 2 • z) := by
  induction t with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨z, z', h1, h2⟩ := ih
    have hc : (((t + 1).choose 2 : ℕ) : ℤ) = t.choose 2 + t := by
      rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right]
      push_cast
      ring_nf
    have key (u : S) : u * A = u + (p : ℤ) • (u * x) := by
      rw [hA, mul_add, mul_one, mul_smul_comm]
    have key' : A ^ t * y = y + ((t : ℤ) * p) • (x * y) + (p : ℤ) ^ 2 • (z' * y) := by
      rw [h1]
      simp only [add_mul, smul_mul_assoc, one_mul]
    let w := x * y + y * x + (p : ℤ) ^ k • (y * y)
    refine ⟨z' * y + z + (t.choose 2 : ℤ) • (w * x) + (p : ℤ) • (z * x) +
      ((p : ℤ) ^ k * t.choose 2) • (w * y) + (p : ℤ) ^ (k + 1) • (z * y),
      (t : ℤ) • (x * x) + z' + (p : ℤ) • (z' * x), ?_, ?_⟩
    · rw [pow_succ, key, h1]
      simp only [add_mul, smul_mul_assoc, one_mul]
      push_cast
      module
    · rw [pow_succ, h2, pow_succ A, mul_add, mul_smul_comm, add_mul _ _ y, key', hc]
      simp only [key, add_mul, smul_mul_assoc, w]
      push_cast
      module

theorem Dif.pow {m : ℕ} (hm : 1 ≤ m) {a b : S} {v : V} (hb : F.red b = 1) (h : F.Dif m a b v) :
    F.Dif (m + 1) (a ^ p) (b ^ p) v := by
  obtain ⟨y, rfl, ey⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨x, hx⟩ := F.divide (b - 1) (by rw [map_sub, hb, map_one, sub_self])
  obtain ⟨z, _, _, h2⟩ := pow_near (y := y) (show b = 1 + (p : ℤ) • x by rw [← hx, add_sub_cancel]) k p
  obtain ⟨t, ht⟩ := F.odd
  have hc : ((p.choose 2 : ℕ) : ℤ) = p * t := by
    have : p.choose 2 = p * t := by
      rw [Nat.choose_two_right, show p - 1 = 2 * t by omega, mul_left_comm]
      exact Nat.mul_div_cancel_left _ two_pos
    rw [this]
    push_cast
    ring_nf
  refine ⟨y + (p : ℤ) • ((t : ℤ) • (x * y + y * x + (p : ℤ) ^ k • (y * y)) + z), ?_, ?_⟩
  · rw [h2, hc]
    module
  · rw [map_add, F.red_smul', add_zero, ey]

variable (F) in
/-- An element of the group that is 1 mod p² is a p-th power in the group. -/
theorem root (g : F.grp) (hg : ∃ x, F.val g = 1 + (p : ℤ) ^ 2 • x) : ∃ h : F.grp, h ^ p = g := by
  have key : ∀ m : ℕ, ∃ h : F.grp, ∃ x, F.val g = F.val (h ^ p) + (p : ℤ) ^ (m + 2) • x := by
    intro m
    induction m with
    | zero =>
      obtain ⟨x, hx⟩ := hg
      exact ⟨1, x, by rw [one_pow, map_one]; exact hx⟩
    | succ m ih =>
      obtain ⟨h, x, hx⟩ := ih
      by_cases hm : m + 2 ≤ i
      · obtain ⟨v, hv⟩ := F.class_exists (by omega) hm g (h ^ p) hx
        obtain ⟨u, hu⟩ := F.attained (show 1 ≤ m + 1 by omega) v
        have h1 : F.Dif (m + 1) (F.val (u * h)) (F.val h) v := by
          have := hu.mul (by omega) (map_one _) (F.val_red h)
            (Dif.zero (m := m + 1) (a := F.val h) (x := 0) (by rw [smul_zero, add_zero]))
          rwa [← map_mul, one_mul, add_zero] at this
        have h2 := h1.pow (by omega) (F.val_red h)
        rw [← map_pow, ← map_pow] at h2
        exact ⟨u * h, hv.same h2⟩
      · refine ⟨h, 0, ?_⟩
        rw [hx, show m + 2 = (i + 1) + (m + 1 - i) by omega, pow_add, mul_smul, F.top, smul_zero]
  obtain ⟨h, x, hx⟩ := key i
  refine ⟨h, (F.val_inj ?_).symm⟩
  rw [hx, show i + 2 = (i + 1) + 1 by omega, pow_add, mul_smul, F.top, add_zero]

theorem comm_mul (g h : F.grp) : F.val ⁅g, h⁆ * (F.val h * F.val g) = F.val g * F.val h := by
  rw [← map_mul, ← map_mul, ← map_mul, commutatorElement_def]
  congr 1
  group

theorem comm_class {g h : F.grp} {v w : V} (hg : F.Dif 1 (F.val g) 1 v)
    (hh : F.Dif 1 (F.val h) 1 w) : F.Dif 2 (F.val ⁅g, h⁆) 1 (F.br v w) := by
  obtain ⟨x, hx, ex⟩ := hg
  obtain ⟨y, hy, ey⟩ := hh
  refine ⟨(x * y - y * x) * F.val (h * g)⁻¹, ?_, ?_⟩
  · have h1 : F.val g * F.val h = F.val h * F.val g + (p : ℤ) ^ 2 • (x * y - y * x) := by
      rw [hx, hy]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    have h2 := comm_mul g h
    rw [h1, ← map_mul] at h2
    have h3 := congrArg (· * F.val (h * g)⁻¹) h2
    simpa only [mul_assoc, F.val_inv, mul_one, add_mul, smul_mul_assoc] using h3
  · rw [map_mul, F.val_red, mul_one, map_sub, map_mul, map_mul, ex, ey, F.emb_br]

theorem comm_dif {m : ℕ} (hm : 1 ≤ m) {g h g₁ h₁ : F.grp} {v w v' w' : V}
    (hg : F.Dif 1 (F.val g) 1 v) (hh : F.Dif 1 (F.val h) 1 w)
    (hg₁ : F.Dif (m + 1) (F.val g₁) (F.val g) v') (hh₁ : F.Dif (m + 1) (F.val h₁) (F.val h) w') :
    F.Dif (m + 2) (F.val ⁅g₁, h₁⁆) (F.val ⁅g, h⁆) (F.br v' w + F.br v w') := by
  obtain ⟨q, hq, _⟩ := comm_class hg hh
  obtain ⟨a, ha, ea⟩ := hg
  obtain ⟨b, hb, eb⟩ := hh
  obtain ⟨x, hx, ex⟩ := hg₁
  obtain ⟨y, hy, ey⟩ := hh₁
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  let e := F.val h * x + y * F.val g + (p : ℤ) ^ (l + 2) • (y * x)
  let z := (x * b - b * x) + (a * y - y * a) + (p : ℤ) • ((p : ℤ) ^ l • (x * y - y * x) - q * e)
  have h0 := comm_mul g h
  have h1 : F.val g₁ * F.val h₁ =
      F.val ⁅g, h⁆ * (F.val h₁ * F.val g₁) + (p : ℤ) ^ (l + 1 + 2) • z := by
    have e1 : F.val h₁ * F.val g₁ = F.val h * F.val g + (p : ℤ) ^ (l + 2) • e := by
      rw [hx, hy]
      simp only [e, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    have e2 : F.val g₁ * F.val h₁ = F.val g * F.val h + (p : ℤ) ^ (l + 2) • (F.val g * y +
        x * F.val h + (p : ℤ) ^ (l + 2) • (x * y)) := by
      rw [hx, hy]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    have e3 : F.val ⁅g, h⁆ * e = e + (p : ℤ) ^ 2 • (q * e) := by
      rw [hq, add_mul, one_mul, smul_mul_assoc]
    rw [e1, e2, mul_add, h0, mul_smul_comm, e3]
    simp only [z]
    generalize q * e = r
    simp only [e, ha, hb, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  refine ⟨z * F.val (h₁ * g₁)⁻¹, ?_, ?_⟩
  · have h2 := comm_mul g₁ h₁
    rw [h1, ← map_mul] at h2
    have h3 := congrArg (· * F.val (h₁ * g₁)⁻¹) h2
    simpa only [mul_assoc, F.val_inv, mul_one, add_mul, smul_mul_assoc] using h3
  · rw [map_mul, F.val_red, mul_one]
    simp only [z, map_add, F.red_smul', map_sub, map_mul, ea, eb, ex, ey, F.emb_br, add_zero]

variable (F) in
/-- Automorphisms that are trivial mod p^(r+1). -/
def Tight (r : ℕ) (f : MulAut F.grp) : Prop :=
  ∀ g, ∃ x, F.val (f g) = F.val g + (p : ℤ) ^ (r + 1) • x

variable (F) in
def Leib (D : V →+ V) : Prop := ∀ v w, D (F.br v w) = F.br (D v) w + F.br v (D w)

theorem Tight.action {r : ℕ} (hr : r + 1 ≤ i) {f : MulAut F.grp} (hf : F.Tight r f) :
    ∃ D : V →+ V,
      (∀ g v, F.Dif 1 (F.val g) 1 v → F.Dif (r + 1) (F.val (f g)) (F.val g) (D v)) ∧
      (1 ≤ r → r + 2 ≤ i → F.Leib D) := by
  have step : ∀ h v, F.Dif (r + 1) (F.val (f h)) (F.val h) v →
      F.Dif (r + 2) (F.val (f (h ^ p))) (F.val (h ^ p)) v := by
    intro h v hv
    rw [map_pow, map_pow, map_pow]
    exact hv.pow (by omega) (F.val_red h)
  have key0 : ∀ u, (∃ x, F.val u = 1 + (p : ℤ) ^ 2 • x) →
      F.Dif (r + 1) (F.val (f u)) (F.val u) 0 := by
    intro u hu
    obtain ⟨h, rfl⟩ := F.root u hu
    obtain ⟨x, hx⟩ := hf h
    obtain ⟨v, hv⟩ := F.class_exists (by omega) hr _ _ hx
    obtain ⟨y, hy, _⟩ := step h v hv
    exact Dif.zero hy
  choose s hs using F.attained (k := 1) le_rfl
  have hd : ∀ v, ∃ w, F.Dif (r + 1) (F.val (f (s v))) (F.val (s v)) w := by
    intro v
    obtain ⟨x, hx⟩ := hf (s v)
    exact F.class_exists (by omega) hr _ _ hx
  choose d hd using hd
  have spec : ∀ g v, F.Dif 1 (F.val g) 1 v → F.Dif (r + 1) (F.val (f g)) (F.val g) (d v) := by
    intro g v hg
    obtain ⟨x, hx⟩ := hg.same (hs v)
    have hu : F.val ((s v)⁻¹ * g) = 1 + (p : ℤ) ^ 2 • (F.val (s v)⁻¹ * x) := by
      rw [map_mul, hx, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]
    have h1 := (hd v).mul (by omega) (F.val_red _) (F.val_red _) (key0 _ ⟨_, hu⟩)
    rwa [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left, add_zero] at h1
  have add : ∀ v w, d (v + w) = d v + d w := by
    intro v w
    have h1 := (hs v).mul le_rfl (map_one _) (map_one _) (hs w)
    rw [mul_one, ← map_mul] at h1
    have h2 := (hd v).mul (by omega) (F.val_red _) (F.val_red _) (hd w)
    rw [← map_mul, ← map_mul, ← map_mul] at h2
    exact (spec _ _ h1).uniq hr h2
  refine ⟨AddMonoidHom.mk' d add, spec, fun hr1 hr2 v w => ?_⟩
  have h1 := comm_class (hs v) (hs w)
  obtain ⟨h, hh⟩ := F.root ⁅s v, s w⁆ (by obtain ⟨x, hx, _⟩ := h1; exact ⟨x, hx⟩)
  obtain ⟨v', hv'⟩ := F.first (by omega) h
  have h2 := hv'.pow le_rfl (map_one _)
  rw [one_pow, ← map_pow, hh] at h2
  have h3 : v' = F.br v w := h2.uniq (by omega) h1
  have h4 := step h _ (spec h v' hv')
  rw [hh, h3, map_commutatorElement] at h4
  exact h4.uniq hr2 (comm_dif hr1 (hs v) (hs w) (hd v) (hd w))

theorem Tight.next (hi : 1 ≤ i) {r : ℕ} {f f' : MulAut F.grp} {D : V →+ V}
    (h : ∀ g v, F.Dif 1 (F.val g) 1 v → F.Dif (r + 1) (F.val (f g)) (F.val g) (D v))
    (h' : ∀ g v, F.Dif 1 (F.val g) 1 v → F.Dif (r + 1) (F.val (f' g)) (F.val g) (D v)) :
    F.Tight (r + 1) (f * f'⁻¹) := by
  intro g
  obtain ⟨v, hv⟩ := F.first hi (f'⁻¹ g)
  have h1 := (h _ v hv).same (h' _ v hv)
  rwa [MulAut.apply_inv_self] at h1

section Count

variable (F) [Finite S]

theorem count_step (hi : 1 ≤ i) {r : ℕ} (hr : r + 1 ≤ i) {C : Type} [Finite C] (c : (V →+ V) → C)
    (hc : ∀ D D' : V →+ V, (1 ≤ r → r + 2 ≤ i → F.Leib D) → (1 ≤ r → r + 2 ≤ i → F.Leib D') →
      c D = c D' → D = D') :
    Nat.card {f // F.Tight r f} ≤ Nat.card C * Nat.card {f // F.Tight (r + 1) f} := by
  have : Finite (MulAut F.grp) := Finite.of_injective (fun f : MulAut F.grp => (f : F.grp → F.grp))
    DFunLike.coe_injective
  choose D hD hL using fun f : {f // F.Tight r f} => f.2.action hr
  apply fiber_bound (fun f => c (D f))
  intro y h
  obtain ⟨f₀, hf₀⟩ := h
  refine Nat.card_le_card_of_injective (fun f => ⟨f.1.1 * f₀.1⁻¹, ?_⟩) ?_
  · have he : D f.1 = D f₀ := hc _ _ (hL _) (hL _) (f.2.trans hf₀.symm)
    exact Tight.next hi (hD f.1) (by rw [he]; exact hD f₀)
  · intro f f' e
    exact Subtype.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val e)))

theorem count_aut [Finite V] (hi : 2 ≤ i) {C : Type} [AddCommGroup C] [Finite C]
    (c : (V →+ V) →+ C) (hc : ∀ D, F.Leib D → c D = 0 → D = 0)
    (hsub : ∀ D D', F.Leib D → F.Leib D' → F.Leib (D - D')) :
    Nat.card (MulAut F.grp) ≤
      Nat.card (V →+ V) * (Nat.card C ^ (i - 2) * Nat.card (V →+ V)) := by
  have : Finite (V →+ V) := Finite.of_injective (fun f : V →+ V => (f : V → V))
    DFunLike.coe_injective
  let T (r : ℕ) := Nat.card {f // F.Tight r f}
  have h0 : Nat.card (MulAut F.grp) = T 0 := by
    refine Nat.card_congr (Equiv.subtypeUnivEquiv fun f g => ?_).symm
    obtain ⟨x, hx⟩ := F.near_one (f g)
    obtain ⟨y, hy⟩ := F.near_one g
    exact ⟨x - y, by rw [hx, hy]; module⟩
  have h1 : T 0 ≤ Nat.card (V →+ V) * T 1 :=
    F.count_step (by omega) (by omega) id fun _ _ _ _ h => h
  have hlast : T (i - 1) ≤ Nat.card (V →+ V) := by
    have h2 : T (i - 1) ≤ Nat.card (V →+ V) * T (i - 1 + 1) :=
      F.count_step (by omega) (by omega) id fun _ _ _ _ h => h
    have h3 : T (i - 1 + 1) ≤ 1 := by
      have : Subsingleton {f // F.Tight (i - 1 + 1) f} := by
        have htriv : ∀ f : {f // F.Tight (i - 1 + 1) f}, f.1 = 1 := by
          intro f
          refine MulEquiv.ext fun g => F.val_inj ?_
          obtain ⟨x, hx⟩ := f.2 g
          rw [hx, show i - 1 + 1 + 1 = i + 1 by omega, F.top, add_zero]
          rfl
        exact ⟨fun f f' => Subtype.ext ((htriv f).trans (htriv f').symm)⟩
      exact Finite.card_le_one_iff_subsingleton.mpr this
    exact h2.trans ((Nat.mul_le_mul_left _ h3).trans (mul_one _).le)
  have hmid : ∀ s, s ≤ i - 2 → T 1 ≤ Nat.card C ^ s * T (1 + s) := by
    intro s
    induction s with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ s ih =>
      intro hs
      have h2 : T (1 + s) ≤ Nat.card C * T (1 + s + 1) := by
        refine F.count_step (by omega) (by omega) c fun D D' hD hD' e => ?_
        have h3 := hc (D - D') (hsub _ _ (hD (by omega) (by omega)) (hD' (by omega) (by omega)))
          (by rw [map_sub, e, sub_self])
        exact sub_eq_zero.mp h3
      calc T 1 ≤ Nat.card C ^ s * T (1 + s) := ih (by omega)
        _ ≤ Nat.card C ^ s * (Nat.card C * T (1 + s + 1)) := Nat.mul_le_mul_left _ h2
        _ = _ := by rw [pow_succ, mul_assoc]; rfl
  have h2 := hmid (i - 2) le_rfl
  rw [show 1 + (i - 2) = i - 1 by omega] at h2
  rw [h0]
  exact h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ hlast)))

theorem card_grp [Finite V] (_hi : 1 ≤ i) : Nat.card F.grp = Nat.card V ^ i := by
  let U (k : ℕ) := {g : F.grp // ∃ x, F.val g = 1 + (p : ℤ) ^ k • x}
  have h0 : Nat.card F.grp = Nat.card (U 1) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun g => F.near_one g).symm
  have hstep : ∀ k, 1 ≤ k → k ≤ i → Nat.card (U k) = Nat.card V * Nat.card (U (k + 1)) := by
    intro k hk hki
    have h1 : ∀ g : U k, ∃ v, F.Dif k (F.val g.1) 1 v := by
      rintro ⟨g, x, hx⟩
      have h := F.class_exists hk hki g 1 (x := x) (by rw [map_one]; exact hx)
      rwa [map_one] at h
    choose c hc using h1
    apply fiber_eq c
    intro v
    obtain ⟨g₀, h₀⟩ := F.attained hk v
    refine Nat.card_congr
      { toFun := fun g => ⟨g₀⁻¹ * g.1.1, ?_⟩
        invFun := fun u => ⟨⟨g₀ * u.1, ?_⟩, ?_⟩
        left_inv := fun g => Subtype.ext (Subtype.ext (mul_inv_cancel_left _ _))
        right_inv := fun u => Subtype.ext (inv_mul_cancel_left _ _) }
    · obtain ⟨x, hx⟩ := (g.2 ▸ hc g.1).same h₀
      refine ⟨F.val g₀⁻¹ * x, ?_⟩
      rw [map_mul, hx, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]
    · obtain ⟨x, hx, _⟩ := h₀
      obtain ⟨y, hy⟩ := u.2
      refine ⟨x + (p : ℤ) • y + (p : ℤ) ^ (k + 1) • (x * y), ?_⟩
      rw [map_mul, hx, hy]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    · have h1 : F.Dif k (F.val u.1) 1 0 := by
        obtain ⟨y, hy⟩ := u.2
        exact Dif.zero hy
      have h2 := h₀.mul hk (map_one _) (map_one _) h1
      rw [mul_one, add_zero, ← map_mul] at h2
      exact (hc _).uniq hki h2
  have hlast : Nat.card (U (i + 1)) = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨1, 0, by simp⟩⟩⟩
    obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    rw [F.top, add_zero] at hx hy
    exact Subtype.ext (F.val_inj (hx.trans hy.symm))
  have key : ∀ s, s ≤ i → Nat.card (U (i + 1 - s)) = Nat.card V ^ s := by
    intro s
    induction s with
    | zero => intro _; rw [Nat.sub_zero, hlast, pow_zero]
    | succ s ih =>
      intro hs
      rw [hstep _ (by omega) (by omega), show i + 1 - (s + 1) + 1 = i + 1 - s by omega,
        ih (by omega), pow_succ']
  have h := key i le_rfl
  rw [show i + 1 - i = 1 by omega] at h
  rw [h0, h]

end Count

end Frame

/- The ring of the model. N is A ⊕ W with the product (a, w)(b, z) = (ab, a₀z + b₀w - a ∧ b), an
associative ring that is not commutative, and Qt K is the ring of quaternions over a ring K. The
involution of N changes the sign of W. The skew elements of Qt N are w + xi + yj + zk with w in W and
x, y, z in A, and their commutator is twice the bracket `br`. -/
section Model

variable {n : ℕ} {R : Type} [CommRing R]

def N (n : ℕ) (R : Type) : Type := A n R × W n R

instance : AddCommGroup (N n R) := inferInstanceAs (AddCommGroup (A n R × W n R))

instance : Mul (N n R) := ⟨fun x y =>
  (mix x.1 y.1, fun k => x.1.1 * y.2 k + y.1.1 * x.2 k - wedge x.1 y.1 k)⟩

instance : One (N n R) := ⟨(base, 0)⟩

/-- An element of N from its two parts. -/
def N.mk (a : A n R) (w : W n R) : N n R := (a, w)

omit [CommRing R] in
@[simp] theorem N.mk_fst (a : A n R) (w : W n R) : (N.mk a w).1 = a := rfl
omit [CommRing R] in
@[simp] theorem N.mk_snd (a : A n R) (w : W n R) : (N.mk a w).2 = w := rfl

omit [CommRing R] in
theorem N.ext {x y : N n R} (h : x.1 = y.1) (h' : x.2 = y.2) : x = y := Prod.ext h h'

theorem N.mul_fst (x y : N n R) : (x * y).1 = mix x.1 y.1 := rfl
theorem N.mul_snd (x y : N n R) (k : Pairs n) :
    (x * y).2 k = x.1.1 * y.2 k + y.1.1 * x.2 k - wedge x.1 y.1 k := rfl
theorem N.one_fst : (1 : N n R).1 = base := rfl
theorem N.one_snd : (1 : N n R).2 = 0 := rfl
theorem N.add_fst (x y : N n R) : (x + y).1 = x.1 + y.1 := rfl
theorem N.add_snd (x y : N n R) : (x + y).2 = x.2 + y.2 := rfl
theorem N.zero_fst : (0 : N n R).1 = 0 := rfl
theorem N.zero_snd : (0 : N n R).2 = 0 := rfl
theorem N.neg_fst (x : N n R) : (-x).1 = -x.1 := rfl
theorem N.neg_snd (x : N n R) : (-x).2 = -x.2 := rfl
theorem N.sub_fst (x y : N n R) : (x - y).1 = x.1 - y.1 := rfl
theorem N.sub_snd (x y : N n R) : (x - y).2 = x.2 - y.2 := rfl

theorem mix_add' (a b c : A n R) : mix a (b + c) = mix a b + mix a c := by
  rw [mix_comm, mix_add, mix_comm b, mix_comm c]

theorem N.mul_add' (x y z : N n R) : x * (y + z) = x * y + x * z := by
  refine N.ext (mix_add' _ _ _) (funext fun k => ?_)
  simp only [N.mul_snd, N.add_snd, N.add_fst, Pi.add_apply, Prod.fst_add, Prod.snd_add, wedge]
  ring

theorem N.add_mul' (x y z : N n R) : (x + y) * z = x * z + y * z := by
  refine N.ext (mix_add _ _ _) (funext fun k => ?_)
  simp only [N.mul_snd, N.add_snd, N.add_fst, Pi.add_apply, Prod.fst_add, Prod.snd_add, wedge]
  ring

instance : Ring (N n R) :=
  { (inferInstance : AddCommGroup (N n R)) with
    mul := fun x y => x * y
    one := 1
    left_distrib := N.mul_add'
    right_distrib := N.add_mul'
    zero_mul := fun x => by
      have h := N.add_mul' 0 0 x
      rw [add_zero] at h
      exact left_eq_add.mp h
    mul_zero := fun x => by
      have h := N.mul_add' x 0 0
      rw [add_zero] at h
      exact left_eq_add.mp h
    mul_assoc := fun x y z => by
      refine N.ext (mix_assoc _ _ _) (funext fun k => ?_)
      simp only [N.mul_snd, N.mul_fst, wedge, mix]
      ring
    one_mul := fun x => by
      refine N.ext (mix_base _) (funext fun k => ?_)
      simp [N.mul_snd, N.one_fst, N.one_snd, base, wedge]
    mul_one := fun x => by
      refine N.ext (mix_base' _) (funext fun k => ?_)
      simp [N.mul_snd, N.one_fst, N.one_snd, base, wedge] }

instance : StarRing (N n R) where
  star x := (x.1, -x.2)
  star_involutive x := N.ext rfl (neg_neg _)
  star_mul x y := by
    refine N.ext (mix_comm _ _) (funext fun k => ?_)
    change -(x.1.1 * y.2 k + y.1.1 * x.2 k - wedge x.1 y.1 k) =
      y.1.1 * -x.2 k + x.1.1 * -y.2 k - wedge y.1 x.1 k
    simp only [wedge]
    ring
  star_add x y := N.ext rfl (neg_add _ _)

theorem N.star_fst (x : N n R) : (star x).1 = x.1 := rfl
theorem N.star_snd (x : N n R) : (star x).2 = -x.2 := rfl

variable {R' : Type} [CommRing R'] (f : R →+* R')

def mapA (a : A n R) : A n R' := (f a.1, fun k => f (a.2.1 k), f a.2.2.1, f a.2.2.2)

theorem mapA_mix (a b : A n R) : mapA f (mix a b) = mix (mapA f a) (mapA f b) := by
  refine Prod.ext (map_mul _ _ _) (Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_)) <;>
    simp [mapA, mix, form, map_sum]

theorem mapA_add (a b : A n R) : mapA f (a + b) = mapA f a + mapA f b := by
  refine Prod.ext (map_add _ _ _) (Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_)) <;> simp [mapA]

theorem map_wedge (a b : A n R) (k : Pairs n) :
    f (wedge a b k) = wedge (mapA f a) (mapA f b) k := by
  simp [mapA, wedge]

def mapN : N n R →+* N n R' where
  toFun x := (mapA f x.1, fun k => f (x.2 k))
  map_one' := by
    refine N.ext (Prod.ext (map_one f) (Prod.ext (funext fun k => map_zero f)
      (Prod.ext (map_zero f) (map_zero f)))) (funext fun k => map_zero f)
  map_mul' x y := by
    refine N.ext (mapA_mix f _ _) (funext fun k => ?_)
    change f (x.1.1 * y.2 k + y.1.1 * x.2 k - wedge x.1 y.1 k) = _
    rw [map_sub, map_add, map_mul, map_mul, map_wedge]
    rfl
  map_zero' := by
    refine N.ext (Prod.ext (map_zero f) (Prod.ext (funext fun k => map_zero f)
      (Prod.ext (map_zero f) (map_zero f)))) (funext fun k => map_zero f)
  map_add' x y := N.ext (mapA_add f _ _) (funext fun k => map_add f _ _)

theorem mapN_star (x : N n R) : mapN f (star x) = star (mapN f x) :=
  N.ext rfl (funext fun _ => map_neg f _)

end Model

section Quaternions

variable {K : Type} [Ring K]

def Qt (K : Type) : Type := K × K × K × K

instance : AddCommGroup (Qt K) := inferInstanceAs (AddCommGroup (K × K × K × K))

instance : Mul (Qt K) := ⟨fun a b =>
  (a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)⟩

instance : One (Qt K) := ⟨(1, 0, 0, 0)⟩

/-- A quaternion from its four coordinates. -/
def Qt.mk (a b c d : K) : Qt K := (a, b, c, d)

omit [Ring K] in
@[simp] theorem Qt.mk_a (a b c d : K) : (Qt.mk a b c d).1 = a := rfl
omit [Ring K] in
@[simp] theorem Qt.mk_b (a b c d : K) : (Qt.mk a b c d).2.1 = b := rfl
omit [Ring K] in
@[simp] theorem Qt.mk_c (a b c d : K) : (Qt.mk a b c d).2.2.1 = c := rfl
omit [Ring K] in
@[simp] theorem Qt.mk_d (a b c d : K) : (Qt.mk a b c d).2.2.2 = d := rfl

omit [Ring K] in
theorem Qt.ext {x y : Qt K} (h₀ : x.1 = y.1) (h₁ : x.2.1 = y.2.1) (h₂ : x.2.2.1 = y.2.2.1)
    (h₃ : x.2.2.2 = y.2.2.2) : x = y := Prod.ext h₀ (Prod.ext h₁ (Prod.ext h₂ h₃))

theorem Qt.mul_def (a b : Qt K) : a * b =
    (a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2,
     a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
     a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
     a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) := rfl
theorem Qt.one_def : (1 : Qt K) = (1, 0, 0, 0) := rfl
theorem Qt.zero_def : (0 : Qt K) = (0, 0, 0, 0) := rfl
theorem Qt.add_def (a b : Qt K) :
    a + b = (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2) := rfl

@[simp] theorem Qt.mul_a (a b : Qt K) :
    (a * b).1 = a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2 := rfl
@[simp] theorem Qt.mul_b (a b : Qt K) :
    (a * b).2.1 = a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1 := rfl
@[simp] theorem Qt.mul_c (a b : Qt K) :
    (a * b).2.2.1 = a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 := rfl
@[simp] theorem Qt.mul_d (a b : Qt K) :
    (a * b).2.2.2 = a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1 := rfl
@[simp] theorem Qt.add_a (a b : Qt K) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem Qt.add_b (a b : Qt K) : (a + b).2.1 = a.2.1 + b.2.1 := rfl
@[simp] theorem Qt.add_c (a b : Qt K) : (a + b).2.2.1 = a.2.2.1 + b.2.2.1 := rfl
@[simp] theorem Qt.add_d (a b : Qt K) : (a + b).2.2.2 = a.2.2.2 + b.2.2.2 := rfl
@[simp] theorem Qt.sub_a (a b : Qt K) : (a - b).1 = a.1 - b.1 := rfl
@[simp] theorem Qt.sub_b (a b : Qt K) : (a - b).2.1 = a.2.1 - b.2.1 := rfl
@[simp] theorem Qt.sub_c (a b : Qt K) : (a - b).2.2.1 = a.2.2.1 - b.2.2.1 := rfl
@[simp] theorem Qt.sub_d (a b : Qt K) : (a - b).2.2.2 = a.2.2.2 - b.2.2.2 := rfl
@[simp] theorem Qt.neg_a (a : Qt K) : (-a).1 = -a.1 := rfl
@[simp] theorem Qt.neg_b (a : Qt K) : (-a).2.1 = -a.2.1 := rfl
@[simp] theorem Qt.neg_c (a : Qt K) : (-a).2.2.1 = -a.2.2.1 := rfl
@[simp] theorem Qt.neg_d (a : Qt K) : (-a).2.2.2 = -a.2.2.2 := rfl
@[simp] theorem Qt.zero_a : (0 : Qt K).1 = 0 := rfl
@[simp] theorem Qt.zero_b : (0 : Qt K).2.1 = 0 := rfl
@[simp] theorem Qt.zero_c : (0 : Qt K).2.2.1 = 0 := rfl
@[simp] theorem Qt.zero_d : (0 : Qt K).2.2.2 = 0 := rfl
@[simp] theorem Qt.one_a : (1 : Qt K).1 = 1 := rfl
@[simp] theorem Qt.one_b : (1 : Qt K).2.1 = 0 := rfl
@[simp] theorem Qt.one_c : (1 : Qt K).2.2.1 = 0 := rfl
@[simp] theorem Qt.one_d : (1 : Qt K).2.2.2 = 0 := rfl

instance : Ring (Qt K) :=
  { (inferInstance : AddCommGroup (Qt K)) with
    mul := fun x y => x * y
    one := 1
    left_distrib := fun a b c => by
      apply Qt.ext <;> simp only [Qt.mul_a, Qt.mul_b, Qt.mul_c, Qt.mul_d, Qt.add_a, Qt.add_b,
        Qt.add_c, Qt.add_d] <;> noncomm_ring
    right_distrib := fun a b c => by
      apply Qt.ext <;> simp only [Qt.mul_a, Qt.mul_b, Qt.mul_c, Qt.mul_d, Qt.add_a, Qt.add_b,
        Qt.add_c, Qt.add_d] <;> noncomm_ring
    zero_mul := fun a => by
      apply Qt.ext <;> simp
    mul_zero := fun a => by
      apply Qt.ext <;> simp
    mul_assoc := fun a b c => by
      apply Qt.ext <;> simp only [Qt.mul_a, Qt.mul_b, Qt.mul_c, Qt.mul_d] <;> noncomm_ring
    one_mul := fun a => by
      apply Qt.ext <;> simp
    mul_one := fun a => by
      apply Qt.ext <;> simp }

instance [Star K] : Star (Qt K) := ⟨fun a => Qt.mk (star a.1) (-star a.2.1) (-star a.2.2.1) (-star a.2.2.2)⟩

@[simp] theorem Qt.star_a [Star K] (a : Qt K) : (star a).1 = star a.1 := rfl
@[simp] theorem Qt.star_b [Star K] (a : Qt K) : (star a).2.1 = -star a.2.1 := rfl
@[simp] theorem Qt.star_c [Star K] (a : Qt K) : (star a).2.2.1 = -star a.2.2.1 := rfl
@[simp] theorem Qt.star_d [Star K] (a : Qt K) : (star a).2.2.2 = -star a.2.2.2 := rfl

instance [StarRing K] : StarRing (Qt K) where
  star a := star a
  star_involutive a := by
    apply Qt.ext <;> simp
  star_mul a b := by
    apply Qt.ext <;> simp only [Qt.star_a, Qt.star_b, Qt.star_c, Qt.star_d, Qt.mul_a, Qt.mul_b,
      Qt.mul_c, Qt.mul_d, star_sub, star_add, star_mul] <;> noncomm_ring
  star_add a b := by
    apply Qt.ext <;> simp only [Qt.star_a, Qt.star_b, Qt.star_c, Qt.star_d, Qt.add_a, Qt.add_b,
      Qt.add_c, Qt.add_d, star_add, neg_add]

variable {K' : Type} [Ring K'] (f : K →+* K')

def mapQ : Qt K →+* Qt K' where
  toFun a := Qt.mk (f a.1) (f a.2.1) (f a.2.2.1) (f a.2.2.2)
  map_one' := by apply Qt.ext <;> simp
  map_mul' a b := by apply Qt.ext <;> simp
  map_zero' := by apply Qt.ext <;> simp
  map_add' a b := by apply Qt.ext <;> simp

theorem mapQ_star [StarRing K] [StarRing K'] (hf : ∀ x, f (star x) = star (f x)) (a : Qt K) :
    mapQ f (star a) = star (mapQ f a) := by
  apply Qt.ext <;> simp [mapQ, hf]

end Quaternions

section Embedding

variable {n : ℕ} {R : Type} [CommRing R]

/-- The skew elements of the quaternions over N. -/
def skewL : L n R →+ Qt (N n R) where
  toFun l := Qt.mk (N.mk 0 l.2.2.2) (N.mk l.1 0) (N.mk l.2.1 0) (N.mk l.2.2.1 0)
  map_zero' := rfl
  map_add' x y := by
    apply Qt.ext <;> refine N.ext ?_ ?_ <;>
      first
      | exact (add_zero _).symm
      | rfl

theorem skewL_apply (l : L n R) :
    skewL l = Qt.mk (N.mk 0 l.2.2.2) (N.mk l.1 0) (N.mk l.2.1 0) (N.mk l.2.2.1 0) := rfl

theorem skewL_star (l : L n R) : star (skewL l) = -skewL l := by
  apply Qt.ext <;> refine N.ext ?_ ?_ <;>
    first
    | exact neg_zero.symm
    | exact congrArg Neg.neg (neg_zero (G := W n R))
    | rfl

theorem skewL_inj : Function.Injective (skewL (n := n) (R := R)) := by
  intro x y h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact congrArg (fun q : Qt (N n R) => q.2.1.1) h
  · exact congrArg (fun q : Qt (N n R) => q.2.2.1.1) h
  · exact congrArg (fun q : Qt (N n R) => q.2.2.2.1) h
  · exact congrArg (fun q : Qt (N n R) => q.1.2) h

theorem skewL_br (x y : L n R) :
    skewL (br x y + br x y) = skewL x * skewL y - skewL y * skewL x := by
  apply Qt.ext <;> refine N.ext ?_ (funext fun k => ?_)
  all_goals
    simp only [skewL_apply, Qt.mk_a, Qt.mk_b, Qt.mk_c, Qt.mk_d, Qt.sub_a, Qt.sub_b, Qt.sub_c,
      Qt.sub_d, Qt.mul_a, Qt.mul_b, Qt.mul_c, Qt.mul_d, N.mk_fst, N.mk_snd, br, N.sub_fst,
      N.sub_snd, N.add_fst, N.add_snd, N.mul_fst, N.mul_snd, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.sub_apply, Pi.zero_apply, mix_zero, mix_zero', Prod.fst_zero, mix_comm y.1,
      mix_comm y.2.1, mix_comm y.2.2.1, wedge_swap y.1, wedge_swap y.2.1, wedge_swap y.2.2.1,
      Pi.neg_apply, wedge_zero, wedge_zero', mul_zero, zero_mul]
  all_goals abel

end Embedding

section Reduction

/-- What reduction from ℤ/p^(i+1) to ℤ/p has in common with its versions on products. -/
structure Good (p i : ℕ) {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (f : M → M') : Prop where
  divide : ∀ x, f x = 0 → ∃ y, x = (p : ℤ) • y
  torsion : ∀ k ≤ i, ∀ x : M, (p : ℤ) ^ k • x = 0 → f x = 0
  top : ∀ x : M, (p : ℤ) ^ (i + 1) • x = 0
  bottom : ∀ x : M', (p : ℤ) • x = 0
  surj : Function.Surjective f

variable {p i : ℕ} {M M' P P' : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup P]
  [AddCommGroup P']

theorem Good.prod {f : M → M'} {g : P → P'} (hf : Good p i f) (hg : Good p i g) :
    Good p i (fun x : M × P => (f x.1, g x.2)) where
  divide x h := by
    obtain ⟨a, ha⟩ := hf.divide x.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := hg.divide x.2 (congrArg Prod.snd h)
    exact ⟨(a, b), Prod.ext ha hb⟩
  torsion k hk x h := Prod.ext (hf.torsion k hk _ (congrArg Prod.fst h))
    (hg.torsion k hk _ (congrArg Prod.snd h))
  top x := Prod.ext (hf.top _) (hg.top _)
  bottom x := Prod.ext (hf.bottom _) (hg.bottom _)
  surj y := by
    obtain ⟨a, ha⟩ := hf.surj y.1
    obtain ⟨b, hb⟩ := hg.surj y.2
    exact ⟨(a, b), Prod.ext ha hb⟩

theorem Good.pi {I : Type} {f : M → M'} (hf : Good p i f) :
    Good p i (fun (x : I → M) (k : I) => f (x k)) where
  divide x h := by
    choose y hy using fun k => hf.divide (x k) (congrFun h k)
    exact ⟨y, funext hy⟩
  torsion k hk x h := funext fun j => hf.torsion k hk _ (congrFun h j)
  top x := funext fun j => hf.top _
  bottom x := funext fun j => hf.bottom _
  surj y := by
    choose x hx using fun k => hf.surj (y k)
    exact ⟨x, funext hx⟩

def reduce (p i : ℕ) : ZMod (p ^ (i + 1)) →+* ZMod (p ^ (0 + 1)) :=
  ZMod.castHom (pow_dvd_pow p (by omega)) _

theorem good_reduce (hp : p.Prime) (i : ℕ) : Good p i (reduce p i) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hv (x : ZMod (p ^ (i + 1))) : ((x.val : ℕ) : ZMod (p ^ (i + 1))) = x := ZMod.natCast_zmod_val x
  have hr (x : ZMod (p ^ (i + 1))) : reduce p i x = 0 ↔ p ∣ x.val := by
    rw [← hv x, map_natCast, ZMod.natCast_eq_zero_iff, zero_add, pow_one, hv x]
  refine ⟨fun x h => ?_, fun k hk x h => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (hr x).mp h
    refine ⟨y, ?_⟩
    rw [zsmul_eq_mul, ← hv x, hy]
    push_cast
    rfl
  · rw [hr]
    have h1 : ((p ^ k * x.val : ℕ) : ZMod (p ^ (i + 1))) = 0 := by
      rw [← h, zsmul_eq_mul, Nat.cast_mul, hv]
      push_cast
      rfl
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h3 : p ^ k * p ^ (i - k + 1) ∣ p ^ k * x.val := by
      rw [← pow_add, show k + (i - k + 1) = i + 1 by omega]
      exact h1
    have h2 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) h3
    exact (dvd_pow_self p (Nat.succ_ne_zero _)).trans h2
  · rw [zsmul_eq_mul]
    have : (((p : ℤ) ^ (i + 1) : ℤ) : ZMod (p ^ (i + 1))) = ((p ^ (i + 1) : ℕ) : ZMod (p ^ (i + 1))) := by
      push_cast
      rfl
    rw [this, ZMod.natCast_self, zero_mul]
  · rw [zsmul_eq_mul]
    have : ((p : ℤ) : ZMod (p ^ (0 + 1))) = ((p ^ (0 + 1) : ℕ) : ZMod (p ^ (0 + 1))) := by
      push_cast
      exact (pow_one _).symm
    rw [this, ZMod.natCast_self, zero_mul]
  · exact ZMod.castHom_surjective _

variable {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'} {n : ℕ}

theorem good_A (h : Good p i f) : Good p i (mapA (n := n) f) := h.prod (h.pi.prod (h.prod h))

theorem good_Q (h : Good p i f) : Good p i (mapQ (mapN (n := n) f)) := by
  have hN : Good p i (mapN (n := n) f) := (good_A h).prod h.pi
  exact hN.prod (hN.prod (hN.prod hN))

def mapL (f : R →+* R') (l : L n R) : L n R' :=
  (mapA f l.1, mapA f l.2.1, mapA f l.2.2.1, fun k => f (l.2.2.2 k))

theorem good_L (h : Good p i f) : Good p i (mapL (n := n) f) :=
  (good_A h).prod ((good_A h).prod ((good_A h).prod h.pi))

theorem mapQ_skewL (l : L n R) : mapQ (mapN f) (skewL l) = skewL (mapL f l) := by
  have h0 : mapA f (0 : A n R) = 0 := by simp [mapA]; rfl
  apply Qt.ext <;> refine N.ext ?_ ?_ <;>
    first
    | exact h0
    | exact funext fun k => map_zero f
    | rfl

theorem two_cancel (hp : Odd p) {x : M} (h : (p : ℤ) • x = 0) (h2 : x + x = 0) : x = 0 := by
  obtain ⟨t, ht⟩ := hp
  have e : (p : ℤ) • x = (t : ℤ) • (x + x) + x := by
    rw [ht]
    push_cast
    module
  rwa [h, h2, smul_zero, zero_add, eq_comm] at e

end Reduction

section Group

variable {n p : ℕ}

noncomputable def model (n : ℕ) (hp : p.Prime) (ho : Odd p) (i : ℕ) :
    Frame p i (Qt (N n (ZMod (p ^ (i + 1))))) (Qt (N n (ZMod (p ^ (0 + 1)))))
      (L n (ZMod (p ^ (0 + 1)))) :=
  have h := good_reduce hp i
  { red := mapQ (mapN (reduce p i))
    red_star := mapQ_star _ (mapN_star _)
    divide := (good_Q h).divide
    torsion := (good_Q h).torsion
    top := (good_Q h).top
    bottom := (good_Q h).bottom
    odd := ho
    emb := skewL
    emb_inj := skewL_inj
    br := fun x y => br x y + br x y
    emb_br := skewL_br
    skew := by
      intro q hq
      have hA (a : A n (ZMod (p ^ (0 + 1)))) (e : a = -a) : a = 0 :=
        two_cancel ho ((good_A h).bottom a) (by nth_rw 1 [e]; exact neg_add_cancel a)
      have hW (w : W n (ZMod (p ^ (0 + 1)))) (e : w = -w) : w = 0 :=
        two_cancel ho (h.pi.bottom w) (by nth_rw 1 [e]; exact neg_add_cancel w)
      have h0 : q.1.1 = 0 := hA _ (congrArg (fun t : Qt (N n (ZMod (p ^ (0 + 1)))) => t.1.1) hq)
      have hw (w : W n (ZMod (p ^ (0 + 1)))) (e : -(-w) = -w) : w = 0 := hW w ((neg_neg w).symm.trans e)
      have h1 : q.2.1.2 = 0 := hw _ (congrArg (fun t : Qt (N n (ZMod (p ^ (0 + 1)))) => t.2.1.2) hq)
      have h2 : q.2.2.1.2 = 0 := hw _ (congrArg (fun t : Qt (N n (ZMod (p ^ (0 + 1)))) => t.2.2.1.2) hq)
      have h3 : q.2.2.2.2 = 0 := hw _ (congrArg (fun t : Qt (N n (ZMod (p ^ (0 + 1)))) => t.2.2.2.2) hq)
      exact ⟨(q.2.1.1, q.2.2.1.1, q.2.2.2.1, q.1.2),
        Qt.ext (N.ext h0.symm rfl) (N.ext rfl h1.symm) (N.ext rfl h2.symm) (N.ext rfl h3.symm)⟩
    lift := by
      intro v
      obtain ⟨l, rfl⟩ := (good_L h).surj v
      exact ⟨skewL l, skewL_star l, mapQ_skewL l⟩ }

theorem small_aut {j : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hpn : n < p) (hj : 1 ≤ j) :
    ∃ (B : Type) (_ : Group B), Finite B ∧ Nat.card B = p ^ ((j + 1) * width n) ∧
      Nat.card (MulAut B) ≤ p ^ (width n ^ 2) *
        ((p ^ (j + 1)) ^ (9 * n + 15) * p ^ (width n ^ 2)) := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fact (1 < p ^ (0 + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero 0) hp.one_lt⟩
  let R := ZMod (p ^ (0 + 1))
  have hR : Finite R := inferInstanceAs (Finite (ZMod (p ^ (0 + 1))))
  have hR' : Finite (ZMod (p ^ (j + 1 + 1))) := inferInstance
  have hV : Finite (L n R) := inferInstance
  have hS : Finite (Qt (N n (ZMod (p ^ (j + 1 + 1))))) := by
    have : Finite (N n (ZMod (p ^ (j + 1 + 1)))) :=
      inferInstanceAs (Finite (A n (ZMod (p ^ (j + 1 + 1))) × W n (ZMod (p ^ (j + 1 + 1)))))
    exact inferInstanceAs (Finite (N n _ × N n _ × N n _ × N n _))
  let F := model n hp ho (j + 1)
  have hbot : ∀ x : L n R, (p : ℤ) • x = 0 := (good_L (good_reduce hp 0)).bottom
  have hE : Nat.card (L n R →+ L n R) ≤ p ^ (width n ^ 2) := by
    let e : (L n R →+ L n R) → Last p (L n R) := fun D => ⟨D, by
      ext1 x
      change p • D x = 0
      rw [← natCast_zsmul]
      exact hbot _⟩
    have : Finite (L n R →+ L n R) := Finite.of_injective
      (fun f : L n R →+ L n R => (f : L n R → L n R)) DFunLike.coe_injective
    have : Finite (Last p (L n R)) := inferInstance
    exact (Nat.card_le_card_of_injective e fun D D' h => congrArg Subtype.val h).trans
      (card_last (coordinates n (p ^ (0 + 1))))
  have hc := F.count_aut (by omega) (recordMap (n := n) (R := R)) (fun D hD h => by
      refine detects hp (Nat.succ_pos 0) hpn hn D (fun x y => ?_) h
      have h1 : D (br x y + br x y) =
        (br (D x) y + br (D x) y) + (br x (D y) + br x (D y)) := hD x y
      rw [map_add] at h1
      apply sub_eq_zero.mp
      apply two_cancel ho (hbot _)
      rw [sub_add_sub_comm, h1]
      abel) (fun D D' h h' x y => by
      have h1 : D (br x y + br x y) =
        (br (D x) y + br (D x) y) + (br x (D y) + br x (D y)) := h x y
      have h2 : D' (br x y + br x y) =
        (br (D' x) y + br (D' x) y) + (br x (D' y) + br x (D' y)) := h' x y
      change D (br x y + br x y) - D' (br x y + br x y) =
        (br (D x - D' x) y + br (D x - D' x) y) + (br x (D y - D' y) + br x (D y - D' y))
      rw [h1, h2, sub_eq_add_neg (D x), sub_eq_add_neg (D y), br_add, br_add', br_neg,
        br_swap x (-D' y), br_neg, br_swap (D' y), neg_neg]
      abel)
  refine ⟨F.grp, inferInstance, inferInstance, ?_, hc.trans ?_⟩
  · rw [F.card_grp (by omega), card_basis (coordinates n (p ^ (0 + 1))), ← pow_mul]
    congr 1
    ring
  · refine Nat.mul_le_mul hE (Nat.mul_le_mul ?_ hE)
    rw [card_data, zero_add, pow_one, ← pow_mul, ← pow_mul]
    refine Nat.pow_le_pow_right hp.pos ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

end Group

section Size

variable {p : ℕ}

theorem move_group {B : Type} [Group B] [Finite B] (hp : p.Prime) {s m : ℕ}
    (hs : Nat.card B = p ^ s) (hm : Nat.card (MulAut B) ≤ m) :
    ∃ (G : Type u) (_ : Group G), Finite G ∧ IsPGroup p G ∧ Group.IsNilpotent G ∧
      Nat.card G = p ^ s ∧ Nat.card (MulAut G) ≤ m := by
  let _ : Fact p.Prime := ⟨hp⟩
  let e : ULift.{u} B ≃* B := MulEquiv.ulift
  have h : Nat.card (ULift.{u} B) = p ^ s := (Nat.card_congr e.toEquiv).trans hs
  have hg := IsPGroup.of_card h
  exact ⟨ULift.{u} B, inferInstance, inferInstance, hg, hg.isNilpotent, h,
    (Nat.card_congr (MulAut.congr e).toEquiv).trans_le hm⟩

end Size

section Bounds

variable {n p : ℕ} {a : ℝ}

theorem width_linear (n : ℕ) : 3 * (n + 3) ≤ width n := Nat.le_add_right _ _

theorem width_quad (n : ℕ) : n ^ 2 ≤ 2 * width n := by
  rw [width, Nat.choose_two_right, Nat.mul_sub, Nat.mul_one, sq]
  omega

theorem width_sq (n : ℕ) : 9 * n + 18 ≤ width n ^ 2 := by
  have h := width_linear n
  have h' := Nat.mul_le_mul_left (width n) (show 3 ≤ width n by omega)
  rw [sq]
  rw [mul_comm (width n) 3] at h'
  omega

/-- In the count, the bottom and top digits together cost two full matrices. -/
theorem group_bound (hn : 3 ≤ n) (hp : p.Prime)
    (hi : width n ^ 2 < p) :
    ∃ (G : Type u) (_ : Group G), Finite G ∧ IsPGroup p G ∧ Group.IsNilpotent G ∧
      Nat.card G = p ^ (width n ^ 3) ∧
      Nat.card (MulAut G) ≤ p ^ ((9 * n + 17) * width n ^ 2) := by
  have hi' := width_sq n
  have he : width n ^ 2 - 1 + 1 = width n ^ 2 := by omega
  obtain ⟨B, grp, hfin, hsize, haut⟩ :=
    small_aut (j := width n ^ 2 - 1) hn hp (by omega) (by omega)
  rw [he, ← pow_succ] at hsize
  rw [he, ← pow_mul, ← pow_add, ← pow_add, show width n ^ 2 +
      (width n ^ 2 * (9 * n + 15) + width n ^ 2) = (9 * n + 17) * width n ^ 2 by ring] at haut
  exact move_group hp hsize haut

theorem bound_le (hp : p.Prime) (n : ℕ) :
    p ^ ((9 * n + 17) * width n ^ 2) ≤
      p ^ (width n ^ 2) * n.factorial * p ^ ((9 * n + 18) * (width n ^ 2 - 1)) := by
  have h : (9 * n + 17) * width n ^ 2 ≤
      width n ^ 2 + (9 * n + 18) * (width n ^ 2 - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.add_mul]
    have := width_sq n
    omega
  apply (Nat.pow_le_pow_right hp.pos h).trans
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ n.factorial_pos)

theorem exponent_nat (hn : 3 ≤ n) :
    n * ((9 * n + 17) * width n ^ 2) < 64 * (width n ^ 3 - 1) := by
  have h : n * (9 * n + 17) ≤ 30 * width n := by
    nlinarith [width_quad n]
  have h3 := Nat.le_self_pow (n := 3) (by decide) (width n)
  have hw := width_linear n
  calc
    _ = n * (9 * n + 17) * width n ^ 2 := by rw [mul_assoc]
    _ ≤ 30 * width n * width n ^ 2 := Nat.mul_le_mul_right _ h
    _ = 30 * width n ^ 3 := by ring
    _ < _ := by omega

theorem exponent_real (ha : 0 < a) (hn : 3 ≤ n) (h : 64 / a < (n : ℝ)) :
    (((9 * n + 17) * width n ^ 2 : ℕ) : ℝ) < ((width n ^ 3 - 1 : ℕ) : ℝ) * a := by
  have h' := (div_lt_iff₀ ha).mp h
  have h'' : (n : ℝ) * (((9 * n + 17) * width n ^ 2 : ℕ) : ℝ) <
      64 * ((width n ^ 3 - 1 : ℕ) : ℝ) := by exact_mod_cast exponent_nat hn
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg n)
  apply h''.trans_le
  rw [← mul_assoc, mul_right_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_right h'.le (Nat.cast_nonneg _)

theorem totient_bound (hp : p.Prime) (ha : 0 < a) {r s : ℕ} (hr : 0 < r)
    (h : (s : ℝ) < ((r - 1 : ℕ) : ℝ) * a) :
    ((p ^ s : ℕ) : ℝ) < (Nat.totient (p ^ r) : ℝ) ^ a := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have ht : p ^ (r - 1) ≤ Nat.totient (p ^ r) := by
    rw [Nat.totient_prime_pow hp hr]
    exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)
  have hl := Real.rpow_lt_rpow_of_exponent_lt hp' h
  rw [Real.rpow_natCast, Real.rpow_natCast_mul (Nat.cast_nonneg _)] at hl
  rw [Nat.cast_pow]
  exact hl.trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) ha.le)

theorem strict_bound (hp : p.Prime) (ha : 0 < a) (hn : 3 ≤ n) (h : 64 / a < (n : ℝ))
    {m : ℕ} (hm : m ≤ p ^ ((9 * n + 17) * width n ^ 2)) :
    (m : ℝ) < (Nat.totient (p ^ (width n ^ 3)) : ℝ) ^ a := by
  have hw : 0 < width n := by have := width_linear n; omega
  exact (Nat.cast_le.mpr hm).trans_lt
    (totient_bound hp ha (Nat.pow_pos hw) (exponent_real ha hn h))

end Bounds

end K26

theorem kourovka_20_26
    (a : ℝ) (ha : 0 < a) :
    let N : ℕ → ℕ := fun n => 3 * (n + 3) + Nat.choose n 2
    let eligible : ℕ → ℕ → Prop := fun n p =>
      3 ≤ n ∧ 64 / a < (n : ℝ) ∧ p.Prime ∧ (N n) ^ 2 < p
    (∃ n p : ℕ, eligible n p) ∧
      ∀ n p : ℕ, eligible n p →
        let i := (N n) ^ 2
        let j := i - 1
        ∃ (G : Type u) (_ : Group G),
          Finite G ∧ IsPGroup p G ∧ Group.IsNilpotent G ∧
          Nat.card G = p ^ ((N n) ^ 3) ∧
          Nat.card (MulAut G) ≤ p ^ i * n.factorial * p ^ ((9 * n + 18) * j) ∧
          (Nat.card (MulAut G) : ℝ) < (Nat.totient (Nat.card G) : ℝ) ^ a := by
  dsimp only
  constructor
  · obtain ⟨n, hn⟩ := exists_nat_gt (max (64 / a) 3)
    obtain ⟨h, h3⟩ := max_lt_iff.mp hn
    obtain ⟨p, hi, hp⟩ := Nat.exists_infinite_primes (K26.width n ^ 2 + 1)
    exact ⟨n, p, by exact_mod_cast h3.le, h, hp, hi⟩
  · rintro n p ⟨hn, h, hp, hi⟩
    obtain ⟨G, grp, hf, hpg, hnil, hs, hm⟩ := K26.group_bound.{u} hn hp hi
    refine ⟨G, grp, hf, hpg, hnil, hs, hm.trans (K26.bound_le hp n), ?_⟩
    rw [hs]
    exact K26.strict_bound hp ha hn h hm
