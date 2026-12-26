module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Kourovka Notebook 21.47

The last theorem, `Kourovka2147.answer`, is the affirmative answer. It only
mentions mathlib notions. All construction steps are included in this file.

* Bridge constructs a finitely presented group admitting a surjective
  endomorphism with a central kernel of order three.
* Words constructs a finite presentation of the group on labelled roots
  and proves its universal property using a length induction.
* Cover and Split use the sum of the three labels in each fibre to define
  a section whose image commutes with the kernel of the projection.
* Action distinguishes two root elements by their action on binary functions.

This is an AI-assisted proof. The accompanying mathematical note describes
the connection with Abels' group and Steinberg groups.
-/

/-!
# Commutators on a path of three edges

We use the convention [a,b] = a b a⁻¹ b⁻¹. Two ways of inserting brackets
on a path agree under the indicated commutation relations. This will
be used both in the solvable example and for words in a root group.
-/
@[expose] public section
namespace Kourovka2147

open scoped commutatorElement
variable {U : Type} [Group U] {a b c d e : U}

theorem cfix (h : Commute a b) : MulAut.conj a b = b := by
  rw [MulAut.conj_apply, h.eq, mul_inv_cancel_right]

theorem cmBr (h : Commute a b) (k : Commute a c) : Commute a ⁅b,c⁆ := by
  rw [commutatorElement_def]
  exact ((h.mul_right k).mul_right h.inv_right).mul_right k.inv_right

theorem path (hab : ⁅a,b⁆ = d) (hbc : ⁅b,c⁆ = e)
    (hac : Commute a c) (hde : Commute d e) (hce : Commute c e) :
    ⁅a,e⁆ = ⁅d,c⁆ := by
  have hconj : MulAut.conj a e = ⁅d,c⁆ * e := by
    calc
      _ = ⁅MulAut.conj a b, MulAut.conj a c⁆ := by rw [← map_commutatorElement, hbc]
      _ = ⁅d * b,c⁆ := by rw [conj_eq_commutatorElement_mul, hab, cfix hac]
      _ = e * ⁅d,c⁆ := by
        rw [commutatorElement_mul_left_eq_conj_mul, hbc, hde.eq, mul_inv_cancel_right]
      _ = _ := (cmBr hde.symm hce.symm).eq
  rw [conj_eq_commutatorElement_mul] at hconj
  exact mul_right_cancel hconj

theorem fpPresented {ι : Type} [Finite ι] {r : Set (FreeGroup ι)}
    (h : r.Finite) : Group.IsFinitelyPresented (PresentedGroup r) := by
  let _ : Finite r := h
  infer_instance

end Kourovka2147
end

/-!
# A finitely presented group with a central element that an automorphism cubes

Only the following finite block of relations is needed. We do not assume
a presentation or a finiteness theorem for any matrix group. The intended
model has a,b,c,d,e on the matrix entries 12,23,34,13,24 and the last
two generators scale coordinates 2 and 3 independently.
-/

@[expose] public section
namespace Kourovka2147.Bridge

open scoped commutatorElement

variable {U : Type} [Group U]

structure Block (a b c d e t s : U) : Prop where
  ab : ⁅a,b⁆ = d
  bc : ⁅b,c⁆ = e
  ac : Commute a c
  ad : Commute a d
  be : Commute b e
  ce : Commute c e
  de : Commute d e
  ts : Commute t s
  tc : Commute t c
  td : Commute t d
  sa : Commute s a
  se : Commute s e
  fixB : Commute (t*s) b
  scaleA : MulAut.conj t a = a^3
  scaleD : MulAut.conj s d = d^3

variable {a b c d e t s : U}

theorem Block.path_eq (p : Block a b c d e t s) : ⁅a,e⁆ = ⁅d,c⁆ :=
  path p.ab p.bc p.ac p.de p.ce

theorem Block.fixBz (p : Block a b c d e t s) : Commute b ⁅a,e⁆ := by
  have hd : ⁅b,a⁆ = d⁻¹ := by rw [← p.ab, commutatorElement_inv]
  have h : MulAut.conj b ⁅a,e⁆ = ⁅a,e⁆ := by
    rw [map_commutatorElement, cfix p.be, conj_eq_commutatorElement_mul, hd,
      commutatorElement_mul_left_eq_conj_mul, p.de.inv_left.commutator_eq, mul_one]
    exact cfix (cmBr p.ad.symm p.de).inv_left
  exact mul_inv_eq_iff_eq_mul.mp h

/-- Conjugate only a and d, leaving the other five generators fixed. -/
theorem Block.shift (p : Block a b c d e t s) (n : ℤ) :
    Block (MulAut.conj (t^n) a) b c (MulAut.conj (s^n) d) e t s := by
  have ha : MulAut.conj ((t*s)^n) a = MulAut.conj (t^n) a := by
    rw [p.ts.mul_zpow, map_mul, MulAut.mul_apply, cfix (p.sa.zpow_left n)]
  have hd : MulAut.conj ((t*s)^n) d = MulAut.conj (s^n) d := by
    rw [p.ts.eq, p.ts.symm.mul_zpow, map_mul, MulAut.mul_apply, cfix (p.td.zpow_left n)]
  have hb := cfix (p.fixB.zpow_left n)
  have ht := cfix (p.ts.symm.zpow_left n)
  have hs := cfix (p.ts.zpow_left n)
  refine ⟨?_,p.bc,?_,?_,p.be,p.ce,?_,p.ts,p.tc,?_,?_,p.se,p.fixB,?_,?_⟩
  · simpa only [map_commutatorElement, ha, hd, hb] using
      congrArg (MulAut.conj ((t*s)^n)) p.ab
  · simpa only [cfix (p.tc.zpow_left n)] using p.ac.map (MulAut.conj (t^n))
  · simpa only [ha,hd] using p.ad.map (MulAut.conj ((t*s)^n))
  · simpa only [cfix (p.se.zpow_left n)] using p.de.map (MulAut.conj (s^n))
  · simpa only [ht] using p.td.map (MulAut.conj (s^n))
  · simpa only [hs] using p.sa.map (MulAut.conj (t^n))
  · have h' : Commute t (t^n) := (Commute.refl t).zpow_right n
    rw [← MulAut.mul_apply, (h'.map MulAut.conj).eq, MulAut.mul_apply, p.scaleA, map_pow]
  · have h' : Commute s (s^n) := (Commute.refl s).zpow_right n
    rw [← MulAut.mul_apply, (h'.map MulAut.conj).eq, MulAut.mul_apply, p.scaleD, map_pow]

abbrev J := Fin 7

def rules : Set (FreeGroup J) :=
  let x : J → FreeGroup J := FreeGroup.of
  { ⁅x 0,x 1⁆ * (x 3)⁻¹, ⁅x 1,x 2⁆ * (x 4)⁻¹,
    ⁅x 0,x 2⁆, ⁅x 0,x 3⁆, ⁅x 1,x 4⁆, ⁅x 2,x 4⁆, ⁅x 3,x 4⁆,
    ⁅x 5,x 6⁆, ⁅x 5,x 2⁆, ⁅x 5,x 3⁆, ⁅x 6,x 0⁆, ⁅x 6,x 4⁆, ⁅x 5*x 6,x 1⁆,
    MulAut.conj (x 5) (x 0) * (x 0 ^ 3)⁻¹, MulAut.conj (x 6) (x 3) * (x 3 ^ 3)⁻¹ }

abbrev A := PresentedGroup rules

theorem isfp : Group.IsFinitelyPresented A := by
  apply fpPresented
  unfold rules
  simp

theorem rules_iff (f : J → U) :
    (∀ r ∈ rules, FreeGroup.lift f r = 1) ↔
    Block (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
  simp only [rules, Set.forall_mem_insert, Set.forall_mem_singleton, map_mul, map_inv,
    map_pow, map_commutatorElement, FreeGroup.lift_apply_of, mul_inv_eq_one,
    commutatorElement_eq_one_iff_commute, MulAut.conj_apply]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩

def x : J → A := PresentedGroup.of

theorem law : Block (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  apply (rules_iff x).mp
  have he : FreeGroup.lift x = PresentedGroup.mk rules :=
    FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  rw [he]
  exact fun _ h => PresentedGroup.one_of_mem h

def z : A := ⁅x 0,x 4⁆

theorem central (g : A) : Commute g z := by
  have h : ∀ k : J, Commute (x k) z := by
    intro k
    unfold z
    fin_cases k
    · rw [law.path_eq]
      exact cmBr law.ad law.ac
    · exact law.fixBz
    · exact cmBr law.ac.symm law.ce
    · exact cmBr law.ad.symm law.de
    · rw [law.path_eq]
      exact cmBr law.de.symm law.ce.symm
    · rw [law.path_eq]
      exact cmBr law.td law.tc
    · exact cmBr law.sa law.se
  let S : Subgroup A :=
    { carrier := {u | Commute u z}
      one_mem' := Commute.one_left _
      mul_mem' := fun ha hb => Commute.mul_left ha hb
      inv_mem' := fun ha => Commute.inv_left ha }
  exact PresentedGroup.generated_by rules S h g

def moveLabels (n : ℤ) : J → A := fun i =>
  if i = 0 then MulAut.conj (x 5 ^ n) (x 0) else
  if i = 3 then MulAut.conj (x 6 ^ n) (x 3) else x i

def move (n : ℤ) : A →* A :=
  PresentedGroup.toGroup ((rules_iff (moveLabels n)).mpr (law.shift n))

theorem move_x (n : ℤ) (i : J) : move n (x i) = moveLabels n i :=
  PresentedGroup.toGroup.of _

theorem comp_move (n : ℤ) :
    (move (-n)).comp (move n) = MonoidHom.id A := by
  apply PresentedGroup.ext
  intro i
  change move (-n) (move n (x i)) = x i
  rw [move_x]
  fin_cases i <;> simp [moveLabels, -map_zpow, map_zpow (move (-n)), MulAut.conj_apply, move_x, mul_assoc]

def dilation : A ≃* A :=
  MonoidHom.toMulEquiv (move 1) (move (-1)) (comp_move 1)
    (by simpa using comp_move (-1))

theorem cube : dilation z = z^3 := by
  change move 1 ⁅x 0,x 4⁆ = ⁅x 0,x 4⁆ ^ 3
  rw [map_commutatorElement, move_x, move_x]
  change ⁅MulAut.conj (x 5 ^ (1 : ℤ)) (x 0), x 4⁆ = ⁅x 0,x 4⁆ ^ 3
  rw [zpow_one, law.scaleA, (central (x 0)).commutatorElement_pow_left]

end Kourovka2147.Bridge
end

/-!
# Detecting the central translation

The seven generators act by affine transformations on rational triples.
The commutator of the first and fifth is translation by one.
-/

@[expose] public section
namespace Kourovka2147.Bridge
open scoped commutatorElement

abbrev Space := ℚ × ℚ × ℚ
abbrev Perm := Equiv.Perm Space

def shift1 (r : ℚ) : Perm where
  toFun p := (p.1 + r, p.2)
  invFun p := (p.1 - r, p.2)
  left_inv p := by simp
  right_inv p := by simp

def sheara : Perm where
  toFun p := (p.1 + p.2.1, p.2)
  invFun p := (p.1 - p.2.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def shearb : Perm where
  toFun p := (p.1, p.2.1 + p.2.2, p.2.2)
  invFun p := (p.1, p.2.1 - p.2.2, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

def shiftc : Perm where
  toFun p := (p.1, p.2.1, p.2.2 + 1)
  invFun p := (p.1, p.2.1, p.2.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

def sheard : Perm where
  toFun p := (p.1 + p.2.2, p.2)
  invFun p := (p.1 - p.2.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

def shifte : Perm where
  toFun p := (p.1, p.2.1 + 1, p.2.2)
  invFun p := (p.1, p.2.1 - 1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

def dilatet : Perm where
  toFun p := (p.1, p.2.1 / 3, p.2.2)
  invFun p := (p.1, p.2.1 * 3, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

def dilates : Perm where
  toFun p := (p.1, p.2.1, p.2.2 / 3)
  invFun p := (p.1, p.2.1, p.2.2 * 3)
  left_inv p := by simp
  right_inv p := by simp

theorem model : Block sheara shearb shiftc sheard shifte dilatet dilates := by
  constructor <;>
    try rw [commutatorElement_def]
  all_goals try rw [show ∀ a b : Perm, Commute a b ↔ a*b = b*a from fun _ _ => Iff.rfl]
  all_goals
    apply Equiv.ext
    rintro ⟨u,v,w⟩
    simp [MulAut.conj_apply, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.inv_def,
          sheara, shearb, shiftc, sheard, shifte, dilatet, dilates]
  all_goals ring

def motions : J → Perm := ![sheara, shearb, shiftc, sheard, shifte, dilatet, dilates]

def act : A →* Perm :=
  PresentedGroup.toGroup ((rules_iff motions).mpr model)

theorem act_z : act z = shift1 1 := by
  have hx (i : J) : act (x i) = motions i := PresentedGroup.toGroup.of _
  rw [z, map_commutatorElement, hx, hx]
  change ⁅sheara,shifte⁆ = shift1 1
  apply Equiv.ext
  intro p
  simp [commutatorElement_def, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    sheara, shifte, shift1]
  ring

def translations : Multiplicative ℤ →* Perm where
  toFun m := shift1 m.toAdd
  map_one' := by
    apply Equiv.ext
    intro p
    simp [shift1]
  map_mul' a b := by
    apply Equiv.ext
    intro p
    simp [shift1, add_comm, add_left_comm]

theorem act_zpow (n : ℤ) : act (z^n) = shift1 n := by
  have ho : shift1 1 = translations (Multiplicative.ofAdd (1 : ℤ)) := by
    change shift1 1 = shift1 ((1 : ℤ) : ℚ)
    simp
  rw [map_zpow, act_z, ho, ← map_zpow]
  simp [translations]

theorem power_inj {n k : ℤ} (h : z^n = z^k) : n = k := by
  have hh := congrArg act h
  rw [act_zpow, act_zpow] at hh
  have he := congrArg (fun p : Perm => (p (0,0,0)).1) hh
  change (0:ℚ) + n = 0 + k at he
  simpa using he

end Kourovka2147.Bridge
end

/-!
# The finite kernel

Factor out the subgroup generated by the cube of the central translation.
The dilation still surjects, and its kernel now has exactly three elements.
-/
@[expose] public section
namespace Kourovka2147

structure Cover (B : Type) [Group B] where
  q : B →* B
  onto : Function.Surjective q
  z : B
  ne : z ≠ 1
  central : ∀ b, Commute b z
  cube : z * z * z = 1
  killed : q z = 1
  small : ∀ b, q b = 1 → b = 1 ∨ b = z ∨ b = z * z

namespace Bridge

def N : Subgroup A := Subgroup.zpowers (z ^ 3)

instance n_normal : N.Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr
    (Subgroup.mem_center_iff.mpr fun g => ((central g).pow_right 3).eq))

abbrev B := A ⧸ N

theorem b_fp : Group.IsFinitelyPresented B := by
  let _ := isfp
  apply Group.IsFinitelyPresented.quotient
  refine ⟨{z^3}, Set.finite_singleton _, le_antisymm ?_ ?_⟩
  · exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr
      (Subgroup.mem_zpowers _))
  · exact Subgroup.zpowers_le.mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

def π : A →* B := QuotientGroup.mk' N

theorem πeq (a : A) : π a = 1 ↔ ∃ n : ℤ, (z ^ 3) ^ n = a :=
  (QuotientGroup.eq_one_iff a).trans Subgroup.mem_zpowers_iff

theorem πcube : π z ^ 3 = 1 := by
  rw [← map_pow]
  exact (πeq _).mpr ⟨1, zpow_one _⟩

theorem πne : π z ≠ 1 := by
  intro h
  obtain ⟨n,hn⟩ := (πeq _).mp h
  have he : z ^ ((3:ℤ)*n) = z ^ (1:ℤ) := by
    rw [zpow_mul, zpow_one, show z ^ (3:ℤ) = z ^ 3 from zpow_natCast _ 3, hn]
  have := power_inj he
  omega

def q : B →* B :=
  QuotientGroup.lift N (π.comp dilation.toMonoidHom) (by
    apply Subgroup.zpowers_le.mpr
    change π (dilation (z^3)) = 1
    rw [map_pow, cube, map_pow, map_pow, πcube, one_pow])

theorem qπ (a : A) : q (π a) = π (dilation a) := rfl

theorem q_onto : Function.Surjective q := by
  intro b
  obtain ⟨a,rfl⟩ := (show Function.Surjective π from QuotientGroup.mk'_surjective N) b
  exact ⟨π (dilation.symm a), by rw [qπ,dilation.apply_symm_apply]⟩

theorem q_small (b : B) (hb : q b = 1) : b = 1 ∨ b = π z ∨ b = π z * π z := by
  obtain ⟨a,rfl⟩ := (show Function.Surjective π from QuotientGroup.mk'_surjective N) b
  rw [qπ] at hb
  obtain ⟨n,hn⟩ := (πeq _).mp hb
  have ha : z ^ n = a := dilation.injective (by rw [map_zpow,cube,hn])
  rw [← ha,map_zpow]
  have e : (π z)^n = π z ^ (n%3) := by
    have h : n = 3*(n/3) + n%3 := by omega
    have t : π z ^ (3:ℤ) = 1 := (zpow_natCast _ 3).trans πcube
    conv => lhs; rw [h, zpow_add, zpow_mul, t, one_zpow, one_mul]
  rw [e]
  rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h|h|h
  · exact Or.inl (by rw [h,zpow_zero])
  · exact Or.inr (Or.inl (by rw [h,zpow_one]))
  · exact Or.inr (Or.inr (by rw [h,show π z ^ (2:ℤ) = π z ^ 2 from zpow_natCast _ 2, sq]))

def cover : Cover B where
  q := q
  onto := q_onto
  z := π z
  ne := πne
  central b := by
    obtain ⟨a,rfl⟩ := (show Function.Surjective π from QuotientGroup.mk'_surjective N) b
    exact (central a).map π
  cube := by simpa only [pow_succ, pow_zero, one_mul] using πcube
  killed := by rw [qπ,cube,map_pow,πcube]
  small := q_small

end Bridge
end Kourovka2147
end

/-!
# Root groups with labels from a group

These are the usual Steinberg relations over the group algebra in
characteristic two, written just on the basis elements. We include the
diagonal indices as dummy generators equal to the identity.
-/
@[expose] public section
namespace Kourovka2147

open scoped commutatorElement

abbrev I := Fin 8

theorem spare (i j k l : I) : ∃ m : I, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  have h : ({i,j,k,l} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 := Finset.card_insert_le i {j,k,l}
    have h2 := Finset.card_insert_le j {k,l}
    have h3 := Finset.card_insert_le k {l}
    rw [Finset.card_singleton] at h3
    omega
  obtain ⟨m,_,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨m, by simpa using hm⟩

noncomputable def mid (i j : I) : I := (spare i j i j).choose

theorem midL (i j : I) : i ≠ mid i j := (spare i j i j).choose_spec.1.symm
theorem midR (i j : I) : mid i j ≠ j := (spare i j i j).choose_spec.2.1

variable {B T : Type} [Group B] [Group T]

structure Laws (x : I → I → B → T) : Prop where
  diag : ∀ i b, x i i b = 1
  square : ∀ i j b, x i j b * x i j b = 1
  cm : ∀ {i j k l}, i ≠ l → j ≠ k → ∀ a b, Commute (x i j a) (x k l b)
  chain : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → ∀ a b,
    ⁅x i j a, x j k b⁆ = x i k (a*b)

structure Frame (x : I → I → B → T) : Prop extends Laws x where
  gen : ∀ S : Subgroup T, (∀ i j b, x i j b ∈ S) → ∀ g, g ∈ S
  lift : ∀ {U : Type} [Group U] (y : I → I → B → U), Laws y →
    ∃ φ : T →* U, ∀ i j b, φ (x i j b) = y i j b

namespace Words

variable {L : Type}

/-- Relations through length n. For commutation the bound applies separately
to both labels. For a product it applies to their total length. -/
structure Level (x : I → I → List L → T) (n : ℕ) : Prop where
  diag : ∀ i u, u.length ≤ n → x i i u = 1
  square : ∀ i j u, u.length ≤ n → x i j u * x i j u = 1
  cm : ∀ {i j k l}, i ≠ l → j ≠ k → ∀ u v, u.length ≤ n → v.length ≤ n →
    Commute (x i j u) (x k l v)
  chain : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → ∀ u v, u.length + v.length ≤ n →
    ⁅x i j u, x j k v⁆ = x i k (u ++ v)

structure Rec (x : I → I → List L → T) : Prop where
  diag : ∀ i u, x i i u = 1
  step : ∀ {i j}, i ≠ j → ∀ a v, 2 ≤ v.length →
    x i j (a :: v) = ⁅x i (mid i j) [a], x (mid i j) j v⁆

variable {x : I → I → List L → T} {n : ℕ} {i j k l : I}

/-- Move an internal cut on a word, changing the intermediate index. -/
theorem slide (h : Level x n)
    (ik : i ≠ k) (il : i ≠ l) (ij : i ≠ j) (kl : k ≠ l) (kj : k ≠ j) (lj : l ≠ j)
    (u v w : List L) (hu : 0 < u.length) (hw : 0 < w.length)
    (hlen : u.length + v.length + w.length = n + 1) :
    ⁅x i k u, x k j (v ++ w)⁆ = ⁅x i l (u ++ v), x l j w⁆ := by
  apply path (h.chain ik kl il u v (by omega)) (h.chain kl lj kj v w (by omega))
  · exact h.cm ij kl _ _ (by omega) (by omega)
  · exact h.cm ij kl.symm _ _ (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega)
  · exact h.cm lj kj.symm _ _ (by omega) (by rw [List.length_append]; omega)

end Words
end Kourovka2147
end

@[expose] public section
namespace Kourovka2147.Words

open scoped commutatorElement

variable {L T : Type} [Group T] {x : I → I → List L → T} {n : ℕ} {i j k l : I}

/-- At length at least three a cut after the first letter is independent
of its intermediate index. Compare both choices with a cut after two letters. -/
theorem head (r : Rec x) (h : Level x n)
    (ik : i ≠ k) (kj : k ≠ j) (ij : i ≠ j)
    (a : L) (v : List L) (hv : 2 ≤ v.length) (he : v.length = n) :
    ⁅x i k [a], x k j v⁆ = x i j (a :: v) := by
  rw [r.step ij a v hv]
  obtain ⟨l,li,lj,lk,lm⟩ := spare i j k (mid i j)
  cases v with
  | nil => simp at hv
  | cons b w =>
    rw [List.length_cons] at hv he
    exact (slide h ik li.symm ij lk.symm kj lj [a] [b] w (by simp)
      (by omega) (by simp; omega)).trans
      (slide h (midL i j) li.symm ij lm.symm (midR i j) lj [a] [b] w
        (by simp) (by omega) (by simp; omega)).symm

theorem positive (r : Rec x) (h : Level x n) (hn : 2 ≤ n)
    (ik : i ≠ k) (kj : k ≠ j) (ij : i ≠ j)
    (u v : List L) (hu : 0 < u.length) (hv : 0 < v.length)
    (he : u.length + v.length = n+1) :
    ⁅x i k u, x k j v⁆ = x i j (u ++ v) := by
  cases u with
  | nil => simp at hu
  | cons a w =>
    rw [List.length_cons] at he
    cases w with
    | nil =>
      rw [List.length_nil] at he
      exact head r h ik kj ij a v (by omega) (by omega)
    | cons b t =>
      obtain ⟨l,li,lj,lk,_⟩ := spare i j k k
      exact (slide h li.symm ik ij lk lj kj [a] (b::t) v (by simp)
        hv (by rw [List.length_singleton]; omega)).symm.trans
        (head r h li.symm lj ij a ((b::t) ++ v) (by rw [List.length_append]; omega)
          (by rw [List.length_append]; omega))

theorem longerCommutes (r : Rec x) (hs₀ : Level x n) (hn : 2 ≤ n)
    (il : i ≠ l) (jk : j ≠ k) (u v : List L) (hu : u.length ≤ n+1)
    (h : ∀ {p q}, p ≠ l → q ≠ k → ∀ t, t.length ≤ n →
      Commute (x p q t) (x k l v)) :
    Commute (x i j u) (x k l v) := by
  by_cases hs : u.length ≤ n
  · exact h il jk u hs
  by_cases ij : i = j
  · rw [ij,r.diag]; exact Commute.one_left _
  cases u with
  | nil => simp at hs
  | cons a t =>
    rw [List.length_cons] at hu hs
    obtain ⟨m,mi,mj,mk,ml⟩ := spare i j k l
    rw [← head r hs₀ mi.symm mj ij a t (by omega) (by omega)]
    exact (cmBr (h il mk [a] (by rw [List.length_singleton]; omega)).symm
      (h ml jk t (by omega)).symm).symm

theorem cmNext (r : Rec x) (h : Level x n) (hn : 2 ≤ n)
    (il : i ≠ l) (jk : j ≠ k) (u v : List L) (hu : u.length ≤ n+1)
    (hv : v.length ≤ n+1) : Commute (x i j u) (x k l v) := by
  apply longerCommutes r h hn il jk u v hu
  intro p q pl qk t ht
  apply Commute.symm
  apply longerCommutes r h hn qk.symm pl.symm v t hv
  exact fun a b w hw => h.cm a b _ _ hw ht

theorem squareNext (r : Rec x) (h : Level x n) (hn : 2 ≤ n)
    (i j : I) (u : List L) (hu : u.length ≤ n+1) : x i j u * x i j u = 1 := by
  by_cases hs : u.length ≤ n
  · exact h.square i j u hs
  by_cases ij : i = j
  · rw [ij,r.diag,one_mul]
  cases u with
  | nil => simp at hs
  | cons a t =>
    have ha : [a].length ≤ n := by rw [List.length_singleton]; omega
    have he := r.step ij a t (by rw [List.length_cons] at hs; omega)
    have hc : Commute (x i (mid i j) [a]) ⁅x i (mid i j) [a],x (mid i j) j t⁆ := by
      rw [← he]
      exact cmNext r h hn ij (midL i j).symm _ _ (by omega) hu
    rw [he, ← sq, hc.commutatorElement_pow_left, sq, h.square _ _ _ ha]
    simp

theorem chainNext (r : Rec x) (h : Level x n) (hn : 2 ≤ n)
    (ik : i ≠ k) (kj : k ≠ j) (ij : i ≠ j)
    (u v : List L) (he : u.length + v.length ≤ n+1) :
    ⁅x i k u, x k j v⁆ = x i j (u ++ v) := by
  by_cases hs : u.length + v.length ≤ n
  · exact h.chain ik kj ij _ _ hs
  have ht : u.length + v.length = n+1 := by omega
  obtain ⟨l,li,lj,lk,_⟩ := spare i j k k
  cases u with
  | nil =>
    cases v with
    | nil => simp at hs
    | cons a w =>
      rw [List.length_nil, List.length_cons] at ht
      have hw : w.length = n := by omega
      refine (path (h.chain ik lk.symm li.symm [] [a] (by simp; omega))
        (head r h lk.symm lj kj a w (by omega) hw) ?_ ?_ ?_).trans
        (head r h li.symm lj ij a w (by omega) hw)
      · exact h.cm ij lk.symm _ _ (by simp) (by omega)
      · exact cmNext r h hn ij lk _ _ (by simp) (by simp [hw])
      · exact cmNext r h hn lj kj.symm _ _ (by omega) (by simp [hw])
  | cons a w =>
    cases v with
    | cons b t => exact positive r h hn ik kj ij _ _ (by simp) (by simp) ht
    | nil =>
      rw [List.length_cons, List.length_nil] at ht
      have hw : w.length = n := by omega
      rw [List.append_nil]
      have hbc := h.chain lk kj lj w [] (by simp [hw])
      rw [List.append_nil] at hbc
      refine (path (head r h li.symm lk ik a w (by omega) hw) hbc
        ?_ ?_ ?_).symm.trans (head r h li.symm lj ij a w (by omega) hw)
      · exact h.cm ij lk _ _ (by simp; omega) (by simp)
      · exact cmNext r h hn ij lk.symm _ _ (by simp [hw]) (by omega)
      · exact h.cm kj lj.symm _ _ (by simp) (by omega)

theorem extend (r : Rec x) (h : Level x 2) (n : ℕ) : Level x (n+2) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ⟨fun i u _ => r.diag i u, squareNext r ih (by omega),
      fun a b => cmNext r ih (by omega) a b,
      fun a b c => chainNext r ih (by omega) a b c⟩

end Kourovka2147.Words
end

@[expose] public section
namespace Kourovka2147.Words

open scoped commutatorElement

variable {L T : Type} [Group T] {x : I → I → List L → T} {n : ℕ} {i j k l : I}

/-- An equality of labels at all positions is preserved by attaching
the same prefix and suffix. -/
theorem insertEq (r : Rec x) (h : Level x 2) {v w : List L}
    (e : ∀ i j, x i j v = x i j w) (u t : List L) (i j : I) :
    x i j (u ++ (v ++ t)) = x i j (u ++ (w ++ t)) := by
  have f : ∀ p q, x p q (v ++ t) = x p q (w ++ t) := by
    intro p q
    by_cases pq : p = q
    · rw [pq,r.diag,r.diag]
    have H := extend r h (v.length + w.length + t.length)
    rw [← H.chain (midL p q) (midR p q) pq _ _ (by omega), e,
      H.chain (midL p q) (midR p q) pq _ _ (by omega)]
  by_cases ij : i = j
  · rw [ij,r.diag,r.diag]
  have H := extend r h (u.length + v.length + w.length + t.length)
  rw [← H.chain (midL i j) (midR i j) ij _ _ (by rw [List.length_append]; omega), f,
    H.chain (midL i j) (midR i j) ij _ _ (by rw [List.length_append]; omega)]

variable {α : Type} {y : I → I → List (α × Bool) → T}

theorem toFree (r : Rec y) (h : Level y 2)
    (cancel : ∀ i j a b, y i j [(a,b),(a,!b)] = y i j []) :
    ∃ f : I → I → FreeGroup α → T, Laws f ∧ ∀ i j u, f i j (.mk u) = y i j u := by
  have he : ∀ i j u v, FreeGroup.Red.Step u v → y i j u = y i j v := by
    intro i j u v huv
    cases huv with
    | @not s t a b => exact insertEq r h (fun p q => cancel p q a b) s t i j
  let f : I → I → FreeGroup α → T := fun i j => Quot.lift (y i j) (he i j)
  refine ⟨f, ⟨?_,?_,?_,?_⟩, fun _ _ _ => rfl⟩
  · rintro i ⟨u⟩
    exact r.diag i u
  · rintro i j ⟨u⟩
    exact (extend r h u.length).square i j u (by omega)
  · rintro i j k l a b ⟨u⟩ ⟨v⟩
    exact (extend r h (u.length + v.length)).cm a b u v (by omega) (by omega)
  · rintro i j k a b c ⟨u⟩ ⟨v⟩
    exact (extend r h (u.length + v.length)).chain a b c u v (by omega)

end Kourovka2147.Words
end

/-!
# Descending the labels to a quotient group
-/
@[expose] public section
namespace Kourovka2147

open scoped commutatorElement

variable {F B T : Type} [Group F] [Group B] [Group T]
variable {x : I → I → F → T}

theorem Laws.descend (h : Laws x) (p : F →* B) (hp : Function.Surjective p)
    (ok : ∀ a b, p a = p b → ∀ i j, x i j a = x i j b) :
    ∃ y : I → I → B → T, Laws y ∧ ∀ i j b, y i j (p b) = x i j b := by
  let y : I → I → B → T := fun i j b => x i j (Function.surjInv hp b)
  have e : ∀ i j b, y i j (p b) = x i j b :=
    fun i j b => ok _ _ (Function.surjInv_eq hp (p b)) i j
  refine ⟨y, ⟨fun i _ => h.diag i _, fun i j _ => h.square i j _,
    fun a b _ _ => h.cm a b _ _, ?_⟩,e⟩
  intro i j k ij jk ik a b
  obtain ⟨u,rfl⟩ := hp a
  obtain ⟨v,rfl⟩ := hp b
  rw [← map_mul, e, e, e, h.chain ij jk ik]

namespace Words

theorem both (h : Laws x) {a b c d : F}
    (hab : ∀ i j, x i j a = x i j b) (hcd : ∀ i j, x i j c = x i j d) (i j : I) :
    x i j (a*c) = x i j (b*d) := by
  by_cases ij : i = j
  · rw [ij,h.diag,h.diag]
  rw [← h.chain (midL i j) (midR i j) ij, hab, hcd, h.chain (midL i j) (midR i j) ij]

def invisible (h : Laws x) : Subgroup F where
  carrier := {a | ∀ i j, x i j a = x i j 1}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} ha hb i j := by simpa using both h ha hb i j
  inv_mem' {a} ha i j := by
    have e := both h ha (c := a⁻¹) (d := a⁻¹) (fun _ _ => rfl) i j
    simpa using e.symm

theorem invNormal (h : Laws x) : (invisible h).Normal := by
  refine ⟨fun a ha g i j => ?_⟩
  have e := both h (both h (a := g) (b := g) (fun _ _ => rfl) ha)
    (c := g⁻¹) (d := g⁻¹) (fun _ _ => rfl) i j
  simpa using e

theorem toQuotient (h : Laws x) (p : F →* B) (hp : Function.Surjective p)
    (s : Set F) (hs : Subgroup.normalClosure s = p.ker)
    (rels : ∀ a ∈ s, ∀ i j, x i j a = x i j 1) :
    ∃ y : I → I → B → T, Laws y ∧ ∀ i j b, y i j (p b) = x i j b := by
  have := invNormal h
  have le : p.ker ≤ invisible h := hs ▸
    (show Subgroup.normalClosure s ≤ invisible h from
      Subgroup.normalClosure_le_normal (fun a ha => rels a ha))
  apply h.descend p hp
  intro a b e i j
  have hmem : a⁻¹ * b ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  have h' := both h (a := a) (b := a) (fun _ _ => rfl) (le hmem) i j
  simpa using h'.symm

end Words
end Kourovka2147
end

/-!
# A finite set of generators

Use words of lengths 0, 1 and 2 on the signed alphabet. Longer words
are abbreviations for successively nested commutators.
-/
@[expose] public section
namespace Kourovka2147.Words

open scoped commutatorElement

abbrev W (α : Type) := List (α × Bool)
abbrev Short (α : Type) := {u : W α // u.length ≤ 2}
abbrev X (α : Type) := I × I × Short α

variable {α B T : Type} [Group B] [Group T]

theorem finiteShort [Finite α] : Finite (Short α) := by
  let f : Short α → Option (α × Bool) × Option (α × Bool) :=
    fun u => (u.val[0]?,u.val[1]?)
  apply Finite.of_injective f
  rintro ⟨u,hu⟩ ⟨v,hv⟩ he
  apply Subtype.ext
  change u = v
  simp only [f,Prod.mk.injEq] at he
  apply List.ext_getElem?
  intro n
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl|rfl|h
  · exact he.1
  · exact he.2
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

noncomputable def term (i j : I) : W α → FreeGroup (X α)
  | [] => FreeGroup.of (i,j,⟨[],by simp⟩)
  | a :: u =>
    if h : (a::u).length ≤ 2 then FreeGroup.of (i,j,⟨a::u,h⟩)
    else if i = j then 1
    else ⁅FreeGroup.of ((i,mid i j,⟨[a],by simp⟩) : X α),term (mid i j) j u⁆

theorem short (i j : I) (u : W α) (h : u.length ≤ 2) :
    term i j u = FreeGroup.of (i,j,⟨u,h⟩) := by
  cases u with
  | nil => rw [term]
  | cons a u => rw [term,dite_eq_left h]

theorem long (i j : I) (a : α × Bool) (u : W α) (h : 2 ≤ u.length) :
    term i j (a :: u) =
      if i = j then 1 else ⁅term i (mid i j) [a],term (mid i j) j u⁆ := by
  rw [term,dite_eq_right (by rw [List.length_cons]; omega),short _ _ [a] (by simp)]

def assign (p : FreeGroup α →* B) (y : I → I → B → T) (v : X α) : T :=
  y v.1 v.2.1 (p (FreeGroup.mk v.2.2.val))

theorem eval (p : FreeGroup α →* B) {y : I → I → B → T} (hy : Laws y)
    (i j : I) (u : W α) :
    FreeGroup.lift (assign p y) (term i j u) = y i j (p (FreeGroup.mk u)) := by
  induction u generalizing i with
  | nil => rw [short i j [] (by simp),FreeGroup.lift_apply_of]; rfl
  | cons a u ih =>
    by_cases h : (a::u).length ≤ 2
    · rw [short i j _ h, FreeGroup.lift_apply_of]; rfl
    rw [long i j _ _ (by rw [List.length_cons] at h; omega)]
    by_cases ij : i = j
    · rw [ite_eq_left ij, map_one, ij, hy.diag]
    rw [ite_eq_right ij,map_commutatorElement,ih,short _ _ [a] (by simp),FreeGroup.lift_apply_of]
    change ⁅y i (mid i j) (p (FreeGroup.mk [a])), _⁆ = _
    rw [hy.chain (midL i j) (midR i j) ij, ← map_mul, FreeGroup.mul_mk]
    rfl

end Kourovka2147.Words
end

/-!
# Six finite families of relators

The first four give Level 2. The last two allow descent from words to the
finitely presented label group. A long label in the last family denotes
the nested commutator defined above.
-/
@[expose] public section
namespace Kourovka2147.Words

open scoped commutatorElement

variable {α B T : Type} [DecidableEq α] [Group B] [Group T]

abbrev Pair (α : Type) := {p : X α × X α // p.1.1 ≠ p.2.2.1 ∧ p.1.2.1 ≠ p.2.1}
abbrev Triple (α : Type) := {p : I × I × I × Short α × Short α //
  p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.1 ∧
  p.2.2.2.1.val.length + p.2.2.2.2.val.length ≤ 2}

noncomputable def rels (s : Set (FreeGroup α)) : Set (FreeGroup (X α)) :=
  Set.range (fun z : I × Short α => let (i,u) := z; term i i u.val) ∪
  Set.range (fun z : X α => let (i,j,u) := z; term i j u.val * term i j u.val) ∪
  Set.range (fun z : Pair α =>
    let ((i,j,u),(k,l,v)) := z.val
    ⁅term i j u.val,term k l v.val⁆) ∪
  Set.range (fun z : Triple α =>
    let (i,j,k,u,v) := z.val
    ⁅term i j u.val,term j k v.val⁆ * (term i k (u.val ++ v.val))⁻¹) ∪
  Set.range (fun z : I × I × α × Bool => let (i,j,a,b) := z;
    term i j [(a,b),(a,!b)] * (term i j ([] : W α))⁻¹) ∪
  Set.range (fun z : I × I × s => let (i,j,r) := z; term i j r.val.toWord * (term i j ([] : W α))⁻¹)

theorem relsFinite [Finite α] {s : Set (FreeGroup α)} (hs : s.Finite) : (rels s).Finite := by
  let _ : Finite s := hs
  let _ : Finite (Short α) := finiteShort
  unfold rels
  repeat' first | apply Set.Finite.union | apply Set.finite_range

def obey (x : I → I → W α → T) (s : Set (FreeGroup α)) : Prop :=
  Level x 2 ∧ (∀ i j a b, x i j [(a,b),(a,!b)] = x i j []) ∧
    ∀ i j r, r ∈ s → x i j r.toWord = x i j []

theorem rels_iff (s : Set (FreeGroup α)) (f : FreeGroup (X α) →* T) :
    (∀ g ∈ rels s, f g = 1) ↔ obey (fun i j u => f (term i j u)) s := by
  simp only [rels,Set.forall_mem_union,Set.forall_mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨hd,hs⟩,hc⟩,hm⟩,hi⟩,hr⟩
    refine ⟨⟨fun i u hu => hd (i,⟨u,hu⟩), ?_, ?_, ?_⟩,?_,?_⟩
    · intro i j u hu
      simpa only [map_mul] using hs (i,j,⟨u,hu⟩)
    · intro i j k l il jk u v hu hv
      simpa only [map_commutatorElement,commutatorElement_eq_one_iff_commute] using
        hc ⟨((i,j,⟨u,hu⟩),(k,l,⟨v,hv⟩)),il,jk⟩
    · intro i j k ij jk ik u v huv
      simpa only [map_mul,map_inv,map_commutatorElement,mul_inv_eq_one] using
        hm ⟨(i,j,k,⟨u,by omega⟩,⟨v,by omega⟩),ij,jk,ik,huv⟩
    · intro i j a b
      simpa only [map_mul,map_inv,mul_inv_eq_one] using hi (i,j,a,b)
    · intro i j r hr'
      simpa only [map_mul,map_inv,mul_inv_eq_one] using hr (i,j,⟨r,hr'⟩)
  · rintro ⟨h,hi,hr⟩
    refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · rintro ⟨i,u,hu⟩
      exact h.diag i u hu
    · rintro ⟨i,j,u,hu⟩
      simpa only [map_mul] using h.square i j u hu
    · rintro ⟨⟨⟨i,j,u,hu⟩,⟨k,l,v,hv⟩⟩,il,jk⟩
      simpa only [map_commutatorElement,commutatorElement_eq_one_iff_commute] using
        h.cm il jk u v hu hv
    · rintro ⟨⟨i,j,k,u,v⟩,ij,jk,ik,huv⟩
      simpa only [map_mul,map_inv,map_commutatorElement,mul_inv_eq_one] using
        h.chain ij jk ik u.val v.val huv
    · rintro ⟨i,j,a,b⟩
      simpa only [map_mul,map_inv,mul_inv_eq_one] using hi i j a b
    · rintro ⟨i,j,r,hr'⟩
      simpa only [map_mul,map_inv,mul_inv_eq_one] using hr i j r hr'

end Kourovka2147.Words
end

/-!
# Existence of the finitely presented group with the universal property
-/
@[expose] public section
namespace Kourovka2147.Words

open scoped commutatorElement

variable {α B T : Type} [DecidableEq α] [Group B] [Group T]

theorem giveRelations (p : FreeGroup α →* B) {s : Set (FreeGroup α)}
    (hs : Subgroup.normalClosure s = p.ker) {y : I → I → B → T} (h : Laws y) :
    ∀ g ∈ rels s, FreeGroup.lift (assign p y) g = 1 := by
  apply (rels_iff s _).mpr
  simp only [eval p h]
  refine ⟨⟨fun i _ _ => h.diag i _,fun i j _ _ => h.square i j _,
    fun a b _ _ _ _ => h.cm a b _ _,?_⟩,?_,?_⟩
  · intro i j k ij jk ik u v _
    rw [h.chain ij jk ik,← map_mul,FreeGroup.mul_mk]
  · intro i j a b
    have he : FreeGroup.mk [(a,b),(a,!b)] = FreeGroup.mk [] :=
      Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))
    simp only [he]
  · intro i j r hr
    have hker : r ∈ p.ker := hs ▸ Subgroup.subset_normalClosure hr
    simp only [FreeGroup.mk_toWord, ← FreeGroup.one_eq_mk, map_one,MonoidHom.mem_ker.mp hker]

variable (s : Set (FreeGroup α))

abbrev P := PresentedGroup (rels s)

noncomputable def root (i j : I) (u : W α) : P s := PresentedGroup.mk (rels s) (term i j u)

theorem root_obey : obey (root s) s :=
  (rels_iff s _).mp fun _ h => PresentedGroup.one_of_mem h

theorem root_rec : Rec (root s) := by
  constructor
  · intro i u
    by_cases hu : u.length ≤ 2
    · exact (root_obey s).1.diag i u hu
    cases u with
    | nil => simp at hu
    | cons a v =>
      rw [root, long i i _ _ (by rw [List.length_cons] at hu; omega),ite_eq_left rfl,map_one]
  · intro i j ij a v hv
    simp only [root, long i j a v hv, ite_eq_right ij, map_commutatorElement]

theorem universal (p : FreeGroup α →* B) (hp : Function.Surjective p)
    (hs : Subgroup.normalClosure s = p.ker) :
    ∃ x : I → I → B → P s, Frame x := by
  obtain ⟨h2,hi,hr⟩ := root_obey s
  obtain ⟨f,hf,hf'⟩ := toFree (root_rec s) h2 hi
  have hr' : ∀ a ∈ s, ∀ i j, f i j a = f i j 1 := by
    intro a ha i j
    have eq := hr i j a ha
    rw [← hf', ← hf',FreeGroup.mk_toWord] at eq
    exact eq
  obtain ⟨x,hx,hx'⟩ := toQuotient hf p hp s hs hr'
  have label : ∀ i j u, x i j (p (FreeGroup.mk u)) = root s i j u :=
    fun i j u => (hx' i j _).trans (hf' i j u)
  refine ⟨x,hx,?_,?_⟩
  · intro S hS
    apply PresentedGroup.generated_by
    rintro ⟨i,j,u,hu⟩
    have h := hS i j (p (FreeGroup.mk u))
    rw [label,root,short i j u hu] at h
    exact h
  · intro U _ y hy
    refine ⟨PresentedGroup.toGroup (giveRelations p hs hy),?_⟩
    intro i j b
    obtain ⟨⟨u⟩,rfl⟩ := hp b
    change PresentedGroup.toGroup (giveRelations p hs hy) (x i j (p (FreeGroup.mk u))) = _
    rw [label]
    exact eval p hy i j u

theorem existence (h : Group.IsFinitelyPresented B) :
    ∃ (G : Type) (_ : Group G) (x : I → I → B → G), Group.IsFinitelyPresented G ∧ Frame x := by
  obtain ⟨n,p,hp,s,hs,he⟩ := h.out
  let _ : Finite (Short (Fin n)) := finiteShort
  obtain ⟨x,hx⟩ := universal s p hp he
  exact ⟨P s,inferInstance,x,fpPresented (relsFinite hs),hx⟩

end Kourovka2147.Words
end

@[expose] public section
namespace Kourovka2147

open scoped commutatorElement

variable {B G : Type} [Group B] [Group G] {x : I → I → B → G}
variable {i j k l : I}

/-- Distribute a commutator over a product when the conjugation is trivial. -/
theorem brR {u v w : G} (h : Commute v ⁅u,w⁆) :
    ⁅u,v*w⁆ = ⁅u,v⁆ * ⁅u,w⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ v ⁅u,w⁆, h.eq, ← mul_assoc _ ⁅u,w⁆ v,
    mul_inv_cancel_right]

theorem brL {u v w : G} (h : Commute u ⁅v,w⁆) :
    ⁅u*v,w⁆ = ⁅v,w⁆ * ⁅u,w⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,h.eq,mul_inv_cancel_right]

theorem Laws.parallel (h : Laws x) (i j : I) (a b : B) :
    Commute (x i j a) (x i j b) := by
  by_cases ij : i = j
  · rw [ij,h.diag]; exact Commute.one_left _
  exact h.cm ij (Ne.symm ij) _ _

namespace Cover

variable (c : Cover B)

/-- The element with label equal to the sum over a coset of the kernel. -/
def avg (x : I → I → B → G) (i j : I) (a : B) :=
  x i j a * x i j (a*c.z) * x i j (a*c.z*c.z)

theorem cmRight (h : Laws x) (il : i ≠ l) (jk : j ≠ k) (a b : B) :
    Commute (x i j a) (c.avg x k l b) :=
  ((h.cm il jk a _).mul_right (h.cm il jk a _)).mul_right (h.cm il jk a _)

theorem cmAvg (h : Laws x) (il : i ≠ l) (jk : j ≠ k) (a b : B) :
    Commute (c.avg x i j a) (c.avg x k l b) :=
  ((c.cmRight h il jk _ b).mul_left (c.cmRight h il jk _ b)).mul_left (c.cmRight h il jk _ b)

theorem rightCoset (h : Laws x) (i j : I) (a : B) :
    c.avg x i j (a*c.z) = c.avg x i j a := by
  have e : a*c.z*c.z*c.z = a := by rw [mul_assoc a, mul_assoc a, c.cube, mul_one]
  have m := (h.parallel i j a (a*c.z)).mul_right (h.parallel i j a (a*c.z*c.z))
  unfold avg
  rw [e,← m.eq,← mul_assoc (x i j a)]

theorem coset (h : Laws x) (a b : B) (eq : c.q a = c.q b) (i j : I) :
    c.avg x i j a = c.avg x i j b := by
  have hk : c.q (a⁻¹ * b) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
  have he : b = a * (a⁻¹*b) := (mul_inv_cancel_left a b).symm
  rcases c.small _ hk with h0 | h1 | h2
  · rw [he,h0,mul_one]
  · rw [he,h1,c.rightCoset h]
  · rw [he,h2,← mul_assoc,c.rightCoset h,c.rightCoset h]

theorem sqAvg (h : Laws x) (i j : I) (a : B) :
    c.avg x i j a * c.avg x i j a = 1 := by
  have sq (u v : G) (cm : Commute u v) (hu : u*u = 1) (hv : v*v = 1) :
      u*v*(u*v) = 1 := by
    rw [← sq,cm.mul_pow,sq,sq,hu,hv,one_mul]
  exact sq _ _ ((h.parallel i j _ _).mul_left (h.parallel i j _ _))
    (sq _ _ (h.parallel i j _ _) (h.square _ _ _) (h.square _ _ _)) (h.square _ _ _)

theorem right (h : Laws x) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : B) :
    ⁅x i j a, c.avg x j k b⁆ = c.avg x i k (a*b) := by
  unfold avg
  rw [brR,brR,h.chain ij jk ik,h.chain ij jk ik,h.chain ij jk ik]
  · simp only [mul_assoc]
  · rw [h.chain ij jk ik]; exact h.cm jk ik.symm _ _
  · rw [h.chain ij jk ik]; exact (h.cm jk ik.symm _ _).mul_left (h.cm jk ik.symm _ _)

theorem shift (a b : B) : a*c.z*b = a*b*c.z := by
  rw [mul_assoc,(c.central b).symm.eq,← mul_assoc]

theorem left (h : Laws x) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : B) :
    ⁅c.avg x i j a, x j k b⁆ = c.avg x i k (a*b) := by
  unfold avg
  rw [brL,brL,h.chain ij jk ik,h.chain ij jk ik,h.chain ij jk ik]
  · rw [c.shift,c.shift,c.shift]
    rw [((h.parallel i k _ _).mul_right (h.parallel i k _ _)).eq]
    rw [(h.parallel i k (a*b*c.z) (a*b)).eq]
  · rw [h.chain ij jk ik]; exact h.cm ik ij.symm _ _
  · rw [h.chain ij jk ik]; exact (h.cm ik ij.symm _ _).mul_left (h.cm ik ij.symm _ _)

theorem avgLaws (h : Laws x) : Laws (c.avg x) := by
  refine ⟨?_, c.sqAvg h, fun a b => c.cmAvg h a b, ?_⟩
  · intro i b
    simp only [avg,h.diag,one_mul]
  · intro i j k ij jk ik a b
    have e : ∀ d, ⁅c.avg x i j a, x j k d⁆ = c.avg x i k (a*d) :=
      c.left h ij jk ik a
    have aux : ∀ d t, Commute (x j k d) ⁅c.avg x i j a, x j k t⁆ := by
      intro d t
      rw [e]
      exact c.cmRight h jk ik.symm _ _
    change ⁅_, x j k b * x j k (b*c.z) * x j k (b*c.z*c.z)⁆ = _
    rw [brR ((aux _ _).mul_left (aux _ _)),brR (aux _ _),e,e,e,
      ← mul_assoc a b,← mul_assoc a (b*c.z),← mul_assoc a b,
      c.rightCoset h,c.rightCoset h,c.rightCoset h,c.sqAvg h,one_mul]

theorem image (h : Laws x) (π : G →* G)
    (e : ∀ i j b, π (x i j b) = x i j (c.q b)) (i j : I) (b : B) :
    π (c.avg x i j b) = x i j (c.q b) := by
  unfold avg
  rw [map_mul,map_mul,e,e,e,map_mul,map_mul,map_mul,c.killed,mul_one,mul_one,
    h.square,one_mul]

end Cover

end Kourovka2147
end

@[expose] public section
namespace Kourovka2147

open scoped commutatorElement

variable {B G : Type} [Group B] [Group G] {x : I → I → B → G}
variable {i j k l : I}

theorem sameBracket {a b c : G} (h : ⁅a,c⁆ = ⁅b,c⁆) : Commute (b⁻¹*a) c := by
  rw [commutatorElement_def,commutatorElement_def] at h
  have e := mul_right_cancel h
  change _ * c = c * _
  calc
    _ = b⁻¹ * (a*c*a⁻¹) * a := by group
    _ = c * (b⁻¹*a) := by rw [e]; group

namespace Cover

variable (c : Cover B)

def diff (x : I → I → B → G) (i j : I) (a : B) :=
  (c.avg x i j a)⁻¹ * x i j a

theorem mixedEasy (h : Laws x) (i j k l : I) (e : i ≠ l ∨ j ≠ k) (a b : B) :
    Commute (c.diff x i j a) (c.avg x k l b) := by
  have ha := c.avgLaws h
  by_cases ij : i = j
  · rw [diff,ij,h.diag,ha.diag,inv_one,one_mul]; exact Commute.one_left _
  by_cases kl : k = l
  · rw [kl,ha.diag]; exact Commute.one_right _
  by_cases il : i = l
  · subst l
    have kj : k ≠ j := Ne.symm (e.resolve_left (by simp))
    apply sameBracket
    rw [← commutatorElement_inv,← commutatorElement_inv (c.avg x k i b),
      c.left h kl ij kj,ha.chain kl ij kj]
  by_cases jk : j = k
  · subst k
    apply sameBracket
    rw [c.right h ij kl il,ha.chain ij kl il]
  exact (ha.cm il jk a b).inv_left.mul_left (c.cmRight h il jk a b)

/-- The opposite-root case cannot be discarded. Express the averaged
generator as a bracket on a path avoiding that opposite pair. -/
theorem mixed (h : Laws x) (i j k l : I) (a b : B) :
    Commute (c.diff x i j a) (c.avg x k l b) := by
  by_cases e : i ≠ l ∨ j ≠ k
  · exact c.mixedEasy h i j k l e a b
  push Not at e
  obtain ⟨rfl,rfl⟩ := e
  by_cases ij : i = j
  · rw [ij,(c.avgLaws h).diag]; exact Commute.one_right _
  have he := (c.avgLaws h).chain (midL j i) (midR j i) (Ne.symm ij) 1 b
  rw [one_mul] at he
  rw [← he]
  exact cmBr (c.mixedEasy h _ _ _ _ (.inl (midR j i).symm) _ _)
    (c.mixedEasy h _ _ _ _ (.inr (midL j i)) _ _)

end Cover

end Kourovka2147
end

@[expose] public section
namespace Kourovka2147

open scoped commutatorElement

variable {B G : Type} [Group B] [Group G] {x : I → I → B → G}
variable {i j k l : I}

namespace Split

variable (π σ : G →* G)

def rest (a : G) := (σ (π a))⁻¹ * a

theorem recover (a : G) : σ (π a) * rest π σ a = a :=
  mul_inv_cancel_left _ _

def good : Subgroup G where
  carrier := {a | ∀ b, Commute (rest π σ a) (σ b)}
  one_mem' b := by
    rw [rest,map_one,map_one,inv_one,one_mul]
    exact Commute.one_left _
  mul_mem' {a b} ha hb := by
    have e : rest π σ (a*b) = rest π σ a * rest π σ b := by
      calc
        _ = (σ (π b))⁻¹ * rest π σ a * b := by
          unfold rest
          rw [map_mul,map_mul,mul_inv_rev]
          group
        _ = _ := by rw [(ha (π b)).inv_right.symm.eq,mul_assoc]; rfl
    intro y
    rw [e]
    exact (ha y).mul_left (hb y)
  inv_mem' {a} ha := by
    have e : rest π σ a⁻¹ = (rest π σ a)⁻¹ := by
      calc
        _ = σ (π a) * (rest π σ a)⁻¹ * (σ (π a))⁻¹ := by
          unfold rest
          rw [map_inv,map_inv]
          group
        _ = _ := by rw [(ha (π a)).inv_left.symm.eq,mul_inv_cancel_right]
    intro y
    rw [e]
    exact (ha y).inv_left

theorem product (sec : ∀ b, π (σ b) = b)
    (comm : ∀ (h : π.ker) b, Commute (h:G) (σ b)) :
    Nonempty (G ≃* G × π.ker) := by
  let f : G × π.ker →* G := MonoidHom.mk' (fun t => σ t.1 * t.2.val) (by
    rintro ⟨a,h⟩ ⟨b,k⟩
    change σ (a*b) * ((h*k : π.ker) : G) = σ a * h.val * (σ b * k.val)
    rw [map_mul,Subgroup.coe_mul,← mul_assoc, mul_assoc (σ a) (σ b),(comm h b).symm.eq,
      ← mul_assoc, mul_assoc _ (σ b)])
  have e (a : G) (h : π.ker) : π (f (a,h)) = a := by
    change π (σ a * h.val) = a
    rw [map_mul,sec,MonoidHom.mem_ker.mp h.property,mul_one]
  have bi : Function.Bijective f := by
    constructor
    · rintro ⟨a,h⟩ ⟨b,k⟩ he
      have eq : a = b := by rw [← e a h,he,e]
      subst b
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show σ a * h.val = σ a * k.val from he)))
    · intro a
      have hm : rest π σ a ∈ π.ker := by
        rw [MonoidHom.mem_ker,rest,map_mul,map_inv,sec,inv_mul_cancel]
      exact ⟨(π a,⟨rest π σ a,hm⟩),recover π σ a⟩
  exact ⟨(MulEquiv.ofBijective f bi).symm⟩

end Split

namespace Cover

variable (c : Cover B)

theorem endo (h : Frame x) :
    ∃ π : G →* G, ∀ i j b, π (x i j b) = x i j (c.q b) := by
  apply h.lift (fun i j b => x i j (c.q b))
  exact ⟨fun i _ => h.diag i _, fun i j _ => h.square i j _, fun a b _ _ => h.cm a b _ _,
    fun ij jk ik a b => (h.chain ij jk ik _ _).trans (congrArg _ (map_mul c.q a b).symm)⟩

theorem split (h : Frame x) (π : G →* G)
    (e : ∀ i j b, π (x i j b) = x i j (c.q b)) : Nonempty (G ≃* G × π.ker) := by
  obtain ⟨y,hy,ey⟩ := (c.avgLaws h.toLaws).descend c.q c.onto (c.coset h.toLaws)
  obtain ⟨σ,eσ⟩ := h.lift y hy
  have σq : ∀ i j b, σ (x i j (c.q b)) = c.avg x i j b :=
    fun i j b => (eσ i j _).trans (ey i j b)
  apply Split.product π σ
  · refine h.gen ((π.comp σ).eqLocus (MonoidHom.id G)) ?_
    intro i j b
    obtain ⟨a,rfl⟩ := c.onto b
    change π (σ (x i j (c.q a))) = x i j (c.q a)
    rw [σq,c.image h.toLaws π e]
  · have all : ∀ g, g ∈ Split.good π σ := by
      apply h.gen
      intro i j a
      change ∀ b, Commute ((σ (π (x i j a)))⁻¹ * x i j a) (σ b)
      rw [e,σq]
      let S := (Subgroup.centralizer ({c.diff x i j a} : Set G)).comap σ
      have hall : ∀ g, g ∈ S := by
        apply h.gen
        intro k l b
        obtain ⟨t,rfl⟩ := c.onto b
        apply Subgroup.mem_comap.mpr
        rw [Subgroup.mem_centralizer_singleton_iff, σq]
        exact (c.mixed h.toLaws i j k l a t).symm.eq
      exact fun b => (show Commute (σ b) (c.diff x i j a) from
        Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_comap.mp (hall b))).symm
    intro k b
    have hc : Commute ((σ (π k.val))⁻¹ * k.val) (σ b) := all k.val b
    rwa [MonoidHom.mem_ker.mp k.property,map_one,inv_one,one_mul] at hc

end Cover

end Kourovka2147
end

@[expose] public section
namespace Kourovka2147

open scoped commutatorElement

variable {B G : Type} [Group B] [Group G] {x : I → I → B → G}
variable {i j k l : I}

namespace Action

/-- Binary functions on eight copies of the label group. -/
abbrev V (B : Type) := I → B → Bool

def trans (i j : I) (a : B) (v : V B) (r : I) (b : B) : Bool :=
  if r = i ∧ i ≠ j then v r b ^^ v j (b*a) else v r b

theorem twice (i j : I) (a : B) (v : V B) : trans i j a (trans i j a v) = v := by
  funext r b
  by_cases h : r = i ∧ i ≠ j
  · simp [trans,h,Ne.symm h.2]
  · simp only [trans,ite_eq_right h]

def perm (i j : I) (a : B) : Equiv.Perm (V B) :=
  ⟨trans i j a,trans i j a,twice i j a,twice i j a⟩

theorem commutes (il : i ≠ l) (jk : j ≠ k) (a b : B) :
    Commute (perm i j a) (perm k l b) := by
  apply Equiv.Perm.ext
  intro v
  change trans i j a (trans k l b v) = trans k l b (trans i j a v)
  funext r g
  simp only [trans,il.symm,jk,false_and,ite_false]
  split <;> split <;> first | rfl | exact Bool.xor_right_comm _ _ _

theorem chain (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : B) :
    ⁅perm i j a, perm j k b⁆ = perm i k (a*b) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Equiv.Perm.ext
  intro v
  change trans i j a (trans j k b v) = trans i k (a*b) (trans j k b (trans i j a v))
  funext r g
  by_cases h : r = i
  · simp [trans,h,ij,jk,ik,ik.symm,jk.symm,mul_assoc]
  · simp [trans,h,ik.symm]

theorem laws : Laws (perm (B := B)) := by
  refine ⟨?_,?_,fun a b => commutes a b,fun a b c => chain a b c⟩
  · intro i a
    apply Equiv.Perm.ext
    intro v
    change trans i i a v = v
    funext r b
    simp [trans]
  · intro i j a
    exact Equiv.Perm.ext (twice i j a)

theorem distinguish {a : B} (ha : a ≠ 1) : perm 0 1 a ≠ perm 0 1 1 := by
  classical
  let v : V B := fun i b => decide (i = 1 ∧ b = 1)
  intro he
  have e := congrArg (fun p : Equiv.Perm (V B) => p v 0 1) he
  change trans 0 1 a v 0 1 = trans 0 1 1 v 0 1 at e
  simp [trans,v,ha] at e

end Action

theorem Cover.nontrivial (c : Cover B) (h : Frame x) (π : G →* G)
    (e : ∀ i j b, π (x i j b) = x i j (c.q b)) : Nontrivial π.ker := by
  obtain ⟨ρ,hρ⟩ := h.lift Action.perm Action.laws
  let d := x 0 1 c.z * (x 0 1 1)⁻¹
  have hd : d ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    unfold d
    rw [map_mul,map_inv,e,e,c.killed,map_one,mul_inv_cancel]
  refine ⟨⟨⟨d,hd⟩,1,?_⟩⟩
  intro h1
  have he : d = 1 := congrArg Subtype.val h1
  have he' := congrArg ρ (mul_inv_eq_one.mp he)
  rw [hρ,hρ] at he'
  exact Action.distinguish c.ne he'

end Kourovka2147
end

/-!
# Kourovka Notebook 21.47

A finitely presented group is isomorphic to a proper direct product
of itself with a nontrivial group.
-/
@[expose] public section
namespace Kourovka2147

theorem fromCover {B : Type} [Group B] (fp : Group.IsFinitelyPresented B) (c : Cover B) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Group.IsFinitelyPresented G ∧ Nontrivial H ∧ Nonempty (G ≃* G × H) := by
  obtain ⟨G,g,x,hg,hx⟩ := Words.existence fp
  obtain ⟨π,e⟩ := c.endo hx
  exact ⟨G,π.ker,g,inferInstance,hg,c.nontrivial hx π e,c.split hx π e⟩

/-- An affirmative answer to problem 21.47. -/
theorem answer :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Group.IsFinitelyPresented G ∧ Nontrivial H ∧ Nonempty (G ≃* G × H) :=
  fromCover Bridge.b_fp Bridge.cover

end Kourovka2147
end
