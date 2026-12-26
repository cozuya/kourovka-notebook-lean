module
public import Field
@[expose] public section
noncomputable section

/-
Refining block positions to individual positions. The inter-block generators
already satisfy the required relations on matrix units, even for opposite
blocks with disjoint endpoints (orth). Define a refined root as a commutator
through a spare block. The identity br_assoc permits changing the spare block
and collecting both scalars onto one edge. This proves independence of choices
and gives all three relations, including those within a block.
-/
namespace K745
open scoped commutatorElement
open Matrix MulAut
variable {G T J : Type} [Group G] [Ring T] {a b c : G}

theorem br_assoc (h : Commute a c) (h' : Commute ⁅a,b⁆ ⁅b,c⁆) (h'' : Commute c ⁅b,c⁆) :
    ⁅⁅a,b⁆,c⁆ = ⁅a,⁅b,c⁆⁆ := by
  symm; apply comm_cj
  rw [map_commutatorElement,cj h,cj_comm (a := a) (b := b) rfl,br_mul h',
    (cm_br h'.symm h''.symm).eq]

abbrev Idx := Fin 5

theorem spare (i j k l : Idx) : ∃ m : Idx, i ≠ m ∧ j ≠ m ∧ k ≠ m ∧ l ≠ m := by
  by_contra! h
  have a := h 0; have b := h 1; have c := h 2; have d := h 3; have e := h 4
  grind

namespace ST
variable (s : ST Idx T G) {i j k l : Idx}

theorem orth (ij : i ≠ j) (kl : k ≠ l) (a b : T) (ab : j = k → a*b = 0)
    (ba : i = l → b*a = 0) (z : i = l → j = k → ∃ e, a*e = a ∧ e*b = 0) : Commute (s.x i j a) (s.x k l b) := by
  by_cases jk : j = k
  · subst k
    by_cases il : i = l
    · subst l
      obtain ⟨m,im,jm,_⟩ := spare i j i j
      obtain ⟨u,hu,he⟩ := z rfl rfl
      have e := s.br im jm.symm ij a u
      rw [hu] at e
      -- Factor a using a supported idempotent when available.
      rw [← e]; apply Commute.symm; apply cm_br
      · rw [← commutatorElement_eq_one_iff_commute,s.br kl im jm,ba rfl,s.zero jm]
      rw [← commutatorElement_eq_one_iff_commute,← commutatorElement_inv,s.br jm.symm kl im.symm,he,s.zero im.symm,inv_one]
    rw [← commutatorElement_eq_one_iff_commute,s.br ij kl il,ab rfl,s.zero il]
  by_cases il : i = l
  · subst l; apply Commute.symm
    rw [← commutatorElement_eq_one_iff_commute,s.br kl ij (Ne.symm jk),ba rfl,s.zero (Ne.symm jk)]
  exact s.cm ij kl jk il _ _

abbrev BJ (D : Type) := Idx × D
variable {D F : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Field F]
  (r : ST Idx (Matrix D D F) G) {p q u v z y : BJ D}

def raw (p q : BJ D) (t : F) := r.x p.1 q.1 (single p.2 q.2 t)

omit [Fintype D] [DecidableEq D] in
theorem free (p q u v : BJ D) : ∃ z : BJ D, p.1 ≠ z.1 ∧ q.1 ≠ z.1 ∧ u.1 ≠ z.1 ∧ v.1 ≠ z.1 := by
  obtain ⟨m,h⟩ := spare p.1 q.1 u.1 v.1
  exact ⟨(m,Classical.arbitrary D),h⟩

omit [Nonempty D] in
theorem rcm (pq : p.1 ≠ q.1) (uv : u.1 ≠ v.1) (qu : q ≠ u) (pv : p ≠ v) (a b : F) :
    Commute (r.raw p q a) (r.raw u v b) := by
  apply r.orth pq uv
  · exact fun e => single_mul_single_of_ne _ _ _ _ (fun h => qu (Prod.ext e h)) _
  · exact fun e => single_mul_single_of_ne _ _ _ _ (fun h => pv (Prod.ext e h.symm)) _
  intro _ h
  refine ⟨single q.2 q.2 1,by rw [single_mul_single_same,mul_one],?_⟩
  exact single_mul_single_of_ne _ _ _ _ (fun e => qu (Prod.ext h e)) _

omit [Nonempty D] in
theorem rbr (pq : p.1 ≠ q.1) (qu : q.1 ≠ u.1) (pu : p.1 ≠ u.1) (a b : F) :
    ⁅r.raw p q a,r.raw q u b⁆ = r.raw p u (a*b) := by
  rw [raw,raw,r.br pq qu pu,single_mul_single_same]; rfl

omit [Nonempty D] in
theorem move (pq : p ≠ q) (pz : p.1 ≠ z.1) (qz : q.1 ≠ z.1) (py : p.1 ≠ y.1)
    (qy : q.1 ≠ y.1) (zy : z.1 ≠ y.1) (a b : F) :
    ⁅r.raw p z a,r.raw z q b⁆ = ⁅r.raw p y (a*b),r.raw y q 1⁆ := by
  have eq := r.rbr zy qy.symm qz.symm b 1
  rw [mul_one] at eq
  rw [← eq,← br_assoc, r.rbr pz zy py]
  · exact r.rcm pz qy.symm (fun e => zy (congrArg Prod.fst e)) pq _ _
  · rw [eq,r.rbr pz zy py]; exact r.rcm py qz.symm (fun e => zy (congrArg Prod.fst e.symm)) pq _ _
  · rw [eq]; exact r.rcm qy.symm qz.symm (fun e => qz (congrArg Prod.fst e))
      (fun e => qy (congrArg Prod.fst e.symm)) _ _

def fine (p q : BJ D) (a : F) :=
  let z := (free p q p q).choose
  ⁅r.raw p z a,r.raw z q 1⁆

theorem factor (pq : p ≠ q) (pz : p.1 ≠ z.1) (qz : q.1 ≠ z.1) (a b : F) :
    ⁅r.raw p z a,r.raw z q b⁆ = r.fine p q (a*b) := by
  have x := (free p q p q).choose_spec.1; have hx := (free p q p q).choose_spec.2.1
  let w := (free p q p q).choose
  obtain ⟨y,py,qy,zy,wy⟩ := free p q z w
  rw [r.move pq pz qz py qy zy,fine,r.move pq x hx py qy wy,mul_one]

theorem fine_eq (pq : p.1 ≠ q.1) (a : F) : r.fine p q a = r.raw p q a := by
  obtain ⟨z,pz,qz,_⟩ := free p q p q
  have h := r.factor (p := p) (q := q) (fun e => pq (congrArg Prod.fst e)) pz qz a 1
  rwa [r.rbr pz qz.symm pq,mul_one,eq_comm] at h

theorem decomp (pq : p ≠ q) (pz : p.1 ≠ z.1) (qz : q.1 ≠ z.1) (a : F) :
    r.fine p q a = ⁅r.raw p z a,r.raw z q 1⁆ := by rw [r.factor pq pz qz,mul_one]

theorem fcm (pq : p ≠ q) (uv : u ≠ v) (qu : q ≠ u) (pv : p ≠ v) (a b : F) :
    Commute (r.fine p q a) (r.fine u v b) := by
  obtain ⟨z,pz,qz,uz,vz⟩ := free p q u v
  rw [r.decomp pq pz qz]
  have h {l m : BJ D} (lm : l.1 ≠ m.1) (mu : m ≠ u) (lv : l ≠ v) (t : F) :
      Commute (r.raw l m t) (r.fine u v b) := by
    obtain ⟨w,lw,mw,uw,vw⟩ := free l m u v
    rw [r.decomp uv uw vw]
    exact cm_br (r.rcm lm uw mu (fun e => lw (congrArg Prod.fst e)) _ _)
      (r.rcm lm vw.symm (fun e => mw (congrArg Prod.fst e)) lv _ _)
  exact (cm_br (h pz (fun e => uz (congrArg Prod.fst e.symm)) pv _).symm
    (h qz.symm qu (fun e => vz (congrArg Prod.fst e.symm)) _).symm).symm

theorem fext (pq : p ≠ q) (qu : q.1 ≠ u.1) (pu : p.1 ≠ u.1) (a b : F) :
    ⁅r.fine p q a,r.fine q u b⁆ = r.fine p u (a*b) := by
  obtain ⟨z,pz,qz,uz,_⟩ := free p q u u
  have neq {x y : BJ D} (h : x.1 ≠ y.1) : x ≠ y := fun e => h (congrArg Prod.fst e)
  rw [r.decomp pq pz qz,r.fine_eq qu,r.fine_eq pu,br_assoc,r.rbr qz.symm qu uz.symm,
    one_mul,r.rbr pz uz.symm pu]
  · exact r.rcm pz qu (neq qz).symm (neq pu) _ _
  · rw [r.rbr qz.symm qu uz.symm,← r.decomp pq pz qz,← r.fine_eq uz.symm]
    exact r.fcm pq (neq uz).symm (neq qz) (neq pu) _ _
  · rw [r.rbr qz.symm qu uz.symm]; exact r.rcm qu uz.symm (neq uz) (neq qu) _ _

theorem fbr (pq : p ≠ q) (qu : q ≠ u) (pu : p ≠ u) (a b : F) :
    ⁅r.fine p q a,r.fine q u b⁆ = r.fine p u (a*b) := by
  obtain ⟨z,pz,qz,uz,_⟩ := free p q u u
  have neq {x y : BJ D} (h : x.1 ≠ y.1) : x ≠ y := fun e => h (congrArg Prod.fst e)
  rw [r.decomp qu qz uz,← r.fine_eq qz,← r.fine_eq uz.symm,← br_assoc,r.fext pq qz pz,
    r.fine_eq pz,r.fine_eq uz.symm,r.factor pu pz uz,mul_one]
  · exact r.fcm pq (neq uz).symm (neq qz) pu _ _
  · rw [r.fext pq qz pz,r.fine_eq qz,r.fine_eq uz.symm,r.factor qu qz uz]
    exact r.fcm (neq pz) qu (neq qz).symm pu _ _
  · rw [r.fine_eq qz,r.fine_eq uz.symm,r.factor qu qz uz,← r.fine_eq uz.symm]
    exact r.fcm (neq uz).symm qu qu.symm (neq uz).symm _ _

def expand : ST (BJ D) F G where
  x := r.fine
  cm := r.fcm
  br := r.fbr
  add := by
    intro p q pq a b
    obtain ⟨z,pz,qz,_⟩ := free p q p q
    have pz' : p ≠ z := fun e => pz (congrArg Prod.fst e)
    rw [r.decomp pq pz qz (a+b),raw,single_add,r.add pz,← raw,← raw,br_mul,
      r.factor pq pz qz,r.factor pq pz qz,mul_one,mul_one,(r.fcm pq pq pq.symm pq b a).eq]
    rw [r.factor pq pz qz,← r.fine_eq pz]
    exact r.fcm pz' pq pz'.symm pq _ _
