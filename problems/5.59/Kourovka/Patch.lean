module
public import Kourovka.Tower

@[expose] public section
namespace K559
universe v
open Equiv
variable {X : Type v}

/-- A partition, together with symmetries of the partition. -/
structure Blocks (X : Type v) where
  rel : X → X → Prop
  eqv : Equivalence rel
  D : Subgroup (Perm X)
  sync : ∀ d ∈ D, ∀ x y, rel (d x) (d y) ↔ rel x y

namespace Blocks
variable (A : Blocks X)
structure Changes where
  f : Perm X
  stays : ∀ x, A.rel x (f x)
  moves : ∀ d ∈ A.D, ∀ x, f (d x) = d (f x)

variable {A}
theorem Changes.ext {e f : A.Changes} (h : ∀ x, e.f x = f.f x) : e = f := by
  cases e; cases f; congr 1; exact Equiv.ext h

instance : Inhabited A.Changes := ⟨⟨1,fun x => A.eqv.refl x,fun _ _ _ => rfl⟩⟩
instance [Finite X] : Finite A.Changes :=
  Finite.of_injective Changes.f (fun _ _ h => Changes.ext (fun x => DFunLike.congr_fun h x))

theorem Changes.back (f : A.Changes) (x : X) : A.rel x (f.f.symm x) := by
  have h := f.stays (f.f.symm x)
  rw [apply_symm_apply] at h
  exact A.eqv.symm h

theorem Changes.reverse (f : A.Changes) (d) (hd : d ∈ A.D) (x : X) :
    f.f.symm (d x) = d (f.f.symm x) := by
  apply f.f.injective
  rw [apply_symm_apply,f.moves d hd,apply_symm_apply]

/-- A selection of disjoint slices, each with one chosen direction. -/
structure Pick (A : Blocks X) where
  hit : Bool → X → Prop
  sat : ∀ b x y, A.rel x y → hit b x → hit b y
  sep : ∀ b c x y, hit b x → hit c y → ∀ d ∈ A.D, d x = y → b = c ∧ x = y

namespace Pick
variable (P : A.Pick)

def active (z : X) : Prop := ∃ b x, P.hit b x ∧ ∃ d ∈ A.D, d x = z

theorem transfer {z z' : X} (he : A.rel z z') (ha : P.active z) : P.active z' := by
  obtain ⟨b,x,h,d,hd,rfl⟩ := ha
  have hr : A.rel x (d.symm z') := (A.sync d hd _ _).mp (by simpa)
  exact ⟨b,_,P.sat b _ _ hr h,d,hd,apply_symm_apply _ _⟩

theorem inert {x : X} (h : ¬ P.active x) {d} (hd : d ∈ A.D) : ¬ P.active (d x) := by
  rintro ⟨b,y,hy,e,he,h'⟩
  exact h ⟨b,y,hy,_,A.D.mul_mem (A.D.inv_mem hd) he,by
    change d.symm (e y) = x
    rw [h',symm_apply_apply]⟩

theorem patch_exists (f : A.Changes) (m : Bool → Perm X)
    (hm : ∀ b x, A.rel x (m b x)) :
    ∃ f' : A.Changes, (∀ b x, P.hit b x → f'.f x = m b x) ∧
      (∀ x, ¬ P.active x → f'.f x = f.f x) := by
  classical
  let Q (z : X) (u : Bool × X × A.D) := P.hit u.1 u.2.1 ∧ u.2.2.val u.2.1 = z
  have pick (z) (h : P.active z) : ∃ u, Q z u := by
    obtain ⟨b,x,hx,d,hd,he⟩ := h
    exact ⟨(b,x,⟨d,hd⟩),hx,he⟩
  let g : X → X := fun z => if h : P.active z then
    let u := (pick z h).choose
    u.2.2.val (m u.1 u.2.1) else f.f z
  have on (b x) (h : P.hit b x) (d) (hd : d ∈ A.D) : g (d x) = d (m b x) := by
    have hx : P.active (d x) := ⟨b,x,h,d,hd,rfl⟩
    unfold g
    rw [dite_eq_left hx]
    generalize hu : (pick (d x) hx).choose = u
    have hh := (pick (d x) hx).choose_spec
    rw [hu] at hh
    obtain ⟨c,y,e,he⟩ := u
    obtain ⟨hy,hy'⟩ := (show P.hit c y ∧ e y = d x from hh)
    have hde := A.D.mul_mem (A.D.inv_mem hd) he
    have h1 : (d⁻¹ * e) y = x := by change d.symm (e y) = x; rw [hy',symm_apply_apply]
    obtain ⟨rfl,rfl⟩ := P.sep c b y x hy h _ hde h1
    have h2 : P.hit c (m c y) := P.sat c _ _ (hm _ _) hy
    have rel := (A.sync _ hde y (m c y)).mpr (hm _ _)
    rw [h1] at rel
    have h3 := P.sat c _ _ rel hy
    have h4 := (P.sep c c _ _ h2 h3 _ hde rfl).2
    exact d.symm_apply_eq.mp h4.symm
  have off (x) (h : ¬ P.active x) : g x = f.f x := by simp [g,h]
  have go (d) (hd : d ∈ A.D) (x) : g (d x) = d (g x) := by
    by_cases h : P.active x
    · obtain ⟨b,y,hy,e,he,rfl⟩ := h
      rw [on b y hy e he]
      exact on b y hy (d*e) (A.D.mul_mem hd he)
    rw [off x h,off _ (P.inert h hd),f.moves d hd]
  have stable (x) : A.rel x (g x) := by
    by_cases h : P.active x
    · obtain ⟨b,y,hy,e,he,rfl⟩ := h
      rw [on b y hy e he]
      exact (A.sync e he _ _).mpr (hm b y)
    rw [off x h]; exact f.stays _
  have bi : Function.Bijective g := by
    constructor
    · intro x y he
      have hr := A.eqv.trans (stable x) (he.symm ▸ A.eqv.symm (stable y) : A.rel (g x) y)
      by_cases h : P.active x
      · obtain ⟨b,z,hz,d,hd,rfl⟩ := h
        have hs : P.hit b (d.symm y) := P.sat b _ _ ((A.sync d hd _ _).mp (by simpa)) hz
        rw [on b z hz _ hd] at he
        have h2 := on b _ hs d hd
        rw [apply_symm_apply] at h2
        rw [h2] at he
        exact d.eq_symm_apply.mp ((m b).injective (d.injective he))
      rw [off x h,off y (fun a => h (P.transfer (A.eqv.symm hr) a))] at he
      exact f.f.injective he
    · intro x
      by_cases h : P.active x
      · obtain ⟨b,z,hz,d,hd,rfl⟩ := h
        have hs : P.hit b ((m b).symm z) := P.sat b _ _ (A.eqv.symm (by
          simpa using hm b ((m b).symm z))) hz
        refine ⟨d ((m b).symm z),?_⟩
        rw [on b _ hs d hd, apply_symm_apply]
      refine ⟨f.f.symm x,?_⟩
      rw [off _ (fun ha => h (P.transfer (A.eqv.symm (f.back _)) ha)),apply_symm_apply]
  exact ⟨⟨Equiv.ofBijective g bi,stable,go⟩,fun b x h => on b x h 1 A.D.one_mem,off⟩
end Pick
end Blocks
end K559
