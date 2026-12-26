module
public import Kourovka.Patch

@[expose] public section
namespace K559.Blocks
universe v
open Equiv
variable {X : Type v} {A B : Blocks X}

/-- Two parallel transports identify the same pairs of blocks. -/
structure Pairing (A B : Blocks X) where
  L : Bool → Perm X
  R : Bool → Perm X
  parallel : ∀ b x y, B.rel (L b x) (R b y) ↔ A.rel x y

namespace Pairing
variable (J : Pairing A B)

theorem same (b : Bool) (x : X) : B.rel (J.L b x) (J.R b x) :=
  (J.parallel b x x).mpr (A.eqv.refl x)

theorem right (b : Bool) (x y : X) : B.rel (J.R b x) (J.R b y) ↔ A.rel x y :=
  ⟨fun h => (J.parallel _ _ _).mp (B.eqv.trans (J.same _ _) h),
   fun h => B.eqv.trans (B.eqv.symm (J.same _ _)) ((J.parallel _ _ _).mpr h)⟩

structure Swap where
  a : Pick A
  b : Pick B
  corr : ∀ r x, a.hit r x ↔ b.hit r (J.R r x)

abbrev Fiber (A B : Blocks X) := A.Changes × B.Changes

variable {J}
namespace Swap
variable (P : Swap J)

def Disj (Q : Swap J) := (∀ x, P.a.active x → ¬ Q.a.active x) ∧
    ∀ y, P.b.active y → ¬ Q.b.active y

protected theorem exists_map (f : Fiber A B) : ∃ g : Fiber A B,
    (∀ r x, P.a.hit r x → J.L r (g.1.f x) = f.2.f (J.R r x)) ∧
    (∀ r x, P.a.hit r x → g.2.f (J.R r x) = J.L r (f.1.f x)) ∧
    (∀ x, ¬ P.a.active x → g.1.f x = f.1.f x) ∧
    (∀ y, ¬ P.b.active y → g.2.f y = f.2.f y) := by
  obtain ⟨u,hu,hu'⟩ := P.a.patch_exists f.1
    (fun r => ((J.R r).trans f.2.f).trans (J.L r).symm) (by
      intro r x
      apply A.eqv.symm
      apply (J.parallel r _ _).mp
      simp only [trans_apply, apply_symm_apply]
      exact B.eqv.symm (f.2.stays _))
  obtain ⟨v,hv,hv'⟩ := P.b.patch_exists f.2
    (fun r => ((J.R r).symm.trans f.1.f).trans (J.L r)) (by
      intro r x
      obtain ⟨x,rfl⟩ := (J.R r).surjective x
      apply B.eqv.symm
      simp only [trans_apply,symm_apply_apply]
      exact (J.parallel _ _ _).mpr (A.eqv.symm (f.1.stays _)))
  refine ⟨(u,v),fun r x h => ?_,fun r x h => ?_,hu',hv'⟩
  · simp [hu r x h]
  · simp [hv r _ ((P.corr r x).mp h)]

noncomputable def shift (f : Fiber A B) := (P.exists_map f).choose

theorem across (f : Fiber A B) (r x) (h : P.a.hit r x) :
    J.L r ((P.shift f).1.f x) = f.2.f (J.R r x) :=
  (P.exists_map f).choose_spec.1 r x h

theorem back (f : Fiber A B) (r x) (h : P.a.hit r x) :
    (P.shift f).2.f (J.R r x) = J.L r (f.1.f x) :=
  (P.exists_map f).choose_spec.2.1 r x h

theorem offA (f : Fiber A B) (x) (h : ¬ P.a.active x) :
    (P.shift f).1.f x = f.1.f x := (P.exists_map f).choose_spec.2.2.1 x h

theorem offB (f : Fiber A B) (x) (h : ¬ P.b.active x) :
    (P.shift f).2.f x = f.2.f x := (P.exists_map f).choose_spec.2.2.2 x h

theorem invol : Function.Involutive P.shift := by
  intro f
  apply Prod.ext <;> apply Changes.ext <;> intro x
  · by_cases h : P.a.active x
    · obtain ⟨r,y,hy,d,hd,rfl⟩ := h
      rw [Changes.moves _ d hd, Changes.moves f.1 d hd]
      exact congrArg d ((J.L r).injective ((P.across _ r y hy).trans (P.back _ r y hy)))
    rw [P.offA _ x h, P.offA _ x h]
  · by_cases h : P.b.active x
    · obtain ⟨r,y,hy,d,hd,rfl⟩ := h
      obtain ⟨z,rfl⟩ := (J.R r).surjective y
      have hz := (P.corr r z).mpr hy
      rw [Changes.moves _ d hd, Changes.moves f.2 d hd,P.back _ r z hz,P.across _ r z hz]
    rw [P.offB _ x h,P.offB _ x h]

theorem commute {P Q : Swap J} (hd : P.Disj Q) (f : Fiber A B) :
    P.shift (Q.shift f) = Q.shift (P.shift f) := by
  have l {R S : Swap J} (h : R.Disj S) {x} (hx : R.a.active x) :
      (R.shift (S.shift f)).1.f x = (S.shift (R.shift f)).1.f x := by
    rw [S.offA _ x (h.1 _ hx)]
    obtain ⟨r,y,hy,d,hmem,rfl⟩ := hx
    rw [Changes.moves _ d hmem, Changes.moves (R.shift f).1 d hmem]
    congr 1
    apply (J.L r).injective
    rw [R.across _ r y hy,R.across _ r y hy,S.offB]
    exact h.2 _ ⟨r,_,(R.corr _ _).mp hy,1,B.D.one_mem,rfl⟩
  have r {R S : Swap J} (h : R.Disj S) {x} (hx : R.b.active x) :
      (R.shift (S.shift f)).2.f x = (S.shift (R.shift f)).2.f x := by
    rw [S.offB _ x (h.2 _ hx)]
    obtain ⟨r,y,hy,d,hmem,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := (J.R r).surjective y
    have hz := (R.corr _ _).mpr hy
    rw [Changes.moves _ d hmem, Changes.moves (R.shift f).2 d hmem,
      R.back _ r z hz, R.back _ r z hz, S.offA]
    exact h.1 _ ⟨r,_,hz,1,A.D.one_mem,rfl⟩
  have hd' : Q.Disj P := ⟨fun x g h => hd.1 x h g,fun x g h => hd.2 x h g⟩
  apply Prod.ext <;> apply Changes.ext <;> intro x
  · by_cases hp : P.a.active x
    · exact l hd hp
    by_cases hq : Q.a.active x
    · exact (l hd' hq).symm
    rw [P.offA _ _ hp,Q.offA _ _ hq,Q.offA _ _ hq,P.offA _ _ hp]
  · by_cases hp : P.b.active x
    · exact r hd hp
    by_cases hq : Q.b.active x
    · exact (r hd' hq).symm
    rw [P.offB _ _ hp,Q.offB _ _ hq,Q.offB _ _ hq,P.offB _ _ hp]
end Swap
end Pairing
end K559.Blocks
