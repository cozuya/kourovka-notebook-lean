module
public import Rigid
@[expose] public section
noncomputable section

/-
The graph construction for extending maps from elementary generators.
Pair a system of roots with the actual elementary matrices. The graph projects
onto the elementary group, and rigidity makes the projection injective.
For the passage to a larger ring, each word in the graph uses only a finite
set of coefficients. It can be lifted to a graph over any subring containing
them. Only the inclusion on matrices needs to be injective.
-/
namespace K745
open Matrix
open scoped commutatorElement
abbrev Mat (T : Type) := Matrix Idx Idx T

def elem (T : Type) [Ring T] : Subgroup (Mat T)ˣ :=
  Subgroup.closure {g | ∃ i j : Idx, i ≠ j ∧ ∃ b : T, g.val = 1 + Matrix.single i j b}
abbrev EL (T : Type) [Ring T] := ↥(elem T)

variable {T U G H : Type} [Ring T] [Ring U] [Group G] [Group H] {i j k l : Idx}

def valM : EL T →* Mat T := (Units.coeHom _).comp (elem T).subtype

theorem injM : Function.Injective (valM (T := T)) := fun _ _ h => Subtype.ext (Units.ext h)

theorem xadd (ij : i ≠ j) (a b : T) : (1 + single i j (a+b) : Mat T) =
    (1 + single i j a) * (1 + single i j b) := by
  rw [single_add,add_mul,one_mul,mul_add,mul_one,single_mul_single_of_ne _ _ _ _ ij.symm]
  abel

def rt (i j : Idx) (a : T) : EL T :=
  if h : i ≠ j then
    ⟨⟨1 + single i j a, 1 + single i j (-a), by rw [← xadd h,add_neg_cancel,single_zero,add_zero],
      by rw [← xadd h,neg_add_cancel,single_zero,add_zero]⟩,Subgroup.subset_closure ⟨i,j,h,a,rfl⟩⟩
  else 1

theorem val_rt (h : i ≠ j) (a : T) : valM (rt i j a) = 1 + single i j a := by rw [rt,dite_eq_left h]; rfl

def roots (T : Type) [Ring T] : ST Idx T (EL T) where
  x := rt
  add h a b := injM (by rw [map_mul,val_rt h,val_rt h,val_rt h,xadd h])
  cm := by
    intro i j k l ij kl jk il a b
    apply injM
    simp only [map_mul,val_rt ij,val_rt kl,add_mul,mul_add,mul_one,one_mul,
      single_mul_single_of_ne _ _ _ _ jk,single_mul_single_of_ne _ _ _ _ il.symm]
    abel
  br ij jk ik a b := injM (by rw [brMatrix valM ij jk ik (val_rt ij a) (val_rt jk b),val_rt ik])

theorem allEl (g : EL T) : g ∈ (roots T).all := by
  have h : elem T ≤ (roots T).all.map (elem T).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro a ⟨i,j,ij,b,e⟩
    exact ⟨_,(roots T).inc ij trivial b,Units.ext ((val_rt ij b).trans e.symm)⟩
  obtain ⟨x,hx,ex⟩ := h g.2
  exact (show x = g from Subtype.ext ex) ▸ hx

theorem extEl (f g : EL T →* G) (h : ∀ i j, i ≠ j → ∀ v, f (rt i j v) = g (rt i j v)) : f = g := by
  apply DFunLike.ext; intro x
  refine (roots T).ind (P := fun x => f x = g x) (allEl x) (by simp) ?_
  intro i j ij _ a b e
  change f (rt i j a * b) = _
  rw [map_mul,map_mul,e,h i j ij]; rfl

namespace ST
variable (s : ST Idx T G)

def pair : ST Idx T (EL T × G) where
  x i j a := (rt i j a,s.x i j a)
  add h a b := Prod.ext ((roots T).add h a b) (s.add h a b)
  cm h e d f a b := Prod.ext ((roots T).cm h e d f a b).eq (s.cm h e d f a b).eq
  br h e d a b := Prod.ext ((roots T).br h e d a b) (s.br h e d a b)

theorem unique (rig : Rigid T) {a : EL T} {b : G} (h : (a,b) ∈ s.pair.all) (ha : valM a = 1) : b = 1 := by
  have e := rig s.pair (valM.comp (MonoidHom.fst _ _)) (fun ij v => val_rt ij v) h ha
  exact congrArg Prod.snd e

theorem extend (rig : Rigid T) : ∃ f : EL T →* G, ∀ i j, i ≠ j → ∀ v, f (rt i j v) = s.x i j v := by
  have ex (a : EL T) : ∃ b, (a,b) ∈ s.pair.all := by
    refine (roots T).ind (P := fun a => ∃ b, (a,b) ∈ s.pair.all) (allEl a) ⟨1,Subgroup.one_mem _⟩ ?_
    rintro i j ij _ v g ⟨b,hb⟩
    exact ⟨_,s.pair.all.mul_mem (s.pair.inc ij trivial v) hb⟩
  choose f hf using ex
  have eq (a : EL T) (b) (hb : (a,b) ∈ s.pair.all) : f a = b := by
    apply mul_inv_eq_one.mp
    apply s.unique rig (a := a*a⁻¹) _ (by simp)
    exact s.pair.all.mul_mem (hf a) (s.pair.all.inv_mem hb)
  exact ⟨⟨⟨f,eq 1 1 (Subgroup.one_mem _)⟩,fun x y => eq _ _ (s.pair.all.mul_mem (hf x) (hf y))⟩,
    fun i j ij v => eq _ _ (s.pair.inc ij trivial v)⟩

def restrictR (f : U →+* T) := s.pull f (map_add _) (map_mul _)

theorem localize (M : G →* Mat T) (E : ∀ {a b}, a ≠ b → ∀ v, M (s.x a b v) = 1 + single a b v)
    {g} (hg : g ∈ s.all) : ∃ S : Set T, S.Finite ∧ ∀ (U : Type) [Ring U] (f : U →+* T),
      S ⊆ Set.range f → ∃ y : EL U, (y,g) ∈ (s.restrictR f).pair.all ∧ f.mapMatrix (valM y) = M g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨∅,Set.finite_empty,fun U _ f _ => ⟨1,Subgroup.one_mem _,by simp⟩⟩
  | mul_left _ hx g _ ih | inv_mul_cancel _ hx g _ ih =>
    obtain ⟨i,j,ij,_,a,rfl⟩ := hx
    obtain ⟨S,hS,hs⟩ := ih
    refine ⟨insert a S,hS.insert a,?_⟩
    intro U _ f hf
    obtain ⟨y,hy,ey⟩ := hs U f (Set.Subset.trans (Set.subset_insert a S) hf)
    obtain ⟨v,rfl⟩ := hf (Set.mem_insert a S)
    have step (b : U) : ∃ z, (z,s.x i j (f b)*g) ∈ (s.restrictR f).pair.all ∧
        f.mapMatrix (valM z) = M (s.x i j (f b)*g) :=
      ⟨rt i j b*y,Subgroup.mul_mem _ ((s.restrictR f).pair.inc ij trivial b) hy,
        by rw [map_mul,map_mul,map_mul,ey,E ij,val_rt ij,map_add,map_one,RingHom.mapMatrix_apply,map_single]⟩
    first | exact step v | rw [s.neg ij,← map_neg]; exact step (-v)

theorem rigidLocal (h : ∀ S : Set T, S.Finite → ∃ (U : Type) (_ : Ring U) (f : U →+* T),
    Rigid U ∧ Function.Injective f ∧ S ⊆ Set.range f) : Rigid T := by
  intro H _ d M E g hg e
  obtain ⟨S,hS,l⟩ := d.localize M E hg
  obtain ⟨U,_,f,r,inj,hf⟩ := h S hS
  obtain ⟨y,hy,ey⟩ := l U f hf
  apply (d.restrictR f).unique r hy
  exact Matrix.map_injective inj (show f.mapMatrix (valM y) = f.mapMatrix 1 by rw [ey,e,map_one])
