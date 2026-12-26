module
public import Mathlib

@[expose] public section
namespace Kourovka1256.Center
open Monoid CoprodI
abbrev Three (G : Type) [Group G] := CoprodI (fun _ : Fin 3 => G)

def into {G : Type} [Group G] (i : Fin 3) : G →* Three G :=
  @CoprodI.of (Fin 3) (fun _ => G) _ i

theorem detect {G : Type} [Group G] (v : Three G)
    (hv : ∀ i, ∃ x : G, x ≠ 1 ∧ into i x * v = v * into i x) : v = 1 := by
  classical
  let M := fun _ : Fin 3 => G
  let e : Three G ≃ Word M := Word.equiv
  obtain ⟨w,hw⟩ := e.symm.surjective v
  change w.prod = v at hw
  by_cases h : w = Word.empty
  · rw [← hw,h,Word.prod_empty]
  obtain ⟨i,j,z,hz⟩ := NeWord.of_word w h
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    exact (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j
  obtain ⟨x,hx,hc⟩ := hv k
  let y : NeWord M k k := .singleton x hx
  have hy : y.prod = into k x := NeWord.prod_singleton (M := M) (i := k) x hx
  have hz' : z.prod = v := (congrArg Word.prod hz).trans hw
  have he : (y.append hki z).prod = (z.append hkj.symm y).prod := by
    rw [NeWord.append_prod, NeWord.append_prod,hy,hz',hc]
  have he' : (y.append hki z).toWord = (z.append hkj.symm y).toWord := e.symm.injective he
  have eqhead := congrArg (fun p => (Word.toList p).head?) he'
  change (y.append hki z).toList.head? = (z.append hkj.symm y).toList.head? at eqhead
  rw [NeWord.toList_head?,NeWord.toList_head?] at eqhead
  exact (hki (congrArg Sigma.fst (Option.some.inj eqhead))).elim

variable {A B : Type} {G : Type} [Group G]
abbrev Triple (A : Type) := Fin 3 × A

def place (i : Fin 3) : FreeGroup A →* FreeGroup (Triple A) := FreeGroup.map (Prod.mk i)

def copies (R : Set (FreeGroup A)) : Set (FreeGroup (Triple A)) :=
  {u | ∃ i, ∃ w ∈ R, place i w = u}

def addLaws (R : Set (FreeGroup B)) (w : FreeGroup B) : Set (FreeGroup B) :=
  R ∪ Set.range fun b => w * FreeGroup.of b * (FreeGroup.of b * w)⁻¹

theorem induces {R : Set (FreeGroup A)} (f : FreeGroup A →* G)
    (hf : ∀ r ∈ R, f r = 1) : ∃ g : PresentedGroup R →* G, ∀ x, g (PresentedGroup.mk R x) = f x := by
  have he : f = FreeGroup.lift (fun x => f (FreeGroup.of x)) :=
    MonoidHom.ext fun _ => FreeGroup.lift_unique f (fun _ => rfl)
  have h : ∀ r ∈ R, FreeGroup.lift (fun x => f (FreeGroup.of x)) r = 1 := by rwa [← he]
  exact ⟨PresentedGroup.toGroup h,fun x => DFunLike.congr_fun he.symm x⟩

theorem center_trivial (R : Set (FreeGroup A)) (w : FreeGroup A)
    (h : PresentedGroup.mk R w ≠ 1) (z : PresentedGroup (copies R))
    (hz : ∀ g, g * z = z * g) : z = 1 := by
  let Y := PresentedGroup (copies R)
  let m := PresentedGroup.mk (copies R)
  let a : Triple A → Three Y := fun t => into t.1 (m (FreeGroup.of t))
  have hl (i : Fin 3) (u : FreeGroup A) : FreeGroup.lift a (place i u) = into i (m (place i u)) := by
    have he : (FreeGroup.lift a).comp (place i) = (into i).comp (m.comp (place i)) := by
      apply FreeGroup.ext_hom
      intro x
      simp only [MonoidHom.comp_apply,place,FreeGroup.map.of,FreeGroup.lift_apply_of]; rfl
    exact DFunLike.congr_fun he u
  have hr : ∀ u ∈ copies R, FreeGroup.lift a u = 1 := by
    rintro _ ⟨i,w,hw,rfl⟩
    rw [hl, show m (place i w) = 1 from PresentedGroup.one_of_mem ⟨i,w,hw,rfl⟩,map_one]
  obtain ⟨g,hg⟩ := induces _ hr
  let d : Three Y →* Y := CoprodI.lift (fun _ : Fin 3 => MonoidHom.id Y)
  have hd (i : Fin 3) (y : Y) : d (into i y) = y :=
    CoprodI.lift_of (M := fun _ : Fin 3 => Y) (fun _ => MonoidHom.id Y) (i := i) y
  have hleft : d.comp g = MonoidHom.id Y := by
    apply PresentedGroup.ext
    intro x
    change d (g (PresentedGroup.mk (copies R) (FreeGroup.of x))) = _
    rw [hg,FreeGroup.lift_apply_of]
    exact hd _ _
  have re (i : Fin 3) (v : FreeGroup A) : FreeGroup.map Prod.snd (place i v) = v := by
    rw [place,FreeGroup.map.comp]
    exact FreeGroup.map.id v
  have hom : (copies R).MapsTo (FreeGroup.map Prod.snd) R := by
    rintro _ ⟨i,v,hv,rfl⟩; rwa [re]
  have hw (i : Fin 3) : m (place i w) ≠ 1 := by
    intro he
    have hh := congrArg (PresentedGroup.map _ hom) he
    rw [map_one] at hh
    change PresentedGroup.mk R (FreeGroup.map Prod.snd (place i w)) = 1 at hh
    rw [re] at hh; exact h hh
  have hgz : g z = 1 := by
    apply detect
    intro i
    have he := congrArg g (hz (m (place i w)))
    rw [map_mul,map_mul,show g (m (place i w)) = _ from hg _,hl] at he
    exact ⟨_,hw i,he⟩
  exact (DFunLike.congr_fun hleft z).symm.trans ((congrArg d hgz).trans d.map_one)

theorem central (R : Set (FreeGroup B)) (w : FreeGroup B) :
    ∀ g, g * PresentedGroup.mk (addLaws R w) w = PresentedGroup.mk (addLaws R w) w * g := by
  let S := addLaws R w
  let z := PresentedGroup.mk S w
  intro g
  apply Subgroup.mem_centralizer_singleton_iff.mp
  refine PresentedGroup.generated_by S (Subgroup.centralizer {z}) ?_ g
  intro x
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  have h := PresentedGroup.one_of_mem (rels := S) (x := w * FreeGroup.of x * (FreeGroup.of x*w)⁻¹)
    (Or.inr ⟨x,rfl⟩)
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul] at h
  exact h.symm

theorem iso_yes (R : Set (FreeGroup A)) (w : FreeGroup A) (hw : PresentedGroup.mk R w = 1) :
    Nonempty (PresentedGroup (copies R) ≃* PresentedGroup (addLaws (copies R) (place 0 w))) := by
  let S := copies R
  let T := addLaws S (place 0 w)
  have hm : R.MapsTo (place 0) S := fun u hu => ⟨0,u,hu,rfl⟩
  have h0 : PresentedGroup.mk S (place 0 w) = 1 :=
    (congrArg (PresentedGroup.map _ hm) hw).trans (map_one _)
  have he : Subgroup.normalClosure S = Subgroup.normalClosure T := by
    apply le_antisymm (Subgroup.normalClosure_mono Set.subset_union_left)
    apply Subgroup.normalClosure_le_normal
    rintro u (hu|⟨x,rfl⟩)
    · exact Subgroup.subset_normalClosure hu
    · apply PresentedGroup.mk_eq_one_iff.mp
      simp [h0]
  exact ⟨QuotientGroup.congr _ _ (MulEquiv.refl _) (by simpa using he)⟩

theorem iso_no (R : Set (FreeGroup A)) (w : FreeGroup A) (f : FreeGroup A →* G)
    (hf : ∀ r ∈ R, f r = 1) (hw : f w ≠ 1)
    (hc : ∀ x : A, f w * f (FreeGroup.of x) = f (FreeGroup.of x) * f w) :
    ¬ Nonempty (PresentedGroup (copies R) ≃* PresentedGroup (addLaws (copies R) (place 0 w))) := by
  rintro ⟨e⟩
  let T := addLaws (copies R) (place 0 w)
  let z := PresentedGroup.mk T (place 0 w)
  obtain ⟨g,hg⟩ := induces _ hf
  have hw' : PresentedGroup.mk R w ≠ 1 := fun h =>
    hw ((hg w).symm.trans ((congrArg g h).trans g.map_one))
  have hz : e.symm z = 1 := by
    refine center_trivial R w hw' _ ?_
    intro y
    obtain ⟨v,rfl⟩ := e.symm.surjective y
    rw [← map_mul,← map_mul,central (copies R) (place 0 w) v]
  have he := e.symm.map_eq_one_iff.mp hz
  let u := f.comp (FreeGroup.map (Prod.snd : Triple A → A))
  have hu (i : Fin 3) (v : FreeGroup A) : u (place i v) = f v := by
    unfold u; rw [MonoidHom.comp_apply,place,FreeGroup.map.comp]
    exact congrArg f (FreeGroup.map.id v)
  have hT : ∀ x ∈ T, u x = 1 := by
    rintro _ (⟨i,v,hv,rfl⟩|⟨x,rfl⟩)
    · rw [hu]; exact hf _ hv
    · rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,hu]
      change f w * f (FreeGroup.map Prod.snd (FreeGroup.of x)) = _
      exact hc x.2
  obtain ⟨k,hk⟩ := induces _ hT
  exact hw ((hu 0 w).symm.trans ((hk _).symm.trans ((congrArg k he).trans k.map_one)))

end Kourovka1256.Center
