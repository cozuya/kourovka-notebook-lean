module
public import Coordinates

@[expose] public section
namespace Kourovka20112.Big
universe u
open Subgroup
open scoped commutatorElement

def tick (t : K) : Big.{u} := ⟨t,0,0,0,1,by simp,by simp⟩
def shift (v : V) : Big.{u} := ⟨0,v.1,0,0,1,v.2,by simp⟩
def last (v : V) : Big.{u} := ⟨0,0,v.1,0,1,by simp,v.2⟩
def five (a : ZMod 5) : Big.{u} := ⟨0,0,0,a,1,by simp,by simp⟩
def perm (s : S) : Big.{u} := ⟨0,0,0,0,s,by simp,by simp⟩

def sectionS : S →* Big.{u} where
  toFun := perm
  map_one' := rfl
  map_mul' s r := by apply Big.ext <;> simp [perm]

def rad : Subgroup Big.{u} where
  carrier := {x | x.a = 0 ∧ x.s = 1}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by rintro x y ⟨h,h'⟩ ⟨k,k'⟩; change (x*y).a = 0 ∧ (x*y).s = 1; simp [h,h',k,k']
  inv_mem' := by rintro x ⟨h,h'⟩; change (x⁻¹).a = 0 ∧ (x⁻¹).s = 1; simp [h,h']

lemma mem_rad {x : Big.{u}} : x ∈ rad ↔ x.a = 0 ∧ x.s = 1 := Iff.rfl

def deep : Subgroup Big.{u} where
  carrier := {x | x.t = 0 ∧ (∀ i, x.v i = 0) ∧ x.a = 0 ∧ x.s = 1}
  one_mem' := ⟨rfl,fun _ => rfl,rfl,rfl⟩
  mul_mem' := by
    rintro x y ⟨h,h',a,b⟩ ⟨k,k',c,d⟩
    exact ⟨by simp [h,k],fun i => by simp [h',k'],by simp [a,c],by simp [b,d]⟩
  inv_mem' := by
    rintro x ⟨h,h',a,b⟩
    exact ⟨by simp [h],fun i => by simp [h'],by simp [a],by simp [b]⟩

lemma mem_deep {x : Big.{u}} : x ∈ deep ↔ x.t = 0 ∧ (∀ i, x.v i = 0) ∧ x.a = 0 ∧ x.s = 1 := Iff.rfl

lemma pair_deep (x y : Big.{u}) :
    x*y⁻¹ ∈ deep ↔ x.t = y.t ∧ (∀ i, x.v i = y.v i) ∧ x.a = y.a ∧ x.s = y.s := by
  have ha : (x*y⁻¹).a = 0 ↔ x.a = y.a := by simp [← sub_eq_add_neg,sub_eq_zero]
  have hs : (x*y⁻¹).s = 1 ↔ x.s = y.s := by rw [mul_s, inv_s, mul_inv_eq_one]
  rw [mem_deep, ha, hs]
  by_cases h : x.a = y.a
  · by_cases k : x.s = y.s
    · have hq : scale y.a * scale (-y.a) = 1 := by rw [← scale_add, add_neg_cancel, scale_zero]
      simp [h,k,← mul_assoc,hq,← sub_eq_add_neg,sub_eq_zero]
    · simp [k]
  · simp [h]

instance : (deep.{u}).Normal where
  conj_mem := by
    intro z hz x
    obtain ⟨ht,hv,ha,hs⟩ := mem_deep.mp hz
    rw [pair_deep]
    simp [ht,hv,ha,hs]

lemma comm_eq {x y z : Big.{u}} (he : x*y = z*(y*x)) : ⁅x,y⁆ = z := by
  rw [commutatorElement_def, he]
  group

lemma derived_deep : ⁅rad.{u},rad⁆ ≤ deep := by
  refine Subgroup.commutator_le.mpr ?_
  intro x hx y hy
  obtain ⟨a,b⟩ := mem_rad.mp hx
  obtain ⟨c,d⟩ := mem_rad.mp hy
  rw [commutatorElement_def, mul_assoc (x*y), ← mul_inv_rev, pair_deep]
  simp [a,b,c,d,add_comm]

lemma lift_comm {x y z : Big.{u}} (hz : z ∈ deep)
    (hx : x ∈ rad) (hy : y ∈ rad) (ht : x.t = 1) (hr : y.t = 0)
    (hv : ∀ i, y.v i = z.n i) : ⁅x,y⁆ = z := by
  obtain ⟨h,k,j,l⟩ := mem_deep.mp hz
  obtain ⟨a,b⟩ := mem_rad.mp hx
  obtain ⟨c,d⟩ := mem_rad.mp hy
  apply comm_eq
  apply Big.ext <;> intros <;> simp [a,b,c,d,h,k,j,l,ht,hr,hv] <;> ring

lemma deep_eq_derived : deep.{u} = ⁅rad,rad⁆ := by
  refine le_antisymm ?_ derived_deep
  intro z hz
  let x : Big.{u} := tick 1
  let y : Big.{u} := shift ⟨z.n,z.hn⟩
  have hx : x ∈ rad := ⟨rfl,rfl⟩
  have hy : y ∈ rad := ⟨rfl,rfl⟩
  exact lift_comm hz hx hy rfl rfl (fun _ => rfl) ▸ commutator_mem_commutator hx hy

/-- Any maximal subgroup missing the last layer would supplement it. Lifts in
that subgroup of a unit translation and a vector translation have a prescribed
commutator, independent of the lifts, recovering the entire layer. -/
lemma deep_le_frattini : deep.{u} ≤ frattini _ := by
  apply le_iInf₂
  intro H hH
  change IsCoatom H at hH
  by_contra h
  have htop : H ⊔ deep = ⊤ := hH.2 _ (lt_of_le_of_ne le_sup_left (fun e => h (sup_eq_left.mp e.symm)))
  apply h
  intro z hz
  obtain ⟨x,hx,w,hw,he⟩ := (mem_sup_of_normal_right (s := H) (t := deep)).mp
    (show tick 1 ∈ H ⊔ deep from htop.symm ▸ mem_top _)
  obtain ⟨y,hy,r,hr,hf⟩ := (mem_sup_of_normal_right (s := H) (t := deep)).mp
    (show shift ⟨z.n,z.hn⟩ ∈ H ⊔ deep from htop.symm ▸ mem_top _)
  obtain ⟨tw,_,aw,sw⟩ := mem_deep.mp hw
  obtain ⟨tr,vr,ar,sr⟩ := mem_deep.mp hr
  have ax : x ∈ rad := ⟨by simpa [aw,tick] using congrArg Big.a he,
    by simpa [sw,tick] using congrArg Big.s he⟩
  have ay : y ∈ rad := ⟨by simpa [ar,shift] using congrArg Big.a hf,
    by simpa [sr,shift] using congrArg Big.s hf⟩
  have ht : x.t = 1 := by simpa [tw,tick] using congrArg Big.t he
  have ht' : y.t = 0 := by simpa [tr,shift] using congrArg Big.t hf
  have hv : ∀ i, y.v i = z.n i := fun i => by simpa [vr,shift] using congrArg (fun g => g.v i) hf
  rw [← lift_comm hz ax ay ht ht' hv, commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)

end Kourovka20112.Big
