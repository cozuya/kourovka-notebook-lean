module
public import Lamp

/-
At a fixed switch state the raw labels generate a group of class at most two.
The effective labels, formed by combining the first two directions of each
family, commute. On the core states this is pairCore; on the marker states
it follows from equality of the two active core labels.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement

/-- The labels at a fixed switch state, before checking partner bits. -/
structure Trio where
  lo : Lamp
  hi : Lamp
  ink : Lamp

def raw (v : Trio) : Set Lamp := {x | x = v.lo ∨ x = v.hi ∨ x = v.ink}
def eff (v : Trio) : Set Lamp := {x | x = v.lo*v.hi ∨ x = v.ink}

def Central (S : Set Lamp) := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Commute z ⁅x,y⁆
def Coherent (X Y : Trio) := Central (raw X ∪ raw Y) ∧
  (∀ x ∈ eff X ∪ eff Y, ∀ y ∈ eff X ∪ eff Y, Commute x y)

lemma coherent_symm {X Y : Trio} (h : Coherent X Y) : Coherent Y X := by
  unfold Coherent at *
  rwa [Set.union_comm,Set.union_comm (eff Y)]

lemma coreCentral (b c d : Bool) (i j k : Four) :
    Commute (coreL d k) ⁅coreL b i,coreL c j⁆ := by
  by_cases h : b = c
  · subst c
    rw [show ⁅coreL b i,coreL b j⁆ = 1 from (ray_comm b _ _).commutator_eq]
    exact Commute.one_right _
  cases b <;> cases c <;> try contradiction
  · rw [show ⁅coreL false i,coreL true j⁆ = _ from cross (unitV i) (unitV j)]
    exact core_dot ..
  · rw [← commutatorElement_inv,show ⁅coreL false j,coreL true i⁆ = _ from cross (unitV j) (unitV i)]
    exact (core_dot ..).inv_right

lemma coherentCore (i j : Four) :
    Coherent ⟨coreL false i,coreL false j,1⟩ ⟨coreL true i,coreL true (cyc j),1⟩ := by
  constructor
  · have h : ∀ x ∈ raw ⟨coreL false i,coreL false j,1⟩ ∪ raw ⟨coreL true i,coreL true (cyc j),1⟩,
        ∃ b k, x = coreL b k := by
      rintro x ((rfl|rfl|rfl)|(rfl|rfl|rfl))
      · exact ⟨false,i,rfl⟩
      · exact ⟨false,j,rfl⟩
      · exact ⟨false,0,(zeroL _).symm⟩
      · exact ⟨true,i,rfl⟩
      · exact ⟨true,cyc j,rfl⟩
      · exact ⟨false,0,(zeroL _).symm⟩
    intro x hx y hy z hz
    obtain ⟨_,_,rfl⟩ := h x hx
    obtain ⟨_,_,rfl⟩ := h y hy
    obtain ⟨_,_,rfl⟩ := h z hz
    exact coreCentral ..
  · rintro x ((rfl|rfl)|(rfl|rfl)) y ((rfl|rfl)|(rfl|rfl)) <;>
      first | exact Commute.one_left _ | exact Commute.one_right _ | exact Commute.refl _ |
        exact pairCore i j | exact (pairCore i j).symm

lemma coherentMark (x y : Lamp) (hx : x*x = 1) (hy : y*y = 1) :
    Coherent ⟨x,x,1⟩ ⟨1,1,y⟩ := by
  have a := invol_comm hx hy
  have b := invol_comm hy hx
  have c : Commute x ⁅y,x⁆ := by rw [← commutatorElement_inv]; exact a.inv_right
  have d : Commute y ⁅x,y⁆ := by rw [← commutatorElement_inv]; exact b.inv_right
  constructor
  · have h : raw ⟨x,x,1⟩ ∪ raw ⟨1,1,y⟩ ⊆ {z | z = x ∨ z = y ∨ z = 1} := by
      simp only [Set.subset_def,Set.mem_union,raw,Set.mem_ofPred_eq]; tauto
    intro u hu v hv w hw
    rcases h hu with rfl|rfl|rfl <;> rcases h hv with rfl|rfl|rfl <;> rcases h hw with rfl|rfl|rfl <;>
      simp [a,b,c,d]
  · simp only [eff,Set.mem_union,Set.mem_ofPred_eq,hx,one_mul]
    rintro _ ((rfl|rfl)|(rfl|rfl)) _ ((rfl|rfl)|(rfl|rfl)) <;> simp

lemma coherentPlain (x y : Lamp) (h : Commute x y) : Coherent ⟨x,y,1⟩ ⟨1,1,1⟩ := by
  constructor
  · have a : ∀ u ∈ raw ⟨x,y,1⟩ ∪ raw ⟨1,1,1⟩, ∀ v ∈ raw ⟨x,y,1⟩ ∪ raw ⟨1,1,1⟩, Commute u v := by
      simp only [raw,Set.mem_union,Set.mem_ofPred_eq,or_self]
      rintro _ ((rfl|rfl|rfl)|rfl) _ ((rfl|rfl|rfl)|rfl) <;> simp [h,h.symm]
    intro u hu v hv w _
    rw [(a u hu v hv).commutator_eq]
    exact Commute.one_right _
  · simp only [eff,Set.mem_union,Set.mem_ofPred_eq,one_mul,or_self]
    rintro _ ((rfl|rfl)|rfl) _ ((rfl|rfl)|rfl) <;> simp

structure State where
  i : Four
  j : Four
  p : Four
  q : Four

def stain (b : Bool) (j : Four) : Four → Lamp := Fin.cases 1 (fun k => markL (b,j,k))

def colX (s : State) : Trio :=
  ⟨if s.q = 0 then coreL false s.i else 1,
    if s.q = 0 then coreL false s.j else 1,
    if s.p = 0 ∧ s.i = cyc s.j then stain true s.j s.q else 1⟩
def colY (s : State) : Trio :=
  ⟨if s.p = 0 then coreL true s.i else 1,
    if s.p = 0 then coreL true (cyc s.j) else 1,
    if s.q = 0 ∧ s.i = s.j then stain false s.j s.p else 1⟩
def col (s : State) (b : Bool) := if b then colY s else colX s

lemma stain_sq (b : Bool) (j p : Four) : stain b j p * stain b j p = 1 := by
  induction p using Fin.cases
  · exact one_mul _
  · exact ray_sq _ _

lemma coherent (s : State) : Coherent (colX s) (colY s) := by
  obtain ⟨i,j,p,q⟩ := s
  have he (b : Bool) (k : Four) : stain b k 0 = 1 := rfl
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
    simp [colX,colY,hp,hq,he]
  · exact coherentCore _ _
  · by_cases hij : i = cyc j
    · simp [hij]
      exact coherent_symm (coherentMark _ _ (ray_sq _ _) (stain_sq ..))
    · simp [hij]
      exact coherent_symm (coherentPlain _ _ (ray_comm _ _ _))
  · by_cases hij : i = j
    · simp [hij]
      exact coherentMark _ _ (ray_sq _ _) (stain_sq ..)
    · simp [hij]
      exact coherentPlain _ _ (ray_comm _ _ _)
  · exact coherentPlain _ _ (Commute.refl _)

lemma stain_range (b : Bool) (j p : Four) : stain b j p ∈ (ray (!b)).range := by
  induction p using Fin.cases with
  | zero => exact Subgroup.one_mem _
  | succ k => exact ⟨toggle (b,j,k),rfl⟩

lemma col_range (s : State) (b : Bool) : raw (col s b) ⊆ (ray b).range := by
  rintro x (rfl|rfl|rfl) <;> cases b <;> simp only [col,Bool.false_eq_true,↓reduceIte,colX,colY] <;>
    split <;> first | exact Subgroup.one_mem _ | exact ⟨_,rfl⟩ | exact stain_range true _ _ |
      exact stain_range false _ _
