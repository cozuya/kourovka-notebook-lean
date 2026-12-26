module
public import Mathlib

/-
The presentation is repeated here so the auxiliary modules can work with the
same groups as the main theorem without a circular import. We work inside A,
using retractions cut instead of separate presentations of the links.
In particular cut_der identifies the relevant loops in a link.
-/

@[expose] public section

namespace K20

/-
The clique D consists of D₁ = {0,1}, D₂ = {2,3} and p₁,p₂,q₁,q₂ = 4,5,6,7.
The vertices x₁ through x₄ are 8 through 11, and y₁ through y₄ are 12 through 15.
The last three vertices 16,17,18 are t_X,t_Y,t_Z, respectively.
-/
def graph : SimpleGraph (Fin 19) :=
  SimpleGraph.fromRel fun i j =>
    (i < 8 ∧ j < 8) ∨
    (i = 8 ∧ (j = 0 ∨ j = 1 ∨ j = 4)) ∨
    (i = 9 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨
    (i = 12 ∧ (j = 0 ∨ j = 1 ∨ j = 6)) ∨
    (i = 13 ∧ (j = 2 ∨ j = 3 ∨ j = 7)) ∨
    (i = 16 ∧ j < 12) ∨
    (i = 17 ∧ (j < 8 ∨ (12 ≤ j ∧ j < 16))) ∨
    (i = 18 ∧ 8 ≤ j ∧ j < 16)

def edgeRelators : Set (FreeGroup (Fin 19)) :=
  {r | ∃ i j : Fin 19, graph.Adj i j ∧
    r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹}

/-- The right-angled Artin group on the specified graph. -/
abbrev A := PresentedGroup edgeRelators

/-- The same presentation in the variety of soluble groups of length at most three. -/
abbrev G := A ⧸ derivedSeries A 3

def project : A →* G := QuotientGroup.mk' (derivedSeries A 3)

def gen (i : Fin 19) : G := project (PresentedGroup.of i)

noncomputable section
open scoped commutatorElement Classical
abbrev Idx := Fin 19
abbrev a (i : Idx) : A := PresentedGroup.of i

variable {R S : Type} [Group R] [Group S]

def send (v : Idx → R) (h : ∀ i j, graph.Adj i j → Commute (v i) (v j)) : A →* R :=
  PresentedGroup.toGroup (f := v) (by
    rintro _ ⟨i,j,hij,rfl⟩
    simpa [commutatorElement_def] using (h i j hij).commutator_eq)

@[simp] lemma send_a (v : Idx → R) (h) (i) : send v h (a i) = v i := PresentedGroup.toGroup.of _

lemma edge {i j : Idx} (h : graph.Adj i j) : Commute (a i) (a j) := by
  apply commutatorElement_eq_one_iff_commute.mp
  have he : ⁅FreeGroup.of i,FreeGroup.of j⁆ ∈ edgeRelators := ⟨i,j,h,rfl⟩
  have := PresentedGroup.one_of_mem he
  rw [map_commutatorElement] at this
  exact this

lemma commCrit {D : Subgroup R} (f : R →* S) :
    ⁅D,D⁆ ≤ f.ker ↔ ∀ x ∈ D, ∀ y ∈ D, Commute (f x) (f y) := by
  simp only [Subgroup.commutator_le, MonoidHom.mem_ker,map_commutatorElement,
    commutatorElement_eq_one_iff_commute]

lemma dmap (f : R →* S) {n : ℕ} {x : R} (hx : x ∈ derivedSeries R n) :
    f x ∈ derivedSeries S n := map_derivedSeries_le_derivedSeries f n ⟨x,hx,rfl⟩

lemma dquot (D : Subgroup R) [D.Normal] (n : ℕ) (h : derivedSeries R n ≤ D) :
    derivedSeries (R ⧸ D) n = ⊥ := by
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective D),Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']
  exact h

lemma dker (f : R →* S) {n : ℕ} (h : derivedSeries S n = ⊥) : derivedSeries R n ≤ f.ker :=
  fun _ hx => Subgroup.mem_bot.mp (h.le (dmap f hx))

lemma dsub {n : ℕ} (h : derivedSeries R n = ⊥) (D : Subgroup R) : derivedSeries D n = ⊥ := by
  have := dker D.subtype h
  rwa [D.ker_subtype,le_bot_iff] at this

lemma dcom {n : ℕ} {x y : R} (hx : x ∈ derivedSeries R n) (hy : y ∈ derivedSeries R n) :
    ⁅x,y⁆ ∈ derivedSeries R (n+1) := Subgroup.commutator_mem_commutator hx hy

lemma dcomm (x y : R) : ⁅x,y⁆ ∈ derivedSeries R 1 :=
  dcom (n := 0) (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma cn {D : Subgroup R} [D.Normal] {x : R} (hx : x ∈ D) (g : R) :
    MulAut.conj g x ∈ D := Subgroup.Normal.conj_mem inferInstance x hx g

lemma cn' {D : Subgroup R} {x g : R} (hx : x ∈ ⁅D,D⁆) (hg : g ∈ D) :
    MulAut.conj g x ∈ ⁅D,D⁆ :=
  (Subgroup.mem_normalizer_iff.mp (Subgroup.normalizer_commutator_ge_left D D hg) x).mp hx

lemma commuteAt {D : Subgroup R} (h : ⁅D,D⁆ = ⊥) {x y : R} (hx : x ∈ D) (hy : y ∈ D) :
    Commute x y := by
  apply commutatorElement_eq_one_iff_commute.mp
  exact Subgroup.mem_bot.mp (h.le (Subgroup.commutator_mem_commutator hx hy))

lemma cmcl {V : Set R} {z x : R} (hx : x ∈ Subgroup.closure V)
    (h : ∀ v ∈ V, Commute v z) : Commute x z := by
  induction hx using Subgroup.closure_induction with
  | mem v hv => exact h v hv
  | one => exact Commute.one_left _
  | mul _ _ _ _ hi hj => exact hi.mul_left hj
  | inv _ _ hi => exact hi.inv_left

lemma congCl {V : Set R} {x : R} (hx : x ∈ Subgroup.closure V)
    (f g : R →* S) (h : ∀ v ∈ V, f v = g v) : f x = g x := by
  induction hx using Subgroup.closure_induction with
  | mem v hv => exact h v hv
  | one => simp
  | mul _ _ _ _ hi hj => rw [map_mul,map_mul,hi,hj]
  | inv _ _ hi => rw [map_inv,map_inv,hi]

abbrev N := derivedSeries A 2
abbrev Q := A ⧸ N
def pr : A →* Q := QuotientGroup.mk' N
lemma pr_surj : Function.Surjective pr := QuotientGroup.mk'_surjective N
lemma pr_one {x : A} : pr x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
lemma pr_ker : pr.ker = N := QuotientGroup.ker_mk' _
lemma g_three : derivedSeries G 3 = ⊥ := dquot _ _ le_rfl
lemma q_two : derivedSeries Q 2 = ⊥ := dquot _ _ le_rfl

abbrev B := Subgroup.closure (a '' {i | i < 16})
abbrev C (t : Idx) := Subgroup.closure (a '' {i | graph.Adj t i})
lemma inB {i : Idx} (hi : i < 16) : a i ∈ B := Subgroup.subset_closure ⟨i,hi,rfl⟩
lemma inC {i t : Idx} (hi : graph.Adj t i) : a i ∈ C t := Subgroup.subset_closure ⟨i,hi,rfl⟩
lemma CB {t : Idx} (ht : 16 ≤ t) : C t ≤ B := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,hi,rfl⟩
  apply inB
  change graph.Adj _ _ at hi
  have hc : ∀ t i : Fin 19, 16 ≤ t → graph.Adj t i → i < 16 := by
    simp only [graph,SimpleGraph.fromRel_adj]
    omega
  exact hc t i ht hi

/-- Retractions onto induced subgroups. -/
def cut (p : Idx → Prop) : A →* A :=
  send (fun i => if p i then a i else 1) (by
    intro i j h
    split <;> split
    · exact edge h
    · exact Commute.one_right _
    all_goals exact Commute.one_left _)

lemma cut_fix {p : Idx → Prop} {x : A} (h : x ∈ Subgroup.closure (a '' {i | p i})) :
    cut p x = x := by
  refine congCl h (cut p) (MonoidHom.id _) ?_
  rintro _ ⟨i,hi,rfl⟩
  simp [cut,show p i from hi]

lemma cut_der {p : Idx → Prop} {x : A} (h : x ∈ Subgroup.closure (a '' {i | p i}))
    (hx : x ∈ N) : x ∈ ⁅⁅Subgroup.closure (a '' {i | p i}),Subgroup.closure (a '' {i | p i})⁆,
      ⁅Subgroup.closure (a '' {i | p i}),Subgroup.closure (a '' {i | p i})⁆⁆ := by
  have e : (⊤ : Subgroup A).map (cut p) ≤ Subgroup.closure (a '' {i | p i}) := by
    rw [← PresentedGroup.closure_range_of edgeRelators,MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    change cut p (a i) ∈ _
    rw [cut,send_a]
    split
    · exact Subgroup.subset_closure ⟨i,by assumption,rfl⟩
    · exact Subgroup.one_mem _
  have h' : x ∈ N.map (cut p) := ⟨x,hx,cut_fix h⟩
  change x ∈ (⁅⁅(⊤ : Subgroup A),⊤⁆,⁅⊤,⊤⁆⁆ : Subgroup A).map (cut p) at h'
  simp only [Subgroup.map_commutator] at h'
  exact Subgroup.commutator_mono (Subgroup.commutator_mono e e) (Subgroup.commutator_mono e e) h'

def ret : Q →* Q := QuotientGroup.lift N (pr.comp (cut (· < 16))) (dker _ q_two)
lemma ret_pr (x : A) : ret (pr x) = pr (cut (· < 16) x) := rfl
abbrev U := ret.ker
lemma ret_t {i : Idx} (h : 16 ≤ i) : pr (a i) ∈ U := by
  simp [MonoidHom.mem_ker,ret_pr,cut,not_lt.mpr h,U]

lemma ret_b {x : A} (h : x ∈ B) : ret (pr x) = pr x := by rw [ret_pr,cut_fix h]
