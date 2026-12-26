module
public import Mathlib

@[expose] public section
namespace Kourovka1256.Raw

abbrev W := List (ℕ × Bool)
abbrev P := ℕ × List W

/-- Indices outside the actual generating set stand for the identity. -/
def rel (p : P) (u : W) : Prop :=
  u ∈ p.2 ∨ (u.length = 1 ∧ p.1 ≤ (u.getD 0 (0,false)).1 ∧ (u.getD 0 (0,false)).2 = true)

theorem rel_iff (p : P) (u : W) :
    rel p u ↔ u ∈ p.2 ∨ ∃ i, p.1 ≤ i ∧ u = [(i,true)] := by
  unfold rel
  cases u with
  | nil => simp
  | cons a t =>
    rcases a with ⟨i,b⟩
    cases t <;> cases b <;> simp

abbrev rels (p : P) := FreeGroup.mk '' {u | rel p u}
abbrev G (p : P) := PresentedGroup (rels p)

def gen (p : P) (i : ℕ) : G p := PresentedGroup.of i

def readW (p : P) (u : W) : G p := PresentedGroup.mk (rels p) (FreeGroup.mk u)

theorem triv_rel (p : P) {u : W} (hu : u ∈ p.2) : readW p u = 1 :=
  PresentedGroup.one_of_mem ⟨u,Or.inl hu,rfl⟩

theorem gen_out {p : P} {i : ℕ} (hi : p.1 ≤ i) : gen p i = 1 :=
  PresentedGroup.one_of_mem ⟨[(i,true)], (rel_iff _ _).mpr (.inr ⟨i,hi,rfl⟩), rfl⟩

theorem readW_surj (p : P) : Function.Surjective (readW p) := by
  intro g
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective (rels p) g
  exact ⟨x.toWord, by rw [readW,FreeGroup.mk_toWord]⟩

theorem append (p : P) (u v : W) : readW p (u ++ v) = readW p u * readW p v :=
  (PresentedGroup.mk _).map_mul (FreeGroup.mk u) (FreeGroup.mk v)

theorem inv (p : P) (u : W) : readW p (FreeGroup.invRev u) = (readW p u)⁻¹ :=
  map_inv (PresentedGroup.mk _) (FreeGroup.mk u)

abbrev Fact := W × W × Bool

def block (a : Fact) : W :=
  let z := a.1 ++ a.2.1 ++ FreeGroup.invRev a.1
  if a.2.2 then z else FreeGroup.invRev z

theorem belongs (p : P) (a : Fact) (h : rel p a.2.1) : readW p (block a) = 1 := by
  have h0 : readW p a.2.1 = 1 := PresentedGroup.one_of_mem ⟨_,h,rfl⟩
  unfold block
  dsimp only
  split <;> simp [append, inv, h0]

theorem write_conjugate {p : P} {x : FreeGroup ℕ}
    (hx : x ∈ Group.conjugatesOfSet (rels p)) :
    ∃ c w : W, rel p w ∧ FreeGroup.mk (c ++ w ++ FreeGroup.invRev c) = x := by
  obtain ⟨_, ⟨w,hw,rfl⟩,h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact ⟨g.toWord,w,hw,by rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
    FreeGroup.mk_toWord]⟩

theorem certificate (p : P) (x : FreeGroup ℕ) (hx : x ∈ Subgroup.normalClosure (rels p)) :
    ∃ z : List Fact, (∀ a ∈ z, rel p a.2.1) ∧ FreeGroup.mk (z.flatMap block) = x := by
  unfold Subgroup.normalClosure at hx
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨[],by simp,rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    obtain ⟨c,w,hw,rfl⟩ := write_conjugate hx
    exact ⟨(c,w,true)::z, List.forall_mem_cons.mpr ⟨hw,hz⟩, rfl⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    obtain ⟨c,w,hw,rfl⟩ := write_conjugate hx
    exact ⟨(c,w,false)::z, List.forall_mem_cons.mpr ⟨hw,hz⟩, rfl⟩

theorem test (p : P) (u : W) : readW p u = 1 ↔
    ∃ z : List Fact, (∀ a ∈ z, rel p a.2.1) ∧
      FreeGroup.reduce (z.flatMap block) = FreeGroup.reduce u := by
  constructor
  · intro h
    obtain ⟨z,hz,h'⟩ := certificate p _ (PresentedGroup.mk_eq_one_iff.mp h)
    exact ⟨z,hz,FreeGroup.reduce.sound h'⟩
  · rintro ⟨z,hz,h⟩
    rw [readW, ← FreeGroup.reduce.exact h]
    change readW p (z.flatMap block) = 1
    clear h
    induction z with
    | nil => rfl
    | cons a z ih =>
      obtain ⟨ha,hz'⟩ := List.forall_mem_cons.mp hz
      rw [List.flatMap_cons, append, belongs _ _ ha, ih hz', one_mul]

/-- A finite assignment of words to all the generators in a presentation. -/
def asgn (r : ℕ) (a : List W) (i : ℕ) := if i < r then a.getD i [] else []

def substW (r : ℕ) (a : List W) (w : W) : W :=
  w.flatMap fun x => if x.2 then asgn r a x.1 else FreeGroup.invRev (asgn r a x.1)

theorem subst_eval (q : P) (r : ℕ) (a : List W) (u : W) :
    readW q (substW r a u) = FreeGroup.lift (fun i => readW q (asgn r a i)) (FreeGroup.mk u) := by
  rw [FreeGroup.lift_mk]
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [substW, List.flatMap_cons, append, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    cases x.2 <;> simp [inv]

theorem descends (p q : P) (a : List W)
    (ha : ∀ w ∈ p.2, readW q (substW p.1 a w) = 1) :
    ∃ f : G p →* G q, ∀ w, f (readW p w) = readW q (substW p.1 a w) := by
  let g (i : ℕ) := readW q (asgn p.1 a i)
  have h : ∀ x ∈ rels p, FreeGroup.lift g x = 1 := by
    rintro _ ⟨w,hw,rfl⟩
    rcases (rel_iff _ _).mp hw with hw | ⟨i,hi,rfl⟩
    · rw [← ha _ hw, subst_eval]
    · change FreeGroup.lift g (FreeGroup.of i) = 1
      rw [FreeGroup.lift_apply_of]
      simp only [g,asgn,not_lt.mpr hi,ite_false]; rfl
  refine ⟨PresentedGroup.toGroup h,fun w => ?_⟩
  rw [subst_eval]
  rfl

theorem finite_table {p q : P} (f : G p →* G q) :
    ∃ a : List W, ∀ w, f (readW p w) = readW q (substW p.1 a w) := by
  choose u hu using readW_surj q
  let a := (List.range p.1).map fun i => u (f (gen p i))
  have hg (i : ℕ) : f (gen p i) = readW q (asgn p.1 a i) := by
    by_cases hi : i < p.1
    · have h : i < a.length := by simp [a,hi]
      simp only [asgn, hi, ite_true,List.getD_eq_getElem _ _ h]
      simp [a,hu]
    · simp only [gen_out (le_of_not_gt hi),map_one,asgn,hi,ite_false]; rfl
  refine ⟨a,fun w => ?_⟩
  rw [subst_eval]
  exact FreeGroup.lift_unique (f.comp (PresentedGroup.mk (rels p))) hg

def undo (p q : P) (a b : List W) (i : ℕ) : W :=
  substW q.1 b (asgn p.1 a i) ++ [(i,false)]

theorem undo_iff (p q : P) (a b : List W) (f : G p →* G q) (g : G q →* G p)
    (hf : ∀ w, f (readW p w) = readW q (substW p.1 a w))
    (hg : ∀ w, g (readW q w) = readW p (substW q.1 b w)) :
    (∀ i ∈ List.range p.1, readW p (undo p q a b i) = 1) ↔ g.comp f = MonoidHom.id (G p) := by
  have h (i : ℕ) : readW p (undo p q a b i) = 1 ↔ g (f (gen p i)) = gen p i := by
    rw [undo, append, ← hg]
    have hf' : f (gen p i) = readW q (asgn p.1 a i) := by
      change f (readW p [(i,true)]) = _
      simpa! [substW] using hf [(i,true)]
    rw [← hf', show readW p [(i,false)] = (gen p i)⁻¹ from inv p [(i,true)],
      mul_inv_eq_one]
  simp_rw [h]
  constructor
  · intro he
    apply PresentedGroup.ext
    intro i
    change g (f (gen p i)) = gen p i
    by_cases hi : i < p.1
    · exact he _ (List.mem_range.mpr hi)
    · rw [gen_out (le_of_not_gt hi),map_one,map_one]
  · intro he i _
    exact DFunLike.congr_fun he (gen p i)

def passes (p q : P) (a b : List W) : Prop :=
  (∀ w ∈ p.2, readW q (substW p.1 a w) = 1) ∧
  ∀ i ∈ List.range p.1, readW p (undo p q a b i) = 1

theorem iso_criterion (p q : P) : Nonempty (G p ≃* G q) ↔
    ∃ a b : List W, passes p q a b ∧ passes q p b a := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨a,ha⟩ := finite_table (p := p) (q := q) e.toMonoidHom
    obtain ⟨b,hb⟩ := finite_table (p := q) (q := p) e.symm.toMonoidHom
    refine ⟨a,b,⟨?_, (undo_iff _ _ _ _ _ _ ha hb).mpr (by ext; simp)⟩,
      ?_,(undo_iff _ _ _ _ _ _ hb ha).mpr (by ext; simp)⟩
    · intro w hw; rw [← ha, triv_rel _ hw, map_one]
    · intro w hw; rw [← hb, triv_rel _ hw, map_one]
  · rintro ⟨a,b,⟨ha,ha'⟩,hb,hb'⟩
    obtain ⟨f,hf⟩ := descends p q a ha
    obtain ⟨g,hg⟩ := descends q p b hb
    exact ⟨MonoidHom.toMulEquiv f g ((undo_iff _ _ _ _ _ _ hf hg).mp ha')
      ((undo_iff _ _ _ _ _ _ hg hf).mp hb')⟩

end Kourovka1256.Raw
