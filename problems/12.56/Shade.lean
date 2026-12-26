module
public import Tree

@[expose] public section
namespace Kourovka1256.Tree
open Classical FreeGroup
variable {A : Type} [DecidableEq A]

/-- Agreement on a set of vertices, up to finitely many exceptions. -/
def flat (C U : Set (FreeGroup A)) (b : Prop) :=
  {v | v ∈ U ∧ ¬ (v ∈ C ↔ b)}.Finite

def plain (C U : Set (FreeGroup A)) := ∃ b, flat C U b

def tame (C : Set (FreeGroup A)) :=
  {v | ∃ a, ¬ (v ∈ C ↔ nextV v a ∈ C)}.Finite

variable {C U V : Set (FreeGroup A)} {x y o : FreeGroup A} {a b : L A} {p q : Prop}

omit [DecidableEq A] in
theorem flat.mono (h : flat C U p) (hs : V ⊆ U) : flat C V p :=
  Set.Finite.subset h fun _ hv => ⟨hs hv.1,hv.2⟩

omit [DecidableEq A] in
theorem flat.unique (h : flat C U p) (h' : flat C U q) (hi : U.Infinite) : p = q := by
  by_contra hn
  apply hi
  apply (Set.Finite.union h h').subset
  intro z hz
  by_cases he : z ∈ C ↔ p
  · exact Or.inr ⟨hz,fun he' => hn (propext (he.symm.trans he'))⟩
  · exact Or.inl ⟨hz,he⟩

omit [DecidableEq A] in
theorem plain.mono (h : plain C U) (hs : V ⊆ U) : plain C V :=
  h.imp fun _ h' => h'.mono hs

theorem still {y : FreeGroup A} {a : L A} {r : ℕ}
    (ht : ∀ v, r ≤ level o v → ∀ d, v ∈ C ↔ nextV v d ∈ C) (ho : o ∈ cone y a)
    (hr : r ≤ level o y) (hw : x ∉ cone y a) : y ∈ C ↔ x ∈ C := by
  by_cases he : x = y
  · rw [he]
  obtain ⟨b,hb⟩ := direction he
  have hn : o ∉ cone y b := dir_other ho (fun e => hw (e ▸ hb))
  have h1 := outside hn
  have h2 : x ∉ cone (nextV y b) (rev b) := by rw [← compl]; simpa
  exact (ht y hr b).trans (still ht h1.2 (by rw [h1.1]; omega) h2)
termination_by level x y
decreasing_by apply inside; assumption

theorem bounded (ht : tame C) (o : FreeGroup A) :
    ∃ r : ℕ, ∀ v, r ≤ level o v → ∀ d, v ∈ C ↔ nextV v d ∈ C := by
  obtain ⟨r,hr⟩ := (Set.Finite.image (level o) ht).bddAbove
  refine ⟨r+1,fun v hv d => ?_⟩
  by_contra hn
  have h : level o v ≤ r := hr ⟨v,⟨d,hn⟩,rfl⟩
  omega

variable [Fintype A]

theorem flat_from_cones {y : FreeGroup A} (h : ∀ a, ∀ z ∈ U, z ∈ cone y a →
    flat C (cone y a) p) : flat C U p := by
  have hl (a : L A) : {v | v ∈ U ∧ v ∈ cone y a ∧ ¬(v ∈ C ↔ p)}.Finite := by
    by_cases he : ∃ z ∈ U, z ∈ cone y a
    · obtain ⟨z,hz,hz'⟩ := he
      exact Set.Finite.subset (h _ _ hz hz') (fun v hv => hv.2)
    · exact Set.finite_empty.subset (fun v hv => (he ⟨v,hv.1,hv.2.1⟩).elim)
  refine ((Set.finite_iUnion hl).insert y).subset ?_
  intro v hv
  by_cases e : v = y
  · exact .inl e
  obtain ⟨a,ha⟩ := direction e
  exact .inr (Set.mem_iUnion.mpr ⟨a,hv.1,ha,hv.2⟩)

/-- A fork is a vertex with two different colours among its outgoing
branches other than its stem. All of those branches have settled. -/
structure Fork (C : Set (FreeGroup A)) (y : FreeGroup A) (a : L A) : Prop where
  split : ¬ plain C (cone y a)ᶜ
  settled : ∀ b, a ≠ b → plain C (cone y b)

theorem descend {y : FreeGroup A} {a : L A} (ht : tame C) (ho : o ∈ cone y a)
    (hn : ¬plain C (cone y a)ᶜ) :
    ∃ z b, Fork C z b ∧ (cone z b)ᶜ ⊆ (cone y a)ᶜ := by
  obtain ⟨r,hr⟩ := bounded ht o
  suffices aux : ∀ d : ℕ, ∀ y a, o ∈ cone y a → ¬plain C (cone y a)ᶜ → r ≤ level o y + d →
      ∃ z b, Fork C z b ∧ (cone z b)ᶜ ⊆ (cone y a)ᶜ from aux r _ _ ho hn (by omega)
  intro d
  induction d with
  | zero =>
    intro y a h1 h2 h3
    refine (h2 ⟨y ∈ C,Set.finite_empty.subset ?_⟩).elim
    intro v hv
    exact (hv.2 (still hr h1 h3 hv.1).symm).elim
  | succ d ih =>
    intro y a h1 h2 h3
    by_cases h : ∀ b, a ≠ b → plain C (cone y b)
    · exact ⟨y,a,⟨h2,h⟩,Set.Subset.rfl⟩
    push Not at h
    obtain ⟨b,hb,hb'⟩ := h
    have h4 := outside (dir_other h1 hb)
    have he : (cone (nextV y b) (rev b))ᶜ = cone y b := by rw [← compl,compl_compl]
    obtain ⟨z,c,hz,hc⟩ := ih (nextV y b) (rev b) h4.2 (by rwa [he]) (by rw [h4.1]; omega)
    rw [he] at hc
    exact ⟨z,c,hz,fun v hv => dir_other (hc hv) hb.symm⟩

theorem dichotomy (ht : tame C) :
    (∃ y, ∀ b, plain C (cone y b)) ∨
    (∃ y a z b, Fork C y a ∧ Fork C z b ∧ (cone z b)ᶜ ⊆ cone y a) := by
  by_cases h : ∃ y, ∀ b, plain C (cone y b)
  · exact .inl h
  right
  push Not at h
  obtain ⟨d,hd⟩ := h 1
  obtain ⟨y,a,hy,_⟩ := descend ht (outside (not_self 1 d)).2 (by rwa [← compl,compl_compl])
  have hn : ¬plain C (cone y a) := by
    intro hp
    obtain ⟨b,hb⟩ := h y
    by_cases he : a = b
    · exact hb (he ▸ hp)
    · exact hb (hy.settled _ he)
  obtain ⟨z,b,hz,hb⟩ := descend ht (outside (not_self y a)).2 (by rwa [← compl,compl_compl])
  rw [← compl,compl_compl] at hb
  exact ⟨y,a,z,b,hy,hz,hb⟩

omit [Fintype A] in
theorem partition_colors {J : Finset (L A)} (h : ∀ b ∈ J, plain C (cone y b)) :
    ∃ S : Finset (L A), S ⊆ J ∧ ∀ b ∈ J, flat C (cone y b) (b ∈ S) := by
  let S := J.filter fun b => flat C (cone y b) True
  refine ⟨S,Finset.filter_subset _ _,?_⟩
  intro b hb
  obtain ⟨p,hp⟩ := h b hb
  have he : b ∈ S ↔ p := by
    rw [Finset.mem_filter,and_iff_right hb]
    exact ⟨fun ht => by rw [hp.unique ht (cone_infinite _ _)]; trivial,
      fun ht => (eq_true ht) ▸ hp⟩
  rw [he]; exact hp

theorem Fork.colors (hf : Fork C y a) : ∃ S : Finset (L A),
    a ∉ S ∧ S.Nonempty ∧ (∃ b, b ≠ a ∧ b ∉ S) ∧
      ∀ b, b ≠ a → flat C (cone y b) (b ∈ S) := by
  obtain ⟨S,hS,he⟩ := partition_colors (J := Finset.univ.erase a)
    (fun b hb => hf.settled b (Finset.mem_erase.mp hb).1.symm)
  have hh (b) (hb : b ≠ a) := he b (by simp [hb])
  refine ⟨S,fun ha => Finset.notMem_erase _ _ (hS ha),?_,?_,hh⟩
  · by_contra hn
    refine hf.split ⟨False,flat_from_cones (y := y) ?_⟩
    intro b v hv h
    have hb : b ≠ a := fun he => hv (he ▸ h)
    simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using hh b hb
  · by_contra! hn
    refine hf.split ⟨True,flat_from_cones (y := y) ?_⟩
    intro b v hv h
    have hb : b ≠ a := fun he => hv (he ▸ h)
    simpa [hn b hb] using hh b hb

end Kourovka1256.Tree
