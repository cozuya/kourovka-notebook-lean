module
public import Tree

@[expose] public section
namespace Kourovka1256.Tree
open Finset
variable {A : Type} [DecidableEq A] {l : ℕ}

noncomputable def hit (p : Prop) : ℕ := by classical exact if p then 1 else 0

@[simp] theorem hit_true : hit True = 1 := by simp [hit]
@[simp] theorem hit_false : hit False = 0 := by simp [hit]

theorem hit_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ∑ i, hit (p i) = #{i | p i} := by
  rw [show #{i | p i} = ∑ i, if p i then 1 else 0 by rw [← sum_filter]; simp]
  apply sum_congr rfl; intro i _; by_cases h : p i <;> simp [h]

noncomputable def deg (g : Fin l → A) (i : A) := ∑ j, hit (g j = i)

def clean (f : Fin l → L A) := ∀ i, rev (f i) ≠ f (finRotate l i)

def diff (S : Finset (L A)) (x y : L A) := ¬(x ∈ S ↔ y ∈ S)

noncomputable def turns (f : Fin l → L A) (p : L A → L A → Prop) :=
  ∑ i, hit (p (rev (f i)) (f (finRotate l i)))

noncomputable def cap (f : Fin l → L A) (S : Finset (L A)) := turns f (diff S)

noncomputable def forkCost (f : Fin l → L A) (a : L A) (S : Finset (L A)) :=
  turns f (fun x y => x ≠ a ∧ y ≠ a ∧ diff S x y)

variable {f : Fin l → L A}

omit [DecidableEq A] in
theorem clean.list (h : clean f) : FreeGroup.IsCyclicallyReduced (List.ofFn f) := by
  have he (i) : (f i).1 = (f (finRotate l i)).1 → (f i).2 = (f (finRotate l i)).2 := by
    intro h1
    by_contra h2
    exact h i (Prod.ext h1 (by change (!(f i).2) = _; cases h3 : (f i).2 <;> cases h4 : (f (finRotate l i)).2 <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]))
  cases l with
  | zero => simp
  | succ l =>
    constructor
    · apply List.isChain_iff_getElem.mpr
      intro i hi
      rw [List.length_ofFn] at hi
      have hh := he ⟨i,by omega⟩
      rw [finRotate_of_lt (by omega)] at hh
      simpa only [List.getElem_ofFn] using hh
    · intro a ha b hb
      simp only [Option.mem_def,List.getLast?_eq_getElem?,List.head?_eq_getElem?,List.length_ofFn,
        Nat.succ_sub_one,List.getElem?_eq_getElem (show l < (List.ofFn f).length by simp),
        List.getElem?_eq_getElem (show 0 < (List.ofFn f).length by simp),List.getElem_ofFn,Option.some.injEq] at ha hb
      subst a b
      have hh := he ⟨l,by omega⟩
      rw [finRotate_last'] at hh
      exact hh

theorem singleton_cap (h : clean f) (a : L A) : cap f {a} = deg (Prod.fst ∘ f) a.1 := by
  have hi (i) : hit (diff {a} (rev (f i)) (f (finRotate l i))) =
      hit (rev (f i) = a) + hit (f (finRotate l i) = a) := by
    have hh := h i
    by_cases h1 : rev (f i) = a <;> by_cases h2 : f (finRotate l i) = a <;>
      simp [diff,h1,h2,-finRotate_apply]; grind
  unfold cap turns deg
  simp_rw [hi]
  rw [sum_add_distrib,Equiv.sum_comp (finRotate l) (fun i => hit (f i = a)),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rcases a with ⟨x,b⟩
  rcases hv : f i with ⟨y,c⟩
  by_cases he : y = x <;> cases b <;> cases c <;> simp [he,rev]

variable [Fintype A]

structure Good (d D : ℕ) (f : Fin l → L A) : Prop where
  reduced : clean f
  range : ∀ i, d ≤ deg (Prod.fst ∘ f) i ∧ deg (Prod.fst ∘ f) i ≤ D
  expand : ∀ S : Finset (L A), 2 ≤ #S → 2 ≤ #Sᶜ → 2 * D < cap f S + d

omit [Fintype A] in
theorem fork_eq {a : L A} {S : Finset (L A)} (ha : a ∉ S) :
    2 * forkCost f a S + cap f {a} = cap f S + cap f (insert a S) := by
  unfold forkCost cap turns
  rw [Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  generalize rev (f i) = x
  generalize f (finRotate l i) = y
  by_cases h1 : x = a
  · subst x; by_cases h2 : y = a <;> by_cases h3 : y ∈ S <;> simp [diff, *]
  by_cases h2 : y = a
  · subst y; by_cases h3 : x ∈ S <;> simp [diff, *]
  by_cases h3 : x ∈ S <;> by_cases h4 : y ∈ S <;> simp [diff, *]

theorem cap_compl (S : Finset (L A)) : cap f Sᶜ = cap f S := by
  simp [cap,turns,diff,not_iff_not]

variable {d D : ℕ}

theorem Good.one (h : Good d D f) {S : Finset (L A)} (hs : #S = 1) : d ≤ cap f S := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp hs
  rw [singleton_cap h.reduced]
  exact (h.range _).1

theorem Good.fork (hr : 4 ≤ Fintype.card (L A)) (h : Good d D f) (a : L A) (S : Finset (L A))
    (ha : a ∉ S) (hs : S.Nonempty) (ht : ∃ b, b ≠ a ∧ b ∉ S) :
    D < 2 * forkCost f a S := by
  obtain ⟨b,hb,hb'⟩ := ht
  have ht' : 0 < #(insert a S)ᶜ := card_pos.mpr ⟨b,by simp [hb,hb']⟩
  have h1 := fork_eq (f := f) ha
  rw [singleton_cap h.reduced] at h1
  have h2 := (h.range a.1).2
  have h3 := (h.range a.1).1
  have hs' := card_pos.mpr hs
  have e := card_insert_of_notMem ha
  have u := card_add_card_compl S
  have v := card_add_card_compl (insert a S)
  have h4 : d ≤ cap f S := by
    by_cases hq : #S = 1
    · exact h.one hq
    have := h.expand S (by omega) (by omega); omega
  by_cases hq : #(insert a S)ᶜ = 1
  · have h5 := h.one hq
    rw [cap_compl] at h5
    have := h.expand S (by omega) (by omega); omega
  have := h.expand (insert a S) (by omega) (by omega); omega

end Kourovka1256.Tree
