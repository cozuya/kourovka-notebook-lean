module
public import Recognize
public import Batch

@[expose] public section
namespace Kourovka1256.Raw
open Primrec Classical

/-- Each entry without a known later equivalent contributes one. -/
noncomputable def score (R : P × P → Prop) (L : List P) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p l k =>
    if ∃ q ∈ l, R (p,q) then k else k+1) L

theorem score_cons (R : P × P → Prop) (p : P) (l : List P) :
    score R (p::l) = if ∃ q ∈ l, R (p,q) then score R l else score R l + 1 := rfl

theorem pr_score {R : ℕ → P × P → Prop} (hR : PrimrecRel R) :
    Primrec₂ fun t => score (R t) := by
  let B (q : P) (x : (ℕ × List P) × P × List P × ℕ) := R x.1.1 (x.2.1,q)
  have hB : PrimrecRel B := hR.comp (fst.comp (fst.comp snd))
    ((fst.comp (snd.comp snd)).pair fst)
  let c (x : ℕ × List P) (z : P × List P × ℕ) :=
    if ∃ q ∈ z.2.1, R x.1 (z.1,q) then z.2.2 else z.2.2+1
  have hc : Primrec₂ c := by
    apply Primrec₂.mk
    unfold c
    apply Primrec.ite
    · exact hB.exists_mem_list.comp (fst.comp (snd.comp snd)) Primrec.id
    · exact snd.comp (snd.comp snd)
    · exact succ.comp (snd.comp (snd.comp snd))
  exact list_rec snd (const 0) hc

theorem score_gap {R S : P × P → Prop} (L : List P)
    (h : ∀ p ∈ L, ∀ q ∈ L, R (p,q) → S (p,q)) : score S L ≤ score R L := by
  induction L with
  | nil => exact le_rfl
  | cons p L ih =>
    have hl := ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    have hh : (∃ q ∈ L, R (p,q)) → ∃ q ∈ L, S (p,q) := by
      rintro ⟨q,hq,h'⟩
      exact ⟨q,hq,h p (by simp) q (by simp [hq]) h'⟩
    rw [score_cons,score_cons]
    split <;> split <;> try omega
    next h1 h2 => exact (h1 (hh h2)).elim

theorem score_eq {R S : P × P → Prop} (L : List P)
    (h : ∀ p ∈ L, ∀ q ∈ L, R (p,q) ↔ S (p,q)) : score R L = score S L :=
  le_antisymm (score_gap L fun p hp q hq => (h p hp q hq).mpr)
    (score_gap L fun p hp q hq => (h p hp q hq).mp)

theorem score_card {X : Type} (f : P → X) (L : List P) :
    score (fun x => f x.1 = f x.2) L = (L.map f).toFinset.card := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [score_cons,ih,List.map_cons,List.toFinset_cons]
    have h : (∃ q ∈ L, f p = f q) ↔ f p ∈ (L.map f).toFinset := by
      simp [eq_comm]
    split
    next ht => rw [Finset.insert_eq_of_mem (h.mp ht)]
    next ht => rw [Finset.card_insert_of_notMem (mt h.mpr ht)]

def Iso (x : P × P) := Nonempty (G x.1 ≃* G x.2)

theorem score_exact {X : Type} [Finite X] (f : P → X) (L : List P)
    (covers : ∀ x, ∃ p ∈ L, f p = x) (matchesOn : ∀ p ∈ L, ∀ q ∈ L, Iso (p,q) ↔ f p = f q) :
    score Iso L = Nat.card X := by
  let _ := Fintype.ofFinite X
  have he : (L.map f).toFinset = Finset.univ := by ext; simp [covers]
  rw [score_eq (S := fun x => f x.1 = f x.2) L matchesOn,score_card,he,
    Finset.card_univ,Nat.card_eq_fintype_card]

theorem settle {R : ℕ → P × P → Prop} (m : ∀ i j, i ≤ j → ∀ x, R i x → R j x)
    (e : ∀ x, Iso x ↔ ∃ t, R t x) (L : List P) :
    ∃ t₀, ∀ t ≥ t₀, score (R t) L = score Iso L := by
  let S (t : ℕ) (x : P × P) := R t x ↔ Iso x
  have sm : ∀ a b, a ≤ b → ∀ x, S a x → S b x := by
    intro a b hab x h
    exact ⟨fun h' => (e x).mpr ⟨b,h'⟩,fun h' => m _ _ hab x (h.mpr h')⟩
  have se (x : P × P) : ∃ t, S t x := by
    by_cases h : Iso x
    · obtain ⟨t,ht⟩ := (e x).mp h
      exact ⟨t,iff_of_true ht h⟩
    · exact ⟨0,iff_of_false (fun h' => h ((e x).mpr ⟨0,h'⟩)) h⟩
  obtain ⟨t₀,h⟩ := Semi.uniform sm (L.product L) (fun x _ => se x)
  exact ⟨t₀,fun t ht => score_eq _ fun p hp q hq =>
    sm _ _ ht _ (h (p,q) (List.mem_product.mpr ⟨hp,hq⟩))⟩

theorem upper_computable {f : ℕ → ℕ} (h : ∀ n, score Iso (batch n) = f n) :
    ∃ a : ℕ × ℕ → ℕ, Primrec a ∧ ∀ n, Antitone (fun t => a (t,n)) ∧
      ∃ t₀, ∀ t ≥ t₀, a (t,n) = f n := by
  obtain ⟨R,hR,m,e⟩ := recognizes_iso
  refine ⟨fun x => score (R x.1) (batch x.2), (pr_score hR).comp fst (pr_batch.comp snd),?_⟩
  intro n
  obtain ⟨t₀,ht⟩ := settle m e (batch n)
  exact ⟨fun _ _ hij => score_gap _ fun _ _ _ _ => m _ _ hij _,t₀,fun t h' => (ht t h').trans (h n)⟩

/-- Equality with the exact count also forces the comparisons at the end of
an enumeration to be correct. -/
theorem last_comparison {R : P × P → Prop} (sound : ∀ x, R x → Iso x)
    (L : List P) (p q : P)
    (h : score R (L ++ [p,q]) = score Iso (L ++ [p,q])) : R (p,q) ↔ Iso (p,q) := by
  induction L with
  | nil =>
    have hz (S : P × P → Prop) : score S [q] = 1 := by rw [score_cons]; simp [score]
    simp only [List.nil_append,score_cons _ p,hz,List.mem_singleton,exists_eq_left] at h
    by_cases hR : R (p,q) <;> by_cases hS : Iso (p,q) <;> simp only [hR,hS,ite_true,ite_false] at h ⊢ <;> omega
  | cons u L ih =>
    rw [List.cons_append,score_cons,score_cons] at h
    have hs := score_gap (R := R) (S := Iso) (L ++ [p,q]) (fun _ _ _ _ => sound _)
    apply ih
    split at h <;> split at h <;> try omega
    next h1 h2 =>
      obtain ⟨v,hv,hv'⟩ := h1
      exact False.elim (h2 ⟨v,hv,sound _ hv'⟩)

end Kourovka1256.Raw
