module
public import Turns
public import Variation

@[expose] public section
namespace Kourovka1256.Tree
open FreeGroup Set
variable {A : Type} {l : ℕ}

abbrev times (p : List (L A)) (n : ℕ) := (List.replicate n p).flatten

theorem times_len (p : List (L A)) (n : ℕ) : (times p n).length = n*p.length := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [Nat.succ_mul]; simp only [times,List.replicate_succ',List.flatten_concat,List.length_append]; rw [← ih]

theorem times_mk (p : List (L A)) (n : ℕ) : FreeGroup.mk (times p n) = FreeGroup.mk p ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',← ih]; simp only [times,List.replicate_succ,List.flatten_cons,mul_mk]

theorem head_turn (f : Fin l → L A) (i : Fin l) {n : ℕ} (hn : 0 < n) :
    ((List.ofFn f).drop (i.val+1) ++ times (List.ofFn f) n).head? = some (f (finRotate l i)) := by
  cases l with
  | zero => exact i.elim0
  | succ l =>
    rcases i with ⟨i,hi⟩
    by_cases h : i < l
    · rw [finRotate_of_lt h, List.head?_eq_getElem?,List.getElem?_append_left (by simp; omega),
        List.getElem?_drop,List.getElem?_eq_getElem (by simp; omega),List.getElem_ofFn]
    · obtain rfl : i = l := by omega
      rw [finRotate_last',List.drop_eq_nil_of_le (by simp),List.nil_append,List.head?_flatten_replicate hn.ne',
        List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]

theorem tail_turn (f : Fin l → L A) (i : Fin l) (j : ℕ) :
    (invRev (times (List.ofFn f) j ++ (List.ofFn f).take (i.val+1))).head? = some (rev (f i)) := by
  have he : (List.ofFn f).take (i.val+1) = (List.ofFn f).take i.val ++ [f i] := by
    rw [List.take_add_one,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]; rfl
  rw [he,invRev_append,invRev_append]; rfl

variable [DecidableEq A] {f : Fin l → L A}

theorem reach (hf : clean f) (x : FreeGroup A) {n : ℕ} (j : ℕ) (hj : j+1 < n) (i : Fin l) :
    ∃ v, level v x = j*l + i.val + 1 ∧ v ∈ cone x (rev (f i)) ∧
      v * FreeGroup.mk (List.ofFn f) ^ n ∈ cone x (f (finRotate l i)) := by
  let p := List.ofFn f
  let u := times p j ++ p.take (i.val+1)
  let w := p.drop (i.val+1) ++ times p (n-(j+1))
  have he : u ++ w = times p n := by
    unfold u w times
    rw [List.append_assoc,← List.append_assoc (p.take _),List.take_append_drop,← List.flatten_cons,
      ← List.flatten_append,← List.replicate_succ,← List.replicate_add,show j+(n-(j+1)+1) = n by omega]
  have hred : FreeGroup.IsReduced (u ++ w) := he.symm ▸ (hf.list.flatten_replicate n).1
  rw [FreeGroup.IsReduced,List.isChain_append] at hred
  have hu := FreeGroup.IsReduced.reduce_eq (L := u) hred.1
  have hw := FreeGroup.IsReduced.reduce_eq (L := w) hred.2.1
  refine ⟨x * (FreeGroup.mk u)⁻¹,?_,?_,?_⟩
  · rw [level,inv_mul_cancel_left,toWord_inv,invRev_length,toWord_mk,hu]
    simp [u,p,Nat.add_assoc]
  · rw [cone,mem_ofPred,inv_mul_cancel_left,toWord_inv,toWord_mk,hu]
    exact tail_turn f i j
  · rw [cone,mem_ofPred,← times_mk,← he,← mul_mk (L₁ := u) (L₂ := w),mul_assoc x,inv_mul_cancel_left,inv_mul_cancel_left,toWord_mk,hw]
    exact head_turn f i (by omega)

variable [Fintype A]

theorem lowerV (hf : clean f) (x : FreeGroup A) (C U : Set (FreeGroup A))
    (p : L A → L A → Prop) (s : L A → Prop)
    (h : ∀ a b, p a b → cone x a ⊆ U ∧ flat C (cone x a) (s a) ∧
      flat C (cone x b) (s b) ∧ ¬(s a ↔ s b)) :
    ∃ K : ℕ, ∀ n : ℕ, (bad C (FreeGroup.mk (List.ofFn f) ^ n)).Finite →
      n * turns f p ≤ (bad C (FreeGroup.mk (List.ofFn f) ^ n) ∩ U).ncard + K := by
  classical
  let E (a : L A) := {v | v ∈ cone x a ∧ ¬ (v ∈ C ↔ s a)}
  let B := ⋃ a : L A, if (E a).Finite then E a else ∅
  have hb : B.Finite := Set.finite_iUnion fun a => by split <;> simp_all only [finite_empty]
  have err (a : L A) (ha : flat C (cone x a) (s a)) (v : FreeGroup A) (hv : v ∈ cone x a)
      (he : v ∉ B) : v ∈ C ↔ s a := by
    by_contra hn
    exact he (mem_iUnion.mpr ⟨a,by rw [ite_eq_left (show (E a).Finite from ha)]; exact ⟨hv,hn⟩⟩)
  refine ⟨B.ncard+B.ncard+turns f p,?_⟩
  rintro (_|n) hg
  · simp
  let g := FreeGroup.mk (List.ofFn f) ^ (n+1)
  let T := (Finset.univ : Finset (Fin l)).filter fun i => p (rev (f i)) (f (finRotate l i))
  have ht : turns f p = T.card := hit_sum _
  have h1 (j : Fin n × ↥T) := reach hf x j.1 (n := n+1) (by omega) j.2.val
  choose v hv hv' hw using h1
  have hi : Function.Injective v := by
    intro a b he
    have eq := congrArg (fun z => level z x) he
    change level (v a) x = level (v b) x at eq
    rw [hv,hv] at eq
    have lt (a b : Fin n × ↥T) (h : a.1.val < b.1.val) :
        a.1.val*l + a.2.val.val + 1 < b.1.val*l + b.2.val.val + 1 := by
      have := Nat.mul_le_mul_right l h
      rw [Nat.succ_mul] at this; omega
    have eq1 : a.1 = b.1 := Fin.ext (by
      rcases lt_trichotomy a.1.val b.1.val with hab|hab|hab
      · exact False.elim ((lt a b hab).ne eq)
      · exact hab
      · exact False.elim ((lt b a hab).ne eq.symm))
    rw [eq1] at eq
    exact Prod.ext eq1 (Subtype.ext (Fin.ext (by omega)))
  have hs : v '' Set.univ ⊆ (bad C g ∩ U) ∪ (B ∪ (· * g⁻¹) '' B) := by
    rintro _ ⟨a,_,rfl⟩
    obtain ⟨hu,hl,hr,hd⟩ := h _ _ (Finset.mem_filter.mp a.2.property).2
    by_cases h2 : v a ∈ B
    · exact .inr (.inl h2)
    by_cases h3 : v a * g ∈ B
    · exact .inr (.inr ⟨_,h3,mul_inv_cancel_right _ _⟩)
    exact .inl ⟨fun he => hd ((err _ hl _ (hv' a) h2).symm.trans (he.trans (err _ hr _ (hw a) h3))),hu (hv' a)⟩
  have h4 := (ncard_le_ncard hs ((hg.inter_of_left _).union (hb.union (hb.image _)))).trans (ncard_union_le _ _)
  have h5 := ncard_union_le B ((· * g⁻¹) '' B)
  rw [ncard_image_of_injective _ (mul_left_injective _)] at h5
  rw [ncard_image_of_injective _ hi,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,← ht] at h4
  rw [Nat.succ_mul,← add_assoc]
  exact Nat.add_le_add_right (h4.trans (Nat.add_le_add_left h5 _)) _

end Kourovka1256.Tree
