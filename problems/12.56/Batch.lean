module
public import Normalize
public import Rank

@[expose] public section
namespace Kourovka1256.Raw
open Primrec

variable {α : Type}

def expand (A : List α) (prev : List (List α)) : List (List α) :=
  [] :: A.flatMap fun a => prev.map (List.cons a)

def box (A : List α) (n : ℕ) := (expand A)^[n] [[]]

theorem mem_box (A : List α) (n : ℕ) (xs : List α) :
    xs ∈ box A n ↔ xs.length ≤ n ∧ ∀ a ∈ xs, a ∈ A := by
  unfold box
  induction n generalizing xs with
  | zero => simp; rintro rfl; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases xs with
    | nil => simp [expand]
    | cons x xs => simp [expand,ih,and_left_comm]

theorem pr_expand [Primcodable α] : Primrec₂ (@expand α) := by
  unfold expand
  refine Primrec₂.mk (list_cons.comp (const []) ?_)
  refine list_flatMap fst ?_
  exact Primrec₂.mk (list_map (snd.comp fst)
    (Primrec₂.mk (list_cons.comp (snd.comp fst) snd)))

theorem pr_box [Primcodable α] : Primrec₂ (@box α) := by
  exact nat_iterate (h := fun (x : List α × ℕ) => expand x.1) snd (const [[]])
    (Primrec₂.mk (pr_expand.comp (fst.comp fst) snd))

def letters (r : ℕ) : List (ℕ × Bool) :=
  (List.range r).flatMap fun i => [(i,false),(i,true)]

theorem mem_letters (r : ℕ) (x : ℕ × Bool) : x ∈ letters r ↔ x.1 < r := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [letters]

theorem pr_letters : Primrec letters := by
  exact list_flatMap list_range (Primrec₂.mk
    (list_cons.comp (snd.pair (const false)) (list_cons.comp (snd.pair (const true)) (const []))))

def cost (p : P) := p.1 + (p.2.map List.length).sum

theorem pr_cost : Primrec cost := by
  have h : Primrec (List.sum : List ℕ → ℕ) := by
    refine (list_foldr (h := fun (_ : List ℕ) (z : ℕ × ℕ) => z.1 + z.2) Primrec.id (const 0)
      (Primrec₂.mk <| nat_add.comp (fst.comp snd) (snd.comp snd))).of_eq ?_
    intro L
    induction L with
    | nil => rfl
    | cons x l ih => simp only [List.sum_cons]; rw [← ih]; rfl
  exact nat_add.comp fst (h.comp (list_map snd (Primrec₂.mk (list_length.comp snd))))

def batch (n : ℕ) : List P :=
  ((List.range (n+1)).flatMap fun r =>
    (box (box (letters r) n) (n+1)).map (Prod.mk r)).filter fun p => cost p ≤ n

theorem pr_batch : Primrec batch := by
  let b (n : ℕ) := (List.range (n+1)).flatMap fun r =>
    (box (box (letters r) n) (n+1)).map (Prod.mk r)
  have hb : Primrec b := by
    unfold b
    exact list_flatMap (list_range.comp succ) (Primrec₂.mk
      (list_map (pr_box.comp (pr_box.comp (pr_letters.comp snd) fst) (succ.comp fst))
        (Primrec₂.mk ((snd.comp fst).pair snd))))
  have hf : PrimrecRel fun p n => cost p ≤ n := nat_le.comp (pr_cost.comp fst) snd
  exact hf.listFilter.comp hb Primrec.id

theorem mem_batch (n : ℕ) (p : P) : p ∈ batch n ↔ cost p ≤ n ∧ p.2.length ≤ n+1 ∧
    ∀ w ∈ p.2, ∀ x ∈ w, x.1 < p.1 := by
  rcases p with ⟨r,L⟩
  simp only [batch,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,
    Prod.mk.injEq,mem_box,mem_letters,cost]
  constructor
  · rintro ⟨⟨_,_,_,⟨hlen,h⟩,rfl,rfl⟩,hc⟩
    exact ⟨of_decide_eq_true hc,hlen,fun w hw => (h w hw).2⟩
  · rintro ⟨hc,hlen,h⟩
    refine ⟨⟨r,by omega,L,⟨hlen,fun w hw => ⟨?_,h w hw⟩⟩,rfl,rfl⟩,decide_eq_true hc⟩
    have hle := List.single_le_sum (l := L.map List.length) (fun _ _ => Nat.zero_le _)
      w.length (List.mem_map_of_mem hw)
    omega

theorem batch_sound {n : ℕ} {p : P} (hp : p ∈ batch n) :
    ∃ (r : ℕ) (S : Finset (FinW r)), r + (∑ w ∈ S, w.length) ≤ n ∧
      (∀ w ∈ S, FreeGroup.IsCyclicallyReduced w) ∧
      Nonempty (G p ≃* PresentedGroup (FreeGroup.mk '' (S : Set (FinW r)))) := by
  rcases p with ⟨r,L⟩
  obtain ⟨hc,_,hv⟩ := (mem_batch n _).mp hp
  have he : ∃ xs : List (FinW r), xs.map wide = L := by
    apply Rank.assign
    intro w hw
    apply Rank.assign
    rintro ⟨i,b⟩ h
    exact ⟨(⟨i,hv _ hw (i,b) h⟩,b),rfl⟩
  obtain ⟨xs,rfl⟩ := he
  obtain ⟨S,hS,hred,hg⟩ := realizes xs
  simp [cost,wide,Function.comp_def] at hc
  change r + (xs.map List.length).sum ≤ n at hc
  exact ⟨r,S,by omega,hred,hg⟩

theorem batch_full {n r : ℕ} (S : Finset (FinW r))
    (h : r + (∑ w ∈ S, w.length) ≤ n) :
    ∃ p ∈ batch n, Nonempty (G p ≃* PresentedGroup (FreeGroup.mk '' (S : Set (FinW r)))) := by
  let L := (S.erase []).toList
  refine ⟨rawCode L, (mem_batch _ _).mpr ?_, ?_⟩
  · have hcost : r + (L.map List.length).sum ≤ n := by
      unfold L; rw [Finset.sum_map_toList]
      exact (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) r).trans h
    have hlen : L.length ≤ (L.map List.length).sum := by
      rw [← List.length_map (f := List.length)]
      apply List.length_le_sum_of_one_le
      intro i hi
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
      exact List.length_pos_of_ne_nil (Finset.mem_erase.mp (Finset.mem_toList.mp hw)).1
    refine ⟨by simpa [cost,rawCode,wide,Function.comp_def] using hcost,
      by simp only [rawCode,List.length_map]; omega,?_⟩
    intro w hw x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    obtain ⟨⟨i,b⟩,_,rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  · obtain ⟨a⟩ := raw_iso L
    have hb := as_finset L
    rw [show L.toFinset = S.erase [] by simp [L]] at hb
    obtain ⟨b⟩ := hb
    obtain ⟨c⟩ := Rank.omit_nil S
    exact ⟨(a.trans b).trans c.symm⟩

end Kourovka1256.Raw
