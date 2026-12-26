module
public import Oracles
public import Score

@[expose] public section
namespace Kourovka1256.Raw
open Primrec Classical

theorem redundant (L : List P) (p q : P) (hp : p ∈ L) (hq : q ∈ L) :
    score Iso (L ++ [p,q]) = score Iso L := by
  let s : Setoid P := {
    r := fun x y => Iso (x,y)
    iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  let f : P → Quotient s := Quotient.mk s
  let _ : DecidableEq (Quotient s) := fun _ _ => Classical.propDecidable _
  have he (l : List P) : score Iso l = (l.map f).toFinset.card :=
    (score_eq (R := Iso) (S := fun x => f x.1 = f x.2) l
      (fun _ _ _ _ => ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩)).trans (score_card f l)
  rw [he,he]
  congr 1
  ext x
  simp only [List.mem_toFinset,List.map_append,List.mem_append,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false]
  exact or_iff_left_of_imp (by rintro (rfl|rfl) <;> apply List.mem_map_of_mem <;> assumption)

def Questions (g : ℕ → ℕ) : Prop :=
  ∃ (b : ℕ → ℕ) (p q : ℕ → P), Primrec b ∧ Primrec p ∧ Primrec q ∧
    ∀ x, p x ∈ batch (b x) ∧ q x ∈ batch (b x) ∧ g x ∈ ({0,1} : Set ℕ) ∧
      (g x = 1 ↔ Iso (p x,q x))

theorem compare {f g : ℕ → ℕ} (h : ∀ n, score Iso (batch n) = f n)
    (hg : Questions g) : Oracle.Reduces g f := by
  obtain ⟨b,p,q,hb,hp,hq,he⟩ := hg
  obtain ⟨R,hR,m,e⟩ := recognizes_iso
  let L (x : ℕ) := batch (b x) ++ [p x,q x]
  have hL : Primrec L := list_append.comp (pr_batch.comp hb)
    (list_cons.comp hp (list_cons.comp hq (const [])))
  have hLf (x : ℕ) : score Iso (L x) = f (b x) :=
    (redundant _ _ _ (he x).1 (he x).2.1).trans (h _)
  let ready (u : ℕ × List ℕ) := u.2[b u.1]? = some (score (R u.2.length) (L u.1))
  have hr : PrimrecPred ready := Primrec.eq.comp (list_getElem?.comp snd (hb.comp fst))
    (option_some.comp ((pr_score hR).comp (list_length.comp snd) (hL.comp fst)))
  let ans (u : ℕ × List ℕ) := if R u.2.length (p u.1,q u.1) then 1 else (0:ℕ)
  have ha : Primrec ans := Primrec.ite (hR.comp (list_length.comp snd)
    ((hp.comp fst).pair (hq.comp fst))) (const 1) (const 0)
  let run (u : ℕ × List ℕ) := if ready u then some (ans u) else none
  have hrun : Primrec run := Primrec.ite hr (option_some.comp ha) (const none)
  refine ⟨run,hrun.to_comp,?_⟩
  intro x
  have valid (k : ℕ) (hk : ready (x,(List.range k).map f)) :
      ans (x,(List.range k).map f) = g x := by
    have hc := ((Oracle.read_table ..).mp hk).2
    rw [← hLf x] at hc
    have ht := last_comparison (R := R ((List.range k).map f).length)
      (fun y hy => (e y).mpr ⟨_,hy⟩) _ _ _ hc.symm
    obtain ⟨_,_,h01,hiff⟩ := he x
    unfold ans
    dsimp only
    rw [ht,← hiff]
    rcases h01 with h0|h1
    · simp [h0]
    · have : g x = 1 := h1
      simp [this]
  constructor
  · obtain ⟨t₀,ht⟩ := settle m e (L x)
    let k := max t₀ (b x) + 1
    have hr' : ready (x,(List.range k).map f) := by
      refine (Oracle.read_table ..).mpr ⟨by dsimp [k]; omega,?_⟩
      simp only [List.length_map,List.length_range]
      exact (hLf x).symm.trans (ht k (by dsimp [k]; omega)).symm
    exact ⟨k,by simp [run,hr',valid k hr']⟩
  · intro k y hy
    unfold run at hy
    split at hy
    next hh => exact (Option.some.inj hy).symm.trans (valid k hh)
    next => contradiction

end Kourovka1256.Raw
