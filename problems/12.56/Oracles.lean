module
public import Mathlib

@[expose] public section
namespace Kourovka1256.Oracle

open Nat.Partrec Encodable

def Reduces (f g : ℕ → ℕ) : Prop :=
  ∃ run : ℕ × List ℕ → Option ℕ, Computable run ∧
    ∀ x : ℕ, (∃ k : ℕ, run (x, (List.range k).map g) = some (f x)) ∧
      ∀ k y : ℕ, run (x, (List.range k).map g) = some y → y = f x

def IsHalt (h : ℕ → ℕ) : Prop := ∀ c : Code, ∀ n : ℕ, h (encode (c,n)) = 0 ↔ ¬(c.eval n).Dom

theorem direct {f g : ℕ → ℕ} (hr : Reduces f g) (hg : Computable g) : Computable f := by
  obtain ⟨run,hc,hs⟩ := hr
  have tab : Computable fun n => (List.range n).map g := by
    refine (Computable.nat_rec (h := fun (_ : ℕ) (z : ℕ × List ℕ) => z.2 ++ [g z.1])
      Computable.id (Computable.const []) (Computable₂.mk <|
        Computable.list_concat.comp (Computable.snd.comp Computable.snd)
          (hg.comp (Computable.fst.comp Computable.snd)))).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ]; exact ih
  let u (x k : ℕ) := run (x,(List.range k).map g)
  have hu : Computable₂ u := Computable₂.mk (hc.comp
    (Computable.fst.pair (tab.comp Computable.snd)))
  apply (Partrec.rfindOpt hu).of_eq
  intro x
  apply Part.eq_some_iff.mpr
  have hdom : (Nat.rfindOpt (u x)).Dom := by
    obtain ⟨k,hk⟩ := (hs x).1
    exact Nat.rfindOpt_dom.mpr ⟨k,f x,hk⟩
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨k,hk⟩ := Nat.rfindOpt_spec hy
  rwa [← (hs x).2 k y hk]

theorem hard {h f : ℕ → ℕ} (hh : IsHalt h) (hr : Reduces h f) : ¬Computable f := by
  intro hf
  have hc := direct hr hf
  apply ComputablePred.halting_problem 0
  have h0 : ComputablePred (fun c : Code => h (encode (c,0)) = 0) := by
    apply computablePred_iff_computable_decide.mpr
    exact Primrec.eq.decide.to_comp.comp
      (hc.comp (Computable.encode.comp (Computable.id.pair (Computable.const (0:ℕ)))))
      (Computable.const 0)
  exact h0.not.of_eq (fun c => by simp only [hh c 0,not_not])

open Primrec

theorem later_code {a : ℕ × ℕ → ℕ} (ha : Primrec a) :
    ∃ c : Code, ∀ t n, (c.eval (Nat.pair t n)).Dom ↔ ∃ s, a (s,n) < a (t,n) := by
  let test (x s : ℕ) := if a (s,x.unpair.2) < a x.unpair then some 0 else (none : Option ℕ)
  have ht : Primrec₂ test := Primrec₂.mk <| Primrec.ite
    (nat_lt.comp (ha.comp (snd.pair ((snd.comp unpair).comp fst))) (ha.comp (unpair.comp fst)))
    (const (some 0)) (const none)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt ht.to_comp))
  refine ⟨c,fun t n => ?_⟩
  rw [hc,Nat.rfindOpt_dom]
  simp [test,Option.mem_def]

def asks (c : Code) (t n : ℕ) := encode (c,Nat.pair t n)

theorem pr_asks (c : Code) : Primrec₂ (asks c) :=
  Primrec₂.mk (Primrec.encode.comp ((const c).pair (Primrec₂.natPair.comp fst snd)))

def certifies (c : Code) (x : ℕ × List ℕ) :=
  ∃ t ∈ List.range x.2.length, x.2[asks c t x.1]? = some 0

theorem pr_certifies (c : Code) : PrimrecPred (certifies c) := by
  have h : PrimrecRel fun t (x : ℕ × List ℕ) => x.2[asks c t x.1]? = some 0 :=
    Primrec.eq.comp (list_getElem?.comp (snd.comp snd) ((pr_asks c).comp fst (fst.comp snd)))
      (const (some 0))
  exact h.exists_mem_list.comp (list_range.comp (list_length.comp snd)) Primrec.id

theorem read_table (g : ℕ → ℕ) (k i y : ℕ) :
    ((List.range k).map g)[i]? = some y ↔ i < k ∧ g i = y := by
  by_cases hi : i < k
  · simp [hi]
  · simp [hi]

theorem upper {f h : ℕ → ℕ} (hh : IsHalt h) {a : ℕ × ℕ → ℕ} (ha : Primrec a)
    (hs : ∀ n, Antitone (fun t => a (t,n)) ∧ ∃ t₀, ∀ t ≥ t₀, a (t,n) = f n) :
    Reduces f h := by
  classical
  obtain ⟨c,hc⟩ := later_code ha
  let run (x : ℕ × List ℕ) := if certifies c x then some (a (x.2.length,x.1)) else none
  have hr : Primrec run := Primrec.ite (pr_certifies c)
    (option_some.comp (ha.comp ((list_length.comp snd).pair fst))) (const none)
  have he (t n : ℕ) : h (asks c t n) = 0 ↔ ∀ s, a (t,n) ≤ a (s,n) := by
    rw [asks,hh c _, hc]; simp
  refine ⟨run,hr.to_comp,?_⟩
  intro n
  obtain ⟨hm,t₀,ht⟩ := hs n
  constructor
  · let k := max t₀ (asks c t₀ n) + 1
    have ht' : t₀ < k := Nat.lt_succ_of_le (le_max_left _ _)
    have hv : certifies c (n,(List.range k).map h) := by
      refine ⟨t₀,List.mem_range.mpr (by simpa), (read_table ..).mpr
        ⟨Nat.lt_succ_of_le (le_max_right _ _), (he _ _).mpr ?_⟩⟩
      intro s
      rcases le_total s t₀ with h|h
      · exact hm h
      · rw [ht s h,ht _ le_rfl]
    exact ⟨k,by simp [run,hv,ht k ht'.le]⟩
  · intro k y hy
    unfold run at hy
    split at hy
    next hcert =>
      simp only [List.length_map,List.length_range,Option.some.injEq] at hy
      obtain ⟨t,ht',hval⟩ := hcert
      have htk : t < k := by simpa using ht'
      have hle := (he t n).mp ((read_table ..).mp hval).2 t₀
      have h1 : a (k,n) ≤ a (t,n) := hm htk.le
      have h2 : a (max k t₀,n) ≤ a (k,n) := hm (le_max_left _ _)
      rw [ht _ (le_max_right _ _)] at h2
      rw [ht _ le_rfl] at hle
      omega
    next => contradiction

end Kourovka1256.Oracle
