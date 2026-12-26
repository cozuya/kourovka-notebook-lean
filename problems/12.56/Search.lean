module
public import Loop

@[expose] public section
namespace Kourovka1256.Machine
open Nat.Partrec Encodable Primrec

def hit (m : ℕ) : Prop := ∃ (c : Code) (x : ℕ), encode (c,x) = m ∧ (c.eval x).Dom

def pairOf (m : ℕ) : Code × ℕ := (decode m).getD (.zero,0)

def trial (m t : ℕ) : ℕ :=
  if encode (pairOf m) = m ∧ (Code.evaln t (pairOf m).1 (pairOf m).2).isSome then 0 else 1

theorem pr_trial : Primrec₂ trial := by
  have h : Primrec pairOf := option_getD.comp Primrec.decode (const _)
  have he : Primrec (fun u : ℕ × ℕ => Code.evaln u.2 (pairOf u.1).1 (pairOf u.1).2) :=
    Code.primrec_evaln.comp ((snd.pair (fst.comp (h.comp fst))).pair (snd.comp (h.comp fst)))
  exact Primrec₂.mk <| Primrec.ite
    ((Primrec.eq.comp (Primrec.encode.comp (h.comp fst)) fst).and
      (Primrec.eq.comp (option_isSome.comp he) (const true))) (const 0) (const 1)

theorem hit_iff (m : ℕ) : hit m ↔ ∃ t, trial m t = 0 := by
  constructor
  · rintro ⟨c,x,rfl,hd⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp hy
    have he : pairOf (encode (c,x)) = (c,x) := by unfold pairOf; rw [encodek]; rfl
    refine ⟨t,?_⟩
    rw [trial, he]
    simp [show Code.evaln t c x = some y from ht]
  · rintro ⟨t,ht⟩
    unfold trial at ht
    split at ht
    next hh =>
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hh.2
      exact ⟨_,_,hh.1,Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound hy⟩⟩
    next => contradiction

theorem unique_output {a : Prog} {s t u : Mem} (h : Exec a s t) (h' : Exec a s u) : t = u := by
  induction h generalizing u with
  | skip => cases h'; rfl
  | inc => cases h'; rfl
  | pair _ _ ih1 ih2 =>
    cases h' with
    | pair hx hy => cases ih1 hx; exact ih2 hy
  | done _ => cases h' <;> first | rfl | omega
  | step _ _ _ ih1 ih2 =>
    cases h' with
    | done => omega
    | step _ hx hy => cases ih1 hx; exact ih2 hy

def Iteration (b : Prog) : Prop := ∀ s : Mem, ∃ t, Exec b (decAt s 2) t ∧
  t 0 = s 0 ∧ t 1 = s 1 + 1 ∧ t 2 = trial (s 0) (s 1)

theorem iteration_exists : ∃ b, Iteration b := by
  obtain ⟨a,ha⟩ := make_prim (Nat.Primrec'.prim_iff₂.mpr pr_trial)
    (fun i : Fin 2 => i.val) 2 (fun i => i.isLt)
  refine ⟨.seq a (.inc 1),fun s => ?_⟩
  obtain ⟨t,h,hst,ht⟩ := ha (decAt s 2)
  refine ⟨_,.pair h (.inc _ _),?_,?_,?_⟩
  · simp [incAt,hst 0 (by decide),decAt]
  · simp [incAt,hst 1 (by decide),decAt]
  · dsimp only at ht; rw [read_tail] at ht
    simp [incAt,ht,read,decAt]

theorem loop_exit {b : Prog} (hb : Iteration b) (s : Mem) :
    (∃ t, Exec (.loop 2 b) s t) ↔ s 2 = 0 ∨ ∃ k, s 1 ≤ k ∧ trial (s 0) k = 0 := by
  constructor
  · rintro ⟨t,he⟩
    generalize ha : Prog.loop 2 b = a at he
    induction he with
    | skip | inc | pair => contradiction
    | done h => cases ha; exact Or.inl h
    | @step s t u i a _ hbody _ _ ih =>
      cases ha
      obtain ⟨v,hv,h0,h1,h2⟩ := hb s
      cases unique_output hbody hv
      right
      rcases ih rfl with h|⟨k,hk,he⟩
      · exact ⟨_,le_rfl,h2.symm.trans h⟩
      · exact ⟨k,by omega,by rwa [h0] at he⟩
  · rintro (hz|⟨k,hk,he⟩)
    · exact ⟨s,.done hz⟩
    induction d : k - s 1 generalizing s with
    | zero =>
      by_cases hz : s 2 = 0
      · exact ⟨s,.done hz⟩
      obtain ⟨t,ht,_,_,h2⟩ := hb s
      rw [show s 1 = k by omega,he] at h2
      exact ⟨t,.step (by omega) ht (.done h2)⟩
    | succ d ih =>
      by_cases hz : s 2 = 0
      · exact ⟨s,.done hz⟩
      obtain ⟨t,ht,h0,h1,_⟩ := hb s
      obtain ⟨u,hu⟩ := ih t (by omega) (by rwa [h0]) (by omega)
      exact ⟨u,.step (by omega) ht hu⟩

def initMem (x : ℕ) : Mem := fun i => if i = 0 then x else 0

theorem universal : ∃ a : Prog, ∀ x, (∃ t, Exec a (initMem x) t) ↔ hit x := by
  obtain ⟨b,hb⟩ := iteration_exists
  refine ⟨.seq (.inc 2) (.loop 2 b),fun x => ?_⟩
  have h : (∃ t, Exec (.loop 2 b) (incAt (initMem x) 2) t) ↔ hit x := by
    simp [loop_exit hb,hit_iff,incAt,initMem]
  rw [← h]
  constructor
  · rintro ⟨t,ht⟩
    cases ht with
    | pair h₁ h₂ => cases h₁; exact ⟨t,h₂⟩
  · rintro ⟨t,ht⟩; exact ⟨t,.pair (.inc _ _) ht⟩

end Kourovka1256.Machine
