module
public import Raw
public import Semi

@[expose] public section
namespace Kourovka1256.Raw
open Primrec

theorem pr_inv : Primrec (@FreeGroup.invRev ℕ) := by
  unfold FreeGroup.invRev
  exact list_reverse.comp (list_map Primrec.id (Primrec₂.mk
    ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd)))))

theorem pr_rel : PrimrecRel rel := by
  have hm : PrimrecRel (fun (w : W) (z : W) => w = z) := Primrec.eq
  have hm' : PrimrecPred (fun x : P × W => x.2 ∈ x.1.2) :=
    (hm.exists_mem_list.comp (snd.comp fst) snd).of_eq (by simp)
  have hd : Primrec (fun x : P × W => x.2.getD 0 (0,false)) :=
    (list_getD _).comp snd (const _)
  exact hm'.or ((Primrec.eq.comp (list_length.comp snd) (const 1)).and
    ((nat_le.comp (fst.comp fst) (fst.comp hd)).and (Primrec.eq.comp (snd.comp hd) (const true))))

theorem pr_block : Primrec block := by
  let z (a : Fact) := a.1 ++ a.2.1 ++ FreeGroup.invRev a.1
  have hz : Primrec z := list_append.comp (list_append.comp fst (fst.comp snd)) (pr_inv.comp fst)
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true)) hz (pr_inv.comp hz)

theorem pr_step : Primrec₂ (fun x : ℕ × Bool => fun l : W =>
    List.casesOn (motive := fun _ => W) l [x] fun hd tl =>
      if x.1 = hd.1 ∧ x.2 = !hd.2 then tl else x :: hd :: tl) := by
  let C (p : (ℕ × Bool) × W) (q : (ℕ × Bool) × W) :=
    if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2
  have hC : Primrec₂ C := Primrec₂.mk <| Primrec.ite
    ((Primrec.eq.comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd))).and
    (Primrec.eq.comp (snd.comp (fst.comp fst)) (Primrec.not.comp (snd.comp (fst.comp snd)))))
    (snd.comp snd) (list_cons.comp (fst.comp fst) (list_cons.comp (fst.comp snd) (snd.comp snd)))
  exact list_casesOn snd (list_cons.comp fst (const [])) hC

theorem pr_red : Primrec (@FreeGroup.reduce ℕ _) := by
  exact list_rec (h := fun (_ : W) (z : (ℕ × Bool) × W × W) =>
      List.casesOn (motive := fun _ => W) z.2.2 [z.1] fun hd tl =>
        if z.1.1 = hd.1 ∧ z.1.2 = !hd.2 then tl else z.1 :: hd :: tl)
    Primrec.id (const []) (Primrec₂.mk <|
    pr_step.comp (fst.comp snd) (snd.comp (snd.comp snd)))

theorem recognizes_word : Semi (fun x : P × W => readW x.1 x.2 = 1) := by
  refine Semi.of_eq (p := fun x : P × W => ∃ z : List Fact,
    (∀ a ∈ z, rel x.1 a.2.1) ∧ FreeGroup.reduce (z.flatMap block) = FreeGroup.reduce x.2)
    ?_ (fun _ => (test _ _).symm)
  apply Semi.choice
  apply Semi.of_pred
  have h : PrimrecRel fun (a : Fact) (p : P) => rel p a.2.1 :=
    pr_rel.comp snd (fst.comp (snd.comp fst))
  have hb : Primrec (fun z : List Fact => z.flatMap block) :=
    list_flatMap Primrec.id (Primrec₂.mk (pr_block.comp snd))
  exact (h.forall_mem_list.comp snd (fst.comp fst)).and
    (Primrec.eq.comp (pr_red.comp (hb.comp snd)) (pr_red.comp (snd.comp fst)))

variable {α : Type} [Primcodable α]

theorem pr_asgn {r : α → ℕ} {a : α → List W} {i : α → ℕ}
    (hr : Primrec r) (ha : Primrec a) (hi : Primrec i) :
    Primrec (fun x => asgn (r x) (a x) (i x)) :=
  Primrec.ite (nat_lt.comp hi hr) ((list_getD []).comp ha hi) (const [])

theorem pr_subst {r : α → ℕ} {a : α → List W} {w : α → W}
    (hr : Primrec r) (ha : Primrec a) (hw : Primrec w) :
    Primrec (fun x => substW (r x) (a x) (w x)) := by
  have h : Primrec fun x : α × (ℕ × Bool) => asgn (r x.1) (a x.1) x.2.1 :=
    pr_asgn (hr.comp fst) (ha.comp fst) (fst.comp snd)
  exact list_flatMap hw (Primrec₂.mk <| Primrec.ite
    (Primrec.eq.comp (snd.comp snd) (const true)) h (pr_inv.comp h))

theorem pr_undo {p q : α → P} {a b : α → List W} {i : α → ℕ}
    (hp : Primrec p) (hq : Primrec q) (ha : Primrec a) (hb : Primrec b) (hi : Primrec i) :
    Primrec (fun x => undo (p x) (q x) (a x) (b x) (i x)) :=
  list_append.comp (pr_subst (fst.comp hq) hb (pr_asgn (fst.comp hp) ha hi))
    (list_cons.comp (hi.pair (const false)) (const []))

theorem recognizes_passes {p q : α → P} {a b : α → List W}
    (hp : Primrec p) (hq : Primrec q) (ha : Primrec a) (hb : Primrec b) :
    Semi (fun x => passes (p x) (q x) (a x) (b x)) := by
  unfold passes
  apply Semi.both
  · apply Semi.all (snd.comp hp)
    apply Semi.comp (f := fun x : α × W => (q x.1, substW (p x.1).1 (a x.1) x.2)) recognizes_word
    exact (hq.comp fst).pair (pr_subst ((fst.comp hp).comp fst) (ha.comp fst) snd)
  · apply Semi.all (list_range.comp (fst.comp hp))
    apply Semi.comp (f := fun x : α × ℕ => (p x.1, undo (p x.1) (q x.1) (a x.1) (b x.1) x.2)) recognizes_word
    exact (hp.comp fst).pair (pr_undo (hp.comp fst) (hq.comp fst) (ha.comp fst) (hb.comp fst) snd)

theorem recognizes_iso : Semi (fun x : P × P => Nonempty (G x.1 ≃* G x.2)) := by
  refine Semi.of_eq (p := fun x : P × P => ∃ a b : List W,
    passes x.1 x.2 a b ∧ passes x.2 x.1 b a) ?_ (fun _ => (iso_criterion _ _).symm)
  apply Semi.choice
  apply Semi.choice
  apply Semi.both
  · exact recognizes_passes (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (snd.comp fst) snd
  · exact recognizes_passes (snd.comp (fst.comp fst)) (fst.comp (fst.comp fst)) snd (snd.comp fst)

end Kourovka1256.Raw
