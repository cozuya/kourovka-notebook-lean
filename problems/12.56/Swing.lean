module
public import Passage

@[expose] public section
namespace Kourovka1256.Tree
open FreeGroup
variable {A : Type} [DecidableEq A] {p q : List (L A)}

theorem exact_word (hp : FreeGroup.IsReduced p) : (FreeGroup.mk p).toWord = p := by
  rw [toWord_mk,hp.reduce_eq]

omit [DecidableEq A] in
theorem twice_red (h : FreeGroup.IsReduced (p ++ p)) : IsCyclicallyReduced p := by
  rw [FreeGroup.IsReduced,List.isChain_append] at h
  exact ⟨h.1,h.2.2⟩

omit [DecidableEq A] in
theorem swing (h : IsCyclicallyReduced (p ++ q)) : IsCyclicallyReduced (q ++ p) := by
  apply twice_red
  have h1 : FreeGroup.IsReduced (p ++ ((q ++ p) ++ (q ++ p)) ++ q) := by
    simpa [List.replicate_succ] using (h.flatten_replicate 3).1
  exact (List.isChain_append.mp (List.isChain_append.mp h1).1).2.1

theorem short_rep (h : IsCyclicallyReduced p) (k : ℕ) :
    (FreeGroup.mk p ^ k).toWord.length = k*p.length := by
  rw [← times_mk,exact_word (h.flatten_replicate k).1,times_len]

theorem inv_red (h : FreeGroup.IsReduced q) : FreeGroup.IsReduced (invRev q) := by
  rw [isReduced_iff_reduce_eq,reduce_invRev,h.reduce_eq]

omit [DecidableEq A] in
theorem no_cancel {a b : L A} (h : rev a ≠ b) (he : a.1 = b.1) : a.2 = b.2 := by
  rcases a with ⟨x,u⟩; rcases b with ⟨y,v⟩
  change x = y at he
  subst y
  cases u <;> cases v <;> simp_all [rev]

theorem squeeze {k : ℕ} (hk : 0 < k) (hp : IsCyclicallyReduced p) (hl : 0 < p.length)
    (q : List (L A)) (hq : FreeGroup.IsReduced q) (g : FreeGroup A)
    (he : FreeGroup.mk q * FreeGroup.mk p ^ k * (FreeGroup.mk q)⁻¹ = g)
    (hg : g.toWord.length ≤ k * p.length) :
    ∃ u, IsCyclicallyReduced u ∧ p.IsRotated u ∧ FreeGroup.mk u ^ k = g := by
  induction q using List.reverseRecOn generalizing p with
  | nil => exact ⟨p,hp,List.IsRotated.refl p,by simpa using he⟩
  | append_singleton q a ih =>
    have hq' : FreeGroup.IsReduced q := (List.isChain_append.mp hq).1
    have step (w : List (L A)) (hw : IsCyclicallyReduced w) (hr : p.IsRotated w)
        (hw' : unitL a * FreeGroup.mk p * (unitL a)⁻¹ = FreeGroup.mk w) :
        ∃ u, IsCyclicallyReduced u ∧ p.IsRotated u ∧ FreeGroup.mk u ^ k = g := by
      have hlen := hr.perm.length_eq
      have he' : FreeGroup.mk q * FreeGroup.mk w ^ k * (FreeGroup.mk q)⁻¹ = g := by
        rw [← hw',conj_pow,← he,← mul_mk]
        unfold unitL
        group
      rw [hlen] at hg hl
      obtain ⟨u,hu,hr',he''⟩ := ih hw hl hq' he' hg
      exact ⟨u,hu,hr.trans hr',he''⟩
    by_cases h1 : p.head? = some (rev a)
    · obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp h1
      apply step (w ++ [rev a]) (swing (p := [rev a]) hp) List.IsRotated.cons_append_singleton
      change unitL a * (unitL (rev a) * FreeGroup.mk w) * _ = FreeGroup.mk w * unitL (rev a)
      rw [unit_rev,mul_inv_cancel_left]
    by_cases h2 : p.getLast? = some a
    · obtain ⟨w,rfl⟩ := List.getLast?_eq_some_iff.mp h2
      apply step (a :: w) (swing hp) List.IsRotated.cons_append_singleton.symm
      change unitL a * (FreeGroup.mk w * unitL a) * _ = unitL a * FreeGroup.mk w
      group
    have hp' : times p k ≠ [] := List.length_pos_iff.mp (by rw [times_len]; exact Nat.mul_pos hk hl)
    have hr : FreeGroup.IsReduced ((q ++ [a]) ++ times p k ++ invRev (q ++ [a])) := by
      apply FreeGroup.IsReduced.append_overlap _ _ hp'
      · refine List.isChain_append.mpr ⟨hq,(hp.flatten_replicate k).1,?_⟩
        simp only [Option.mem_def,List.getLast?_concat,Option.some.injEq,times,
          List.head?_flatten_replicate hk.ne']
        rintro _ rfl y hy
        exact no_cancel (fun e => h1 (e.symm ▸ hy))
      · refine List.isChain_append.mpr ⟨(hp.flatten_replicate k).1,inv_red hq,?_⟩
        simp only [Option.mem_def,invRev_append,times,List.getLast?_flatten_replicate hk.ne']
        intro y hy b hb
        change some (rev a) = some b at hb
        rw [← Option.some.inj hb]
        exact no_cancel (fun e => h2 (by rw [hy,← rev_rev y,e,rev_rev]))
    have eq : FreeGroup.mk ((q ++ [a]) ++ times p k ++ invRev (q ++ [a])) = g := by
      rw [← mul_mk,← mul_mk,← inv_mk,times_mk]; exact he
    rw [← eq,exact_word hr,List.length_append,List.length_append,times_len,
      invRev_length,List.length_append,List.length_singleton] at hg
    omega

theorem swing_conj {k m : ℕ} (hk : 0 < k) (hm : m ≤ k) (hp : IsCyclicallyReduced p)
    (hq : IsCyclicallyReduced q) (hl : 0 < p.length) (he : p.length = q.length) (x : FreeGroup A)
    (h : x * FreeGroup.mk p ^ k * x⁻¹ = FreeGroup.mk q ^ m) : k = m ∧ p.IsRotated q := by
  obtain ⟨u,hu,hr,he'⟩ := squeeze hk hp hl x.toWord isReduced_toWord (FreeGroup.mk q ^ m) (by rwa [mk_toWord])
    (by rw [short_rep hq,he]; exact Nat.mul_le_mul_right _ hm)
  have hlen := congrArg (fun g : FreeGroup A => g.toWord.length) he'
  change (FreeGroup.mk u ^ k).toWord.length = (FreeGroup.mk q ^ m).toWord.length at hlen
  rw [short_rep hu,short_rep hq,← hr.perm.length_eq,← he] at hlen
  obtain rfl := Nat.eq_of_mul_eq_mul_right hl hlen
  have he'' := congrArg FreeGroup.toWord ((pow_left_inj hk.ne').mp he')
  rw [exact_word hu.1,exact_word hq.1] at he''
  exact ⟨rfl,he'' ▸ hr⟩

end Kourovka1256.Tree
