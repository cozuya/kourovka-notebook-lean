module
public import Stars
public import Swing
public import Marked

@[expose] public section
namespace Kourovka1256.Tree
open Filter FreeGroup
variable {A : Type} [DecidableEq A] [Fintype A] {l d D k : ℕ} {m : ℤ} {f g : Fin l → L A}

abbrev spelled (f : Fin l → L A) := FreeGroup.mk (List.ofFn f)

theorem pull_bound (hg : Good d D g) (e : FreeGroup A ≃* FreeGroup A) (hm : m.natAbs ≤ k)
    (he : e (spelled f) ^ k = spelled g ^ m) (a : L A) :
    limitV (e ⁻¹' cone 1 a) (spelled f ^ k) (k*D) := by
  have h := path_bound 1 a (List.ofFn g)
  rw [List.map_ofFn,List.sum_ofFn] at h
  have hl : limitV (cone 1 a) (spelled g) D := by
    refine ⟨h.1,h.2.trans (le_trans (b := deg (Prod.fst ∘ g) a.1) ?_ (hg.range _).2)⟩
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by by_cases h : (g i).1 = a.1 <;> simp [h])
  apply limitV.pull
  rw [map_pow,he]
  exact ⟨(hl.zpow m).1,(hl.zpow m).2.trans (Nat.mul_le_mul_right D hm)⟩

omit [Fintype A] in
theorem inv_cyc {w : List (L A)} (hw : IsCyclicallyReduced w) : IsCyclicallyReduced (invRev w) := by
  apply twice_red
  rw [← invRev_append]
  exact inv_red (List.isChain_append.mpr ⟨hw.1,hw⟩)

def orient (b : Bool) (w : List (L A)) := if b then invRev w else w

theorem signs (hr : 4 ≤ Fintype.card (L A)) (hl : 0 < l) (hf : Good d D f) (hg : Good d D g)
    (e : FreeGroup A ≃* FreeGroup A) (hk : 0 < k) (hm : m.natAbs ≤ k)
    (he : e (spelled f) ^ k = spelled g ^ m) :
    k = m.natAbs ∧ ∃ (p : Equiv.Perm (L A)) (b : Bool), (∀ i, p (rev i) = rev (p i)) ∧
      List.IsRotated (List.ofFn f) (orient b (List.ofFn (p ∘ g))) := by
  have hc (a : L A) : ∃ x b, ∀ᶠ v in cofinite, e v ∈ cone 1 a ↔ v ∈ cone x b := by
    have hi : (e ⁻¹' cone 1 a).Infinite := (cone_infinite 1 a).preimage (by rw [e.surjective.range_eq]; simp)
    have hj : (e ⁻¹' cone 1 a)ᶜ.Infinite := by
      rw [← Set.preimage_compl,compl]
      exact (cone_infinite _ _).preimage (by rw [e.surjective.range_eq]; simp)
    exact edge hr hf (tame_pull 1 a e) hi hj hk (pull_bound hg e hm he a)
  obtain ⟨x,p,hp⟩ := star e hr hc
  have hs := star_map e hr x p hp
  have he' (w : List (L A)) : e.symm (FreeGroup.mk w) = x * FreeGroup.mk (w.map p) * x⁻¹ := by
    induction w with
    | nil => change e.symm 1 = x * 1 * x⁻¹; simp
    | cons a w ih =>
      change e.symm (unitL a * FreeGroup.mk w) = x * (unitL (p a) * FreeGroup.mk (w.map p)) * x⁻¹
      rw [_root_.map_mul,(hs a).1,ih]
      group
  have hh := congrArg e.symm he
  rw [map_pow,e.symm_apply_apply,map_zpow,he' (List.ofFn g),List.map_ofFn,conj_zpow] at hh
  have he'' : x⁻¹ * spelled f ^ k * (x⁻¹)⁻¹ = spelled (p ∘ g) ^ m := by rw [hh]; unfold spelled; group
  have hw : clean (p ∘ g) := by
    intro i
    simp only [Function.comp_apply,← (hs (g i)).2]
    exact p.injective.ne (hg.reduced i)
  let b : Bool := decide (m < 0)
  have hq : IsCyclicallyReduced (orient b (List.ofFn (p ∘ g))) := by
    unfold orient; split
    · exact inv_cyc hw.list
    · exact hw.list
  have h0 : spelled (p ∘ g) ^ m = FreeGroup.mk (orient b (List.ofFn (p ∘ g))) ^ m.natAbs := by
    dsimp [b]
    cases m with
    | ofNat m => simp [orient,Int.not_lt.mpr (Int.natCast_nonneg m)]
    | negSucc m => simp [orient,spelled,← inv_mk,inv_pow]
  rw [h0] at he''
  have h1 := swing_conj hk hm hf.reduced.list hq (by simpa) (by unfold orient; split <;> simp) x⁻¹ he''
  exact ⟨h1.1,p,b,fun i => (hs i).2,h1.2⟩

variable {r : ℕ}

theorem label (p : Equiv.Perm (L (Fin r))) (hp : ∀ i, p (rev i) = rev (p i)) :
    ∃ e : Rank.Label r, Rank.letter e = p := by
  let s (i : Fin r) := (p (i,true)).1
  have h (i : L (Fin r)) : (p i).1 = s i.1 := by
    rcases i with ⟨i,_|_⟩
    · have he := congrArg Prod.fst (hp (i,true)); exact he
    · rfl
  have hy : Function.Surjective s := by
    intro i
    obtain ⟨j,hj⟩ := p.surjective (i,true)
    exact ⟨j.1,by rw [← h j,hj]⟩
  let e := Equiv.ofBijective s ((Fintype.bijective_iff_surjective_and_card s).mpr ⟨hy,rfl⟩)
  refine ⟨(e,fun i => !(p (i,true)).2),?_⟩
  funext i
  apply Prod.ext
  · exact (h i).symm
  rcases i with ⟨i,_|_⟩
  · have he : p (i,false) = rev (p (i,true)) := hp (i,true)
    simp [Rank.letter,he,rev]
  · simp [Rank.letter]

abbrev Ticket (r l : ℕ) := Rank.Label r × Bool × Fin l

def view (g : Fin l → L (Fin r)) (t : Ticket r l) : List (L (Fin r)) :=
  (orient t.2.1 (List.ofFn (Rank.letter t.1 ∘ g))).rotate t.2.2.val

theorem rigid {f g : Fin l → L (Fin r)} (hr : 2 ≤ r) (hl : 0 < l)
    (hf : Good d D f) (hg : Good d D g)
    (iso : Mark.M (spelled f) ≃* Mark.M (spelled g)) : ∃ t, List.ofFn f = view g t := by
  have hcard : 4 ≤ Fintype.card (L (Fin r)) := by simp [L]; omega
  obtain ⟨e,k,m,hk,he⟩ := Mark.recover iso
  have hm : m.natAbs ≤ k := by
    by_contra! hn
    have aux : ∃ j : ℤ, j.natAbs = k ∧ e.symm (spelled g) ^ m.natAbs = spelled f ^ j := by
      have h := congrArg e.symm he
      rw [map_pow,e.symm_apply_apply,map_zpow] at h
      cases m with
      | ofNat m => exact ⟨k,by simp,by simpa using h.symm⟩
      | negSucc m => exact ⟨-(k:ℤ),by simp,by simpa using congrArg Inv.inv h.symm⟩
    obtain ⟨j,hj,hj'⟩ := aux
    have := (signs hcard hl hg hf e.symm (by omega) (by omega) hj').1
    omega
  obtain ⟨_,p,b,hp,hrot⟩ := signs hcard hl hf hg e hk hm he
  obtain ⟨u,hu⟩ := label p hp
  obtain ⟨n,hn⟩ := hrot.symm
  have hlen : (orient b (List.ofFn (p ∘ g))).length = l := by unfold orient; split <;> simp
  refine ⟨(u,b,⟨n % l,Nat.mod_lt _ hl⟩),?_⟩
  simp only [view,hu,← hn]
  exact (by simpa only [hlen] using (List.rotate_mod (orient b (List.ofFn (p ∘ g))) n).symm)

end Kourovka1256.Tree
