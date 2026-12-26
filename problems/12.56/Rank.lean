module
public import Mathlib

@[expose] public section
namespace Kourovka1256.Rank

abbrev W (s : ℕ) := List (Fin s × Bool)
abbrev Label (s : ℕ) := Equiv.Perm (Fin s) × (Fin s → Bool)

variable {r s l : ℕ}

def spell (i : Fin s ↪ Fin r) (w : W s) : FreeGroup (Fin r) :=
  FreeGroup.mk (w.map fun a => (i a.1, a.2))

abbrev PG (i : Fin s ↪ Fin r) (ws : List (W s)) :=
  PresentedGroup (spell i '' {w | w ∈ ws})

def letter (e : Label s) (a : Fin s × Bool) : Fin s × Bool :=
  (e.1 a.1, if e.2 a.1 then !a.2 else a.2)

def sub (e : Label r) (x : Fin r) : FreeGroup (Fin r) :=
  if e.2 x then (FreeGroup.of (e.1 x))⁻¹ else FreeGroup.of (e.1 x)

def auto (e : Label r) : FreeGroup (Fin r) ≃* FreeGroup (Fin r) :=
  MonoidHom.toMulEquiv (FreeGroup.lift (sub e))
    (FreeGroup.lift (sub (e.1.symm, e.2 ∘ e.1.symm)))
    (by
      apply FreeGroup.ext_hom
      intro x
      by_cases h : e.2 x <;> simp [sub, h])
    (by
      apply FreeGroup.ext_hom
      intro x
      by_cases h : e.2 (e.1.symm x) <;> simp [sub, h])

theorem auto_mk (e : Label r) (u : W r) :
    auto e (FreeGroup.mk u) = FreeGroup.mk (u.map (letter e)) := by
  induction u with
  | nil => exact map_one _
  | cons a u ih =>
    rcases a with ⟨x,b⟩
    change auto e (FreeGroup.mk [(x,b)] * FreeGroup.mk u) =
      FreeGroup.mk [letter e (x,b)] * FreeGroup.mk (u.map (letter e))
    rw [map_mul, ih]
    congr 1
    rw [show ∀ z, auto e z = FreeGroup.lift (sub e) z from fun _ => rfl]
    cases b
    · change FreeGroup.lift (sub e) (FreeGroup.of x)⁻¹ = _
      rw [map_inv, FreeGroup.lift_apply_of]
      by_cases h : e.2 x <;> simp [sub, h, letter] <;> rfl
    · change FreeGroup.lift (sub e) (FreeGroup.of x) = _
      rw [FreeGroup.lift_apply_of]
      by_cases h : e.2 x <;> simp [sub, h, letter] <;> rfl

theorem rename_iso (i j : Fin s ↪ Fin r) (ws : List (W s)) (e : Label s) :
    Nonempty (PG i ws ≃* PG j (ws.map (List.map (letter e)))) := by
  classical
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair i (j ∘ e.1) i.injective
    (j.injective.comp e.1.injective)
  let f := Function.extend i e.2 (fun _ => false)
  let u : Label r := (p,f)
  have hu (w : W s) : auto u (spell i w) = spell j (w.map (letter e)) := by
    rw [spell, auto_mk, spell, List.map_map, List.map_map]
    congr 1
    apply List.map_inj_left.mpr
    rintro ⟨x,b⟩ _
    have hf : f (i x) = e.2 x := i.injective.extend_apply _ _ _
    simp [letter, u, hp, hf]
  have he : Subgroup.map (auto u).toMonoidHom
      (Subgroup.normalClosure (spell i '' {w | w ∈ ws})) =
      Subgroup.normalClosure (spell j '' {w | w ∈ ws.map (List.map (letter e))}) := by
    rw [Subgroup.map_normalClosure _ (auto u).toMonoidHom (auto u).surjective]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨w,hw,rfl⟩, (hu w).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨w,hw,rfl⟩, hu w⟩
  exact ⟨QuotientGroup.congr _ _ (auto u) he⟩

theorem move_iso (i j : Fin s ↪ Fin r) (ws : List (W s)) :
    Nonempty (PG i ws ≃* PG j ws) := by
  have h := rename_iso i j ws (Equiv.refl _, fun _ => false)
  have he : letter (s := s) (Equiv.refl _, fun _ => false) = id := by
    funext a; rfl
  rw [he, show List.map (id : Fin s × Bool → Fin s × Bool) = id from funext List.map_id, List.map_id] at h
  exact h

structure Shape (ws : List (W s)) (l : ℕ) : Prop where
  pos : ∀ w ∈ ws, 0 < w.length
  sorted : (ws.map List.length).Pairwise (· ≤ ·)
  len : ws.flatten.length = l
  full : ∀ x : Fin s, ∃ b, (x,b) ∈ ws.flatten

def Shows (G : Type) [Group G] (r s l : ℕ) : Prop :=
  ∃ (i : Fin s ↪ Fin r) (ws : List (W s)), Shape ws l ∧ Nonempty (G ≃* PG i ws)

theorem separate {α : Type} (us vs : List (List α))
    (hl : us.map List.length = vs.map List.length) (h : us.flatten = vs.flatten) : us = vs := by
  induction us generalizing vs with
  | nil => simpa using hl.symm
  | cons u us ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, he⟩ := List.append_inj h hl.1
      rw [ih vs hl.2 he]

def pack {ws : List (W s)} (hs : Shape ws l) (e : Label s) :
    Nat.Partition l × List.Vector (Fin s × Bool) l :=
  (⟨ws.map List.length, by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hk)
      exact hs.pos w hw,
    by rw [Multiset.sum_coe, ← List.length_flatten, hs.len]⟩,
    ⟨ws.flatten.map (letter e), by rw [List.length_map, hs.len]⟩)

theorem same_pack {ws vs : List (W s)} (h : Shape ws l) (h' : Shape vs l)
    (e e' : Label s) (he : pack h e = pack h' e') :
    ws.map (List.map (letter e)) = vs.map (List.map (letter e')) := by
  have hlen : (ws.map List.length).Perm (vs.map List.length) :=
    Multiset.coe_eq_coe.mp (congrArg (fun p => p.1.parts) he)
  have hl := hlen.eq_of_pairwise (fun _ _ _ _ => le_antisymm) h.sorted h'.sorted
  apply separate
  · simpa [List.map_map, Function.comp_def] using hl
  · rw [← List.map_flatten, ← List.map_flatten]
    exact congrArg (fun p => p.2.val) he

theorem pack_inj {ws : List (W s)} (h : Shape ws l) : Function.Injective (pack h) := by
  intro e e' he
  have hw : ws.flatten.map (letter e) = ws.flatten.map (letter e') :=
    congrArg (fun p => p.2.val) he
  have hall (x : Fin s) : e.1 x = e'.1 x ∧ e.2 x = e'.2 x := by
    obtain ⟨b,hb⟩ := h.full x
    have ha := List.map_inj_left.mp hw (x,b) hb
    cases b <;> cases h₁ : e.2 x <;> cases h₂ : e'.2 x <;> simp [letter, h₁, h₂] at ha ⊢ <;> assumption
  exact Prod.ext (Equiv.ext fun x => (hall x).1) (funext fun x => (hall x).2)

theorem assign {α β : Type} (f : α → β) (ys : List β) (hy : ∀ y ∈ ys, ∃ x, f x = y) :
    ∃ xs : List α, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[],rfl⟩
  | cons y ys ih =>
    obtain ⟨x,rfl⟩ := hy y (by simp)
    obtain ⟨xs,rfl⟩ := ih (fun b hb => hy b (by simp [hb]))
    exact ⟨x::xs,rfl⟩

theorem squeeze (ws : List (W r)) :
    ∃ (s : ℕ) (i : Fin s ↪ Fin r) (vs : List (W s)),
      vs.map (List.map (fun a => (i a.1,a.2))) = ws ∧
      ∀ x, ∃ b, (x,b) ∈ vs.flatten := by
  let S := (ws.flatten.map Prod.fst).toFinset
  let i : Fin S.card ↪ Fin r := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let f (a : Fin S.card × Bool) := (i a.1, a.2)
  have h : ∃ vs : List (W S.card), vs.map (List.map f) = ws := by
    apply assign
    intro w hw
    apply assign
    rintro ⟨x,b⟩ hb
    have hx : x ∈ S := List.mem_toFinset.mpr <| List.mem_map.mpr
      ⟨(x,b),List.mem_flatten.mpr ⟨w,hw,hb⟩,rfl⟩
    refine ⟨(S.equivFin ⟨x,hx⟩,b),Prod.ext ?_ rfl⟩
    exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx⟩)
  obtain ⟨vs,hvs⟩ := h
  refine ⟨_,i,vs,hvs,?_⟩
  intro x
  have hx : i x ∈ S := (S.equivFin.symm x).property
  obtain ⟨⟨y,b⟩,hy,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  rw [← hvs, ← List.map_flatten] at hy
  obtain ⟨⟨z,c⟩,hz,hz'⟩ := List.mem_map.mp hy
  have hh : z = x := i.injective ((congrArg Prod.fst hz').trans he)
  exact ⟨c,hh ▸ hz⟩

open Subgroup in
theorem omit_nil (R : Finset (W r)) :
    Nonempty (PresentedGroup (FreeGroup.mk '' (R : Set (W r))) ≃*
      PresentedGroup (FreeGroup.mk '' ((R.erase []) : Set (W r)))) := by
  have he : normalClosure (FreeGroup.mk '' (R : Set (W r))) =
      normalClosure (FreeGroup.mk '' (R.erase [] : Set (W r))) := by
    apply le_antisymm
    · apply normalClosure_le_normal
      rintro _ ⟨w, hw, rfl⟩
      by_cases h : w = []
      · subst w; exact one_mem _
      exact subset_normalClosure ⟨w,Finset.mem_erase.mpr ⟨h,hw⟩,rfl⟩
    · exact normalClosure_mono (Set.image_mono fun _ h => Finset.mem_of_mem_erase h)
  exact ⟨QuotientGroup.congr _ _ (MulEquiv.refl _) (by simpa using he)⟩

theorem shows_of_set (R : Finset (W r)) :
    ∃ s ≤ r, Shows (PresentedGroup (FreeGroup.mk '' (R : Set (W r)))) r s
      (∑ w ∈ R, w.length) := by
  let f (a b : W r) := decide (a.length ≤ b.length)
  let ws := (R.erase []).toList.mergeSort f
  have hws : ws.Perm (R.erase []).toList := List.mergeSort_perm _ _
  have hmem (w : W r) : w ∈ ws ↔ w ≠ [] ∧ w ∈ R := by
    rw [hws.mem_iff, Finset.mem_toList, Finset.mem_erase]
  have hsort : (ws.map List.length).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    have hp := List.pairwise_mergeSort (le := f)
      (by simp only [f,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [f, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
      (R.erase []).toList
    simpa [f,ws] using hp
  have hsum : ws.flatten.length = ∑ w ∈ R, w.length := by
    rw [List.length_flatten, (hws.map _).sum_eq, Finset.sum_map_toList]
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro w hw hn
    simp [hw] at hn
    simp [hn]
  obtain ⟨s,i,vs,hvs,hfull⟩ := squeeze ws
  have hs := Fintype.card_le_of_embedding i
  simp only [Fintype.card_fin] at hs
  have hl : vs.map List.length = ws.map List.length := by
    rw [← hvs]; simp [Function.comp_def]
  refine ⟨s, hs, i, vs, ⟨?_, hl.symm ▸ hsort, ?_, hfull⟩, ?_⟩
  · intro v hv
    have hv' : v.map (fun a => (i a.1,a.2)) ∈ ws := hvs ▸ List.mem_map_of_mem hv
    simpa using List.length_pos_of_ne_nil ((hmem _).mp hv').1
  · rw [List.length_flatten, hl, ← List.length_flatten, hsum]
  · have he : spell i '' {v | v ∈ vs} = FreeGroup.mk '' (R.erase [] : Set (W r)) := by
      have hc : (R.erase [] : Set (W r)) = {w | w ∈ ws} := by
        ext w
        simp [hmem, and_comm]
      rw [hc, ← hvs]
      ext v
      simp [spell]
    unfold PG
    rw [he]
    exact omit_nil R

theorem fiber_count {X : Type} (G : X → Type) [∀ x, Group (G x)]
    (different : ∀ x y, Nonempty (G x ≃* G y) → x = y)
    (hs : ∀ x, Shows (G x) r s l) :
    Finite X ∧ Nat.card X * (2^s * s.factorial) ≤
      Fintype.card (Nat.Partition l) * (2*s)^l := by
  classical
  unfold Shows at hs
  choose i ws shape iso using hs
  let enc (x : X × Label s) := pack (shape x.1) x.2
  have hinj : Function.Injective enc := by
    rintro ⟨x,e⟩ ⟨y,f⟩ h
    have hw := same_pack (shape x) (shape y) e f h
    have hxy : x = y := by
      apply different
      obtain ⟨ix⟩ := iso x
      obtain ⟨iy⟩ := iso y
      have hx := rename_iso (i x) (i y) (ws x) e
      rw [hw] at hx
      obtain ⟨a⟩ := hx
      obtain ⟨b⟩ := rename_iso (i y) (i y) (ws y) f
      exact ⟨(ix.trans a).trans (iy.trans b).symm⟩
    subst y
    exact congrArg (Prod.mk x) (pack_inj (shape x) h)
  have : Finite (X × Label s) := Finite.of_injective enc hinj
  have : Finite X := Finite.of_injective (fun x : X => ((x,(Equiv.refl _,fun _ => false)) : X × Label s))
    (fun _ _ h => congrArg Prod.fst h)
  refine ⟨inferInstance, ?_⟩
  let _ := Fintype.ofFinite X
  have h := Fintype.card_le_of_injective _ hinj
  simpa [Label, Fintype.card_perm, Nat.card_eq_fintype_card, mul_comm] using h

open Real
abbrev Triple (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)

theorem count {X : Type} (G : X → Type) [∀ x, Group (G x)] {n : ℕ}
    (different : ∀ x y, Nonempty (G x ≃* G y) → x = y)
    (possible : ∀ x, ∃ r s l : ℕ, s ≤ r ∧ r+l ≤ n ∧ Shows (G x) r s l) :
    Finite X ∧ ∀ A B : ℝ, 0 ≤ B →
      (∀ l ≤ n, (Fintype.card (Nat.Partition l) : ℝ) ≤ exp A) →
      (∀ s : ℕ, 1 ≤ s → s ≤ n →
        log ((2 * (s:ℝ)) ^ (n - s) / ((2:ℝ)^s * (s.factorial:ℝ))) ≤ B) →
      (Nat.card X : ℝ) ≤ exp (3*log ((n:ℝ)+1) + A + B) := by
  classical
  have hp (x : X) : ∃ t : Triple n, (t.2.1.val + t.2.2.val ≤ n ∧
      Shows (G x) t.1 t.2.1 t.2.2) := by
    obtain ⟨r,s,l,h₁,h₂,h₃⟩ := possible x
    exact ⟨(⟨r,by omega⟩,⟨s,by omega⟩,⟨l,by omega⟩),by dsimp; omega,h₃⟩
  choose f hf using hp
  have haux (t : Triple n) : Finite {x // f x = t} ∧
      Nat.card {x // f x = t} * (2^t.2.1.val * t.2.1.val.factorial) ≤
        Fintype.card (Nat.Partition t.2.2.val) * (2*t.2.1.val)^t.2.2.val := by
    apply fiber_count (r := t.1) (fun x => G x.val)
    · exact fun x y h => Subtype.ext (different _ _ h)
    · rintro ⟨x,rfl⟩; exact (hf x).2
  have : ∀ t : Triple n, Finite {x // f x = t} := fun t => (haux t).1
  refine ⟨Finite.of_equiv _ (Equiv.sigmaFiberEquiv f), ?_⟩
  intro A B hB hpart hmax
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _t : Triple n, exp A * exp B := by
      apply Finset.sum_le_sum
      intro t _
      by_cases h : Nonempty {x // f x = t}
      · obtain ⟨x,hx⟩ := h
        have hbudget : t.2.1.val + t.2.2.val ≤ n := hx ▸ (hf x).1
        let s := t.2.1.val
        let l := t.2.2.val
        have hsl : s+l ≤ n := hbudget
        have hi := (haux t).2
        have hc : (Nat.card {x // f x = t} : ℝ) * ((2:ℝ)^s * s.factorial) ≤
            Fintype.card (Nat.Partition l) * (2*(s:ℝ))^l := by exact_mod_cast hi
        have hdiv : (2 * (s:ℝ)) ^ l / (2^s * (s.factorial:ℝ)) ≤ exp B := by
          by_cases hs : s = 0
          · rw [hs]
            refine le_trans ?_ (one_le_exp_iff.mpr hB)
            cases l <;> simp
          have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
          refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp (hmax s (by omega) (by omega)))
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
        apply le_trans ((le_div_iff₀ (by positivity)).mpr hc)
        rw [mul_div_assoc]
        exact mul_le_mul (hpart _ (by omega)) hdiv (by positivity) (exp_pos _).le
      · have : IsEmpty {x // f x = t} := not_nonempty_iff.mp h
        simp [(by positivity : 0 ≤ exp A * exp B)]
    _ = _ := by
      rw [exp_add, exp_add, show (3:ℝ) = ↑(3:ℕ) by norm_num, exp_nat_mul, exp_log (by positivity)]
      simp [Triple]; ring

end Kourovka1256.Rank
