module
public import Passage

@[expose] public section
namespace Kourovka1256.Tree
open Filter FreeGroup Set
variable {A : Type} [DecidableEq A] [Fintype A] {l d D k : ℕ} {f : Fin l → L A}
  {C U : Set (FreeGroup A)} {x : FreeGroup A}

abbrev lowcost (C U : Set (FreeGroup A)) (f : Fin l → L A) (m : ℕ) :=
  ∃ K : ℕ, ∀ n : ℕ, (bad C (FreeGroup.mk (List.ofFn f) ^ n)).Finite →
    n * m ≤ (bad C (FreeGroup.mk (List.ofFn f) ^ n) ∩ U).ncard + K

omit [DecidableEq A] [Fintype A] in
theorem lowcost.global (hk : 0 < k) (hc : limitV C (FreeGroup.mk (List.ofFn f)^k) (k*D))
    {m : ℕ} (hm : lowcost C univ f m) : m ≤ D := by
  obtain ⟨K,hK⟩ := hm
  have h := hc.pow (K+1)
  rw [← pow_mul,Nat.mul_comm k,← Nat.mul_assoc] at h
  have hs := hK _ h.1
  rw [inter_univ] at hs
  by_contra! hl
  have := Nat.mul_le_mul_left ((K+1)*k) hl
  rw [Nat.mul_succ] at this
  have hlt := Nat.le_mul_of_pos_right (K+1) hk
  have := h.2
  omega

omit [DecidableEq A] [Fintype A] in
theorem lowcost.pair {U V : Set (FreeGroup A)} (hd : Disjoint U V) {m n : ℕ}
    (hm : lowcost C U f m) (hn : lowcost C V f n) : lowcost C univ f (m+n) := by
  obtain ⟨K,hK⟩ := hm
  obtain ⟨J,hJ⟩ := hn
  refine ⟨K+J,fun i hi => ?_⟩
  rw [Nat.mul_add,inter_univ]
  have := Nat.add_le_add (hK i hi) (hJ i hi)
  rw [add_add_add_comm,← ncard_union_eq (hd.mono inter_subset_right inter_subset_right)
    (hi.inter_of_left U) (hi.inter_of_left V)] at this
  exact this.trans (Nat.add_le_add_right (ncard_le_ncard (union_subset inter_subset_left inter_subset_left) hi) _)

theorem fork_low (hr : 4 ≤ Fintype.card (L A)) (hf : Good d D f) {a : L A} (h : Fork C x a) :
    ∃ m : ℕ, D < 2*m ∧ lowcost C (cone x a)ᶜ f m := by
  obtain ⟨S,ha,hs,ht,hc⟩ := h.colors
  refine ⟨_,hf.fork hr a S ha hs ht,lowerV hf.reduced x C _ _ (· ∈ S) ?_⟩
  rintro b c ⟨hb,hc',hd⟩
  exact ⟨fun _ he => dir_other he hb,hc b hb,hc c hc',hd⟩

theorem solid (hr : 4 ≤ Fintype.card (L A)) (hf : Good d D f) (ht : tame C)
    (hk : 0 < k) (hc : limitV C (FreeGroup.mk (List.ofFn f)^k) (k*D)) :
    ∃ x, ∀ a, plain C (cone x a) := by
  rcases dichotomy ht with h | ⟨x,a,y,b,h1,h2,he⟩
  · exact h
  obtain ⟨m,hm,h3⟩ := fork_low hr hf h1
  obtain ⟨n,hn,h4⟩ := fork_low hr hf h2
  have := lowcost.global hk hc (lowcost.pair (disjoint_compl_left.mono_right he) h3 h4)
  omega

theorem global_coloring {S : Finset (L A)} (h : ∀ a, flat C (cone x a) (a ∈ S)) :
    ∀ᶠ v in cofinite, ∀ a, v ∈ cone x a → (v ∈ C ↔ a ∈ S) := by
  rw [eventually_all]
  intro a
  exact eventually_cofinite.mpr (Set.Finite.subset (h a) fun v hv =>
    ⟨by by_contra hn; exact hv (fun h1 => (hn h1).elim), fun he => hv (fun _ => he)⟩)

theorem edge (hr : 4 ≤ Fintype.card (L A)) (hf : Good d D f) (ht : tame C)
    (hi : C.Infinite) (hj : Cᶜ.Infinite)
    (hk : 0 < k) (hc : limitV C (FreeGroup.mk (List.ofFn f)^k) (k*D)) :
    ∃ x a, ∀ᶠ v in cofinite, v ∈ C ↔ v ∈ cone x a := by
  obtain ⟨x,hx⟩ := solid hr hf ht hk hc
  obtain ⟨S,_,hs⟩ := partition_colors (J := Finset.univ) (fun b _ => hx b)
  have h (a) := hs a (Finset.mem_univ _)
  have hv := global_coloring h
  have hm : lowcost C univ f (cap f S) := lowerV hf.reduced x C _ _ (· ∈ S)
    (fun a b hab => ⟨subset_univ _,h a,h b,hab⟩)
  have hbound := hm.global hk hc
  have hn : 0 < S.card := by
    by_contra! hn
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    have hp : flat C univ False := flat_from_cones (y := x) (fun a _ _ _ => by simpa [h0] using h a)
    exact hi (by simpa [flat] using hp)
  have hn' : 0 < Sᶜ.card := by
    by_contra! hn'
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn')
    have hp : flat C univ True := flat_from_cones (y := x) (fun a _ _ _ => by
      have ha : a ∈ S := by simpa using (show a ∉ Sᶜ by rw [h0]; simp)
      simpa [ha] using h a)
    exact hj (by simpa [flat] using! hp)
  have ht' : ∀ᶠ v in (cofinite : Filter (FreeGroup A)), v ≠ x := by simp [eventually_cofinite]
  by_cases he : S.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp he
    refine ⟨x,a,?_⟩
    filter_upwards [hv,ht'] with v hv' hvx
    obtain ⟨b,hb⟩ := direction hvx
    rw [hv' b hb,Finset.mem_singleton]
    exact ⟨fun e => e ▸ hb,direction_eq hb⟩
  have hq : Sᶜ.card = 1 := by
    by_contra hh
    have := hf.expand S (by omega) (by omega)
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hn
    have := hf.range a.1
    omega
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hq
  refine ⟨nextV x a,rev a,?_⟩
  rw [← compl]
  filter_upwards [hv,ht'] with v hv' hvx
  obtain ⟨b,hb⟩ := direction hvx
  rw [hv' b hb,← not_iff_not,← Finset.mem_compl,ha,Finset.mem_singleton,mem_compl_iff,not_not]
  exact ⟨fun e => e ▸ hb,direction_eq hb⟩

end Kourovka1256.Tree
