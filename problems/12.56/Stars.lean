module
public import Edges
public import Rank

@[expose] public section
namespace Kourovka1256.Tree
open Filter FreeGroup Set
variable {A : Type} [DecidableEq A] [Fintype A]

omit [Fintype A] in
theorem meet (x : FreeGroup A) (a : L A) {p : FreeGroup A → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∃ v ∈ cone x a, p v := by
  by_contra! hn
  exact cone_infinite x a ((eventually_cofinite.mp h).subset hn)

theorem third (hr : 4 ≤ Fintype.card (L A)) (a b : L A) : ∃ c, c ≠ a ∧ c ≠ b := by
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {a,b}) (t := Finset.univ) (by
      have h := Finset.card_insert_le a {b}
      rw [Finset.card_singleton] at h
      rw [Finset.card_univ]; omega)
  exact ⟨c,by simpa using hc⟩

omit [Fintype A] in
theorem branches {x y : FreeGroup A} {b : L A} (h : x ∈ cone y b) :
    ∃ a, ∀ c, c ≠ a → cone x c ⊆ cone y b := by
  obtain ⟨a,ha⟩ := direction (show y ≠ x from fun e => not_self y b (e ▸ h))
  exact ⟨a,fun _ he => nested h (dir_other ha he.symm)⟩

theorem tighten (hr : 4 ≤ Fintype.card (L A)) {x y : FreeGroup A} {a b : L A}
    (h : ∀ᶠ v in cofinite, v ∈ cone x a → v ∈ cone y b) : cone x a ⊆ cone y b := by
  intro v hv
  by_contra hn
  have h' : v ∈ cone (nextV y b) (rev b) := by rw [← compl]; exact hn
  obtain ⟨r,hr'⟩ := branches hv
  obtain ⟨s,hs⟩ := branches h'
  obtain ⟨c,hc,hd⟩ := third hr r s
  obtain ⟨w,hw,hw'⟩ := meet v c h
  have hw'' := hs c hd hw
  rw [← compl] at hw''
  exact hw'' (hw' (hr' c hc hw))

theorem edge_unique (hr : 4 ≤ Fintype.card (L A)) {x y : FreeGroup A} {a b : L A}
    (h : ∀ᶠ v in cofinite, v ∈ cone x a ↔ v ∈ cone y b) : x = y ∧ a = b := by
  have he : cone x a = cone y b := Set.Subset.antisymm
    (tighten hr (h.mono fun _ hv => hv.mp)) (tighten hr (h.mono fun _ hv => hv.mpr))
  have hxy : x = y := by
    by_contra hn
    have hn' : x ∉ cone y b := by rw [← he]; simp
    have hx : nextV x a ∈ cone y b := by rw [← he]; exact near x a
    have hy := stay hx (b := rev a) (by simpa)
    exact hn' (by simpa using hy)
  subst y
  exact ⟨rfl,direction_eq (near x a) (by rw [← he]; exact near x a)⟩

variable (e : FreeGroup A ≃* FreeGroup A)

theorem star (hr : 4 ≤ Fintype.card (L A))
    (h : ∀ i : L A, ∃ x a, ∀ᶠ v in cofinite, e v ∈ cone 1 i ↔ v ∈ cone x a) :
    ∃ (x : FreeGroup A) (p : Equiv.Perm (L A)), ∀ i, ∀ᶠ v in cofinite, e v ∈ cone 1 i ↔ v ∈ cone x (p i) := by
  choose y b hy using h
  have ht : ∀ᶠ v in cofinite, e v ≠ 1 ∧ ∀ i, e v ∈ cone 1 i ↔ v ∈ cone (y i) (b i) := by
    have h1 : ∀ᶠ v in (cofinite : Filter (FreeGroup A)), v ≠ 1 := by simp [eventually_cofinite]
    exact (h1.mono fun _ hv => by simpa).and (eventually_all.mpr hy)
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (L A) by omega)
  let x := y j
  have hs (i : L A) : ∃ a, cone (y i) (b i) ⊆ cone x a := by
    by_cases hi : y i = x
    · exact ⟨b i,by rw [hi]⟩
    obtain ⟨a,ha⟩ := direction hi
    by_cases hx : x ∈ cone (y i) (b i)
    · have hsub := sector_subset hx ha
      have hba : b j = a := by
        by_contra hn
        obtain ⟨v,hv,_,hv'⟩ := meet x (b j) ht
        have he := direction_eq ((hv' j).mpr hv) ((hv' i).mpr (hsub (dir_other hv hn)))
        exact hi (by rw [← he])
      obtain ⟨c,hc,hc'⟩ := third hr j i
      obtain ⟨v,hv,_,hv'⟩ := meet (y c) (b c) ht
      have h1 := (hv' c).mpr hv
      have h2 : v ∉ cone x a := by rw [← hba]; exact fun h => hc (direction_eq h1 ((hv' j).mpr h))
      exact (hc' (direction_eq h1 ((hv' i).mpr (hsub h2)))).elim
    exact ⟨a,nested ha hx⟩
  choose p hp using hs
  have surj : Function.Surjective p := by
    intro a
    obtain ⟨v,hv,he,hv'⟩ := meet x a ht
    obtain ⟨i,hi⟩ := direction he
    exact ⟨i,direction_eq (hp i ((hv' i).mp hi)) hv⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card p).mpr ⟨surj,rfl⟩
  refine ⟨x,Equiv.ofBijective p hbij,fun i => ?_⟩
  filter_upwards [ht] with v hv
  refine ⟨fun h => hp i ((hv.2 i).mp h),fun h => ?_⟩
  obtain ⟨j,hj⟩ := direction hv.1
  have he : j = i := hbij.1 (direction_eq (hp j ((hv.2 j).mp hj)) h)
  exact he ▸ hj

theorem star_map (hr : 4 ≤ Fintype.card (L A)) (x : FreeGroup A) (p : Equiv.Perm (L A))
    (h : ∀ i, ∀ᶠ v in cofinite, e v ∈ cone 1 i ↔ v ∈ cone x (p i)) (a : L A) :
    e.symm (unitL a) = x * unitL (p a) * x⁻¹ ∧ p (rev a) = rev (p a) := by
  let u := e.symm (unitL a)
  have hs : ∀ᶠ v in cofinite, e (u⁻¹*v) ∈ cone 1 (rev a) ↔ u⁻¹*v ∈ cone x (p (rev a)) :=
    eventually_cofinite.mpr ((eventually_cofinite.mp (h (rev a))).preimage
      (f := fun v => u⁻¹*v) (mul_right_injective _).injOn)
  have he : ∀ᶠ v in cofinite, v ∈ cone (u*x) (p (rev a)) ↔ v ∈ cone (nextV x (p a)) (rev (p a)) := by
    filter_upwards [hs,h a] with v hv hv'
    rw [← compl,mem_compl_iff,← hv',← mem_compl_iff,compl]
    simpa only [cone,mem_ofPred,mul_inv_rev,mul_assoc,nextV,one_mul,inv_one,_root_.map_mul,
      _root_.map_inv,u,MulEquiv.apply_symm_apply] using hv.symm
  obtain ⟨he1,he2⟩ := edge_unique hr he
  exact ⟨eq_mul_inv_of_mul_eq he1,he2⟩

end Kourovka1256.Tree
