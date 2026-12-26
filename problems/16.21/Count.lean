module
public import Hyper
@[expose] public section
noncomputable section
namespace KV
open Module LinearMap Submodule
open scoped Pointwise Classical
universe u v t
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {ι : Type t} {s : Finset ι} {X : ι → End F V} {H U W K : Submodule F V}

structure Spread (s : Finset ι) (X : ι → End F V) (W H U : Submodule F V) : Prop where
  mono : W ≤ H
  within : ∀ i ∈ s, H.map (X i) ≤ U
  inj : ∀ i ∈ s, Function.Injective (X i)
  agree : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ W, X i x = X j x
  act : ∀ i ∈ s, ∀ (f : Dual F V) (v : V), v ∈ U → f v = 0 → W.map (X i) ≤ ker f →
    ∃ p : ι → ι, Set.InjOn p s ∧ ∀ j ∈ s, p j ∈ s ∧ ∀ x ∈ H, X (p j) x = transvection f v (X j x)

theorem Spread.img (h : Spread s X W H U) {i : ι} (hi : i ∈ s) {x : V} (hx : x ∈ H) :
    X i x ∈ U := h.within i hi (mem_map_of_mem hx)

theorem Spread.bad_le_aux (h : Spread s X W H U) (i : ι) (hi : i ∈ s)
    (he : H.map (X i) = H) (k : Hyp K U) (hz : W.map (X i) ≤ K) [FiniteDimensional F V]
    (hu : Hyp H U) :
    (s.filter fun j => H.map (X j) = H).card ≤ (s.filter fun j => H.map (X j) = K).card := by
  obtain ⟨f,v,hv,hfv,hf,hk⟩ := hu.swap k ((map_mono h.mono).trans he.le) hz
  obtain ⟨p,hp,ha⟩ := h.act i hi f v hv hfv hf
  refine Finset.card_le_card_of_injOn p ?_ (hp.mono (Finset.filter_subset _ _))
  intro j hj
  obtain ⟨hj,hh⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨(ha j hj).1,?_⟩
  conv_rhs => rw [← hk, ← hh,← map_comp]
  ext y
  simp only [mem_map,comp_apply]
  exact exists_congr fun x => and_congr_right fun hx => by rw [(ha j hj).2 x hx]

theorem Spread.bad_le [FiniteDimensional F V] (h : Spread s X W H U) (hu : Hyp H U)
    {k : ℕ} (hd : finrank F W + k = finrank F U) :
    (2 ^ k - 1) * (s.filter fun i => H.map (X i) = H).card ≤ s.card := by
  let b := s.filter fun i => H.map (X i) = H
  by_cases hb : b.Nonempty
  · obtain ⟨i,hi⟩ := hb
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    have hz : W.map (X i) ≤ U := (map_mono h.mono).trans (h.within i hi)
    obtain ⟨t,ht,hfan⟩ := fan hz k (by rw [dim_map (h.inj i hi),hd])
    calc
      _ = ∑ _ ∈ t, b.card := by simp [ht.symm,b]
      _ ≤ ∑ K ∈ t, (s.filter fun j => H.map (X j) = K).card := Finset.sum_le_sum fun K hK =>
        h.bad_le_aux i hi he (hfan K hK).1 (hfan K hK).2 hu
      _ ≤ s.card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter s t (fun i => H.map (X i))]
        exact Finset.card_filter_le _ _
  · change _ * b.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hb]

variable [FiniteDimensional F V]

theorem lift_form (hu : Hyp H U) (hk : K ≤ U) (f : Dual F V) (hf : K ⊓ H ≤ ker f) :
    ∃ g : Dual F V, K ≤ ker g ∧ ∀ x ∈ H, g x = f x := by
  by_cases hle : K ≤ H
  · exact ⟨f,by rwa [inf_eq_left.mpr hle] at hf,fun _ _ => rfl⟩
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hle
  obtain ⟨p,hp,hp'⟩ := hu.form (hk hx) hx'
  refine ⟨f - f x • p,?_,fun y hy => by simp [(hp' _ (hu.1 hy)).mpr hy]⟩
  intro y hy
  have a := K.sub_mem hy (K.smul_mem (p y) hx)
  have b : y - p y • x ∈ H := (hp' _ (hk a)).mp (by simp [hp])
  have h0 : f (y - p y • x) = 0 := hf (show y - p y • x ∈ K ⊓ H from ⟨a,b⟩)
  simpa [mem_ker,mul_comm] using h0

theorem Spread.reduce (h : Spread s X W H U) (hu : Hyp H U) (hk : Hyp K H) :
    Spread (s.filter fun i => Cut (X i) H = K) X (W ⊓ K) K H := by
  refine ⟨inf_le_right,?_,fun i hi => h.inj i (Finset.mem_filter.mp hi).1,?_,?_⟩
  · intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact map_le_iff_le_comap.mpr inf_le_right
  · intro i hi j hj x hx
    exact h.agree i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 x hx.1
  · intro i hi f v hv hfv hf
    obtain ⟨hi,hci⟩ := Finset.mem_filter.mp hi
    have hz : W.map (X i) ⊓ H ≤ ker f := by
      rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
      have hx' : x ∈ Cut (X i) H := ⟨h.mono hx,hy⟩
      rw [hci] at hx'
      exact hf (mem_map_of_mem (p := W ⊓ K) ⟨hx,hx'⟩)
    obtain ⟨g,hg,hg'⟩ := lift_form hu ((map_mono h.mono).trans (h.within i hi)) f hz
    obtain ⟨p,hp,ha⟩ := h.act i hi g v (hu.1 hv) ((hg' _ hv).trans hfv) hg
    refine ⟨p,hp.mono (Finset.filter_subset _ _),?_⟩
    intro j hj
    obtain ⟨hj,hcj⟩ := Finset.mem_filter.mp hj
    refine ⟨Finset.mem_filter.mpr ⟨(ha j hj).1,?_⟩,?_⟩
    · rw [← hcj]
      ext x
      simp only [Cut,mem_inf,mem_comap]
      exact and_congr_right fun hx => by
        rw [(ha j hj).2 x hx, transvection.apply]
        exact H.add_mem_iff_left (H.smul_mem _ hv)
    · intro x hx
      have hxh : X j x ∈ H := (show x ∈ Cut (X j) H by rwa [hcj]).2
      rw [(ha j hj).2 x (hk.1 hx),transvection.apply,transvection.apply,hg' _ hxh]

omit [FiniteDimensional F V] in
theorem sum_fibers {α : Type*} {f : ι → α} {r : Finset α} {P : ι → Prop} {a b : ℕ}
    (h : ∀ j ∈ r, a * (s.filter fun i => f i = j).card ≤
      b * ((s.filter fun i => f i = j).filter P).card) :
    a * (s.filter fun i => f i ∈ r).card ≤ b * (s.filter P).card := by
  have h' := Finset.sum_le_sum h
  simp only [← Finset.mul_sum] at h'
  rw [Finset.sum_card_fiberwise_eq_card_filter s r f] at h'
  apply h'.trans
  apply Nat.mul_le_mul_left
  have he : ∀ j, ((s.filter fun i => f i = j).filter P) = ((s.filter P).filter fun i => f i = j) := by
    intro j; ext; simp [and_left_comm,and_comm]
  simp_rw [he]
  rw [Finset.sum_card_fiberwise_eq_card_filter _ _ f]
  exact Finset.card_filter_le _ _

theorem Spread.count (h : Spread s X W H U) (hu : Hyp H U)
    (k : ℕ) (hk : finrank F W + k = finrank F H) :
    2^k * s.card ≤ (2^(k+1)-1) * (s.filter fun i => Clear (X i) H W).card := by
  induction d : finrank F H using Nat.strong_induction_on generalizing s W H U k with
  | h d ih =>
    cases k with
    | zero =>
      have he : W = H := eq_of_le_of_finrank_eq h.mono hk
      have ht : ∀ i, Clear (X i) H W := fun _ _ hl _ => he.symm ▸ hl
      simp [ht]
    | succ k =>
      let r := (s.image fun i => Cut (X i) H).filter fun K => Hyp K H
      have hsub : ∀ i ∈ s, H.map (X i) ≠ H → Cut (X i) H ∈ r := by
        intro i hi he
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi,
          hu.cut (h.inj i hi) (h.within i hi) (fun hs => he ?_)⟩
        exact eq_of_le_of_finrank_eq (map_le_iff_le_comap.mpr (fun x hx => hs x hx))
          (dim_map (h.inj i hi) _)
      let t := s.filter fun i => Cut (X i) H ∈ r
      have aux : ∀ K ∈ r, ∀ l, finrank F (W ⊓ K : Submodule F V) + l = finrank F K →
          2^l * (s.filter fun i => Cut (X i) H = K).card ≤
            (2^(l+1)-1) * ((s.filter fun i => Cut (X i) H = K).filter fun i => Clear (X i) H W).card := by
        intro K hK l hl
        have hh := (Finset.mem_filter.mp hK).2
        have hdim := hh.2
        have hbase := ih (finrank F K) (by omega) (h.reduce hu hh) hh l hl rfl
        refine hbase.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
        intro i hi
        obtain ⟨hi,hcl⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨hi,Clear.prev ?_⟩
        rw [(Finset.mem_filter.mp hi).2]
        exact fun L hl hs => (hcl L hl hs).trans inf_le_left
      by_cases hx : ∀ i ∈ s, W.map (X i) ≤ H
      · have h1 : 2^k * t.card ≤ (2^(k+1)-1) * (s.filter fun i => Clear (X i) H W).card := by
          apply sum_fibers (f := fun i => Cut (X i) H) (r := r)
          intro K hK
          apply aux K hK
          obtain ⟨hi0,hh⟩ := Finset.mem_filter.mp hK
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hi0
          have hle : W ≤ Cut (X i) H := le_inf h.mono (map_le_iff_le_comap.mp (hx i hi))
          rw [inf_eq_left.mpr hle]
          have := hh.2; omega
        let b := (s.filter fun i => H.map (X i) = H).card
        have ht : s.card ≤ b + t.card := by
          have hle := Finset.card_le_card (show (s.filter fun i => H.map (X i) ≠ H) ⊆ t from
            fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
              hsub i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2⟩)
          have he := Finset.card_filter_add_card_filter_not (s := s) (fun i => H.map (X i) = H)
          exact he.ge.trans (Nat.add_le_add_left hle b)
        have hub : (2^(k+1+1)-1) * b ≤ s.card := h.bad_le hu (by rw [← hu.2,← hk]; omega)
        have hp : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
        have heq : (2^(k+1)-1) * 2 + 1 = 2^(k+1+1)-1 := by rw [pow_succ]; omega
        have hb : ((2^(k+1)-1)*2) * b ≤ t.card := by rw [← heq,add_mul,one_mul] at hub; omega
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+1)-1 from by
          rw [pow_succ]; have : 0 < 2^k := by positivity
          omega)
        calc
          _ ≤ (2^(k+1)-1) * (2^(k+1) * (b + t.card)) := by gcongr
          _ = 2^k * (((2^(k+1)-1)*2)*b) + (2^(k+1)-1)*(2^(k+1)*t.card) := by rw [mul_add, mul_add]; congr 1; rw [pow_succ]; ring
          _ ≤ 2^k * t.card + (2^(k+1)-1)*(2^(k+1)*t.card) := by gcongr
          _ = (2^(k+1+1)-1) * (2^k*t.card) := by rw [← heq,add_mul,one_mul]; ring_nf
          _ ≤ (2^(k+1+1)-1) * _ := Nat.mul_le_mul_left _ h1
          _ = _ := by ac_rfl
      · push Not at hx
        obtain ⟨i,hi,he⟩ := hx
        have hno : ∀ j ∈ s, ¬ W.map (X j) ≤ H := by
          intro j hj hj'
          apply he
          rintro _ ⟨x,hx,rfl⟩
          rw [h.agree i hi j hj x hx]
          exact hj' (mem_map_of_mem hx)
        have heq : s = t := by
          symm; apply Finset.filter_true_of_mem
          intro j hj
          exact hsub j hj (fun e => hno j hj ((map_mono h.mono).trans e.le))
        have hc : s.card = t.card := congrArg Finset.card heq
        rw [hc]
        apply sum_fibers (f := fun i => Cut (X i) H) (r := r)
        intro K hK
        apply aux K hK
        obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hK
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
        have hl : ¬W ≤ Cut (X j) H := fun he => hno j hj (map_le_iff_le_comap.mpr (he.trans inf_le_right))
        have := (hh.inter h.mono hl).2
        have := hh.2
        omega
