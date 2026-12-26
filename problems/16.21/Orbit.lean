module
public import Lift
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A T : End F V} {n k : ℕ} {x y : V} {L H W : Submodule F V} {f : Dual F V}

def orb (T : End F V) (x : V) : ℕ → Submodule F V
  | 0 => ⊥
  | n+1 => orb T x n ⊔ F ∙ ((T^n) x)

theorem orb_le : orb T x n ≤ W ↔ ∀ i < n, (T ^ i) x ∈ W := by
  induction n with
  | zero => simp [orb]
  | succ n ih =>
    rw [orb,sup_le_iff,ih,span_singleton_le_iff_mem]
    exact ⟨fun ⟨a,b⟩ i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (a i)
      (fun e => e.symm ▸ b), fun h => ⟨fun i hi => h _ (by omega),h n (by omega)⟩⟩

theorem orb_mem (T : End F V) (x : V) {i : ℕ} (h : i < n) : (T ^ i) x ∈ orb T x n :=
  orb_le.mp le_rfl i h

theorem orb_head (h : 0 < n) : x ∈ orb T x n := by simpa using orb_mem T x h

theorem orb_stable (h : (T ^ n) x ∈ orb T x n) : Stable T (orb T x n) := by
  change orb T x n ≤ (orb T x n).comap T
  rw [orb_le]
  intro i hi
  rw [mem_comap,← End.mul_apply,← pow_succ']
  rcases Nat.lt_or_eq_of_le hi with hh|hh
  · exact orb_mem _ _ hh
  · change i+1 = n at hh; rwa [hh]

theorem orb_miss (hx : x ∈ Lev f T n) (hy : f ((T ^ n) x) ≠ 0) : (T ^ n) x ∉ orb T x n :=
  fun h => hy (((orb_le (W := ker f) (n := n) (T := T) (x := x)).mpr (fun i hi => hx i hi)) h)

theorem orb_lt (hm : (T ^ (n+1)) x ∉ orb T x (n+1)) : (T ^ n) x ∉ orb T x n := by
  intro h
  apply hm
  rw [pow_succ',End.mul_apply,orb]
  exact mem_sup_left (orb_stable h _ h)

variable [FiniteDimensional F V]

theorem dim_orb (h : (T ^ n) x ∉ orb T x n) : finrank F (orb T x (n+1)) = n+1 := by
  induction n with
  | zero => rw [orb,finrank_sup_span_singleton h,orb,finrank_bot]
  | succ n ih => rw [orb,finrank_sup_span_singleton h,ih (orb_lt h)]

theorem dim_orb_le (T : End F V) (x : V) (n : ℕ) : finrank F (orb T x n) ≤ n := by
  induction n with
  | zero => rw [orb,finrank_bot]
  | succ n ih =>
    by_cases h : (T^n) x ∈ orb T x n
    · rw [orb,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]; omega
    · exact (dim_orb h).le

omit [FiniteDimensional F V] in
theorem orb_clear (h : (T ^ n) x ∉ orb T x n) : Clear T (orb T x n) ⊥ := by
  induction n with
  | zero => exact fun _ hl _ => hl
  | succ n ih =>
    intro L hl hs
    apply ih (orb_lt h) L _ hs
    intro y hy
    have h1 := hl hy
    rw [orb] at h1
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_sup.mp h1
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw
    by_cases hz0 : a = 0
    · simpa [hz0] using hz
    have h2 := hl (hs _ hy)
    rw [map_add,map_smul,← End.mul_apply,← pow_succ'] at h2
    exfalso
    apply h
    apply (Submodule.smul_mem_iff _ hz0).mp
    have hm : orb T x n ≤ (orb T x (n+1)).comap T := by
      rw [orb_le]
      intro i hi
      rw [mem_comap,← End.mul_apply,← pow_succ']
      exact orb_mem _ _ (by omega)
    exact ((orb T x (n+1)).add_mem_iff_right (show T z ∈ _ from hm hz)).mp h2

theorem orb_total (hi : Function.Injective T) (h : (T ^ n) x ∉ orb T x n)
    (hd : finrank F V = n+1) : Reg T := by
  have e := dim_orb h
  rw [orb,finrank_sup_span_singleton h] at e
  exact ⟨hi,_,⟨le_top,by rw [finrank_top,e,hd]⟩,orb_clear h⟩

omit [FiniteDimensional F V] in
theorem lev_orb_disjoint (h : x ∈ Lev f T n) (h' : f ((T ^ n) x) ≠ 0) :
    Disjoint (orb T x (n+1)) (Lev f T (n+1)) := by
  suffices aux : ∀ k : ℕ, k ≤ n+1 → ∀ y ∈ orb T x k, y ∈ Lev f T (n+1) → y = 0 from
    disjoint_def.mpr fun _ h1 h2 => aux _ le_rfl _ h1 h2
  intro k hk
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    intro y hy hh
    rw [orb] at hy
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_sup.mp hy
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hw
    have hl : orb T x k ≤ ker (f.comp (T ^ (n-k))) := by
      apply orb_le.mpr
      intro i hi
      rw [mem_ker,comp_apply,← End.mul_apply,← pow_add]
      exact h _ (by omega)
    have hz' : f ((T ^ (n-k)) z) = 0 := hl hz
    have hp := hh (n-k) (by omega)
    rw [map_add,map_smul,map_add,map_smul,← End.mul_apply,← pow_add,Nat.sub_add_cancel (by omega),
      hz',zero_add] at hp
    have hb := (smul_eq_zero.mp hp).resolve_right h'
    rw [hb,zero_smul,add_zero] at hh ⊢
    exact ih (by omega) _ hz hh

structure Chunk (T : End F V) (x : V) (n : ℕ) (L : Submodule F V) : Prop where
  fresh : (T ^ n) x ∉ orb T x n
  closed : ∀ y, (T ^ (n+1)) y ∈ orb T y (n+1)
  stable : Stable T L
  compl : IsCompl (orb T x (n+1)) L

theorem chunk (ht : NS T) : ∃ (x : V) (n : ℕ) (L : Submodule F V), 0 < n ∧ Chunk T x n L := by
  let P := fun i : ℕ => ∃ f : Dual F V, Tall f T i
  have h1 : P 1 := by
    obtain ⟨x,_,hx⟩ := ht.pair
    obtain ⟨f,hf,hl⟩ := sep hx
    exact ⟨f,x,by rw [lev_one]; exact hl (mem_span_singleton_self _),by simp [hf]⟩
  have hh : ∃ n, 0 < n ∧ P n ∧ ¬P (n+1) := by
    have aux : ∀ k, 0 < k → P k → ∃ n, 0 < n ∧ P n ∧ ¬P (n+1) := by
      intro k hk h
      induction d : finrank F V - k using Nat.strong_induction_on generalizing k with
      | h _ ih =>
        by_cases h' : P (k+1)
        · have := h.choose_spec.lt
          exact ih _ (by omega : finrank F V - (k+1) < _) _ (by omega) h' rfl
        exact ⟨k,hk,h,h'⟩
    exact aux 1 (by omega) h1
  obtain ⟨n,hn,⟨f,x,hx,hx'⟩,hm⟩ := hh
  have h := orb_miss hx hx'
  have hi := lev_orb_disjoint hx hx'
  refine ⟨x,n,Lev f T (n+1),hn,h,?_,Stable.of_not_tall (fun ht => hm ⟨f,ht⟩),hi,?_⟩
  · intro y
    by_contra hy
    obtain ⟨g,hg,hg'⟩ := sep hy
    exact hm ⟨g,y,fun i hi => hg' (orb_mem T y hi),by simp [hg]⟩
  · apply codisjoint_iff.mpr
    apply eq_top_of_finrank_eq
    have he := finrank_sup_add_finrank_inf_eq (orb T x (n+1)) (Lev f T (n+1))
    rw [hi.eq_bot,finrank_bot,dim_orb h] at he
    have := Tall.dim (show Tall f T n from ⟨x,hx,hx'⟩)
    omega

theorem Chunk.dim (h : Chunk T x n L) : n + 1 + finrank F L = finrank F V := by
  have hm := finrank_sup_add_finrank_inf_eq (orb T x (n+1)) L
  rw [h.compl.sup_eq_top,h.compl.inf_eq_bot,finrank_top,finrank_bot,dim_orb h.fresh] at hm
  omega

omit [FiniteDimensional F V] in
theorem Chunk.spans (h : Chunk T x n L) (v : V) : ∃ w ∈ orb T x (n+1), ∃ z ∈ L, w + z = v :=
  mem_sup.mp (by rw [h.compl.sup_eq_top]; trivial)

theorem Chunk.bounds (h : Chunk T x n L) : n+1 ≤ finrank F V := by have := h.dim; omega

def Thin (T : End F V) := ∃ a : F, finrank F (range (T - a • (1 : End F V))) ≤ 1

theorem Thin.orb_le (h : Thin T) (x : V) (n : ℕ) : finrank F (orb T x n) ≤ 2 := by
  obtain ⟨a,ha⟩ := h
  let L := range (T - a • (1 : End F V))
  have hl : orb T x n ≤ L ⊔ F ∙ x := by
    have hs : Stable T (L ⊔ F ∙ x) := by
      intro y hy
      have he : T y - a • y ∈ L := mem_range_self _ y
      simpa using (L ⊔ F ∙ x).add_mem (mem_sup_left he) ((L ⊔ F ∙ x).smul_mem a hy)
    exact KV.orb_le.mpr fun i _ => hs.iter (mem_sup_right (mem_span_singleton_self _)) i
  have h' := finrank_mono hl
  by_cases hx : x ∈ L
  · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hx)] at h'
    exact h'.trans (ha.trans (by decide))
  rw [finrank_sup_span_singleton hx] at h'
  change finrank F L ≤ 1 at ha; omega

theorem Thin.cover (h : Thin A) (hn : 2 < finrank F V) (ha : NS A) (hi : Function.Injective A)
    (ht : NS T) (hd : det T = det A ^ finrank F V) : T ∈ cl A ^ finrank F V := by
  obtain ⟨a,ha'⟩ := h
  let B := A - a • (1 : End F V)
  have ha0 : a ≠ 0 := by
    intro e; rw [e,zero_smul,sub_zero,dim_range hi] at ha'; omega
  obtain ⟨u,hu,hu'⟩ := IsConcreteLE.not_le_iff_exists.mp (show ¬range B ≤ ⊥ from fun he =>
    ha a (sub_eq_zero.mp (range_eq_bot.mp (eq_bot_iff.mpr he))))
  have he : F ∙ u = range B := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hu)
    (by rw [finrank_span_singleton (show u ≠ 0 from hu')]; exact ha')
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F (show u ≠ 0 from hu')
  refine scaled_cover hn ha ht hd (det_ne hi) ha0 (f := a⁻¹ • f.comp B) (u := u) ?_
  ext x
  obtain ⟨b,hb⟩ := mem_span_singleton.mp (show B x ∈ F ∙ u by rw [he]; exact mem_range_self _ _)
  rw [LinearMap.smul_apply,transvection.apply,LinearMap.smul_apply,comp_apply,← hb,map_smul,hf,
    smul_add,smul_smul,smul_eq_mul,smul_eq_mul,mul_one,mul_inv_cancel_left₀ ha0,hb]
  simp [B]
