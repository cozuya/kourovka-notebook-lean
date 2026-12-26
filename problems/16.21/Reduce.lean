module
public import Orbit
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A T : End F V} {n k : ℕ} {x y : V} {L H W : Submodule F V} {a : F}

def fixed (A : End F V) (a : F) := ker (A - a • (1 : End F V))

@[simp] theorem mem_fixed : x ∈ fixed A a ↔ A x = a • x := by simp [fixed,sub_eq_zero]

theorem fixed_meet {b : F} (h : a ≠ b) : fixed A a ⊓ fixed A b = ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨ha,hb⟩
  by_contra hne
  exact smul_ne_zero (sub_ne_zero.mpr h) (show x ≠ 0 from hne) (by
    rw [sub_smul,← mem_fixed.mp ha,← mem_fixed.mp hb,sub_self])

theorem NS.of_thick (ha : ¬ Thin T) : NS T := by
  rintro a rfl
  exact ha ⟨a,by rw [sub_self,range_zero,finrank_bot]; decide⟩

variable [FiniteDimensional F V]

theorem thick_iff : ¬Thin A ↔ ∀ b, finrank F (fixed A b) + 2 ≤ finrank F V := by
  unfold Thin
  push Not
  refine forall_congr' fun b => ?_
  have := (A - b • (1 : End F V)).finrank_range_add_finrank_ker
  unfold fixed; omega

theorem thick_restrict (_hn : 4 < finrank F V) (ha : ¬Thin A) (hh : Hyp H ⊤) (hs : Stable A H)
    (hk : ∀ b, finrank F (fixed A b) + 2 = finrank F V → ¬ fixed A b ≤ H) :
    ¬Thin (A.restrict hs) := by
  apply thick_iff.mpr
  intro b
  let M := H.subtype
  let Q := (fixed (A.restrict hs) b).map M
  have hq : Q ≤ fixed A b := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_fixed.mpr (congrArg Subtype.val (mem_fixed.mp hx))
  have hle := finrank_mono hq
  have he : finrank F Q = finrank F (fixed (A.restrict hs) b) := dim_map H.subtype_injective _
  have hd := (slot_sub hh).dim
  have hb := thick_iff.mp ha b
  by_contra he'
  apply hk b (by omega)
  rw [← eq_of_le_of_finrank_eq hq (by omega)]
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem eigen_hyp (hn : 4 < finrank F V) (ha : ¬Thin A) (he : ¬NoEig A) :
    ∃ H, Hyp H ⊤ ∧ ∃ hs : Stable A H, ¬Thin (A.restrict hs) := by
  by_cases hex : ∃ a, finrank F (fixed A a) + 2 = finrank F V
  · obtain ⟨a,had⟩ := hex
    let P := A - a • (1 : End F V)
    have hd : finrank F P.range + finrank F (fixed A a) = finrank F V := P.finrank_range_add_finrank_ker
    obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp (show ¬ fixed A a ≤ P.range from
      fun hl => by have := finrank_mono hl; omega)
    obtain ⟨f,hf,hk⟩ := sep hx'
    have hs : Stable A (ker f) := by
      intro y hy
      have hle : A y - a • y ∈ ker f := hk (mem_range_self P y)
      simpa using (ker f).add_mem hle ((ker f).smul_mem a hy)
    have hh := hyp_kernel (show f ≠ 0 by intro e; simp [e] at hf)
    refine ⟨_,hh,hs,thick_restrict hn ha hh hs ?_⟩
    intro b hb hl
    by_cases he : a = b
    · subst b; exact one_ne_zero (hf.symm.trans (hl hx))
    have ht := finrank_sup_add_finrank_inf_eq (fixed A a) (fixed A b)
    rw [fixed_meet he,finrank_bot] at ht
    have := (fixed A a ⊔ fixed A b : Submodule F V).finrank_le
    omega
  unfold NoEig at he
  push Not at he
  obtain ⟨a,he⟩ := he
  let P := A - a • (1 : End F V)
  have hne : P.range ≠ ⊤ := fun e => he (injective_iff_surjective.mpr (range_eq_top.mp e))
  obtain ⟨H,hh,hp⟩ := extendHyp le_top (finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne))
  have hs : Stable A H := by
    intro x hx
    have hm : A x - a • x ∈ H := hp (mem_range_self P x)
    simpa using H.add_mem hm (H.smul_mem a hx)
  exact ⟨H,hh,hs,thick_restrict hn ha hh hs fun b hb => (hex ⟨b,hb⟩).elim⟩

omit [FiniteDimensional F V] in
theorem Stable.inf (h : Stable T L) (h' : Stable T H) : Stable T (L ⊓ H) :=
  fun x hx => ⟨h x hx.1,h' x hx.2⟩

omit [FiniteDimensional F V] in
theorem Stable.sup (h : Stable T L) (h' : Stable T H) : Stable T (L ⊔ H) := by
  intro x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hx
  rw [map_add]; exact mem_sup.mpr ⟨_,h _ hv,_,h' _ hw,rfl⟩

theorem NoEig.nontriv (h : NoEig T) (hs : Stable T H) (hn : H ≠ ⊥) : 2 ≤ finrank F H := by
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hn)
  have hx0 : x ≠ 0 := hx'
  have hm : T x ∉ F ∙ x := by
    intro he
    obtain ⟨a,ha⟩ := mem_span_singleton.mp he
    exact hx0 (avoids_iff.mp (h a) _ ha.symm)
  have hl : F ∙ x < H := lt_of_le_of_ne ((span_singleton_le_iff_mem _ _).mpr hx)
    (fun e => hm (e.symm ▸ hs _ hx))
  have hf := finrank_lt_finrank_of_lt hl; rw [finrank_span_singleton hx0] at hf; omega

theorem NoEig.nohyp (h : NoEig T) (hs : Stable T H) (hh : Hyp H ⊤) : False := by
  obtain ⟨v,hv,hv'⟩ := hh.out
  obtain ⟨f,hf,hker⟩ := hh.form hv hv'
  apply (h (f (T v))).outside hs hv'
  exact (hker _ mem_top).mp (by simp [hf])

theorem NoEig.le3 (h : NoEig T) (hs : Stable T H) (hl : Stable T L) (he : L < H)
    (hd : finrank F H ≤ 3) : L = ⊥ := by
  by_contra hn
  have hm := h.nontriv hl hn
  have hd' := finrank_lt_finrank_of_lt he
  have hh : Hyp L H := ⟨he.le,by omega⟩
  obtain ⟨v,hv,hv'⟩ := hh.out
  obtain ⟨f,hf,hker⟩ := hh.form hv hv'
  apply (h (f (T v))).outside hl hv'
  exact (hker _ (H.sub_mem (hs _ hv) (H.smul_mem _ hv))).mp (by simp [hf])

theorem no_five (h : Chunk A x 2 L) (he : NoEig A) (hn : finrank F V = 5) : False := by
  let W := orb A x 3
  have hw : Stable A W := orb_stable (h.closed x)
  have hd : finrank F W = 3 := dim_orb h.fresh
  have hl : finrank F L = 2 := by have := h.dim; omega
  have h0 : x ∈ W := orb_head (by decide)
  have h1 : x ≠ 0 := by intro hx; have := h.fresh; simp [hx] at this
  obtain ⟨y,hy,hy0⟩ := IsConcreteLE.exists_of_lt (show ⊥ < L from bot_lt_iff_ne_bot.mpr
    (by intro e; rw [e,finrank_bot] at hl; omega))
  let M := orb A (x+y) 3
  have hm : Stable A M := orb_stable (h.closed _)
  have hdm : finrank F M ≤ 3 := dim_orb_le _ _ _
  have hxy : x+y ∈ M := orb_head (by decide)
  have hyw : y ∉ W := fun hy' => hy0 (h.compl.disjoint.le_bot (show y ∈ W ⊓ L from ⟨hy',hy⟩))
  have hxl : x ∉ L := fun hl' => h1 (h.compl.disjoint.le_bot (show x ∈ W ⊓ L from ⟨h0,hl'⟩))
  have hmw : M ⊓ W = ⊥ := he.le3 hw (hm.inf hw) (lt_of_le_of_ne inf_le_right (by
    intro heq
    have he' : W ≤ M := (heq.ge.trans inf_le_left)
    have he'' := eq_of_le_of_finrank_le he' (by omega)
    exact hyw (by rw [he''] at h0 ⊢; simpa using M.sub_mem hxy h0))) hd.le
  have hml : M ⊓ L = ⊥ := he.le3 hm (hm.inf h.stable) (lt_of_le_of_ne inf_le_left (by
    intro heq
    have he' : M ≤ L := heq.ge.trans inf_le_right
    exact hxl (by simpa using L.sub_mem (he' hxy) hy))) hdm
  have he1 := finrank_sup_add_finrank_inf_eq M W
  have he2 := finrank_sup_add_finrank_inf_eq M L
  rw [hmw,finrank_bot] at he1
  rw [hml,finrank_bot] at he2
  have hw' : W ≤ M ⊔ L := orb_le.mpr fun i _ => (hm.sup h.stable).iter
    (show x ∈ M ⊔ L by simpa using (M ⊔ L).sub_mem (mem_sup_left hxy) (mem_sup_right hy)) i
  have hl' : L ≤ M ⊔ W := by
    have hy' : y ∈ M ⊔ W := by simpa using (M ⊔ W).sub_mem (mem_sup_left hxy) (mem_sup_right h0)
    have hi : (M ⊔ W) ⊓ L = L := by
      by_contra hne
      have he' := he.le3 h.stable ((hm.sup hw).inf h.stable) (lt_of_le_of_ne inf_le_right hne) (by omega)
      exact hy0 (he' ▸ (show y ∈ (M ⊔ W) ⊓ L from ⟨hy',hy⟩))
    exact hi.ge.trans inf_le_left
  have hwL : W ⊔ L = ⊤ := h.compl.sup_eq_top
  have hmt := top_unique (show ⊤ ≤ M ⊔ L by rw [← hwL]; exact sup_le hw' le_sup_right)
  have hmt' := top_unique (show ⊤ ≤ M ⊔ W by rw [← hwL]; exact sup_le le_sup_right hl')
  rw [hmt',finrank_top] at he1
  rw [hmt,finrank_top] at he2
  omega
