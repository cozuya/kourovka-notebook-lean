module
public import Reduce
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A T : End F V} {n k : ℕ} {x y z w : V} {L H W : Submodule F V} {a b c d : F}

def Four (F : Type u) [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (x y z w : V) : Prop :=
  ∀ v, ∃ (i j k l : F), i • x + j • y + k • z + l • w = v

def Quad (A : End F V) := ∃ (c d : F) (x z : V), d ≠ 0 ∧ Four F x (A x) z (A z) ∧
  A (A x) = c • A x - d • x ∧ A (A z) = c • A z - d • z

theorem orb_two : y ∈ orb T x 2 ↔ ∃ i j : F, i • x + j • T x = y := by
  simp only [orb,pow_zero,End.one_apply,bot_sup_eq,pow_one]
  constructor
  · intro hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
    exact ⟨_,_,rfl⟩
  · rintro ⟨i,j,rfl⟩
    exact mem_sup.mpr ⟨_,mem_span_singleton.mpr ⟨i,rfl⟩,_,mem_span_singleton.mpr ⟨j,rfl⟩,rfl⟩

theorem Chunk.pair (h : Chunk T x 1 L) : T x ∉ F ∙ x := by
  simpa [orb] using h.fresh

theorem combine_ind (h : y ∉ F ∙ x) (hx : x ≠ 0)
    {a b i j : F} (he : a • x + b • y = i • x + j • y) : a = i ∧ b = j := by
  have e : b = j := by
    by_contra hne
    apply h
    apply ((F ∙ x).smul_mem_iff (sub_ne_zero.mpr hne)).mp
    rw [sub_smul,eq_sub_of_add_eq' he,add_sub_right_comm,add_sub_cancel_right]
    exact (F ∙ x).sub_mem ((F ∙ x).smul_mem _ (mem_span_singleton_self _))
      ((F ∙ x).smul_mem _ (mem_span_singleton_self _))
  subst j
  have ha := add_right_cancel he
  exact ⟨by_contradiction fun hne => smul_ne_zero (sub_ne_zero.mpr hne) hx
    (by rw [sub_smul,ha,sub_self]),rfl⟩

theorem Chunk.quadratic (h : Chunk T x 1 L) (hi : Function.Injective T) :
    ∃ c d : F, d ≠ 0 ∧ T (T x) = c • T x - d • x ∧ ∀ y ∈ L, T (T y) = c • T y - d • y := by
  have hx : x ≠ 0 := by intro e; apply h.pair; simp [e]
  have aux : ∀ v, ∃ i j : F, i • v + j • T v = T (T v) := by
    intro v; apply orb_two.mp; simpa [pow_two] using h.closed v
  obtain ⟨a,b,he⟩ := aux x
  have ha : a ≠ 0 := by
    intro e
    have htx : T (b • x) = T (T x) := by simpa [e] using he
    exact h.pair (mem_span_singleton.mpr ⟨b,hi htx⟩)
  refine ⟨b,-a,neg_ne_zero.mpr ha,by rw [← he,neg_smul,sub_neg_eq_add,add_comm],?_⟩
  intro y hy
  obtain ⟨i,j,hij⟩ := aux (x+y)
  rw [map_add,map_add,smul_add,smul_add,add_add_add_comm] at hij
  have hcomm : i • x + j • T x - T (T x) = T (T y) - (i • y + j • T y) := by
    rw [eq_sub_iff_add_eq,sub_add_eq_add_sub,hij,add_sub_cancel_left]
  have hh : i • x + j • T x - T (T x) = 0 := by
    apply (mem_bot F).mp
    apply h.compl.disjoint.le_bot
    refine ⟨(orb T x 2).sub_mem (orb_two.mpr ⟨i,j,rfl⟩) (orb_two.mpr ⟨a,b,he⟩),?_⟩
    rw [hcomm]
    exact L.sub_mem (h.stable _ (h.stable _ hy)) (L.add_mem (L.smul_mem _ hy) (L.smul_mem _ (h.stable _ hy)))
  obtain ⟨rfl,rfl⟩ := combine_ind h.pair hx (he.trans (sub_eq_zero.mp hh).symm)
  rw [hh,eq_comm,sub_eq_zero] at hcomm
  rw [hcomm,neg_smul,sub_neg_eq_add,add_comm]


variable [FiniteDimensional F V]

omit [FiniteDimensional F V] in
theorem Chunk.scalar_tail (h : Chunk T x 1 L) (hs : ∀ y ∈ L, T y = b • y)
    (hne : L ≠ ⊥) (hi : Function.Injective T) : Thin T := by
  obtain ⟨c,d,_,hx,hl⟩ := h.quadratic hi
  obtain ⟨y,hy,hy'⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  have hp : b*b = c*b-d := by
    have he := hl y hy
    rw [hs y hy,map_smul,hs y hy,smul_smul,smul_smul,← sub_smul] at he
    by_contra h0
    exact (smul_ne_zero (sub_ne_zero.mpr h0) (show y ≠ 0 from hy')) (by rw [sub_smul,he,sub_self])
  let P := T - b • (1 : End F V)
  have h1 : P (T x) = (c-b) • P x := by
    change T (T x) - b • T x = (c-b) • (T x - b • x)
    rw [hx,smul_sub,smul_smul,sub_mul,hp,sub_sub_cancel]
    module
  have h2 : range P ≤ F ∙ P x := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,hw,z,hz,rfl⟩ := h.spans v
    obtain ⟨i,j,rfl⟩ := orb_two.mp hw
    have hz0 : P z = 0 := by simp [P,hs _ hz]
    rw [map_add,map_add,map_smul,map_smul,h1,hz0,add_zero]
    exact mem_span_singleton.mpr ⟨i + j*(c-b),by rw [add_smul,mul_smul]⟩
  refine ⟨b,(finrank_mono h2).trans ?_⟩
  by_cases he : P x = 0
  · rw [he,span_singleton_eq_bot.mpr rfl,finrank_bot]; decide
  exact (finrank_span_singleton he).le

theorem Chunk.four (h : Chunk T x 1 L) (hd : finrank F V ≤ 4)
    (y : V) (hy : y ∈ L) (hy' : T y ∉ F ∙ y) : Four F x (T x) y (T y) := by
  have he : orb T y 2 = L := by
    have h2 : (T ^ 1) y ∉ orb T y 1 := by simpa [orb] using hy'
    exact eq_of_le_of_finrank_le (orb_le.mpr (fun i _ => h.stable.iter hy i))
      (by have := h.dim; rw [dim_orb h2]; omega)
  intro v
  obtain ⟨w,hw,z,hz,rfl⟩ := h.spans v
  obtain ⟨i,j,rfl⟩ := orb_two.mp hw
  rw [← he] at hz
  obtain ⟨k,l,rfl⟩ := orb_two.mp hz
  exact ⟨i,j,k,l,add_assoc _ _ _⟩

theorem short_quad (h : Chunk T x 1 L) (hi : Function.Injective T) (hn : ¬Thin T)
    (hd : 2 < finrank F V) (hd' : finrank F V ≤ 4) : finrank F V = 4 ∧ Quad T := by
  have hne : L ≠ ⊥ := fun e => by have := h.dim; rw [e,finrank_bot] at this; omega
  have hs : NS (T.restrict h.stable) := by
    intro b he
    apply hn
    exact h.scalar_tail (b := b) (fun z hz => congrArg (fun X : End F L => (X ⟨z,hz⟩ : V)) he) hne hi
  obtain ⟨y,_,hy⟩ := hs.pair
  have hy' : T y ∉ F ∙ (y : V) := by
    intro he
    obtain ⟨b,hb⟩ := mem_span_singleton.mp he
    exact hy (mem_span_singleton.mpr ⟨b,Subtype.ext hb⟩)
  have h2 : (T ^ 1) y ∉ orb T y 1 := by simpa [orb] using hy'
  have hm := finrank_mono ((orb_le (T := T) (x := (y : V)) (n := 2)).mpr (fun i _ => h.stable.iter y.property i))
  rw [dim_orb h2] at hm
  obtain ⟨c,d,hd0,hx,hl⟩ := h.quadratic hi
  exact ⟨by have := h.dim; omega,c,d,x,y,hd0,h.four hd' y y.property hy',hx,hl y y.property⟩

theorem by_restrict (ha : ¬Thin A) (hi : Function.Injective A) (hn : 2 < finrank F V)
    (hh : Hyp H ⊤) (hs : Stable A H) (hc : Covers (A.restrict hs) (finrank F H)) :
    Covers A (finrank F V) := by
  have hj := slot_sub hh
  have hi' := (ext_sub hs).inj hj.1 hi
  have hd := det_ne hi
  have hd' := det_ne hi'
  have hk := hj.dim
  have he := eigen_step hn hk hi (NS.of_thick ha) hj (ext_sub hs)
    (mul_div_cancel₀ (det A) hd').symm (div_ne_zero hd hd') hc
  rwa [hk] at he

theorem chunk_three (h : Chunk T x 2 L) (h4 : finrank F V = 4)
    (ht : ¬ Thin T) (hi : Function.Injective T) : Covers T (finrank F V) := by
  let H := orb T x 3
  have hh : Hyp H ⊤ := ⟨le_top,by rw [finrank_top,h4,show finrank F H = 3 from dim_orb h.fresh]⟩
  have hs : Stable T H := orb_stable (h.closed x)
  apply by_restrict ht hi (by omega) hh hs
  have hd : finrank F H = 3 := dim_orb h.fresh
  apply reg_cover _ (by omega)
  let v : H := ⟨x,orb_head (by decide)⟩
  have hv : ((T.restrict hs)^2) v ∉ orb (T.restrict hs) v 2 := by
    intro hm
    obtain ⟨a,b,he⟩ := orb_two.mp hm
    apply h.fresh
    apply orb_two.mpr
    rw [pow_two]
    exact ⟨a,b,congrArg Subtype.val (show a • v + b • T.restrict hs v =
      (T.restrict hs * T.restrict hs) v by rwa [← pow_two])⟩
  exact orb_total ((ext_sub hs).inj H.subtype_injective hi) hv hd

theorem thick_cover (q : ∀ {N : Type v} [AddCommGroup N] [Module F N] [FiniteDimensional F N]
    {B : End F N}, finrank F N = 4 → Function.Injective B → Quad B → Covers B 4)
    (hn : 2 < finrank F V) (hi : Function.Injective A) (ht : ¬ Thin A) : Covers A (finrank F V) := by
  induction d : finrank F V using Nat.strong_induction_on generalizing V with
  | h m ih =>
    have hns := NS.of_thick ht
    have hc : Covers A (finrank F V) → Covers A m := by rw [d]; exact id
    apply hc
    obtain ⟨x,n,L,hn',h⟩ := chunk hns
    have := h.bounds
    by_cases e : finrank F V = n+1
    · exact reg_cover (orb_total hi h.fresh e) hn
    by_cases h4 : finrank F V ≤ 4
    · by_cases hn1 : n = 1
      · subst n
        obtain ⟨hd,hq⟩ := short_quad h hi ht hn h4
        rw [hd]; exact q hd hi hq
      have h2 : n = 2 := by omega
      subst n
      exact chunk_three h (by omega) ht hi
    by_cases hne : NoEig A
    · by_cases h6 : 6 ≤ finrank F V
      · exact long_noeig hi hne hns h6
      have h5 : finrank F V = 5 := by omega
      have hn0 : n ≠ 3 := by
        rintro rfl
        exact hne.nohyp (orb_stable (h.closed x)) ⟨le_top,by rw [dim_orb h.fresh,finrank_top,h5]⟩
      by_cases h2 : n = 2
      · subst n; exact (no_five h hne h5).elim
      have h1 : n = 1 := by omega
      subst n
      have hl : finrank F L = 3 := by have := h.dim; omega
      obtain ⟨y,hy,hy0⟩ := IsConcreteLE.exists_of_lt (show ⊥ < L from bot_lt_iff_ne_bot.mpr
        (by intro e; rw [e,finrank_bot] at hl; omega))
      have hle : orb A y 2 < L := lt_of_le_of_ne (orb_le.mpr (fun i _ => h.stable.iter hy i))
        (by intro he; have := dim_orb_le A y 2; rw [he] at this; omega)
      have h0 := hne.le3 h.stable (orb_stable (h.closed y)) hle hl.le
      exact (hy0 (h0 ▸ (orb_head (T := A) (x := y) (by decide : 0 < 2)))).elim
    obtain ⟨H,hh,hs,ht'⟩ := eigen_hyp (by omega) ht hne
    have hd := (slot_sub hh).dim
    exact by_restrict ht hi hn hh hs (ih _ (by omega : finrank F H < m) (by omega)
      ((ext_sub hs).inj H.subtype_injective hi) ht' rfl)
