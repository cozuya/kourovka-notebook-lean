module
public import Pivot
@[expose] public section
noncomputable section
namespace KV
open Module LinearMap Submodule
open scoped Pointwise
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

def Stable (T : End F V) (L : Submodule F V) : Prop := ∀ x ∈ L, T x ∈ L

def Clear (T : End F V) (H W : Submodule F V) : Prop :=
  ∀ L ≤ H, Stable T L → L ≤ W

def Hyp (H U : Submodule F V) : Prop := H ≤ U ∧ finrank F H + 1 = finrank F U

def Cut (T : End F V) (H : Submodule F V) := H ⊓ H.comap T

variable {H K Z U W : Submodule F V} {T : End F V}

theorem Clear.next (h : Clear T W Z) : Clear T (Cut T W) (Z ⊓ Cut T W) := by
  intro L hl hs
  exact le_inf (h L (hl.trans inf_le_left) hs) hl

theorem Clear.prev (h : Clear T (Cut T W) Z) : Clear T W Z := by
  intro L hl hs
  exact h L (fun x hx => ⟨hl hx, hl (hs x hx)⟩) hs

variable [FiniteDimensional F V]

omit [FiniteDimensional F V] in
theorem dim_map {A : Type*} [AddCommGroup A] [Module F A] {f : V →ₗ[F] A}
    (hf : Function.Injective f) (L : Submodule F V) : finrank F (L.map f) = finrank F L := by
  have he := (LinearEquiv.ofInjective (f.comp L.subtype) (hf.comp L.subtype_injective)).finrank_eq.symm
  have heq : range (f.comp L.subtype) = L.map f := by simp only [range_comp,range_subtype]
  rwa [heq] at he

omit [FiniteDimensional F V] in

theorem Hyp.lt (h : Hyp H U) : H < U := by
  refine lt_of_le_of_ne h.1 ?_
  rintro rfl
  exact (Nat.succ_ne_self _) h.2

omit [FiniteDimensional F V] in
theorem Hyp.out (h : Hyp H U) : ∃ x ∈ U, x ∉ H := IsConcreteLE.exists_of_lt h.lt

theorem Hyp.add {x : V} (h : Hyp H U) (hx : x ∈ U) (hx' : x ∉ H) : H ⊔ F ∙ x = U := by
  exact eq_of_le_of_finrank_eq (sup_le h.1 ((span_singleton_le_iff_mem _ _).mpr hx))
    ((finrank_sup_span_singleton hx').trans h.2)

theorem Hyp.inter (h : Hyp H U) (hk : K ≤ U) (hk' : ¬K ≤ H) : Hyp (K ⊓ H) K := by
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hk'
  have he : K ⊔ H = U := le_antisymm (sup_le hk h.1) (by
    conv_lhs => rw [← h.add (hk hx) hx']
    exact sup_le le_sup_right (le_sup_left (a := K) (b := H) |>.trans' ((span_singleton_le_iff_mem _ _).mpr hx)))
  have e := finrank_sup_add_finrank_inf_eq K H
  rw [he,← h.2] at e
  exact ⟨inf_le_left,by omega⟩

theorem Hyp.cut (h : Hyp H U) (hi : Function.Injective T)
    (ht : H.map T ≤ U) (hne : ¬ Stable T H) : Hyp (Cut T H) H := by
  have he : ¬ H.map T ≤ H := fun e => hne (fun _ hx => e (mem_map_of_mem hx))
  have h' := (h.inter ht he).2
  have eq : (Cut T H).map T = H.map T ⊓ H := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨mem_map_of_mem hy.1,hy.2⟩
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      exact ⟨y,⟨hy,hz⟩,rfl⟩
  rw [← eq,dim_map hi,dim_map hi] at h'
  exact ⟨inf_le_left,h'⟩

theorem Hyp.form (h : Hyp H U) {x : V} (hx : x ∈ U) (hx' : x ∉ H) :
    ∃ f : Dual F V, f x = 1 ∧ ∀ y ∈ U, f y = 0 ↔ y ∈ H := by
  obtain ⟨f,hf,hk⟩ := sep hx'
  refine ⟨f,hf,fun y hy => ⟨?_,fun e => hk e⟩⟩
  rw [← h.add hx hx'] at hy
  obtain ⟨w,hw,z,hz,rfl⟩ := mem_sup.mp hy
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
  have hw0 : f w = 0 := hk hw
  simp [hw0,hf]
  rintro rfl; simpa

theorem Hyp.swap (h : Hyp H U) (k : Hyp K U) (hz : Z ≤ H) (hz' : Z ≤ K) :
    ∃ (f : Dual F V) (v : V), v ∈ U ∧ f v = 0 ∧ Z ≤ ker f ∧ H.map (transvection f v) = K := by
  by_cases e : H = K
  · exact ⟨0,0,zero_mem _,rfl,by simp,by simp [e]⟩
  have hd := h.2
  have hd' := k.2
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp (show ¬ H ≤ K from
    fun hl => e (eq_of_le_of_finrank_eq hl (by omega)))
  obtain ⟨y,hy,hy'⟩ := IsConcreteLE.not_le_iff_exists.mp (show ¬ K ≤ H from
    fun hl => e (eq_of_le_of_finrank_eq hl (by omega)).symm)
  obtain ⟨f,hf,hf'⟩ := h.form (k.1 hy) hy'
  obtain ⟨g,hg,hg'⟩ := k.form (h.1 hx) hx'
  have h1 : f x = 0 := (hf' x (h.1 hx)).mpr hx
  have h2 : g y = 0 := (hg' y (k.1 hy)).mpr hy
  have hu := U.add_mem (h.1 hx) (k.1 hy)
  have ht : (f-g) (x+y) = 0 := by simp [hf,hg,h1,h2]
  refine ⟨f-g,x+y,hu,ht,?_,?_⟩
  · intro z hz0
    have hzu := h.1 (hz hz0)
    simp [(hf' _ hzu).mpr (hz hz0),(hg' _ hzu).mpr (hz' hz0)]
  · apply eq_of_le_of_finrank_eq
    · rintro _ ⟨z,hz0,rfl⟩
      apply (hg' _ (U.add_mem (h.1 hz0) (U.smul_mem ((f-g) z) hu))).mp
      simp [hg,h2,(hf' _ (h.1 hz0)).mpr hz0]
    · rw [dim_map (show Function.Injective (transvection (f-g) (x+y)) from
        (LinearEquiv.transvection ht).injective)]
      omega

theorem extendHyp (hz : Z ≤ U) (hne : finrank F Z < finrank F U) :
    ∃ H, Hyp H U ∧ Z ≤ H := by
  induction hdim : finrank F U - finrank F Z generalizing Z with
  | zero => omega
  | succ d ih =>
    by_cases hd : d = 0
    · exact ⟨Z,⟨hz,by omega⟩,le_rfl⟩
    obtain ⟨x,hx,hx'⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hz (by rintro rfl; omega))
    have he := finrank_sup_span_singleton hx'
    have hle : Z ⊔ F ∙ x ≤ U := sup_le hz ((span_singleton_le_iff_mem _ _).mpr hx)
    obtain ⟨H,hH,hzH⟩ := ih hle (by omega) (by omega)
    exact ⟨H,hH,le_sup_left.trans hzH⟩

theorem Hyp.fan_aux (h : Hyp H U) (k : Hyp K H) {x : V} (hx : x ∈ U) (hx' : x ∉ H) :
    ∃ L R, Hyp L U ∧ Hyp R U ∧ L ⊓ H = K ∧ R ⊓ H = K ∧ x ∈ L ∧ x ∉ R ∧ R ≠ H := by
  have aux : ∀ t ∈ U, t ∉ H → Hyp (K ⊔ F ∙ t) U ∧ (K ⊔ F ∙ t) ⊓ H = K ∧ K ⊔ F ∙ t ≠ H := by
    intro t ht ht'
    have hl := k.1.trans h.1
    have h1 : Hyp (K ⊔ F ∙ t) U := ⟨sup_le hl ((span_singleton_le_iff_mem _ _).mpr ht), by
      rw [finrank_sup_span_singleton (show t ∉ K from fun hm => ht' (k.1 hm)), k.2,h.2]⟩
    have h2 : ¬ K ⊔ F ∙ t ≤ H := fun hl => ht' (hl (mem_sup_right (mem_span_singleton_self t)))
    have h3 := (h.inter h1.1 h2).2
    refine ⟨h1, (eq_of_le_of_finrank_eq (le_inf le_sup_left k.1) ?_).symm, ne_of_not_le h2⟩
    have := h1.2; have := k.2; have := h.2
    omega
  obtain ⟨y,hy,hy'⟩ := k.out
  obtain ⟨hl,hli,_⟩ := aux x hx hx'
  obtain ⟨hr,hri,hne⟩ := aux (x+y) (U.add_mem hx (h.1 hy)) (fun he => hx'
    (by simpa using H.sub_mem he hy))
  refine ⟨_,_,hl,hr,hli,hri,mem_sup_right (mem_span_singleton_self x),?_,hne⟩
  intro hh
  have hs : x+y ∈ K ⊔ F ∙ (x+y) := mem_sup_right (mem_span_singleton_self _)
  apply hy'
  rw [← hri]
  exact ⟨by simpa using (K ⊔ F ∙ (x+y)).sub_mem hs hh,hy⟩

theorem fan (hz : Z ≤ U) (k : ℕ) (hd : finrank F Z + k = finrank F U) :
    ∃ s : Finset (Submodule F V), s.card + 1 = 2 ^ k ∧ ∀ H ∈ s, Hyp H U ∧ Z ≤ H := by
  classical
  induction k generalizing U with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨H,hH,hzh⟩ := extendHyp hz (by omega)
    have hh := hH.2
    obtain ⟨s,hs,hsub⟩ := ih hzh (by omega)
    obtain ⟨x,hx,hx'⟩ := hH.out
    choose! l r hl hr hil hir hxl hxr hrne using
      fun K hk => hH.fan_aux (hsub K hk).1 hx hx'
    have hinjl : Set.InjOn l s := fun a ha b hb e => by rw [← hil a ha, ← hil b hb,e]
    have hinjr : Set.InjOn r s := fun a ha b hb e => by rw [← hir a ha, ← hir b hb,e]
    have hj : Disjoint (s.image l) (s.image r) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b,hb,e⟩ := Finset.mem_image.mp h2
      exact hxr b hb (e.symm ▸ hxl a ha)
    have hn : H ∉ s.image l ∪ s.image r := by
      simp only [Finset.mem_union, Finset.mem_image]
      rintro (⟨a,ha,e⟩|⟨b,hb,e⟩)
      · exact hx' (e ▸ hxl a ha)
      · exact hrne b hb e
    refine ⟨insert H (s.image l ∪ s.image r),?_,?_⟩
    · rw [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint hj,
        Finset.card_image_of_injOn hinjl, Finset.card_image_of_injOn hinjr,pow_succ]
      omega
    · simp only [Finset.mem_insert,Finset.mem_union, Finset.mem_image]
      rintro _ (rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
      · exact ⟨hH,hzh⟩
      · exact ⟨hl a ha,(hsub a ha).2.trans ((hil a ha).symm.le.trans inf_le_left)⟩
      · exact ⟨hr a ha,(hsub a ha).2.trans ((hir a ha).symm.le.trans inf_le_left)⟩
