module
public import Transport
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A T : End F V} {x y z w : V} {L : Submodule F V} {a b c d : F}

-- Forms needed for the dimension four tables over fields of at most three elements.
def Normal (T : End F V) :=
  (∃ a b : F, a ≠ 0 ∧ Realize T (duoM a b)) ∨
  (∃ a : F, a ≠ 0 ∧ Realize T (lineM a (-1) (2*a))) ∨
  (∃ a d : F, a ≠ 0 ∧ Realize T (cubeM a a (-a*d) d)) ∨
  (∃ b c d : F, Realize T (quartM (-1) b c d))

theorem small_sq (hs : ¬Large F) (ha : a ≠ 0) : a*a = 1 := by
  by_cases h : a = 1
  · simp [h]
  have : a = -1 := by_contradiction fun h' => hs ⟨a,ha,h,h'⟩
  simp [this]

theorem Quad.real (h : Quad A) (hn : finrank F V = 4) : ∃ a b : F, a ≠ 0 ∧ Realize A (duoM a b) := by
  obtain ⟨c,d,x,z,hd,hf,hx,hz⟩ := h
  exact ⟨-d,c,neg_ne_zero.mpr hd,duo_real hf hn (by rw [hx]; module) (by rw [hz]; module)⟩

theorem orb_three (h : y ∈ orb T x 3) : ∃ i j k : F, i • x + j • T x + k • T (T x) = y := by
  change y ∈ orb T x 2 ⊔ F ∙ ((T ^ 2) x) at h
  rw [pow_two,End.mul_apply] at h
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp h
  obtain ⟨i,j,rfl⟩ := orb_two.mp hu
  obtain ⟨k,rfl⟩ := mem_span_singleton.mp hv
  exact ⟨i,j,k,rfl⟩

theorem orb_four (h : y ∈ orb T x 4) :
    ∃ i j k l : F, i • x + j • T x + k • T (T x) + l • T (T (T x)) = y := by
  change y ∈ orb T x 3 ⊔ F ∙ ((T ^ 3) x) at h
  rw [pow_succ,pow_two,End.mul_apply,End.mul_apply] at h
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp h
  obtain ⟨i,j,k,rfl⟩ := orb_three hu
  obtain ⟨l,rfl⟩ := mem_span_singleton.mp hv
  exact ⟨i,j,k,l,rfl⟩

theorem Four.coeff (hf : Four F x y z w) (hn : finrank F V = 4) {i j k l : F}
    (he : a • x + b • y + c • z + d • w = i • x + j • y + k • z + l • w) :
    a = i ∧ b = j ∧ c = k ∧ d = l := by
  have h := hf.inj hn (show linfour x y z w ![a,b,c,d] = linfour x y z w ![i,j,k,l] from he)
  exact ⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3⟩

theorem cube_eq (h : Chunk T x 2 L) (hn : finrank F V = 4)
    (hf : Four F y x (T x) (T (T x))) (hy : T y = a • y)
    (hx : T (T (T x)) = b • x + c • T x + d • T (T x)) : a*a*a = b + c*a + d*a*a := by
  obtain ⟨i,j,k,he⟩ := orb_three (h.closed (x+y))
  rw [pow_succ,pow_two,End.mul_apply,End.mul_apply] at he
  simp only [map_add,hy,map_smul,hx] at he
  have e : (a*a*a) • y + b • x + c • T x + d • T (T x) =
      (i+j*a+k*a*a) • y + i • x + j • T x + k • T (T x) := by
    linear_combination (norm := module) -he
  obtain ⟨e1,rfl,rfl,rfl⟩ := hf.coeff hn e
  exact e1

variable [FiniteDimensional F V]

theorem Chunk.normal_four (h : Chunk T x 3 L) (hn : finrank F V = 4) (hd : det T = 1) : Normal T := by
  have he : orb T x 4 = ⊤ := eq_top_of_finrank_eq ((dim_orb h.fresh).trans hn.symm)
  have hf : Four F x (T x) (T (T x)) (T (T (T x))) := fun v => orb_four (by rw [he]; exact mem_top)
  obtain ⟨a,b,c,d,hh⟩ := hf (T (T (T (T x))))
  have hr := quart_real hf hn hh.symm
  rw [hr.det_eq,quart_det,neg_eq_iff_eq_neg] at hd
  subst a
  exact .inr (.inr (.inr ⟨b,c,d,hr⟩))

theorem Chunk.normal_three (h : Chunk T x 2 L) (hn : finrank F V = 4)
    (hs : ¬Large F) (hd : det T = 1) : Normal T := by
  have hl : finrank F L = 1 := by have := h.dim; omega
  have hne : L ≠ ⊥ := by intro e; rw [e,finrank_bot] at hl; omega
  obtain ⟨y,hy,hy'⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  have hy0 : y ≠ 0 := hy'
  have hspan : F ∙ y = L := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hy)
    (by rw [hl,finrank_span_singleton hy0])
  have hf : Four F y x (T x) (T (T x)) := by
    intro v
    obtain ⟨w,hw,z,hz,rfl⟩ := h.spans v
    obtain ⟨i,j,k,rfl⟩ := orb_three hw
    rw [← hspan] at hz
    obtain ⟨l,rfl⟩ := mem_span_singleton.mp hz
    exact ⟨l,i,j,k,by abel⟩
  obtain ⟨a,he⟩ := mem_span_singleton.mp (show T y ∈ F ∙ y by rw [hspan]; exact h.stable _ hy)
  obtain ⟨b,c,d,hx⟩ := orb_three (h.closed x)
  rw [pow_succ,pow_two,End.mul_apply,End.mul_apply] at hx
  have hr := cube_real hf hn he.symm hx.symm
  have heq := cube_eq h hn hf he.symm hx.symm
  rw [hr.det_eq,cube_det] at hd
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have ha2 := small_sq hs ha
  have hb : b = a := mul_left_cancel₀ ha (hd.trans ha2.symm)
  subst b
  have hc : c = -a*d := by
    apply mul_right_cancel₀ ha
    rw [ha2,one_mul] at heq
    linear_combination -heq
  subst c
  exact .inr (.inr (.inl ⟨a,d,ha,hr⟩))

theorem Chunk.normal_line (h : Chunk T x 1 L) (hn : finrank F V = 4) (hi : Function.Injective T)
    (hs : ¬Large F) (hd : det T = 1) (he : ∀ y ∈ L, T y = a • y) : Normal T := by
  have hl : finrank F L = 2 := by have := h.dim; omega
  have hne : L ≠ ⊥ := by intro e; rw [e,finrank_bot] at hl; omega
  obtain ⟨y,hy,hy'⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  have hy0 : y ≠ 0 := hy'
  have hyl := (span_singleton_le_iff_mem _ _).mpr hy
  have hlt : F ∙ y < L := lt_of_le_of_ne hyl
    (by intro e; rw [← e,finrank_span_singleton hy0] at hl; omega)
  obtain ⟨z,hz,hz'⟩ := IsConcreteLE.exists_of_lt hlt
  have hspan : F ∙ y ⊔ F ∙ z = L := eq_of_le_of_finrank_le
    (sup_le hyl ((span_singleton_le_iff_mem _ _).mpr hz))
    (by rw [hl,finrank_sup_span_singleton hz',finrank_span_singleton hy0])
  have hf : Four F y z x (T x) := by
    intro v
    obtain ⟨w,hw,u,hu,rfl⟩ := h.spans v
    obtain ⟨i,j,rfl⟩ := orb_two.mp hw
    rw [← hspan] at hu
    obtain ⟨s,hs',t,ht,rfl⟩ := mem_sup.mp hu
    obtain ⟨k,rfl⟩ := mem_span_singleton.mp hs'
    obtain ⟨l,rfl⟩ := mem_span_singleton.mp ht
    exact ⟨k,l,i,j,by abel⟩
  obtain ⟨c,d,_,hx,hh⟩ := h.quadratic hi
  have hr := line_real hf hn (he _ hy) (he _ hz) (b := -d) (c := c) (by rw [hx]; module)
  rw [hr.det_eq,line_det,mul_neg,neg_neg] at hd
  have ha : a ≠ 0 := by intro e; simp [e] at hd
  have ha2 := small_sq hs ha
  rw [ha2,one_mul] at hd
  subst d
  have hp : a*a = c*a-1 := by
    have he' := hh y hy
    rw [he y hy,map_smul,he y hy,smul_smul,smul_smul,← sub_smul] at he'
    by_contra h0
    exact (smul_ne_zero (sub_ne_zero.mpr h0) hy0) (by rw [sub_smul,he',sub_self])
  have hc : c = 2*a := by
    apply mul_right_cancel₀ ha
    linear_combination -hp - ha2
  subst c
  exact .inr (.inl ⟨a,ha,hr⟩)

theorem Chunk.normal_two (h : Chunk T x 1 L) (hn : finrank F V = 4) (hi : Function.Injective T)
    (hs : ¬Large F) (hd : det T = 1) : Normal T := by
  by_cases he : NS (T.restrict h.stable)
  · obtain ⟨y,_,hy⟩ := he.pair
    have hy' : T y ∉ F ∙ (y : V) := by
      intro hm
      obtain ⟨b,hb⟩ := mem_span_singleton.mp hm
      exact hy (mem_span_singleton.mpr ⟨b,Subtype.ext hb⟩)
    obtain ⟨c,d,hd0,hx,hl⟩ := h.quadratic hi
    have hq : Quad T := ⟨c,d,x,y,hd0,h.four hn.le y y.property hy',hx,hl y y.property⟩
    exact .inl (hq.real hn)
  unfold NS at he
  push Not at he
  obtain ⟨a,ha⟩ := he
  exact h.normal_line hn hi hs hd (a := a) fun z hz =>
    congrArg (fun X : End F L => (X ⟨z,hz⟩ : V)) ha

theorem normal_small (hn : finrank F V = 4) (ht : NS T) (hi : Function.Injective T)
    (hs : ¬Large F) (hd : det T = 1) : Normal T := by
  obtain ⟨x,n,L,hn',h⟩ := chunk ht
  have hb := h.bounds
  have hn3 : n ≤ 3 := by omega
  interval_cases n
  · exact h.normal_two hn hi hs hd
  · exact h.normal_three hn hs hd
  · exact h.normal_four hn hd
