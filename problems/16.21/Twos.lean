module
public import Frames
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A B X Y S : End F V} {x y z w : V} {a b c d r t : F}

def Large (F : Type u) [Field F] : Prop := ∃ r : F, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

def projVal (d t a : F) := (a-d)^2 - t^2 * a

theorem choose_shift (h : Large F) (c k : F) : ∃ t : F, t ≠ 0 ∧ t^2 ≠ k ∧ (t = -t → c ≠ t) := by
  obtain ⟨r,hr,h1,h2⟩ := h
  by_cases he : (1 : F) = -1
  · have haux : ∀ s : F, s = -s := by intro s; simpa using congrArg (fun z : F => z*s) he
    have hx : 1+r ≠ 0 := fun e => h2 (eq_neg_of_add_eq_zero_right e)
    have ha : 1+r ≠ r := by simp
    have hb : 1+r ≠ 1 := by simpa
    by_contra! hn
    have aux : ∀ s : F, s ≠ 0 → c ≠ s → s^2 = k := by
      intro s hs hs'
      by_contra hne
      exact hs' (hn s hs hne).2
    have hneq : ∀ u v : F, u ≠ v → u^2 ≠ v^2 := fun u v huv e => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
      · exact huv e
      · exact huv (e.trans (haux _).symm)
    by_cases hc : c = 1
    · exact hneq _ _ ha ((aux _ hx (by rw [hc]; exact Ne.symm hb)).trans (aux _ hr (hc ▸ Ne.symm h1)).symm)
    by_cases hcr : c = r
    · exact hneq _ _ hb ((aux _ hx (by rw [hcr]; exact Ne.symm ha)).trans (aux _ one_ne_zero hc).symm)
    exact hneq _ _ h1 ((aux _ hr hcr).trans (aux _ one_ne_zero hc).symm)
  · by_cases hk : (1:F)^2 = k
    · refine ⟨r,hr,fun h => ?_,fun h => (he ?_).elim⟩
      · exact (sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hk.symm)).elim h1 h2
      · exact mul_right_cancel₀ hr (by simpa)
    exact ⟨1,one_ne_zero,hk,fun e => (he e).elim⟩

theorem params (h : Large F) (c : F) (hd : d ≠ 0) :
    ∃ r s t : F, r*s = 1 ∧ d*r ≠ d*s ∧ t ≠ 0 ∧ (t = -t → c ≠ t) ∧
      projVal d t (d*r) ≠ 0 ∧ projVal d t (d*s) ≠ 0 := by
  obtain ⟨r,hr,h1,h2⟩ := (show Large F from h)
  obtain ⟨t,ht,hk,hc⟩ := choose_shift h c ((d*r-d)^2/(d*r))
  have he : projVal d t (d*r) ≠ 0 := fun he => hk ((eq_div_iff (mul_ne_zero hd hr)).mpr (sub_eq_zero.mp he).symm)
  refine ⟨r,r⁻¹,t,mul_inv_cancel₀ hr,?_,ht,hc,he,?_⟩
  · intro e
    have h' : r^2 = 1^2 := by
      rw [pow_two,one_pow]; exact (congrArg (r * ·) (mul_left_cancel₀ hd e)).trans (mul_inv_cancel₀ hr)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h').elim h1 h2
  · intro e
    apply he
    calc
      _ = r^2 * projVal d t (d*r⁻¹) := by unfold projVal; field_simp; ring
      _ = _ := by rw [e,mul_zero]

structure Shape (X : End F V) (x y z w : V) (a b d t : F) : Prop where
  fst : X x = a • x
  snd : X y = b • y
  thd : X z = d • z - t • w
  fth : X w = (d+t^2) • w - (d*t) • z

structure Paired (A : End F V) (x y z w : V) (c d : F) : Prop where
  span : Four F x y z w
  fst : A x = y
  snd : A y = c • y - d • x
  thd : A z = w
  fth : A w = c • w - d • z

variable [FiniteDimensional F V]

theorem Paired.sim (h : Paired A x y z w c d) (hn : finrank F V = 4)
    (hr : r ≠ 0) (he : B x = (c*r) • x - r • y) (he' : B z = (c-t) • z - w)
    (h1 : c • B x - d • x = B (B x)) (h2 : c • B z - d • z = B (B z)) : IsConj A B := by
  obtain ⟨P,hx,hy,hz,hw⟩ := h.span.assign hn x (B x) z (B z)
  have hpx : x ∈ range P := hx ▸ mem_range_self P x
  have hpz : z ∈ range P := hz ▸ mem_range_self P z
  have hpy : y ∈ range P := by
    have hmem : (c*r) • x - r • y ∈ range P := (hy.trans he) ▸ mem_range_self P y
    apply ((range P).smul_mem_iff hr).mp
    simpa using (range P).sub_mem ((range P).smul_mem (c*r) hpx) hmem
  have hpw : w ∈ range P := by
    have hmem : (c-t) • z - w ∈ range P := (hw.trans he') ▸ mem_range_self P w
    simpa using (range P).sub_mem ((range P).smul_mem (c-t) hpz) hmem
  have hi := injective_iff_surjective.mpr (range_eq_top.mp (h.span.incl hpx hpy hpz hpw))
  have hE : P * A = B * P := by
    refine h.span.ext ?_ ?_ ?_ ?_ <;> simp only [End.mul_apply,h.fst,h.snd,h.thd,h.fth,map_sub,
      map_smul,hx,hy,hz,hw,h1,h2]
  exact ⟨(as_unit hi).unit,hE⟩

omit [FiniteDimensional F V] in
theorem diag_two (hx : X x = a • x) (hy : X y = c • x + b • y) (hab : a ≠ b) :
    ∃ k : F, X (y + k • x) = b • (y + k • x) := by
  let k := c / (b-a)
  have he : k * (b-a) = c := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
  refine ⟨k,?_⟩
  rw [map_add,map_smul,hx,hy,← he]; module

omit [FiniteDimensional F V] in
theorem Four.shift (h : Four F x y z w) (k : F) : Four F x (y + k • x) z w := by
  intro p
  obtain ⟨a,b,c,d,rfl⟩ := h p
  exact ⟨a-b*k,b,c,d,by module⟩

theorem Paired.build (h : Paired A x y z w c d) (hn : finrank F V = 4)
    {s : F} (hrs : r*s = 1) (hab : d*r ≠ d*s) (t : F) :
    ∃ B ∈ cl A, ∃ k : F, Shape (A*B) x (y + k • x) z w (d*r) (d*s) d t ∧ B z = (c-t) • z - w := by
  obtain ⟨B,hx,hy,hz,hw⟩ := h.span.assign hn ((c*r) • x - r • y) ((c*(r-1)*c+d*s) • x - (c*(r-1)) • y)
    ((c-t) • z - w) ((d-t*(c-t)) • z + t • w)
  have hr : r ≠ 0 := left_ne_zero_of_mul_eq_one hrs
  have h1 : (A*B) x = (d*r) • x := by
    rw [End.mul_apply,hx,map_sub,map_smul,map_smul,h.fst,h.snd]; module
  have h2 : (A*B) y = (c*(r-1)*d) • x + (d*s) • y := by
    rw [End.mul_apply,hy,map_sub,map_smul,map_smul,h.fst,h.snd]; module
  obtain ⟨k,hk⟩ := diag_two h1 h2 hab
  refine ⟨B,h.sim hn hr hx hz ?_ ?_,k,⟨h1,hk,?_,?_⟩,hz⟩
  · rw [hx,map_sub,map_smul,map_smul,hx,hy,smul_sub r,smul_smul r,mul_add,
      show r*(d*s) = d from by rw [mul_left_comm,hrs,mul_one]]
    module
  · rw [hz,map_sub,map_smul,hz,hw]; module
  · rw [End.mul_apply,hz,map_sub,map_smul,h.thd,h.fth]; module
  · rw [End.mul_apply,hw,map_add,map_smul,map_smul,h.thd,h.fth]; module

theorem Shape.split (h : Shape X x y z w a b d t) (hf : Four F x y z w) (hn : finrank F V = 4) :
    ∃ H, Hyp H ⊤ ∧ Stable X H ∧ x ∉ H := by
  obtain ⟨g,hx,hy,hz,hw⟩ := hf.assign hn (1:F) 0 0 0
  refine ⟨ker g,hyp_kernel (by rintro rfl; simp at hx),?_,by simp [hx]⟩
  have he : g.comp X = a • g := by
    apply hf.ext <;> simp [h.fst,h.snd,h.thd,h.fth,hx,hy,hz,hw]
  intro v hv
  change g.comp X v = 0
  rw [he,LinearMap.smul_apply,show g v = 0 from hv,smul_zero]

theorem Shape.sign {v : V} {k : F} (h : Shape X x y z w a b d t)
    (hf : Four F x y z w) (hn : finrank F V = 4) (h' : Shape Y x (v+k • x) z w b a d (-t))
    (hf' : Four F x v z w) : IsConj X Y := by
  obtain ⟨P,hx,hy,hz,hw⟩ := hf.assign hn (v+k • x) x z (-w)
  have he : P * X = Y * P := by
    refine hf.ext ?_ ?_ ?_ ?_ <;> simp only [End.mul_apply,h.fst,h.snd,h.thd,h.fth,map_sub,
      map_smul,map_neg,hx,hy,hz,hw]
    · exact h'.snd.symm
    · exact h'.fst.symm
    · rw [h'.thd]; module
    · rw [h'.fth]; module
  have hx' : x ∈ range P := hy ▸ mem_range_self _ _
  have hv' : v ∈ range P := by
    have h1 : v + k • x ∈ range P := hx ▸ mem_range_self P x
    simpa using (range P).sub_mem h1 ((range P).smul_mem k hx')
  have hz' : z ∈ range P := hz ▸ mem_range_self P z
  have hw' : w ∈ range P := (range P).neg_mem_iff.mp (hw ▸ mem_range_self P w)
  have hi := range_eq_top.mp (hf'.incl hx' hv' hz' hw')
  exact ⟨(as_unit (injective_iff_surjective.mpr hi)).unit,he⟩

omit [FiniteDimensional F V] in
theorem Shape.filter_pair (h : Shape X x y z w a b d t) (v : V) (i j k l : F)
    (he : v = i • x + j • y + k • z + l • w) :
    X (X v) - (2*d+t^2) • X v + (d^2) • v =
      (i * projVal d t a) • x + (j * projVal d t b) • y := by
  subst v
  simp only [map_add,map_smul,map_sub,h.fst,h.snd,h.thd,h.fth,projVal]
  module

theorem Shape.reg (h : Shape X x y z w a b d t) (hf : Four F x y z w) (hn : finrank F V = 4)
    (hi : Function.Injective X) (ht : t ≠ 0) (hab : a ≠ b) (ha : projVal d t a ≠ 0)
    (hb : projVal d t b ≠ 0) : Reg X := by
  obtain ⟨g,hx,hy,hz,hw⟩ := hf.assign hn (1:F) 1 0 1
  refine ⟨hi,ker g,hyp_kernel (by rintro rfl; simp at hx),?_⟩
  intro L hl hs v hv
  obtain ⟨i,j,k,l,he⟩ := hf v
  have hp : (i * projVal d t a) • x + (j * projVal d t b) • y ∈ L := by
    rw [← h.filter_pair _ _ _ _ _ he.symm]
    exact L.add_mem (L.sub_mem (hs _ (hs _ hv)) (L.smul_mem _ (hs _ hv))) (L.smul_mem _ hv)
  have h1 := hl hp
  have h2 := hl (hs _ hp)
  simp only [mem_ker,map_add,map_smul,h.fst,h.snd,hx,hy,smul_eq_mul,mul_one] at h1 h2
  have hi0 : i = 0 := by
    by_contra hne
    apply mul_ne_zero (mul_ne_zero hne ha) (sub_ne_zero.mpr hab)
    linear_combination h2 - b * h1
  rw [hi0,zero_mul,zero_add] at h1
  have hj0 := (mul_eq_zero.mp h1).resolve_right hb
  subst v
  rw [hi0,hj0,zero_smul,zero_smul,zero_add,zero_add] at hv ⊢
  have hl0 : l = 0 := by simpa [hz,hw] using hl hv
  rw [hl0,zero_smul,add_zero] at hv ⊢
  have hk := hl (hs _ hv)
  simp [h.thd,hz,hw,ht] at hk
  simp [hk]

def Risk (a d t c b : F) := b*b = a ∨ (2*b = c-t ∧ projVal d t (b*b) = 0)

omit [FiniteDimensional F V] in
theorem Paired.risk (h : Paired A x y z w c d) (h1 : (A * B) x = a • x)
    (h2 : B z = (c-t) • z - w) {f : Dual F V} (hf : f ≠ 0) (he : Left f b A)
    (he' : Left f b B) : Risk a d t c b := by
  by_cases hx : f x = 0
  · have hz : f z ≠ 0 := by
      intro hz
      apply hf
      apply h.span.ext <;> simp [← h.fst,← h.thd,he x,he z,hx,hz]
    have hw : f w = b*f z := h.thd ▸ he z
    have ht : 2*b = c-t := by
      have e := he' z
      rw [h2,map_sub,map_smul,smul_eq_mul,hw] at e
      apply mul_right_cancel₀ hz
      linear_combination -e
    have hd : b*b-d = -t*b := by
      have e := he w
      rw [h.fth,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hw] at e
      apply mul_right_cancel₀ hz
      linear_combination e + (b*f z)*ht
    exact Or.inr ⟨ht,by unfold projVal; rw [hd]; ring⟩
  exact Or.inl (mul_right_cancel₀ hx (by
    have hh := (he.mul he') x
    rwa [h1,map_smul,smul_eq_mul,eq_comm] at hh))

omit [FiniteDimensional F V] in
theorem split_sim (h : IsConj (A*B) X) :
    ∃ P Q : End F V, IsConj A P ∧ IsConj B Q ∧ P*Q = X ∧
      ∀ b (f : Dual F V), f ≠ 0 → Left f b P → Left f b Q →
        ∃ g : Dual F V, g ≠ 0 ∧ Left g b A ∧ Left g b B := by
  obtain ⟨e,he⟩ := h
  let P := fun Y => (e : End F V) * Y * (↑e⁻¹ : End F V)
  have hY : ∀ Y : End F V, (e : End F V) * Y = P Y * e := fun _ => by simp [P,mul_assoc]
  refine ⟨P A,P B,⟨e,hY A⟩,⟨e,hY B⟩,?_,?_⟩
  · apply e.isUnit.mul_right_cancel
    simpa [P,mul_assoc] using (show (e : End F V)*(A*B) = X*↑e from he)
  intro b f hf h1 h2
  have hl : ∀ Y, Left f b (P Y) → Left (f.comp (e : End F V)) b Y := by
    intro Y hL x
    change f (((e : End F V)*Y) x) = _
    rw [hY,End.mul_apply,hL _]; rfl
  refine ⟨_,?_,hl _ h1,hl _ h2⟩
  intro h0
  apply hf
  ext x
  have hq : f (((e : End F V)*↑e⁻¹) x) = 0 := congrArg (fun z : Dual F V => z ((↑e⁻¹ : End F V) x)) h0
  rw [Units.mul_inv] at hq
  exact hq

theorem quad_large (h : Large F) (hn : finrank F V = 4) (hi : Function.Injective A) (hq : Quad A) :
    Covers A 4 := by
  obtain ⟨c,d,x,z,hd,hsp,h1,h2⟩ := hq
  have hp : Paired A x (A x) z (A z) c d := ⟨hsp,rfl,h1,rfl,h2⟩
  obtain ⟨r,s,t,hrs,hab,ht,htc,ha,hb⟩ := params h c hd
  obtain ⟨B,hB,k,hk,hz⟩ := hp.build hn hrs hab t
  obtain ⟨C,hC,l,hl,hw⟩ := hp.build hn ((mul_comm s r).trans hrs) hab.symm (-t)
  have hf := hsp.shift k
  have hXY := hk.sign hf hn hl hsp
  have hr := hk.reg hf hn (hi.comp (inj_sim hB hi)) ht hab ha hb
  obtain ⟨H,hh,hs,hx⟩ := hk.split hf hn
  intro T hns hit hdT
  have hd' : det T = det (A*B) * det (A*B) := by rw [hdT,detmul,← det_sim hB]; ring
  obtain ⟨X,hX,Y,hY,rfl⟩ := Set.mem_mul.mp (reg_split hr (by omega) hk.fst hs hh hx hns hit hd')
  obtain ⟨P,Q,hP,hQ,hPQ,hL⟩ := split_sim hX
  obtain ⟨R,S,hR,hS,hRS,hR'⟩ := split_sim (IsConj.trans hXY.symm hY)
  have hw1 := (Word.single hP).append (Word.single (IsConj.trans hB hQ))
  have hw2 := (Word.single hR).append (Word.single (IsConj.trans hC hS))
  rw [hPQ] at hw1
  rw [hRS] at hw2
  refine ⟨_,hw1.append hw2,?_⟩
  intro b f he
  by_contra hne
  obtain ⟨g,hg,hg1,hg2⟩ := hL b f hne (he _ (by simp)) (he _ (by simp))
  obtain ⟨u,hu,hu1,hu2⟩ := hR' b f hne (he _ (by simp)) (he _ (by simp))
  have hq := hp.risk hk.fst hz hg hg1 hg2
  have hw' := hp.risk hl.fst hw hu hu1 hu2
  simp only [Risk,projVal,neg_sq] at hq hw'
  rcases hq with e|⟨e,e'⟩ <;> rcases hw' with p|⟨p,p'⟩
  · exact hab (e.symm.trans p)
  · rw [e] at p'; exact ha p'
  · rw [p] at e'; exact hb e'
  · have heq : t = -t := by linear_combination e - p
    apply htc heq
    have hsum : t + t = 0 := eq_neg_iff_add_eq_zero.mp heq
    have hc : 1+1 = (0:F) := mul_right_cancel₀ ht (by rw [add_mul,one_mul,zero_mul,hsum])
    rw [← one_add_one_eq_two,hc,zero_mul] at e
    exact sub_eq_zero.mp e.symm
