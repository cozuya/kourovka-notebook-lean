module
public import Align
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  {U : Type w} [AddCommGroup U] [Module F U]
variable {j : U →ₗ[F] V} {B C : End F U} {A Y T : End F V} {H : Submodule F V} {a b : F}
  {v : V} {l : List (End F U)} {x y : U}

def Up (A : End F V) (j : U →ₗ[F] V) (v : V) (a : F) (l : List (End F U)) (x : U) :=
  ∃ (T : End F V) (m : List (End F V)), Word A l.length T m ∧ Extends T j l.prod ∧
    T v = j x + a^l.length • v ∧ ∀ b (f : Dual F V), (∀ X ∈ m, Left f b X) →
      ∀ Y ∈ l, Left (f.comp j) b Y

variable [FiniteDimensional F V] [FiniteDimensional F U]

theorem Slot.conj_ext (hj : Slot j) (hv : v ∉ range j) (hs : Extends A j C)
    (he : IsConj C B) :
    ∃ X ∈ cl A, Extends X j B := by
  obtain ⟨e,hi⟩ := he
  obtain ⟨g,hg⟩ := hj.coords hv
  let P := LinearEquiv.ofInjectiveEndo (e : End F U) (inj_unit e.isUnit)
  let p := (g.symm.trans (P.prodCongr (LinearEquiv.refl F F))).trans g
  let X := p.toLinearMap * A * p.symm.toLinearMap
  have hh : ∀ x, X (p x) = p (A x) := by simp [X]
  have he' : ∀ x, p (j x) = j (P x) := by
    intro x
    have heq : ∀ x, g (x,0) = j x := by simp [hg]
    simp [p,← heq]
  refine ⟨X,similar (E := p.toLinearMap) p.injective (fun z => (hh z).symm),?_⟩
  intro x
  obtain ⟨z,rfl⟩ := P.surjective x
  have hcz : B (P z) = P (C z) := congrArg (fun g : End F U => g z) (Eq.symm hi)
  rw [← he',hh,hs,he',hcz]

omit [FiniteDimensional F U] in
theorem move_last (_hj : Slot j) (hv : v ∉ range j) (he : Extends Y j B)
    (hy : Y v = j y + a • v) (z : U) :
    ∃ D ∈ cl Y, Extends D j B ∧ D v = j (y + (B z - a • z)) + a • v := by
  obtain ⟨f,hf,hk⟩ := sep hv
  let P := transvection f (j z)
  have hz : f (j z) = 0 := hk (mem_range_self j z)
  have hi : Function.Injective P := (LinearEquiv.transvection hz).injective
  have hp : ∀ x, P (j x) = j x := by
    intro x; simp [P,transvection.apply,show f (j x) = 0 from hk (mem_range_self j x)]
  have hpv : P v = v + j z := by simp [P,transvection.apply,hf]
  refine ⟨back P * Y * P, similar (E := back P) (back_inj hi) (by intro t; simp [apply_back hi]),?_,?_⟩
  · intro x
    apply hi
    rw [End.mul_apply,End.mul_apply,apply_back hi,hp,he,hp]
  · apply hi
    rw [End.mul_apply,End.mul_apply,apply_back hi,hpv,map_add,hy,he,map_add P,hp,map_smul P,hpv,
      map_add j,map_sub,map_smul j,smul_add]
    abel

omit [FiniteDimensional F V] [FiniteDimensional F U] in
theorem Up.cons (h : Up A j v a l x) (hY : IsConj A Y) (he : Extends Y j B)
    (hy : Y v = j y + a • v) : Up A j v a (B::l) (B x + a ^ l.length • y) := by
  obtain ⟨T,m,hw,hT,ht,hh⟩ := h
  refine ⟨Y*T,[Y]++m,?_,?_,?_,?_⟩
  · rw [List.length_cons,Nat.add_comm]; exact (Word.single hY).append hw
  · intro z; rw [List.prod_cons,End.mul_apply,hT,he,End.mul_apply]
  · rw [End.mul_apply,ht,map_add,map_smul,he,hy,smul_add,map_add,map_smul,smul_smul,
      List.length_cons,pow_succ,add_assoc]
  intro b f hf X hx
  rcases List.mem_cons.mp hx with rfl|hx
  · intro z
    rw [comp_apply,← he,hf Y (by simp) _]; rfl
  · exact hh b f (fun X hX => hf X (by simp [hX])) _ hx

theorem lift_family (hj : Slot j) (hv : v ∉ range j) (hs : Extends A j C)
    (hi : Function.Injective A) (hd : det A = det C * a) (ha : a ≠ 0)
    (hl : ∀ B ∈ l, IsConj C B) :
    ∃ (x : U) (W : Submodule F U), (∀ z ∈ W, Up A j v a l (x+z)) ∧
      ∀ f : Dual F U, W ≤ ker f → ∀ B ∈ l, Left f a B := by
  induction l with
  | nil =>
    refine ⟨0,⊥,?_,by simp⟩
    intro z hz
    rw [mem_bot] at hz
    exact ⟨1,[],by simp [Word],by simp [Extends],by simp [hz],by simp⟩
  | cons B l ih =>
    obtain ⟨x,W,hlift,hW⟩ := ih (fun D hD => hl D (by simp [hD]))
    have hB := hl B (by simp)
    obtain ⟨Y,hY,he⟩ := hj.conj_ext hv hs hB
    obtain ⟨y,hy⟩ := he.last hj (he.inj hj.1 (inj_sim hY hi)) (by
      rw [← det_sim hY,← det_sim hB,hd]) hv
    refine ⟨B x + a ^ l.length • y, W.map B ⊔ range (B - a • (1 : End F U)),?_,?_⟩
    · intro z hz
      obtain ⟨_,⟨w,hw,rfl⟩,u,hu,rfl⟩ := mem_sup.mp hz
      have h0 := pow_ne_zero l.length ha
      obtain ⟨r,hr⟩ := (range (B - a • (1 : End F U))).smul_mem (a^l.length)⁻¹ hu
      change B r - a • r = _ at hr
      obtain ⟨D,hD,hed,hdv⟩ := move_last hj hv he hy r
      convert (hlift w hw).cons (IsConj.trans hY hD) hed hdv using 1
      rw [hr,map_add,smul_add,smul_inv_smul₀ h0]; abel
    · intro f hf
      have hfb : Left f a B := by
        intro z
        have h0 : f ((B - a • (1 : End F U)) z) = 0 := hf (mem_sup_right (mem_range_self _ z))
        simpa [sub_eq_zero] using h0
      have hfw : W ≤ ker f := by
        intro w hw
        have h0 : f (B w) = 0 := hf (mem_sup_left (mem_map_of_mem hw))
        exact (mul_eq_zero.mp ((hfb w).symm.trans h0)).resolve_left ha
      intro Z hZ
      rcases List.mem_cons.mp hZ with rfl|hz
      · exact hfb
      exact hW f hfw Z hz

theorem lift_all (hj : Slot j) (hs : Extends A j C) (hi : Function.Injective A)
    (hd : det A = det C * a) (ha : a ≠ 0) (he : Extends T j B) (hb : Function.Injective B)
    {n : ℕ} (hdet : det T = det B * a ^ n) (hB : Strong C n B) :
    ∃ m, Word A n T m ∧ ∀ b (f : Dual F V), (∀ X ∈ m, Left f b X) → ∀ x, f (j x) = 0 := by
  obtain ⟨v,_,hv⟩ := hj.2.out
  obtain ⟨y,hy⟩ := he.last hj hb hdet hv
  obtain ⟨l,⟨rfl,h1,rfl⟩,hkill⟩ := hB
  obtain ⟨x,W,hup,hW⟩ := lift_family hj hv hs hi hd ha h1
  have htop : W = ⊤ := by
    by_contra h
    obtain ⟨z,_,hz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
    obtain ⟨g,hg0,hg⟩ := sep hz
    have hh := hkill a g (hW g hg)
    simp [hh] at hg0
  obtain ⟨D,m,hm,hed,hvD,he'⟩ := hup (y-x) (by rw [htop]; trivial)
  rw [add_sub_cancel] at hvD
  have hdt : D = T := by
    ext z
    have h0 : ∀ w ∈ range j, D w = T w := by rintro _ ⟨u,rfl⟩; rw [he,hed]
    apply commute_span h0 (hvD.trans hy.symm)
    rw [hj.2.add mem_top hv]; trivial
  subst D
  refine ⟨m,hm,?_⟩
  intro b f hf x
  exact congrArg (fun z : Dual F U => z x) (hkill b _ (he' b f hf))

theorem eigen_step {n : ℕ} (hn : 2 < finrank F V) (hnd : n + 1 = finrank F V)
    (hi : Function.Injective A) (ha : NS A) (hj : Slot j) (he : Extends A j C)
    (hd : det A = det C * a) (ha0 : a ≠ 0) (hc : Covers C n) : Covers A (n+1) := by
  intro T ht hit htd
  obtain ⟨R,hr,X,H,B,hxr,hh,hns,hx,hb,hxd⟩ :=
    factor_hyp hn ha hi ht hit (pow_ne_zero n ha0)
  have hri := inj_sim hr hi
  have hxi : Function.Injective X := by
    apply inj_unit; apply unit_det
    intro e; apply det_ne hit; rw [← hxr,detmul,e,zero_mul]
  have hbi := hx.inj H.subtype_injective hxi
  have hbdet : det B = det C ^ n := by
    rw [← hxr,detmul,← det_sim hr,pow_succ] at htd
    have h1 := mul_right_cancel₀ (det_ne hi) htd
    rw [hxd,hd,mul_pow] at h1
    exact mul_right_cancel₀ (pow_ne_zero n ha0) h1
  have hdim : finrank F U = finrank F H := by have := hj.dim; have := (slot_sub hh).dim; omega
  let e := LinearEquiv.ofFinrankEq (R := F) U H hdim
  let p := H.subtype.comp e.toLinearMap
  let D := e.symm.toLinearMap.comp (B.comp e.toLinearMap)
  have hp : range p = H := by rw [range_comp,range_eq_top.mpr e.surjective,Submodule.map_top,range_subtype]
  have hp' : Slot p := ⟨H.subtype_injective.comp e.injective,by rwa [hp]⟩
  have hd' : ∀ x, B (e x) = e (D x) := by simp [D]
  have hde := det_inter e hd'
  have hD : Extends X p D := fun x => (hx (e x)).trans (congrArg Subtype.val (hd' x))
  have hdi := hD.inj hp'.1 hxi
  have hdn : NS D := by
    intro b hg
    apply hb b
    ext x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [hd',hg,LinearMap.smul_apply,End.one_apply,map_smul]; rfl
  have hcov := hc D hdn hdi (hde.symm.trans hbdet)
  have hshift : ∃ Y ∈ cl A, Extends Y p C := by
    let u := LinearEquiv.ofInjective j hj.1
    let w := LinearEquiv.ofInjective p hp'.1
    obtain ⟨g,hg⟩ := exists_linearEquiv_restrict_eq (u.symm.trans w)
    have hhg : ∀ x, g (j x) = p x := by
      intro x
      have hh' := hg (u x)
      rw [LinearEquiv.trans_apply,u.symm_apply_apply] at hh'
      exact hh'.symm
    let Y := g.toLinearMap * A * g.symm.toLinearMap
    have hgy : ∀ x, Y (g x) = g (A x) := by simp [Y]
    exact ⟨Y,similar (E := g.toLinearMap) g.injective (fun x => (hgy x).symm),
      fun x => by rw [← hhg,hgy,he,hhg]⟩
  obtain ⟨Y,hY,hYC⟩ := hshift
  have hdetY := (det_sim hY).symm.trans hd
  obtain ⟨m,hm,h0⟩ := lift_all hp' hYC (inj_sim hY hi) hdetY ha0 hD hdi
    (by rwa [← hde]) hcov
  have hw : Word A n X m := ⟨hm.1,fun W hW => IsConj.trans hY (hm.2.1 W hW), hm.2.2⟩
  rw [← hxr]
  refine ⟨_,hw.append (Word.single hr),?_⟩
  intro b f hf
  by_contra hne
  have hle : H ≤ ker f := by
    rw [← hp]
    rintro _ ⟨x,rfl⟩
    exact h0 b f (fun X hX => hf X (List.mem_append_left _ hX)) x
  apply hns
  rw [vanish_hyper hh hle hne]
  exact (hf R (by simp)).stable
