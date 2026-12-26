module
public import Select
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  {U : Type w} [AddCommGroup U] [Module F U]
variable {A B C T : End F V} {n k : ℕ} {a : F}

def Left (f : Dual F V) (a : F) (T : End F V) : Prop := ∀ x, f (T x) = a * f x

def Word (A : End F V) (n : ℕ) (T : End F V) (l : List (End F V)) : Prop :=
  l.length = n ∧ (∀ X ∈ l, IsConj A X) ∧ l.prod = T

def Strong (A : End F V) (n : ℕ) (T : End F V) : Prop := ∃ l, Word A n T l ∧
  ∀ (a : F) (f : Dual F V), (∀ X ∈ l, Left f a X) → f = 0

variable {l m : List (End F V)} {f : Dual F V}

theorem Word.single (h : IsConj A B) : Word A 1 B [B] := by simp [Word,h]

theorem Word.append (h : Word A n B l) (h' : Word A k C m) : Word A (n+k) (B*C) (l++m) := by
  refine ⟨by simp [h.1,h'.1],?_,by rw [List.prod_append,h.2.2,h'.2.2]⟩
  intro X hx
  exact (List.mem_append.mp hx).elim (h.2.1 X) (h'.2.1 X)

theorem Word.mem (h : Word A n T l) : T ∈ cl A ^ n := by
  obtain ⟨rfl,h,rfl⟩ := h
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Set.mul_mem_mul (show x ∈ cl A from h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem word_of_mem (h : T ∈ cl A ^ n) : ∃ l, Word A n T l := by
  induction n generalizing T with
  | zero => exact ⟨[],by simp_all [Word]⟩
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨X,hX,Y,hY,rfl⟩ := Set.mem_mul.mp h
    obtain ⟨l,hl⟩ := ih hX
    exact ⟨_,hl.append (Word.single hY)⟩

theorem Strong.mem (h : Strong A n T) : T ∈ cl A ^ n := by
  obtain ⟨_,hl,_⟩ := h; exact hl.mem

theorem Left.mul (h : Left f a A) {b : F} (h' : Left f b B) : Left f (a*b) (A*B) := by
  intro x; rw [End.mul_apply,h _,h' _,mul_assoc]

theorem Word.left (h : Word A n T l) (he : ∀ X ∈ l, Left f a X) : Left f (a^n) T := by
  obtain ⟨rfl,hall,rfl⟩ := h
  clear hall
  induction l with
  | nil => intro x; simp
  | cons x l ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact (he x (by simp)).mul (ih (fun y hy => he y (by simp [hy])))

theorem Strong.more (h : Strong A n B) (hc : IsConj A C) : Strong A (n+1) (B*C) := by
  obtain ⟨l,hl,hh⟩ := h
  exact ⟨_,hl.append (Word.single hc),fun a f hf => hh a f (fun X hX => hf X (by simp [hX]))⟩

theorem strong_expand (h : Strong B n T) (hb : B ∈ cl A ^ k) : Strong A (k*n) T := by
  have aux : ∀ l : List (End F V), (∀ X ∈ l, IsConj B X) →
      ∃ m, Word A (k*l.length) l.prod m ∧
        ∀ a (f : Dual F V), (∀ X ∈ m, Left f a X) → ∀ X ∈ l, Left f (a^k) X := by
    intro l hl
    induction l with
    | nil => exact ⟨[],by simp [Word]⟩
    | cons x l ih =>
      obtain ⟨m,hm,hi⟩ := ih (fun X hX => hl X (by simp [hX]))
      obtain ⟨r,hr⟩ := word_of_mem (conj_prod hb (hl x (by simp)))
      rw [List.length_cons,mul_add,mul_one,add_comm,List.prod_cons]
      refine ⟨_,hr.append hm,?_⟩
      intro a f he X hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hr.left (fun Y hy => he Y (by simp [hy]))
      · exact hi a f (fun Y hy => he Y (by simp [hy])) X hx
  obtain ⟨l,⟨rfl,hl,rfl⟩,he⟩ := h
  obtain ⟨m,hm,hi⟩ := aux l hl
  exact ⟨m,hm,fun a f hf => he _ f (hi a f hf)⟩

variable [FiniteDimensional F V]

theorem Word.det_eq (h : Word A n T l) : det T = det A ^ n := by
  obtain ⟨rfl,h,rfl⟩ := h
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ',detmul,← det_sim (h x (by simp)),
      ih (fun y hy => h y (by simp [hy]))]

theorem Left.zero (he : Left f a A) (ha : Avoids A a) : f = 0 := by
  ext x
  obtain ⟨z,rfl⟩ := (injective_iff_surjective.mp ha) x
  simp [he z]

omit [FiniteDimensional F V] in
theorem Left.stable (he : Left f a A) : Stable A (ker f) := by
  intro x hx; simp [he x,show f x = 0 from hx]

theorem triple_cover (ha : Reg A) (hn : 2 < finrank F V) (ht : NS T) (hi : Function.Injective T)
    (hd : det T = det A ^ 3) : Strong A 3 T := by
  obtain ⟨ha',H,hh,_⟩ := (show Reg A from ha)
  have dim := (slot_sub hh).dim
  have hd0 := det_ne ha'
  let S := (fun b : F => b*b) '' {b | ¬Avoids A b} ∪ {1}
  have hs : S.Finite := ((finite_bad A).image _).union (Set.finite_singleton _)
  have hz : (0 : F) ∉ S := by
    rintro (⟨b,hb,he⟩|h1)
    · have h0 : b = 0 := by simpa using he
      exact hb (by simpa [h0,Avoids])
    · exact zero_ne_one h1
  obtain ⟨C,hc,hdet,hav⟩ := select_reg (V := H) (by omega) (det A * det A) (mul_ne_zero hd0 hd0) S hs hz
  have hia := reg_inv ha (back_right ha')
  obtain ⟨D,hD,j,hj,hns,hx⟩ := fit_product hia.1 ((reg_ns ha (by omega)).back_ns ha') ha hc dim
  have hsx : Extends (A*D) j C := by
    intro x; rw [End.mul_apply,hx,← End.mul_apply,back_right ha']; rfl
  have hdetX : det (A*D) = det C * 1 := by rw [hdet,mul_one,detmul,← det_sim hD]
  have hprod := split_cover hj hsx hdetX hc (hav 1 (Or.inr rfl)) ha ht hi
    (by rw [hd,hdetX,hdet,mul_one]; ring)
  obtain ⟨Y,hy,Z,hZ,rfl⟩ := Set.mem_mul.mp hprod
  obtain ⟨e,he⟩ := (show IsConj (A*D) Y from hy)
  let E : End F V := e
  let P := E * A * (↑e⁻¹ : End F V)
  let Q := E * D * (↑e⁻¹ : End F V)
  have hP : IsConj A P := ⟨e,by simp [SemiconjBy,P,E,mul_assoc]⟩
  have hQ : IsConj A Q := IsConj.trans hD ⟨e,by simp [SemiconjBy,Q,E,mul_assoc]⟩
  have hPQ : P * Q = Y := by
    apply e.isUnit.mul_right_cancel
    simpa [P,Q,E,mul_assoc] using (show (e : End F V) * (A*D) = Y * e from he)
  have hl := (Word.single hP).append (Word.single hQ)
  rw [hPQ] at hl
  refine ⟨_,hl.append (Word.single hZ),?_⟩
  intro b f hf
  have hY := hl.left (a := b) (f := f) (fun X hX => hf X (List.mem_append_left _ hX))
  let g := f.comp (e : End F V)
  have hg : Left g (b*b) (A*D) := by
    intro x
    change f (((e : End F V) * (A*D)) x) = _
    rw [show (e : End F V) * (A*D) = Y * e from he,End.mul_apply,hY _,pow_two]; rfl
  have hgA : Left g b A := by
    intro x
    change f (((e : End F V)*A) x) = _
    have heA : (e : End F V)*A = P * ↑e := by simp [P,E,mul_assoc]
    rw [heA,End.mul_apply,hf P (by simp) _]; rfl
  have hg0 : g = 0 := by
    by_cases he0 : Avoids A b
    · exact hgA.zero he0
    have hvan := hsx.dual_zero (hav _ (Or.inl ⟨b,he0,rfl⟩)) hg
    by_contra hg0
    apply hns
    rw [vanish_hyper hj.2 (show range j ≤ ker g by rintro _ ⟨z,rfl⟩; exact hvan z) hg0]
    have hs0 := eq_of_le_of_finrank_eq (stable_iff.mp hgA.stable) (dim_map ha' _)
    intro x hx
    obtain ⟨w,hw,rfl⟩ := (show x ∈ (ker g).map A by rwa [hs0])
    rw [← End.mul_apply,back_left ha']; exact hw
  ext x
  obtain ⟨y,rfl⟩ := injective_iff_surjective.mp (inj_unit e.isUnit) x
  exact congrArg (fun z : Dual F V => z y) hg0
