module
public import Pivot
@[expose] public section
noncomputable section

/-
Detection of relations by matrices over a finite field of characteristic two.
If a word maps to the identity, its pivot must end where it began. The pivot
entry detects the diagonal correction and the rest of the pivot column detects
the column factor. After peeling, the pivot row detects the row factor as well.
Thus reduce deletes a position, and faithful follows by finite induction.
-/
namespace K745.ST
open Matrix
variable {G J F : Type} [Group G] [Field F] [CharP F 2] (r : ST J F G) {i j k l : J}
variable [Fintype J] [DecidableEq J] {S : Set J} (M : G →* Matrix J J F)
  (E : ∀ {a b}, a ≠ b → ∀ v, M (r.x a b v) = 1 + single a b v)
include E
omit [CharP F 2] in
theorem mx (ij : i ≠ j) (v : F) (g : G) (k l : J) :
    M (r.x i j v*g) k l = M g k l + if k = i then v*M g j l else 0 := by
  rw [map_mul,E ij]; split
  · subst k; exact transvection_mul_apply_same i j l v (M g)
  · rw [add_zero]; exact transvection_mul_apply_of_ne i j k l (by assumption) v (M g)

theorem mw (ij : i ≠ j) (u : Fˣ) (g : G) (k l : J) :
    M (r.w i j u*g) k l = if k = i then ↑u*M g j l else
      if k = j then ↑u⁻¹*M g i l else M g k l := by
  rw [w,mul_assoc,mul_assoc,r.mx M E ij,r.mx M E ij.symm,r.mx M E ij,
    r.mx M E ij,r.mx M E ij.symm,r.mx M E ij,r.mx M E ij]
  simp only [Ne.symm ij, ↓reduceIte,add_zero,mul_add,← mul_assoc,Units.inv_mul,
    Units.mul_inv,one_mul]
  by_cases a : k = i
  · subst k; simp [ij,CharTwo.add_self_eq_zero, add_comm,add_left_comm]; rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  by_cases b : k = j
  · subst k; simp [ij.symm,add_comm]; rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  simp [a,b]

omit [CharP F 2] in
theorem fixed {p : J → J → Prop} (h : ∀ a b, a ≠ b → p a b → i ≠ a)
    {g : G} (hg : g ∈ r.span p) (d : G) (l : J) : M (g*d) i l = M d i l := by
  refine r.ind (P := fun g => M (g*d) i l = M d i l) hg (by simp) ?_
  intro a b ab hp v f hf; rw [mul_assoc,r.mx M E ab,ite_eq_right (h a b ab hp),add_zero,hf]

omit [CharP F 2] in
theorem cf {g : G} (hg : g ∈ r.col S i) (hi : j ∉ S ∨ j = i) (l : J) :
    M g j l = (1 : Matrix J J F) j l := by
  have h := r.fixed M E (i := j) (fun a b ab ⟨ha,hb⟩ h => by grind) hg 1 l
  rwa [mul_one,map_one] at h

omit [CharP F 2] in
theorem visible {g : G} (hg : g ∈ r.col S i) (h : ∀ j, M g j i = (1 : Matrix J J F) j i)
    (hs : S.Finite) : g = 1 := by
  induction S,hs using Set.Finite.induction_on generalizing g with
  | empty =>
    refine r.ind (P := fun g => g = 1) hg rfl ?_
    rintro a b ab ⟨ha,_⟩; exact False.elim ha
  | @insert a s ha _ ih =>
    by_cases ai : a = i
    · subst a; exact ih (r.mono (fun x ⟨y,z⟩ => ⟨by grind,z⟩) hg) h
    obtain ⟨v,d,rfl,hd⟩ := r.colsplit ai hg
    have e := h a
    rw [r.mx M E ai, r.cf M E hd (.inl (by simp)),r.cf M E hd (.inr rfl),
      one_apply_ne ai, one_apply_eq,ite_eq_left rfl,mul_one,zero_add] at e
    rw [e,r.zero ai,one_mul] at h ⊢
    exact ih (r.mono (fun _ ⟨y,z⟩ => ⟨by grind,z⟩) hd) h

omit [CharP F 2] in
theorem rf {g : G} (hg : g ∈ r.row S i) (hi : j ∉ S ∨ i = j) (l : J) :
    M g l j = (1 : Matrix J J F) l j := by
  refine r.ind (P := fun g => ∀ k, M g k j = (1 : Matrix J J F) k j) hg (by simp) ?_ l
  rintro a b ab ⟨rfl,hb⟩ v f hf k
  rw [r.mx M E ab,hf,hf,one_apply_ne (show b ≠ j by grind),mul_zero,ite_self,add_zero]

omit [CharP F 2] in
theorem visible' {g : G} (hg : g ∈ r.row S i) (h : ∀ j, M g i j = (1 : Matrix J J F) i j)
    (hs : S.Finite) : g = 1 := by
  induction S,hs using Set.Finite.induction_on generalizing g with
  | empty =>
    refine r.ind (P := fun g => g = 1) hg rfl ?_
    rintro a b ab ⟨_,ha⟩; exact False.elim ha
  | @insert a s ha _ ih =>
    by_cases ai : i = a
    · subst a; exact ih (r.mono (fun x ⟨y,z⟩ => ⟨y,by grind⟩) hg) h
    obtain ⟨v,d,rfl,hd⟩ := r.rowsplit ai hg
    have e := h a
    rw [r.mx M E ai,r.rf M E hd (.inl (by simp)),r.rf M E hd (.inl (by simp)),
      one_apply_ne ai,one_apply_eq,ite_eq_left rfl,mul_one,zero_add] at e
    rw [e,r.zero ai,one_mul] at h ⊢
    exact ih (r.mono (fun _ ⟨y,z⟩ => ⟨y,by grind⟩) hd) h

omit [CharP F 2] in
theorem bf {g : G} (hg : g ∈ r.base S i) (d : G) (u : F) (hu : ∀ k, M d k i = if k = i then u else 0) :
    ∀ k, M (g*d) k i = if k = i then u else 0 := by
  refine r.ind (P := fun g => ∀ k, M (g*d) k i = if k = i then u else 0) hg (by rwa [one_mul]) ?_
  rintro a b ab ⟨_,_,bi⟩ v f hf k
  rw [mul_assoc,r.mx M E ab,hf,hf b,ite_eq_right bi,mul_zero,ite_self,add_zero]

theorem scaleD (ij : i ≠ j) (u : Fˣ) (k : J) :
    M (r.diag i j u) k i = if k = i then ↑u else 0 := by
  rw [← mul_one (r.diag _ _ _),diag,mul_assoc,r.mw M E ij,r.mw M E ij,r.mw M E ij,r.mw M E ij]
  simp [ij.symm,one_apply]; split_ifs <;> simp_all only [ne_eq]

theorem walkvec {g : G} (hg : r.Walk S i k g) : M g k i ≠ 0 ∧ ∀ j, j ≠ k → M g j i = 0 := by
  induction hg with
  | start => simp [one_apply]
  | @shear k a b g ab _ _ bk v _ ih =>
    simp only [r.mx M E ab,ih.2 b bk,mul_zero,ite_self,add_zero]; exact ih
  | @turn k b g kb _ v _ ih =>
    constructor
    · rw [r.mw M E kb,ite_eq_right kb.symm,ite_eq_left rfl]; exact mul_ne_zero (Units.ne_zero _) ih.1
    intro j jb
    rw [r.mw M E kb,ite_eq_right jb,ih.2 b kb.symm,mul_zero]
    split
    · rfl
    exact ih.2 j (by assumption)

theorem reduce [Finite F] (sp : Third J) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    {g : G} (hg : g ∈ r.full S) (h : M g = 1) : g ∈ r.full (S \ {i}) := by
  obtain ⟨k,hk,c,hc,d,hd,rfl⟩ := r.normalform hi hg
  have ki : k = i := by
    have a := r.fixed M E (i := k) (fun _ _ ab ⟨_,e⟩ => by grind) hc d i
    rw [h, one_apply] at a
    by_contra ne
    exact (r.walkvec M E hd).1 (by rwa [ite_eq_right ne,eq_comm] at a)
  subst k
  obtain ⟨_,(_|⟨ne,_⟩)⟩ := r.walkgood sp ij hi hj hd
  case inr => exact (ne rfl).elim
  rename_i H
  obtain ⟨_,b,hb,u,rfl⟩ := H
  have he := r.bf M E hb _ _ (r.scaleD M E ij u)
  have eu : u = 1 := by
    have a := r.fixed M E (i := i) (fun _ _ ab ⟨_,e⟩ => by grind) hc (b*r.diag i j u) i
    rw [h, one_apply_eq, he,ite_eq_left rfl] at a
    exact Units.ext a.symm
  subst u; rw [r.diag_one ij,mul_one] at h he
  have ec : c = 1 := by
    apply r.visible M E hc _ (Set.toFinite _)
    intro l
    have a := congrArg (fun m : Matrix J J F => m l i) h
    rw [map_mul] at a
    simpa [Matrix.mul_apply,he] using a
  rw [ec,one_mul] at h ⊢
  obtain ⟨a,ha,y,hy,rfl⟩ := r.peel hb
  have ey : y = 1 := by
    apply r.visible' M E hy _ (Set.toFinite _)
    intro l
    have e := r.fixed M E (i := i) (fun _ _ _ h => Ne.symm h.1.2) ha y l
    rw [h] at e; exact e.symm
  rwa [ey,mul_one,r.diag_one ij,mul_one]

theorem faithful [Finite F] (sp : Third J) {g : G} (hg : g ∈ r.full S) (h : M g = 1) : g = 1 := by
  have hs := Set.toFinite S
  induction S,hs using Set.Finite.induction_on with
  | empty =>
    refine r.ind (P := fun g => g = 1) hg rfl ?_
    rintro a b ab ⟨ha,_⟩; exact False.elim ha
  | @insert a s ha _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b,hb⟩ := hs
      have m := r.reduce M E sp (Set.mem_insert a s) (Set.mem_insert_of_mem a hb)
        (show a ≠ b by grind) hg h
      exact ih (r.mono (fun _ ⟨x,y⟩ => ⟨by grind,by grind⟩) m)
    refine r.ind (P := fun g => g = 1) hg rfl ?_
    rintro x y xy ⟨hx,hy⟩; rw [Set.not_nonempty_iff_eq_empty.mp hs] at hx hy; grind
