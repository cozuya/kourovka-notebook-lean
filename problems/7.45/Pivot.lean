module
public import Roots
@[expose] public section
noncomputable section

/-
Single-column elimination in a group satisfying the root relations.

The parameter S restricts the positions allowed in the word. A Walk transports
the pivot line i to the pivot line k. A shear may be used if its source is not
the current pivot, and a scaled swap may change the pivot. In normalform the
remaining left factor only adds multiples of the pivot row to other rows.
The key case changes the pivot when there is a nonzero coefficient to pivot on.

For a walk returning to i, walkgood leaves a word not using column i and one
diagonal correction. The latter is always put on the same pair i,j. Finally
peel separates off row i, leaving a word on a smaller set of indices.
-/
namespace K745.ST
open MulAut
variable {G J F : Type} [Group G] [Field F] [CharP F 2] (r : ST J F G) {i j k l : J}

inductive Walk (S : Set J) (i : J) : J → G → Prop
  | start : Walk S i i 1
  | shear {k a b g} (ab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (bk : b ≠ k) (v : F)
      (prev : Walk S i k g) : Walk S i k (r.x a b v * g)
  | turn {k b g} (kb : k ≠ b) (hb : b ∈ S) (v : Fˣ) (prev : Walk S i k g) :
      Walk S i b (r.w k b v * g)

variable {S : Set J}

def col (S : Set J) (k : J) := r.span fun a b => a ∈ S ∧ b = k

def base (S : Set J) (i : J) := r.span fun a b => a ∈ S ∧ b ∈ S ∧ b ≠ i

def full (S : Set J) := r.span fun a b => a ∈ S ∧ b ∈ S

omit [CharP F 2] in
theorem colsplit (bk : j ≠ k) {c : G} (hc : c ∈ r.col S k) :
    ∃ v d, c = r.x j k v * d ∧ d ∈ r.col (S \ {j}) k := by
  refine r.ind (P := fun c => ∃ v d, c = r.x j k v * d ∧ d ∈ r.col (S \ {j}) k) hc ?_ ?_
  · exact ⟨0,1,by rw [r.zero bk,one_mul],Subgroup.one_mem _⟩
  rintro a b ab ⟨ha,rfl⟩ u _ ⟨v,d,rfl,hd⟩
  by_cases h : a = j
  · subst a; exact ⟨u+v,d, by rw [r.add bk,mul_assoc],hd⟩
  exact ⟨v,_,by rw [← mul_assoc,(r.cm ab bk bk.symm ab u v).eq,mul_assoc],
    (r.col _ _).mul_mem (r.inc ab ⟨⟨ha,h⟩,rfl⟩ u) hd⟩

theorem normalform (hi : i ∈ S) {g : G} (hg : g ∈ r.full S) :
    ∃ k ∈ S, ∃ c ∈ r.col S k, ∃ h, r.Walk S i k h ∧ g = c * h := by
  refine r.ind (P := fun g => ∃ k ∈ S, ∃ c ∈ r.col S k, ∃ h, r.Walk S i k h ∧ g = c * h) hg ?_ ?_
  · exact ⟨i,hi,1,Subgroup.one_mem _,1,.start,(one_mul _).symm⟩
  rintro a b ab ⟨ha,hb⟩ v _ ⟨k,hk,c,hc,h,hh,rfl⟩
  by_cases bk : b = k
  · subst b; exact ⟨k,hk,_,(r.col _ _).mul_mem (r.inc ab ⟨ha,rfl⟩ v) hc,h,hh,(mul_assoc ..).symm⟩
  by_cases ak : a = k
  · subst a
    obtain ⟨u,d,rfl,hd⟩ := r.colsplit bk hc
    have cm : Commute (r.x b k u) d := by
      apply cm_cl _ hd
      rintro _ ⟨p,q,pq,⟨hp,rfl⟩,e,rfl⟩
      exact r.cm bk pq pq.symm bk _ _
    rw [cm.eq]
    have wrap (e : F) : ∃ f ∈ r.col (S \ {k}) b,
        r.x k b e * d = f * d * r.x k b e := by
      refine r.ind (P := fun d => ∃ f ∈ r.col (S \ {k}) b, r.x k b e * d = f * d * r.x k b e) hd ?_ ?_
      · exact ⟨1,Subgroup.one_mem _,by simp⟩
      rintro p q pq ⟨hp,rfl⟩ t g ⟨f,hf,ef⟩
      have pb : p ≠ b := hp.2
      refine ⟨_,(r.col _ _).mul_mem (r.inc pb ⟨⟨hp.1,pq⟩,rfl⟩ (t*e)) hf,?_⟩
      have eq := r.act' pq ab pb t e
      rw [conj_apply,mul_inv_eq_iff_eq_mul] at eq
      rw [← mul_assoc,eq,mul_assoc _ (r.x q b e),ef]
      simp only [mul_assoc]
      have ec : Commute (r.x p q t) f := by
        apply cm_cl _ hf
        rintro _ ⟨l,m,lm,⟨hl,rfl⟩,a,rfl⟩
        exact r.cm pq lm (Ne.symm hl.2) pb _ _
      rw [← mul_assoc (r.x p q t), ec.eq,mul_assoc]
    by_cases hu : u = 0
    · subst u
      obtain ⟨f,hf,ef⟩ := wrap v
      have dcm : Commute f d := by
        apply cm_cl _ hd
        rintro _ ⟨p,q,pq,⟨hp,rfl⟩,e,rfl⟩
        apply Commute.symm; apply cm_cl _ hf
        rintro _ ⟨l,m,lm,⟨hl,rfl⟩,a,rfl⟩
        exact r.cm pq lm (Ne.symm hl.2) hp.2 _ _
      have fh : r.Walk S i k (f*(r.x k b v*h)) := by
        refine r.ind (P := fun f => r.Walk S i k (f*(r.x k b v*h))) hf ?_ ?_
        · exact (by rw [one_mul]; exact .shear ab hk hb bk v hh)
        rintro p q pq ⟨hp,rfl⟩ e g ih
        rw [mul_assoc]; exact .shear pq hp.1 hb bk e ih
      exact ⟨k,hk,d,r.mono (fun _ h => ⟨h.1.1,h.2⟩) hd,_,fh,
        by rw [r.zero bk,mul_one, ← mul_assoc,ef,dcm.eq,mul_assoc,mul_assoc]⟩
    let z : Fˣ := (Units.mk0 u hu)⁻¹
    have he : r.x b k u = r.x k b z * (r.w k b z * r.x k b z) := by
      rw [w, mul_assoc _ (r.x k b ↑z), ← r.add ab,CharTwo.add_self_eq_zero,r.zero ab,
        mul_one,← mul_assoc,← r.add ab,CharTwo.add_self_eq_zero,r.zero ab,one_mul]
      simp [z]
    have dh : r.Walk S i b (d*(r.w k b z*(r.x k b z*h))) := by
      refine r.ind (P := fun d => r.Walk S i b (d*(r.w k b z*(r.x k b z*h)))) hd ?_ ?_
      · exact (by rw [one_mul]; exact .turn ab hb z (.shear ab hk hb bk ↑z hh))
      rintro p q pq ⟨hp,rfl⟩ e g ih
      rw [mul_assoc]; exact .shear pq hp.1 hk ab e ih
    have sub : r.col (S \ {k}) b ≤ r.col S b := r.mono (fun _ h => ⟨h.1.1,h.2⟩)
    have ez : d * r.x k b z = r.x k b z * (r.x k b z * d * r.x k b z) := by
      rw [← mul_assoc,← mul_assoc,← r.add ab,CharTwo.add_self_eq_zero,r.zero ab,one_mul]
    obtain ⟨l,hl,el⟩ := wrap ↑z
    rw [el,mul_assoc (l*d),← r.add ab,CharTwo.add_self_eq_zero,r.zero ab,mul_one] at ez
    exact ⟨b,hb,_,(r.col _ _).mul_mem (r.inc ab ⟨hk,rfl⟩ v)
       ((r.col _ _).mul_mem (r.inc ab ⟨hk,rfl⟩ ↑z) (sub hl)),_,dh,by
         rw [he,← mul_assoc d,ez]; simp only [mul_assoc]⟩
  have H : conj (r.x a b v) c ∈ r.col S k := by
    apply r.go _ hc
    rintro p q pq ⟨hp,rfl⟩ u
    by_cases bp : b = p
    · subst p; rw [r.act ab pq ak]; exact (r.col _ _).mul_mem (r.inc ak ⟨ha,rfl⟩ _)
        (r.inc pq ⟨hp,rfl⟩ u)
    rw [cj (r.cm ab pq bp ak _ _)]; exact r.inc pq ⟨hp,rfl⟩ u
  exact ⟨k,hk,_,H,_,.shear ab ha hb bk v hh,by rw [conj_apply]; group⟩

variable [Finite F]

def Good (S : Set J) (i j : J) (g : G) := ∃ b ∈ r.base S i, ∃ u, g = b * r.diag i j u

omit [CharP F 2] [Finite F] in
theorem bgood {a b : G} (ha : a ∈ r.base S i) (hb : r.Good S i j b) : r.Good S i j (a*b) := by
  obtain ⟨x,hx,u,rfl⟩ := hb
  exact ⟨_,(r.base _ _).mul_mem ha hx,u,(mul_assoc ..).symm⟩

omit [CharP F 2] [Finite F] in
theorem wb (jk : j ≠ k) (hj : j ∈ S) (hk : k ∈ S) (ji : j ≠ i) (ki : k ≠ i) (v : Fˣ) :
    r.w j k v ∈ r.base S i :=
  (r.base _ _).mul_mem ((r.base _ _).mul_mem (r.inc jk ⟨hj,hk,ki⟩ _) (r.inc jk.symm ⟨hk,hj,ji⟩ _))
    (r.inc jk ⟨hj,hk,ki⟩ _)

omit [Finite F] in
theorem turnw (jk : j ≠ k) (ij : i ≠ j) (ik : i ≠ k) (u v : Fˣ) :
    r.w j k u * r.w i j v = r.w i k (v*u) * r.w j k u := by
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← conj_apply]
  conv => lhs; arg 2; unfold w
  conv => rhs; unfold w
  rw [map_mul,map_mul,r.iw jk ij.symm ik.symm,r.wi jk ij.symm ik.symm, mul_inv_rev,
    Units.val_mul, Units.val_mul]

theorem dgood (sp : Third J) (ij : i ≠ j) (hj : j ∈ S) {g : G} (hg : r.Good S i j g)
    (ik : i ≠ k) (hk : k ∈ S) (u : Fˣ) : r.Good S i j (r.diag i k u * g) := by
  have h : ∀ y, r.Good S i j y → r.Good S i j (r.diag i j u * y) := by
    rintro _ ⟨a,ha,v,rfl⟩
    have e : conj (r.diag i j u) a ∈ r.base S i := by
      apply r.go _ ha
      intro m n mn hm c
      obtain ⟨b,eb⟩ := r.dact sp ij mn u c
      rw [eb]; exact r.inc mn hm _
    exact ⟨_,e,u*v,by rw [← r.diag_mul sp ij,conj_apply]; group⟩
  by_cases jk : j = k
  · subst k; exact h g hg
  have e : r.w j k 1 * (r.diag i j u * r.w j k 1) = r.diag i k u := by
    simp only [diag,← mul_assoc,r.turnw jk ij ik,mul_one]
    rw [mul_assoc _ (r.w j k 1),r.turnw jk ij ik,one_mul,← mul_assoc,mul_assoc,
      r.wcan jk,mul_one]
  have hw := r.wb jk hj hk ij.symm ik.symm 1
  rw [← e,mul_assoc,mul_assoc]
  exact r.bgood hw (h _ (r.bgood hw hg))

theorem walkgood (sp : Third J) (ij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) {g : G}
    (hg : r.Walk S i k g) : k ∈ S ∧ ((k = i ∧ r.Good S i j g) ∨
      (i ≠ k ∧ ∃ p, r.Good S i j p ∧ g = r.w i k 1 * p)) := by
  have aux {l : J} (il : i ≠ l) (hl : l ∈ S) (v : Fˣ) {p} (hp : r.Good S i j p) :
      ∃ q, r.Good S i j q ∧ r.w i l v * p = r.w i l 1 * q := by
    refine ⟨_,r.dgood sp ij hj hp il hl v⁻¹,?_⟩
    rw [diag,← mul_assoc,← mul_assoc,r.reflect sp il,one_mul,inv_inv,mul_one]
  induction hg with
  | start => exact ⟨hi,.inl ⟨rfl,1,Subgroup.one_mem _,1,by rw [r.diag_one ij,one_mul]⟩⟩
  | @shear k a b g ab ha hb bk v _ ih =>
    obtain ⟨hk,h⟩ := ih; refine ⟨hk,?_⟩
    rcases h with ⟨rfl,hg⟩|⟨ik,p,hp,rfl⟩
    · exact .inl ⟨rfl,r.bgood (r.inc ab ⟨ha,hb,bk⟩ v) hg⟩
    classical
    have mem (l : J) (hl : l ∈ S) : Equiv.swap i k l ∈ S := by
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    have nb : Equiv.swap i k b ≠ i := by
      simpa using (Equiv.swap i k).injective.ne bk
    have he : conj (r.w i k 1) (r.x a b v) ∈ r.base S i := by
      obtain ⟨c,e⟩ := r.sw sp ik ab 1 v
      rw [e]; exact r.inc ((Equiv.swap i k).injective.ne ab) ⟨mem _ ha,mem _ hb,nb⟩ _
    exact .inr ⟨ik,_,r.bgood he hp,by rw [conj_apply,r.winv ik,← mul_assoc,← mul_assoc,
      ← mul_assoc,← mul_assoc,r.wcan ik,one_mul]⟩
  | @turn k b g kb hb v _ ih =>
    obtain ⟨hk,h⟩ := ih; refine ⟨hb,?_⟩
    rcases h with ⟨rfl,hg⟩|⟨ik,p,hp,rfl⟩
    · exact .inr ⟨kb,aux kb hb v hg⟩
    by_cases ib : i = b
    · subst b
      rw [r.wflip sp kb, ← mul_assoc]
      exact .inl ⟨rfl,r.dgood sp ij hj hp ik hk _⟩
    rw [← mul_assoc,r.turnw kb ik ib,mul_assoc]
    exact .inr ⟨ib,aux ib hb _ (r.bgood (r.wb kb hk hb ik.symm (Ne.symm ib) _) hp)⟩

def row (S : Set J) (i : J) := r.span fun a b => a = i ∧ b ∈ S

omit [CharP F 2] [Finite F] in
theorem rowsplit (ij : i ≠ j) {c : G} (hc : c ∈ r.row S i) :
    ∃ v d, c = r.x i j v * d ∧ d ∈ r.row (S \ {j}) i := by
  refine r.ind (P := fun c => ∃ v d, c = r.x i j v * d ∧ d ∈ r.row (S \ {j}) i) hc ?_ ?_
  · exact ⟨0,1,by rw [r.zero ij,one_mul],Subgroup.one_mem _⟩
  rintro a b ab ⟨rfl,hb⟩ u _ ⟨v,d,rfl,hd⟩
  by_cases h : b = j
  · subst b; exact ⟨u+v,d, by rw [r.add ij,mul_assoc],hd⟩
  exact ⟨v,_,by rw [← mul_assoc,(r.cm ab ij ab.symm ij u v).eq,mul_assoc],
    (r.row _ _).mul_mem (r.inc ab ⟨rfl,hb,h⟩ u) hd⟩

omit [Finite F] in
theorem peel {g : G} (hg : g ∈ r.base S i) :
    ∃ a ∈ r.full (S \ {i}), ∃ b ∈ r.row S i, g = a*b := by
  refine r.ind (P := fun g => ∃ a ∈ r.full (S \ {i}), ∃ b ∈ r.row S i, g = a*b) hg ?_ ?_
  · exact ⟨1,Subgroup.one_mem _,1,Subgroup.one_mem _,(one_mul _).symm⟩
  rintro a b ab ⟨ha,hb,bi⟩ v _ ⟨d,hd,c,hc,rfl⟩
  by_cases ai : a = i
  · subst a
    have h {e f : G} (he : e ∈ r.full (S \ {i})) (hf : f ∈ r.row S i) :
        conj e f ∈ r.row S i := by
      refine r.ind (P := fun e => conj e f ∈ r.row S i) he (by simpa) ?_
      rintro l m lm ⟨hl,hm⟩ t g ih
      rw [cj_mul]; apply r.go _ ih
      rintro p q pq ⟨rfl,hq⟩ u
      have im : p ≠ m := Ne.symm hm.2
      by_cases ql : q = l
      · subst q; rw [r.act' pq lm im]
        exact (r.row _ _).mul_mem (r.inc im ⟨rfl,hm.1⟩ _) (r.inc pq ⟨rfl,hq⟩ _)
      rw [cj (r.cm pq lm ql im _ _).symm]; exact r.inc pq ⟨rfl,hq⟩ _
    exact ⟨_,hd,_,(r.row _ _).mul_mem (h ((r.full _).inv_mem hd) (r.inc ab ⟨rfl,hb⟩ v)) hc,
      by rw [conj_apply]; group⟩
  exact ⟨_,(r.full _).mul_mem (r.inc ab ⟨⟨ha,ai⟩,hb,bi⟩ v) hd,_,hc,(mul_assoc ..).symm⟩
