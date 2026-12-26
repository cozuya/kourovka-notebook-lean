module
public import Kourovka.Tower
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination

/-
A finite array for the two kinds of corner. Each symbol consists of two residues
modulo 3. A pair of strings matches at i if their first residues agree exactly at
i, where the second residue of the second string must be one larger. In particular
this is an oriented condition, and the pair determines i.

At each position read uses a common key to transform the symbols of both strings.
Off i the two outputs determine the key uniquely by linear interpolation. At i
the two slopes are missing, and we recover them by imposing a zero sum of the
slopes over the whole table. Thus for any given matching input pair, the tables
produce every pair with the same match exactly once (fill).

Rows and columns are functions of the A- and B-orbits. The normal and twisted
matches label the two families of corners of the square. Good rules out accidental
coincidences; both match locations run bijectively through H. The two values of
d allow us to keep different orbit information in the two models.
-/

@[expose] public section
namespace K559.Grid

universe v
abbrev D := ZMod 3
abbrev Val := D × D
abbrev Slope := ZMod 2 × D
abbrev Key := Val × Slope

def sign (d : ZMod 2) : D := if d = 0 then 1 else -1

def read (m : Key) (u : Val) : Val :=
  (m.1.1 + u.1 * sign m.2.1, m.1.2 + u.1 * m.2.2 + u.2)

theorem solve2 (i j x y : D) (h : i ≠ j) :
    ∃! z : D × D, z.1 + i * z.2 = x ∧ z.1 + j * z.2 = y := by
  let d := (x-y)/(i-j)
  have hd : (i-j)*d = x-y := mul_div_cancel₀ _ (sub_ne_zero.mpr h)
  refine ⟨(x-i*d, d), ⟨sub_add_cancel _ _, ?_⟩, ?_⟩
  · change x-i*d+j*d = y
    linear_combination -hd
  rintro ⟨a,b⟩ ⟨r,s⟩
  change a + i * b = x at r
  change a + j * b = y at s
  have t : b = d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination r - s - hd
  subst b
  rw [← r, add_sub_cancel_right]

theorem solve1 (i j x y : D) (h : i ≠ j) (t : x ≠ y) :
    ∃! z : D × ZMod 2, z.1 + i * sign z.2 = x ∧ z.1 + j * sign z.2 = y := by
  obtain ⟨⟨c,d⟩, ⟨a,b⟩, e⟩ := solve2 i j x y h
  have r : d ≠ 0 := by
    intro hd
    apply t
    simp [← a, ← b, hd]
  have s : ∀ z : D, z ≠ 0 → ∃ u, sign u = z := by decide
  have si : ∀ u v, sign u = sign v → u = v := by decide
  obtain ⟨u, rfl⟩ := s d r
  refine ⟨(c,u), ⟨a,b⟩, ?_⟩
  intro z hz
  have he := e (z.1, sign z.2) hz
  exact Prod.ext (Prod.mk.inj he).1 (si _ _ (Prod.mk.inj he).2)

theorem solve (u v x y : Val) (h : u.1 ≠ v.1) (t : x.1 ≠ y.1) :
    ∃! z : Key, read z u = x ∧ read z v = y := by
  obtain ⟨a, ⟨ha, hb⟩, ha'⟩ := solve1 u.1 v.1 x.1 y.1 h t
  obtain ⟨b, ⟨hc, hd⟩, hb'⟩ := solve2 u.1 v.1 (x.2-u.2) (y.2-v.2) h
  refine ⟨((a.1,b.1),a.2,b.2), ⟨Prod.ext ha (eq_sub_iff_add_eq.mp hc),
    Prod.ext hb (eq_sub_iff_add_eq.mp hd)⟩, ?_⟩
  rintro ⟨⟨c,d⟩,e,f⟩ ⟨r,s⟩
  have p := ha' (c,e) ⟨congrArg Prod.fst r, congrArg Prod.fst s⟩
  have q := hb' (d,f) ⟨eq_sub_iff_add_eq.mpr (congrArg Prod.snd r),
    eq_sub_iff_add_eq.mpr (congrArg Prod.snd s)⟩
  rw [← p, ← q]

theorem sep (m : Key) (u v : Val) (h : u.1 ≠ v.1) : (read m u).1 ≠ (read m v).1 := by
  simp only [read, ne_eq, add_right_inj]
  have nz : sign m.2.1 ≠ 0 := by unfold sign; split <;> decide
  exact fun e => h (mul_right_cancel₀ nz e)

variable {I : Type v} [Fintype I]
def Table (I : Type v) [Fintype I] := {z : I → Key // ∑ i, (z i).2 = 0}
instance : Finite (Table I) := by unfold Table; infer_instance
instance : Nonempty (Table I) := ⟨⟨fun _ => 0, by simp⟩⟩

def Match (t : I) (u v : I → Val) : Prop :=
  (u t).1 = (v t).1 ∧ (u t).2 + 1 = (v t).2 ∧ ∀ i, i ≠ t → (u i).1 ≠ (v i).1

def run (z : Table I) (u : I → Val) (i : I) := read (z.val i) (u i)

theorem run_match {t : I} {u v : I → Val} (h : Match t u v) (z : Table I) :
    Match t (run z u) (run z v) := by
  refine ⟨by simp [run, read, h.1], ?_, fun i hi => sep _ _ _ (h.2.2 i hi)⟩
  simp only [run, read, h.1, ← h.2.1, add_assoc]

theorem fill {t : I} {u v x y : I → Val} (h : Match t u v) (e : Match t x y) :
    ∃! z : Table I, run z u = x ∧ run z v = y := by
  classical
  have hn (i : I) (hi : i ≠ t) := solve (u i) (v i) (x i) (y i) (h.2.2 i hi) (e.2.2 i hi)
  let w : I → Key := fun i => if hi : i ≠ t then (hn i hi).exists.choose else 0
  let s := Finset.univ.erase t
  let d := -∑ i ∈ s, (w i).2
  let m : Key := (((x t).1 - (u t).1 * sign d.1, (x t).2 - (u t).2 - (u t).1 * d.2), d)
  let z : Table I := ⟨Function.update w t m, by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), Function.update_self]
    have a : ∑ i ∈ s, (Function.update w t m i).2 = ∑ i ∈ s, (w i).2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    exact (congrArg (· + d) a).trans (add_neg_cancel _)⟩
  have hz (i) : run z u i = x i ∧ run z v i = y i := by
    by_cases hi : i = t
    · subst i
      simp [run, z, m, read, ← h.1, ← h.2.1, ← add_assoc]
      exact Prod.ext e.1 e.2.1
    · simp only [run, z, Function.update_of_ne hi, w, dite_eq_left hi]
      exact (hn i hi).exists.choose_spec
  refine ⟨z, ⟨funext fun i => (hz i).1, funext fun i => (hz i).2⟩, ?_⟩
  intro z' h'
  have eq (i) (hi : i ≠ t) : z'.val i = z.val i :=
    (hn i hi).unique ⟨congrFun h'.1 i, congrFun h'.2 i⟩ (hz i)
  have hs : (z'.val t).2 = (z.val t).2 := by
    have a := z'.property.trans z.property.symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),
        ← Finset.sum_erase_add _ (fun i => (z.val i).2) (Finset.mem_univ t)] at a
    have b : ∑ i ∈ s, (z'.val i).2 = ∑ i ∈ s, (z.val i).2 :=
      Finset.sum_congr rfl fun i hi => congrArg Prod.snd (eq i (Finset.mem_erase.mp hi).1)
    exact add_left_cancel (b ▸ a : (∑ i ∈ s, (z.val i).2) + (z'.val t).2 = _)
  apply Subtype.ext
  funext i
  by_cases hi : i = t
  · subst i
    have a : read (z'.val t) (u t) = read (z.val t) (u t) :=
      (congrFun h'.1 t).trans (hz t).1.symm
    simp only [read, hs, Prod.mk.injEq, add_left_inj] at a
    exact Prod.ext (Prod.ext a.1 a.2) hs
  · exact eq i hi

omit [Fintype I] in
theorem single {t s : I} {u v : I → Val} (h : Match t u v) (e : Match s u v) : t = s :=
  by_contra fun hne => e.2.2 _ hne h.1

omit [Fintype I] in
theorem asymm {t s : I} {u v : I → Val} (h : Match t u v) (e : Match s v u) : False := by
  have ht : t = s := by_contra fun hne => e.2.2 _ hne h.1.symm
  subst s
  have a := e.2.1
  rw [← h.2.1, add_assoc] at a
  have : (1 : D) + 1 = 0 := add_left_cancel (a.trans (add_zero _).symm)
  exact (by decide : (1 : D) + 1 ≠ 0) this

abbrev Cell (I : Type v) [Fintype I] := I × Table I

variable (u v : I → I → Val) (c : I ≃ I)

def project (w : I → I → Val) (x : Cell I) := run x.2 (w x.1)

theorem unique (h : ∀ i, Match (c i) (u i) (v i)) {x y : Cell I}
    (hr : project u x = project u y) (hs : project v x = project v y) : x = y := by
  obtain ⟨i,z⟩ := x
  obtain ⟨j,w⟩ := y
  change run z (u i) = run w (u j) at hr
  change run z (v i) = run w (v j) at hs
  have a := run_match (h i) z
  rw [hr,hs] at a
  obtain rfl := c.injective (single a (run_match (h j) w))
  exact Prod.ext rfl ((fill (h i) (run_match (h i) w)).unique ⟨hr,hs⟩ ⟨rfl,rfl⟩)

theorem realize (h : ∀ i, Match (c i) (u i) (v i)) (t : I) (a b : I → Val)
    (ht : Match t a b) : ∃ x : Cell I, project u x = a ∧ project v x = b := by
  obtain ⟨i,rfl⟩ := c.surjective t
  obtain ⟨z,hz⟩ := (fill (h i) ht).exists
  exact ⟨(i,z),hz⟩

variable {H : Type v} [Group H]

def common (A B : Subgroup H) (g x y : H) := x * y⁻¹ ∈ A ∧ g⁻¹ * (x*y⁻¹) * g ∈ B

structure Good (A B : Subgroup H) (g : H) : Prop where
  first : ∀ x y, common A B 1 x y → x = y
  second : ∀ x y, common A B g x y → x = y
  out : ¬ ∃ a ∈ A, ∃ b ∈ B, a * b = g

variable (A B : Subgroup H) (g : H)

open Classical in
noncomputable def rows (d : Bool) (x i : H) : Val :=
  if x * i⁻¹ ∈ A then (0,0)
  else if d = true ∧ x * (g*i)⁻¹ ∈ A then (0,-1) else (1,0)

open Classical in
noncomputable def cols (d : Bool) (x i : H) : Val :=
  if x * i⁻¹ ∈ B then (0,1)
  else if d = false ∧ x * (g⁻¹*i)⁻¹ ∈ B then (0,-1) else (-1,0)

theorem row_inv (d : Bool) (x a : H) (ha : a ∈ A) :
    rows A g d (a*x) = rows A g d x := by
  funext i
  unfold rows; split_ifs <;> first | rfl | simp [mul_assoc, A.mul_mem_cancel_left ha] at *; grind

theorem col_inv (d : Bool) (x b : H) (hb : b ∈ B) :
    cols B g d (b*x) = cols B g d x := by
  funext i
  unfold cols; split_ifs <;> first | rfl | simp [mul_assoc, B.mul_mem_cancel_left hb] at *; grind
variable {A B g} (h : Good A B g)
include h

theorem missing {x y : H} (ha : x * (g*y)⁻¹ ∈ A) (hb : x * y⁻¹ ∈ B) : False := by
  apply h.out
  refine ⟨_, A.inv_mem ha, _, hb, ?_⟩
  simp [mul_assoc]

theorem missing' {x y : H} (ha : x * y⁻¹ ∈ A) (hb : x * (g⁻¹*y)⁻¹ ∈ B) : False := by
  apply h.out
  refine ⟨_, A.inv_mem ha, _, hb, ?_⟩
  simp [mul_assoc]

theorem normal (d : Bool) (i : H) : Match i (rows A g d i) (cols B g d i) := by
  refine ⟨by simp [rows,cols], by simp [rows,cols], ?_⟩
  intro j hj
  have a : i * j⁻¹ ∈ A → i * j⁻¹ ∈ B → False := fun u v =>
    hj (h.first _ _ ⟨u, by simpa using v⟩).symm
  have b : i * (g*j)⁻¹ ∈ A → i * j⁻¹ ∈ B → False := missing h
  have e : i * j⁻¹ ∈ A → i * (g⁻¹*j)⁻¹ ∈ B → False := missing' h
  cases d <;> simp only [rows, cols] <;> split_ifs <;> first | decide | grind

omit h in
def tag (g : H) (d : Bool) : H ≃ H := if d then Equiv.mulLeft g⁻¹ else Equiv.refl H

theorem twisted (d : Bool) (i : H) :
    Match (tag g d i) (cols B g d (g⁻¹*i)) (rows A g d i) := by
  have ng : g ∉ A := fun hg => h.out ⟨g,hg,1,B.one_mem,mul_one _⟩
  have nk : g⁻¹ ∉ B := fun hg => h.out ⟨1,A.one_mem,g,by simpa using B.inv_mem hg,one_mul _⟩
  cases d
  · change Match i _ _
    refine ⟨by simp [cols,rows,mul_assoc,nk], ?_, ?_⟩
    · simp [cols, rows, nk, mul_assoc]
    intro j hj
    have a : i*j⁻¹ ∈ A → g⁻¹*i*j⁻¹ ∈ B → False := fun u v =>
      h.out ⟨_,u,_,B.inv_mem v,by simp [mul_assoc]⟩
    have b : i*j⁻¹ ∈ A → g⁻¹*i*(g⁻¹*j)⁻¹ ∈ B → False := fun u v =>
      hj (h.second _ _ ⟨u, by simpa [mul_assoc] using v⟩).symm
    simp only [cols, rows]; split_ifs <;> first | decide | grind
  · change Match (g⁻¹*i) _ _
    refine ⟨by simp [cols, rows, ng, mul_assoc], by simp [cols,rows,ng,mul_assoc]; decide, ?_⟩
    intro j hj
    have a : i*j⁻¹ ∈ A → g⁻¹*i*j⁻¹ ∈ B → False := by
      intro u v
      exact h.out ⟨_,u,_,B.inv_mem v,by simp [mul_assoc]⟩
    have b : i*(g*j)⁻¹ ∈ A → g⁻¹*i*j⁻¹ ∈ B → False := fun u v =>
      hj (by rw [h.second i (g*j) ⟨u, by simpa [mul_assoc] using v⟩]; simp)
    simp only [cols, rows]; split_ifs <;> first | decide | grind
end K559.Grid
