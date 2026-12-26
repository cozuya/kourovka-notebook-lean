module
public import Mathlib

@[expose] public section

namespace Kourovka1759

/-- A residue class, including the choice of its normalized coordinate. -/
structure Cell where
  r : ℤ
  m : ℤ
  lo : 0 ≤ r
  hi : r < m

abbrev Digit (d : ℤ) := ↥(Set.Ico (0 : ℤ) d)

namespace Cell

def run (A : Cell) (k : ℤ) := A.r + A.m * k

def pts (A : Cell) := Set.range A.run

theorem pos (A : Cell) : 0 < A.m := lt_of_le_of_lt A.lo A.hi

theorem same {A B : Cell} (hr : A.r = B.r) (hm : A.m = B.m) : A = B := by
  cases A
  cases B
  congr

theorem run_mem (A : Cell) (k : ℤ) : A.run k ∈ A.pts := ⟨k, rfl⟩

theorem rep_mem (A : Cell) : A.r ∈ A.pts := ⟨0, by simp [run]⟩

theorem inj (A : Cell) : Function.Injective A.run := by
  intro i j h
  exact mul_left_cancel₀ A.pos.ne' (add_left_cancel h)

theorem nonneg_iff (A : Cell) (k : ℤ) : 0 ≤ A.run k ↔ 0 ≤ k := by
  unfold run
  constructor
  · intro h
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) A.pos.le
    linarith [A.hi]
  · exact fun h => add_nonneg A.lo (mul_nonneg A.pos.le h)

theorem mod_eq {A : Cell} {z : ℤ} (h : z ∈ A.pts) : z % A.m = A.r := by
  obtain ⟨k, rfl⟩ := h
  rw [run, Int.add_mul_emod_self_left, Int.emod_eq_of_lt A.lo A.hi]

theorem eq_meet {A B : Cell} (hm : A.m = B.m) {z : ℤ} (ha : z ∈ A.pts)
    (hb : z ∈ B.pts) : A = B := by
  apply same _ hm
  rw [← mod_eq ha, ← mod_eq hb, hm]

def whole : Cell := ⟨0, 1, le_rfl, by decide⟩

@[simp] theorem whole_run (k : ℤ) : whole.run k = k := by simp [whole, run]

theorem mem_whole (k : ℤ) : k ∈ whole.pts := ⟨k, whole_run k⟩

theorem eq_whole {A : Cell} (hm : A.m = 1) : A = whole :=
  eq_meet hm A.rep_mem (mem_whole _)

theorem whole_of_all {A : Cell} (h : ∀ z, z ∈ A.pts) : A = whole := by
  obtain ⟨k, hk⟩ := h (A.r + 1)
  have he : A.m * k = 1 := add_left_cancel hk
  apply eq_whole
  by_cases hn : k ≤ 0
  · linarith [mul_nonpos_of_nonneg_of_nonpos A.pos.le hn]
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) A.pos.le
    linarith [show 1 ≤ A.m from A.pos]

def nest (A B : Cell) : Cell :=
  ⟨A.run B.r, A.m * B.m, (A.nonneg_iff B.r).mpr B.lo, by
    have hh := mul_le_mul_of_nonneg_left (show B.r + 1 ≤ B.m from B.hi) A.pos.le
    unfold run
    linarith [A.hi]⟩

theorem nest_run (A B : Cell) (k : ℤ) : (A.nest B).run k = A.run (B.run k) := by
  simp only [run, nest]
  ring

theorem nest_mem (A : Cell) {B : Cell} {k : ℤ} (h : k ∈ B.pts) :
    A.run k ∈ (A.nest B).pts := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l, nest_run A B l⟩

theorem mem_nest {A B : Cell} {z : ℤ} (h : z ∈ (A.nest B).pts) :
    ∃ k, k ∈ B.pts ∧ A.run k = z := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨B.run k, B.run_mem _, (nest_run A B k).symm⟩

theorem nest_sub (A B : Cell) : (A.nest B).pts ⊆ A.pts := by
  intro z h
  obtain ⟨k, _, rfl⟩ := mem_nest h
  exact A.run_mem _

theorem nest_sep (A : Cell) {B C : Cell} (h : Disjoint B.pts C.pts) :
    Disjoint (A.nest B).pts (A.nest C).pts := by
  apply Set.disjoint_left.mpr
  intro z hb hc
  obtain ⟨k, hk, rfl⟩ := mem_nest hb
  obtain ⟨l, hl, he⟩ := mem_nest hc
  exact Set.disjoint_left.mp h hk (A.inj he ▸ hl)

def col (d : ℤ) (i : Digit d) : Cell := ⟨i.val, d, i.property.1, i.property.2⟩

theorem col_eq (A : Cell) : A = col A.m ⟨A.r, A.lo, A.hi⟩ := rfl

theorem col_cover {d : ℤ} (hd : 0 < d) (z : ℤ) : ∃ i : Digit d, z ∈ (col d i).pts :=
  ⟨⟨z % d, Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩, z / d,
    Int.emod_add_mul_ediv z d⟩

theorem col_unique {d : ℤ} {i j : Digit d} {z : ℤ}
    (hi : z ∈ (col d i).pts) (hj : z ∈ (col d j).pts) : i = j :=
  Subtype.ext (congrArg Cell.r (eq_meet (A := col d i) (B := col d j) rfl hi hj))

/-- A meeting class whose modulus is a multiple is a coordinate refinement. -/
theorem refine_of_meet {A X : Cell} {e z : ℤ} (he : X.m = A.m * e)
    (ha : z ∈ A.pts) (hx : z ∈ X.pts) :
    ∃ j : Digit e, X = A.nest (col e j) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hx
  have hr : A.run (k - e * l) = X.r := by
    unfold run at *
    rw [he] at hl
    linear_combination hk - hl
  have h0 := (A.nonneg_iff (k - e * l)).mp (hr.symm ▸ X.lo)
  have h1 : k - e * l < e := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn A.pos.le
    unfold run at hr
    linarith [A.lo, X.hi]
  exact ⟨⟨_, h0, h1⟩, same hr.symm he⟩

theorem sub_of_meet {A X : Cell} {z : ℤ} (hd : A.m ∣ X.m)
    (ha : z ∈ A.pts) (hx : z ∈ X.pts) : X.pts ⊆ A.pts := by
  obtain ⟨_, he⟩ := hd
  obtain ⟨j, rfl⟩ := refine_of_meet he ha hx
  exact nest_sub _ _

theorem factor {d e : ℤ} (hd : 0 < d) {X : Cell} (h : X.m = d * e) :
    ∃ (i : Digit d) (j : Digit e), X = (col d i).nest (col e j) := by
  obtain ⟨i, hi⟩ := col_cover hd X.r
  obtain ⟨j, hj⟩ := refine_of_meet (A := col d i) h hi X.rep_mem
  exact ⟨i, j, hj⟩

end Cell

open Cell

/-- A row sends each coordinate to the same coordinate in the output class. -/
def Row (f : Equiv.Perm ℤ) (X Y : Cell) : Prop := ∀ k, f (X.run k) = Y.run k

namespace Row

variable {f g : Equiv.Perm ℤ} {X Y Z : Cell}

theorem one (X : Cell) : Row 1 X X := fun _ => rfl

theorem mul (hg : Row g Y Z) (hf : Row f X Y) : Row (g * f) X Z := by
  intro k
  rw [Equiv.Perm.mul_apply, hf, hg]

theorem inv (h : Row f X Y) : Row f⁻¹ Y X := by
  intro k
  rw [← h]
  exact f.symm_apply_apply _

theorem nest (h : Row f X Y) (A : Cell) : Row f (X.nest A) (Y.nest A) := by
  intro k
  rw [nest_run, nest_run, h]

theorem maps (h : Row f X Y) {z : ℤ} (hz : z ∈ X.pts) : f z ∈ Y.pts := by
  obtain ⟨k, rfl⟩ := hz
  exact ⟨k, (h k).symm⟩

theorem sep (h : Row f X Y) {A B : Cell} (ha : Row f A B) (hd : Disjoint X.pts A.pts) :
    Disjoint Y.pts B.pts := by
  apply Set.disjoint_left.mpr
  exact fun _ hy hb => Set.disjoint_left.mp hd (h.inv.maps hy) (ha.inv.maps hb)

end Row

/-- An indexed partition into classes. -/
structure Frame {I : Type} (P : I → Cell) : Prop where
  cover : ∀ z, ∃ i, z ∈ (P i).pts
  uniq : ∀ {i j z}, z ∈ (P i).pts → z ∈ (P j).pts → i = j

theorem uniform {d : ℤ} (hd : 0 < d) : Frame (col d) :=
  ⟨col_cover hd, fun h h' => col_unique h h'⟩

namespace Frame

variable {I : Type} {P Q : I → Cell}

theorem sep (h : Frame P) {i j : I} (hne : i ≠ j) : Disjoint (P i).pts (P j).pts :=
  Set.disjoint_left.mpr fun _ hi hj => hne (h.uniq hi hj)

theorem image (hp : Frame P) {g : Equiv.Perm ℤ} (h : ∀ i, Row g (P i) (Q i)) : Frame Q := by
  constructor
  · intro z
    obtain ⟨x, rfl⟩ := g.surjective z
    obtain ⟨i, hi⟩ := hp.cover x
    exact ⟨i, (h i).maps hi⟩
  · intro i j z hi hj
    exact hp.uniq ((h i).inv.maps hi) ((h j).inv.maps hj)

theorem nested (hp : Frame P) {J : Type} {R : J → Cell} (hr : Frame R) :
    Frame (fun p : I × J => (P p.1).nest (R p.2)) := by
  constructor
  · intro z
    obtain ⟨i, k, rfl⟩ := hp.cover z
    obtain ⟨j, hj⟩ := hr.cover k
    exact ⟨(i, j), nest_mem _ hj⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ z h h'
    obtain ⟨k, hk, rfl⟩ := mem_nest h
    obtain ⟨l, hl, he⟩ := mem_nest h'
    obtain rfl : i' = i := hp.uniq ⟨l, he⟩ ((P i).run_mem k)
    obtain rfl : l = k := (P i').inj he
    exact Prod.ext rfl (hr.uniq hk hl)

theorem ext_perm (hp : Frame P) {f g : Equiv.Perm ℤ}
    (h : ∀ i k, f ((P i).run k) = g ((P i).run k)) : f = g := by
  apply Equiv.Perm.ext
  intro z
  obtain ⟨i, k, rfl⟩ := hp.cover z
  exact h i k

theorem bijective (hp : Frame P) : Function.Bijective (fun p : I × ℤ => (P p.1).run p.2) := by
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ he
    obtain rfl : i = j := hp.uniq ⟨k, he⟩ ((P j).run_mem l)
    exact Prod.ext rfl ((P i).inj he)
  · intro z
    obtain ⟨i, k, rfl⟩ := hp.cover z
    exact ⟨(i, k), rfl⟩

theorem table (hp : Frame P) (hq : Frame Q) : ∃ g : Equiv.Perm ℤ, ∀ i, Row g (P i) (Q i) := by
  let e := Equiv.ofBijective _ hp.bijective
  let f := Equiv.ofBijective _ hq.bijective
  refine ⟨e.symm.trans f, ?_⟩
  intro i k
  change f (e.symm (e (i, k))) = f (i, k)
  rw [e.symm_apply_apply]

end Frame

/-- A table in which the source classes form a uniform partition. -/
def Regular (g : Equiv.Perm ℤ) : Prop :=
  ∃ d : ℤ, 0 < d ∧ ∀ i : Digit d, ∃ Y : Cell, Row g (col d i) Y

theorem multiple {I : Type} [Fintype I] (P : I → Cell) :
    ∃ d : ℤ, 0 < d ∧ ∀ i, (P i).m ∣ d :=
  ⟨∏ i, (P i).m, Finset.prod_pos fun i _ => (P i).pos,
    fun i => Finset.dvd_prod_of_mem (fun j => (P j).m) (Finset.mem_univ i)⟩

namespace Regular

variable {g f : Equiv.Perm ℤ}

theorem finer {d : ℤ} (hd : 0 < d) (h : ∀ i : Digit d, ∃ Y : Cell, Row g (col d i) Y)
    {X : Cell} (hx : d ∣ X.m) : ∃ Y, Row g X Y := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨i, j, rfl⟩ := factor hd he
  obtain ⟨Y, hy⟩ := h i
  exact ⟨_, hy.nest (col e j)⟩

theorem one : Regular 1 := ⟨1, by decide, fun _ => ⟨_, Row.one _⟩⟩

theorem mul (hg : Regular g) (hf : Regular f) : Regular (g * f) := by
  obtain ⟨d, hd, hg⟩ := hg
  obtain ⟨e, he, hf⟩ := hf
  refine ⟨e * d, mul_pos he hd, fun k => ?_⟩
  obtain ⟨i, j, hk⟩ := factor (X := col (e * d) k) (e := d) he rfl
  obtain ⟨B, hb⟩ := hf i
  obtain ⟨C, hc⟩ := finer hd hg (X := B.nest (col d j)) (dvd_mul_left _ _)
  rw [hk]
  exact ⟨C, hc.mul (hb.nest _)⟩

theorem of_frame {I : Type} [Fintype I] {P : I → Cell} (hp : Frame P)
    (h : ∀ i, ∃ Y, Row g (P i) Y) : Regular g := by
  obtain ⟨d, hd, hm⟩ := multiple P
  refine ⟨d, hd, fun j => ?_⟩
  let X := col d j
  obtain ⟨i, hi⟩ := hp.cover X.r
  obtain ⟨e, he⟩ := hm i
  obtain ⟨k, hk⟩ := refine_of_meet he hi X.rep_mem
  obtain ⟨B, hb⟩ := h i
  change ∃ Y, Row g X Y
  rw [hk]
  exact ⟨_, hb.nest _⟩

theorem inv (hg : Regular g) : Regular g⁻¹ := by
  obtain ⟨d, hd, hg⟩ := hg
  choose Q hq using hg
  exact of_frame ((uniform hd).image hq) fun i => ⟨_, (hq i).inv⟩

end Regular

end Kourovka1759
