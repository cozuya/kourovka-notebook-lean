module
public import Kourovka.Grid

/-
Let r,c be the two strings read at a cell. By the matching property there is a
permutation t of the cells with (c(g⁻¹ t x), r(t x)) = (r(x), c(x)). Take the
pointwise stabilizer of the row function for the wall subgroup in this model.
A permutation stabilizing both the rows and columns is trivial since together
they determine the cell. Reversing a crossing would reverse a match, which is
impossible. In one model t preserves the H coordinate, and in the other t⁻¹ g
does. Take both models together and adjoin a parity coordinate.
-/

@[expose] public section
namespace K559
universe v
variable {H : Type v} [Group H] {A B : Subgroup H} {g : H}

namespace Grid
variable [Fintype H]

def regular : H →* Equiv.Perm (Cell H) where
  toFun u := Equiv.prodCongr (Equiv.mulLeft u) (Equiv.refl _)
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp [mul_assoc]

theorem reg (u : H) (x : Cell H) : regular u x = (u*x.1,x.2) := rfl

variable (h : Good A B g) (d : Bool)
include h

theorem swap_exists : ∃ a : Equiv.Perm (Cell H),
    ∀ x, project (rows A g d) (a x) = project (cols B g d) x ∧
      project (cols B g d) (regular g⁻¹ (a x)) = project (rows A g d) x ∧
      tag g d (a x).1 = x.1 := by
  let u := rows A g d
  let v := cols B g d
  let v' := fun i => v (g⁻¹*i)
  have h0 : ∀ i, Match (Equiv.refl H i) (u i) (v i) := normal h d
  have h1 : ∀ i, Match (tag g d i) (v' i) (u i) := twisted h d
  choose a ha hb using fun x : Cell H =>
    realize v' u (tag g d) h1 x.1 (project u x) (project v x) (run_match (h0 x.1) x.2)
  have hi : Function.Injective a := fun x y eq => unique u v (Equiv.refl H) h0
    ((ha x).symm.trans (by rw [eq,ha])) ((hb x).symm.trans (by rw [eq,hb]))
  refine ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.mp hi), fun x => ⟨hb x,ha x,?_⟩⟩
  have r : Match (tag g d (a x).1) (project v' (a x)) (project u (a x)) :=
    run_match (h1 (a x).1) (a x).2
  rw [ha,hb] at r
  exact single r (run_match (h0 x.1) x.2)

noncomputable def swap : Equiv.Perm (Cell H) := (swap_exists h d).choose

theorem swap_r (x) : project (rows A g d) (swap h d x) = project (cols B g d) x :=
  ((swap_exists h d).choose_spec x).1

theorem swap_c (x) : project (cols B g d) (regular g⁻¹ (swap h d x)) = project (rows A g d) x :=
  ((swap_exists h d).choose_spec x).2.1

theorem swap_tag (x) : tag g d (swap h d x).1 = x.1 := ((swap_exists h d).choose_spec x).2.2

omit h in
def fixes {X Y : Type*} (r : X → Y) : Subgroup (Equiv.Perm X) where
  carrier := {k | ∀ x, r (k x) = r x}
  mul_mem' {a b} ha hb x := (ha (b x)).trans (hb x)
  one_mem' _ := rfl
  inv_mem' {a} ha x := by simpa using (ha (a⁻¹ x)).symm

variable (A B g) in
noncomputable def W := fixes (project (rows A g d))

omit h in
theorem wA (u : H) (hu : u ∈ A) : regular u ∈ W A g d := by
  intro x
  simp only [project,reg,row_inv A g d _ _ hu]

theorem wB (u : H) (hu : u ∈ B) : swap h d * regular u * (swap h d)⁻¹ ∈ W A g d := by
  intro x
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply, swap_r]
  have hcol (y : Cell H) : project (cols B g d) (regular u y) = project (cols B g d) y := by
    simp only [project,reg,col_inv B g d _ _ hu]
  rw [hcol,← swap_r h d, ← Equiv.Perm.mul_apply, mul_inv_cancel]
  rfl

theorem wT : swap h d * regular g⁻¹ * swap h d ∈ W A g d := by
  intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, swap_r, swap_c]

theorem apart (k l : Equiv.Perm (Cell H)) (hk : k ∈ W A g d) (hl : l ∈ W A g d)
    (eq : k * swap h d = swap h d * l) : l = 1 := by
  ext x : 1
  apply unique _ _ _ (fun i => (show Match (Equiv.refl H i) _ _ from normal h d i))
  · exact hl x
  · rw [← swap_r h d, ← Equiv.Perm.mul_apply, ← eq, Equiv.Perm.mul_apply,
      hk _, swap_r]
    rfl

theorem directed (k l : Equiv.Perm (Cell H)) (hk : k ∈ W A g d) (hl : l ∈ W A g d)
    (eq : swap h d * k * swap h d = l) : False := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Cell H))
  let y := k (swap h d x)
  have a : project (rows A g d) y = project (cols B g d) x :=
    (hk _).trans (swap_r h d _)
  have b : project (cols B g d) y = project (rows A g d) x := by
    rw [← swap_r h d, show swap h d y = l x by rw [← eq]; rfl, hl x]
  have hy : Match y.1 (project (rows A g d) y) (project (cols B g d) y) :=
    run_match (normal h d _) y.2
  rw [a,b] at hy
  exact asymm hy (run_match (normal h d _) x.2)

end Grid

/-- An oriented frame for the square. -/
structure Frame (A B : Subgroup H) (g : H) (K : Type v) [Group K] where
  f : H →* K
  inj : Function.Injective f
  t : K
  W : Subgroup K
  wA : ∀ u ∈ A, f u ∈ W
  wB : ∀ u ∈ B, t * f u * t⁻¹ ∈ W
  wT : t * f g⁻¹ * t ∈ W
  apart : ∀ k l, k ∈ W → l ∈ W → k * t = t * l → l = 1
  direct : ∀ k l, k ∈ W → l ∈ W → t * k * t = l → False
  sign : K →* Multiplicative (ZMod 2)
  st : sign t ≠ 1
  sw : ∀ w ∈ W, sign w = 1

structure Setup (A B : Subgroup H) (g : H) (K : Type v) [Group K] extends Frame A B g K where
  P : Subgroup K
  Q : Subgroup K
  pa : ∀ u ∈ A, f u ∈ P
  qb : ∀ u ∈ B, f u ∈ Q
  pt : t ∈ P
  qt : t⁻¹ * f g ∈ Q
  ph : ∀ x, f x ∈ P → x ∈ A
  qh : ∀ x, f x ∈ Q → x ∈ B

namespace Grid
variable [Fintype H]

abbrev Base (H : Type v) [Fintype H] :=
  (Bool → Equiv.Perm (Cell H)) × Multiplicative (ZMod 2)

def embed : H →* Base H where
  toFun h := (fun _ => regular h, 1)
  map_one' := by simp; rfl
  map_mul' x y := by simp; rfl

def region (U : Subgroup H) (d : Bool) : Subgroup (Base H) where
  carrier := {k | ∀ x, (k.1 d x).1 * x.1⁻¹ ∈ U}
  one_mem' x := by change x.1*x.1⁻¹ ∈ U; simp
  mul_mem' {x y} hx hy z := by
    have := U.mul_mem (hx (y.1 d z)) (hy z)
    rw [mul_assoc, inv_mul_cancel_left] at this
    exact this
  inv_mem' {x} hx z := by
    have a := U.inv_mem (hx ((x.1 d)⁻¹ z))
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, mul_inv_rev, inv_inv] at a
    exact a

theorem region_embed (U : Subgroup H) (d : Bool) (x : H) : embed x ∈ region U d ↔ x ∈ U := by
  change (∀ y : Cell H, x*y.1*y.1⁻¹ ∈ U) ↔ _
  simp

variable (h : Good A B g)
include h

noncomputable def setup : Setup A B g (Base H) where
  f := embed
  inj := by
    intro x y hx
    obtain ⟨w⟩ := (inferInstance : Nonempty (Table H))
    simpa [embed, reg] using congrArg (fun k : Base H => (k.1 false (1,w)).1) hx
  t := (swap h, Multiplicative.ofAdd 1)
  W := Subgroup.prod (Subgroup.pi Set.univ (W A g)) ⊥
  wA x hx := ⟨fun d _ => wA d x hx, Subgroup.one_mem _⟩
  wB x hx := ⟨fun d _ => wB h d x hx, by simp [embed]⟩
  wT := ⟨fun d _ => wT h d, by
    apply Subgroup.mem_bot.mpr
    change Multiplicative.ofAdd (1 : ZMod 2) * 1 * Multiplicative.ofAdd 1 = 1
    decide⟩
  apart k l hk hl eq := by
    refine Prod.ext (funext fun d => ?_) (Subgroup.mem_bot.mp hl.2)
    exact apart h d _ _ (hk.1 d trivial) (hl.1 d trivial)
      (congrArg (fun z : Base H => z.1 d) eq)
  direct k l hk hl eq := directed h false _ _ (hk.1 false trivial) (hl.1 false trivial)
    (congrArg (fun z : Base H => z.1 false) eq)
  sign := MonoidHom.snd _ _
  st := by change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1; decide
  sw _ hw := Subgroup.mem_bot.mp hw.2
  P := region A false
  Q := region B true
  pa x := (region_embed A false x).mpr
  qb x := (region_embed B true x).mpr
  ph x := (region_embed A false x).mp
  qh x := (region_embed B true x).mp
  pt := by
    intro x
    have r : (swap h false x).1 = x.1 := swap_tag h false x
    change (swap h false x).1 * x.1⁻¹ ∈ A
    rw [r, mul_inv_cancel]; exact A.one_mem
  qt := by
    intro x
    let y := (swap h true)⁻¹ (regular g x)
    change y.1 * x.1⁻¹ ∈ B
    have r : g⁻¹ * (swap h true y).1 = y.1 := swap_tag h true y
    rw [show swap h true y = regular g x from (swap h true).apply_symm_apply _,
      reg, inv_mul_cancel_left] at r
    rw [← r, mul_inv_cancel]; exact B.one_mem

end Grid
end K559
