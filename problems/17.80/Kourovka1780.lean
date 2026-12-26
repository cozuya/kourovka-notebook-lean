module
public import Mathlib
public import Wheel

@[expose] public section

namespace Kourovka1780

def commWord {G : Type*} [Group G] (u v : G) : G :=
  u⁻¹ * v⁻¹ * u * v

def engel {G : Type*} [Group G] (u v : G) : ℕ → G
  | 0 => u
  | k + 1 => commWord (engel u v k) v

def relators (n m : ℕ) : Set (FreeGroup Bool) :=
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  {engel a b n * a⁻¹, engel b a m * b⁻¹}

abbrev M (n m : ℕ) := PresentedGroup (relators n m)

def x (n m : ℕ) : M n m := PresentedGroup.of false

def y (n m : ℕ) : M n m := PresentedGroup.of true

/- The auxiliary generators are the successive iterates. The relator
at each index equates its commutator with the next generator, wrapping
around at the last index. A map into this presentation suffices; an
isomorphism of presentations is not needed. -/
def pentagons (N : Wheel.Sizes) : Set (FreeGroup Wheel.Letter) :=
  Set.range fun r : Wheel.Rule N =>
    commWord (FreeGroup.of r.val) (FreeGroup.of (!r.val.1, 0)) *
      (FreeGroup.of (Wheel.roll N r.val))⁻¹

def vertex (N : Wheel.Sizes) (f : Bool) (i : ℕ) : PresentedGroup (pentagons N) :=
  PresentedGroup.of (f,i)

theorem first_infinite (N : Wheel.Sizes) : ¬IsOfFinOrder (vertex N false 1) := by
  intro h
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  apply Wheel.nontrivial N (rels := pentagons N) (by rintro _ ⟨r,rfl⟩; exact ⟨r,rfl⟩) k hk
  apply PresentedGroup.mk_eq_one_iff.mp
  have hb : FreeGroup.mk ((Wheel.frame N).border k) = (FreeGroup.of (false,1))⁻¹ ^ k := by
    clear he hk
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ, ← ih, Contour.Outline.border, List.replicate_succ']; rfl
  rw [hb,map_pow,map_inv,inv_pow]
  change ((vertex N false 1) ^ k)⁻¹ = 1
  rw [he,inv_one]

theorem step_vertex (N : Wheel.Sizes) (f : Bool) (i : ℕ) (hi : i < N.len f) :
    commWord (vertex N f i) (vertex N (!f) 0) =
      vertex N f (if i + 1 = N.len f then 0 else i + 1) := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := pentagons N)
    (x := commWord (FreeGroup.of (f,i)) (FreeGroup.of (!f,0)))
    (y := FreeGroup.of (Wheel.roll N (f,i))) ⟨⟨(f,i),hi⟩,rfl⟩
  simp only [commWord,map_mul,map_inv] at h
  exact h

theorem iterate_vertex (N : Wheel.Sizes) (f : Bool) (i : ℕ) (hi : i ≤ N.len f) :
    engel (vertex N f 0) (vertex N (!f) 0) i =
      vertex N f (if i = N.len f then 0 else i) := by
  induction i with
  | zero => simp [engel]
  | succ i ih =>
    rw [engel, ih (by omega), ite_eq_right (by omega : i ≠ N.len f)]
    exact step_vertex N f i hi

theorem map_engel {G H : Type*} [Group G] [Group H] (φ : G →* H) (a b : G) (k : ℕ) :
    φ (engel a b k) = engel (φ a) (φ b) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [engel,commWord,map_mul,map_inv,ih]

theorem commutator_infinite_order_and_group_infinite (n m : ℕ) (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (¬ IsOfFinOrder (commWord (x n m) (y n m))) ∧ Infinite (M n m) := by
  let N : Wheel.Sizes := ⟨fun f => if f then m else n, by intro f; cases f; exact hn; exact hm⟩
  let g := fun f => vertex N f 0
  have hrel : ∀ r ∈ relators n m, FreeGroup.lift g r = 1 := by
    have ret (f : Bool) : engel (g f) (g (!f)) (N.len f) = g f := by
      rw [show g = (fun f => vertex N f 0) from rfl]
      simp only [iterate_vertex N f (N.len f) le_rfl,ite_true]
    simp only [relators,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro _ (rfl|rfl) <;> rw [map_mul,map_inv,map_engel,FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of,mul_inv_eq_one]
    · exact ret false
    · exact ret true
  have h : ¬IsOfFinOrder (commWord (x n m) (y n m)) := by
    intro hf
    have hmap := (PresentedGroup.toGroup hrel).isOfFinOrder hf
    simp only [x,y,commWord,map_mul,map_inv,PresentedGroup.toGroup.of] at hmap
    have hc : commWord (g false) (g true) = vertex N false 1 := by
      have h1 := step_vertex N false 0 (by change 0 < n; omega)
      rw [ite_eq_right (by change 1 ≠ n; omega : 0 + 1 ≠ N.len false)] at h1
      exact h1
    exact first_infinite N (hc ▸ (show IsOfFinOrder (commWord (g false) (g true)) from hmap))
  exact ⟨h,⟨fun _ => h (isOfFinOrder_of_finite _)⟩⟩

end Kourovka1780
