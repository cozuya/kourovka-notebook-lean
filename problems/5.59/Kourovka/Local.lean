module
public import Kourovka.Frame
public import Kourovka.Paths
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section
namespace K559
universe v
variable {H K : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}

def look {I : Type*} (L : K → I) (a z : K) := L (a*z)
@[simp] theorem look_look {I : Type*} (L : K → I) (a b : K) :
    look (look L a) b = look L (a*b) := by funext; simp [look, mul_assoc]
@[simp] theorem look_one {I : Type*} (L : K → I) : look L 1 = L := by funext; simp [look]

def size (n : ℕ) := 50 * (n+1)

namespace Frame
variable (F : Frame A B g K)

inductive Small : K → Prop where
| w (w : K) : w ∈ F.W → Small w
| h (h : H) : Small (F.f h)
| t : Small F.t
| i : Small F.t⁻¹

theorem Small.one : F.Small 1 := .w _ F.W.one_mem

variable {F} in
theorem Small.inv {k} (h : F.Small k) : F.Small k⁻¹ := by
  cases h with
  | w w hw => exact .w _ (F.W.inv_mem hw)
  | h x => rw [← map_inv]; exact .h _
  | t => exact .i
  | i => rw [inv_inv]; exact .t

theorem Small.step (r : Bool) : F.Small (K559.step F.t r) := by
  cases r; exact .i; exact .t

def ball : ℕ → Set K
| 0 => {1}
| n+1 => {z | ∃ k, F.Small k ∧ ∃ y ∈ ball n, k*y=z}

variable {F}
theorem Small.push {k y} (hk : F.Small k) {n} (hy : y ∈ F.ball n) : k*y ∈ F.ball (n+1) :=
  ⟨k,hk,y,hy,rfl⟩

theorem grow : Monotone F.ball := by
  apply monotone_nat_of_le_succ
  exact fun _ _ h => ⟨_,Small.one _,_,h,one_mul _⟩

theorem center (F : Frame A B g K) (n) : 1 ∈ F.ball n := grow (Nat.zero_le n) (show 1 ∈ F.ball 0 from rfl)

theorem Small.inB {k} (hk : F.Small k) : k ∈ F.ball 1 := ⟨_,hk,_,center _ 0,mul_one _⟩

theorem small_finite (F : Frame A B g K) [Finite H] [Finite F.W] : Set.Finite {k | F.Small k} := by
  apply Set.Finite.subset (((Set.toFinite (F.W : Set K)).union (Set.finite_range F.f)).union
    (Set.finite_singleton F.t |>.insert F.t⁻¹))
  intro k h
  cases h with
  | w w hw => exact Or.inl (Or.inl hw)
  | h x => exact Or.inl (Or.inr ⟨x,rfl⟩)
  | t => exact Or.inr (Or.inr rfl)
  | i => exact Or.inr (Or.inl rfl)

theorem ball_finite (F : Frame A B g K) [Finite H] [Finite F.W] (n : ℕ) : (F.ball n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact (F.small_finite).image2 (·*·) ih

variable {I : Type*}

def Same (F : Frame A B g K) (n : ℕ) (L M : K → I) := Set.EqOn L M (F.ball n)
def Clear (F : Frame A B g K) (n : ℕ) (L : K → I) := Set.InjOn L (F.ball n)

variable {L M N : K → I} {n m : ℕ}
theorem Same.refl (F : Frame A B g K) (n) (L : K → I) : F.Same n L L := fun _ _ => rfl
theorem Same.symm (h : F.Same n L M) : F.Same n M L := Set.EqOn.symm h
theorem Same.trans (h : F.Same n L M) (e : F.Same n M N) : F.Same n L N := Set.EqOn.trans h e
theorem Same.cut (h : F.Same n L M) (le : m ≤ n) : F.Same m L M := Set.EqOn.mono (grow le) h
theorem Clear.cut (h : F.Clear n L) (le : m ≤ n) : F.Clear m L := Set.InjOn.mono (grow le) h
theorem Same.at_one (h : F.Same n L M) : L 1 = M 1 := h (center _ _)
theorem Same.shift (h : F.Same (n+1) L M) {k} (hk : F.Small k) :
    F.Same n (look L k) (look M k) := fun _ ha => h (hk.push ha)
theorem Clear.shift (h : F.Clear (n+1) L) {k} (hk : F.Small k) :
    F.Clear n (look L k) := fun _ ha _ hb he => mul_left_cancel (h (hk.push ha) (hk.push hb) he)

theorem Same.ident {k l} (h : F.Same n (look L k) (look L l))
    (hc : F.Clear m L) (hk : k ∈ F.ball m) (hl : l ∈ F.ball m) : k = l :=
  hc hk hl (by simpa [look] using h.at_one)

theorem append {k y} (h : k ∈ F.ball n) (hy : y ∈ F.ball m) : k*y ∈ F.ball (m+n) := by
  induction n generalizing k with
  | zero => have he : k = 1 := h; simpa [he]
  | succ n ih =>
    obtain ⟨x,hx,z,hz,rfl⟩ := h
    rw [mul_assoc]
    exact hx.push (ih hz)

theorem Same.many (h : F.Same (n+m) L M) {k} (hk : k ∈ F.ball m) :
    F.Same n (look L k) (look M k) := fun _ ha => h (append hk ha)

theorem Clear.many (h : F.Clear (n+m) L) {k} (hk : k ∈ F.ball m) :
    F.Clear n (look L k) := fun _ ha _ hb e => mul_left_cancel (h (append hk ha) (append hk hb) e)

/-- A wall and any of its translates in the stabilizer have the same priority. -/
structure Priority (F : Frame A B g K) (I : Type) (d : ℕ) where
  rank : (K → I) → ℕ
  lt : ∀ L, rank L < d
  fixed : ∀ L w, w ∈ F.W → rank (look L w) = rank L
  localRank : ∀ {L M}, F.Same 17 L M → rank L = rank M
  far : ∀ L, F.Clear 17 L → ∀ k ∈ F.ball 4, k ∉ F.W → rank L ≠ rank (look L k)

end Frame
end K559
