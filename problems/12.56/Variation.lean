module
public import Shade

@[expose] public section
namespace Kourovka1256.Tree
open FreeGroup Set
variable {A : Type} {C : Set (FreeGroup A)} {g h : FreeGroup A}

def bad (C : Set (FreeGroup A)) (g : FreeGroup A) := {v | ¬(v ∈ C ↔ v*g ∈ C)}

def limitV (C : Set (FreeGroup A)) (g : FreeGroup A) (m : ℕ) :=
  (bad C g).Finite ∧ (bad C g).ncard ≤ m

variable {m n : ℕ}

theorem limitV.mul (hg : limitV C g m) (hh : limitV C h n) : limitV C (g*h) (m+n) := by
  have hs : bad C (g*h) ⊆ bad C g ∪ (· * g⁻¹) '' bad C h := by
    intro v hv
    by_cases he : v ∈ C ↔ v*g ∈ C
    · exact Or.inr ⟨v*g,fun he' => hv (by rw [← mul_assoc]; exact he.trans he'), mul_inv_cancel_right _ _⟩
    · exact Or.inl he
  have hf := hg.1.union (hh.1.image (· * g⁻¹))
  refine ⟨hf.subset hs,(ncard_le_ncard hs hf).trans ((ncard_union_le _ _).trans ?_)⟩
  rw [ncard_image_of_injective _ (mul_left_injective _)]
  exact Nat.add_le_add hg.2 hh.2

theorem limitV.inv (hg : limitV C g m) : limitV C g⁻¹ m := by
  have hs : bad C g⁻¹ ⊆ (· * g) '' bad C g := by
    intro v hv
    exact ⟨v*g⁻¹,fun he => hv (by rw [inv_mul_cancel_right] at he; exact he.symm),inv_mul_cancel_right _ _⟩
  have hf := hg.1.image (· * g)
  refine ⟨hf.subset hs,(ncard_le_ncard hs hf).trans ?_⟩
  rw [ncard_image_of_injective _ (mul_left_injective _)]
  exact hg.2

theorem lim_one (C : Set (FreeGroup A)) : limitV C 1 0 := by simp [limitV,bad]

theorem limitV.pow (hg : limitV C g m) (n : ℕ) : limitV C (g^n) (n*m) := by
  induction n with
  | zero => simpa using lim_one C
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hg

theorem limitV.zpow (hg : limitV C g m) (n : ℤ) : limitV C (g^n) (n.natAbs*m) := by
  cases n with
  | ofNat n => simpa using hg.pow n
  | negSucc n => simpa using (hg.pow (n+1)).inv

theorem limitV.pull (e : FreeGroup A ≃* FreeGroup A) (hg : limitV C (e g) m) :
    limitV (e ⁻¹' C) g m := by
  have hs : bad (e ⁻¹' C) g ⊆ e.symm '' bad C (e g) := by
    intro v hv
    exact ⟨e v,fun he => hv (by simp only [Set.mem_preimage,_root_.map_mul]; exact he),e.symm_apply_apply _⟩
  have hf := hg.1.image e.symm
  refine ⟨hf.subset hs,(ncard_le_ncard hs hf).trans ?_⟩
  rw [ncard_image_of_injective _ e.symm.injective]
  exact hg.2

variable [DecidableEq A]

theorem letter_bound (x : FreeGroup A) (a b : L A) :
    limitV (cone x a) (unitL b) (if b.1 = a.1 then 1 else 0) := by
  have h {v} (hv : v ∈ bad (cone x a) (unitL b)) :
      (v = x ∧ a = b) ∨ (nextV v b = x ∧ a = rev b) := by
    change ¬ (v ∈ cone x a ↔ nextV v b ∈ cone x a) at hv
    by_cases hc : v ∈ cone x a
    · have he : nextV v b = x := by_contra fun hn => hv (iff_of_true hc (stay hc hn))
      right
      refine ⟨he,direction_eq hc ?_⟩
      rw [← he]
      simpa using near (nextV v b) (rev b)
    · have hy : nextV v b ∈ cone x a := by_contra fun hn => hv (iff_of_false hc hn)
      have he : v = x := by_contra fun hn => hc (by simpa using stay hy (b := rev b) (by simpa))
      subst v
      exact Or.inl ⟨rfl,direction_eq hy (near x b)⟩
  split
  next he =>
    have hs : bad (cone x a) (unitL b) ⊆ {if a = b then x else nextV x (rev b)} := by
      intro v hv
      rcases h hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    exact ⟨(finite_singleton _).subset hs,(ncard_le_ncard hs).trans (by simp)⟩
  next he =>
    have hs : bad (cone x a) (unitL b) ⊆ ∅ := by
      intro v hv
      rcases h hv with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact (he rfl).elim
    exact ⟨finite_empty.subset hs,(ncard_le_ncard hs).trans (by simp)⟩

theorem path_bound (x : FreeGroup A) (a : L A) (p : List (L A)) :
    limitV (cone x a) (FreeGroup.mk p) ((p.map fun b => if b.1 = a.1 then 1 else 0).sum) := by
  induction p with
  | nil => exact lim_one _
  | cons b p ih => exact (letter_bound x a b).mul ih

theorem tame_pull [Fintype A] (x : FreeGroup A) (a : L A) (e : FreeGroup A ≃* FreeGroup A) :
    tame (e ⁻¹' cone x a) := by
  have h (b : L A) : (bad (e ⁻¹' cone x a) (unitL b)).Finite := by
    have h := path_bound x a (e (unitL b)).toWord
    rw [mk_toWord] at h
    exact (limitV.pull e h).1
  exact (Set.finite_iUnion h).subset (by rintro v ⟨b,hb⟩; exact mem_iUnion.mpr ⟨b,hb⟩)

end Kourovka1256.Tree
