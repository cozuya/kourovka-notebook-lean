module
public import Mathlib

@[expose] public section
namespace Kourovka1256.Tree
open FreeGroup

abbrev L (A : Type) := A × Bool
variable {A : Type}

def rev (a : L A) : L A := (a.1,!a.2)

@[simp] theorem rev_rev (a : L A) : rev (rev a) = a := by simp [rev]
@[simp] theorem rev_ne (a : L A) : rev a ≠ a := by rcases a with ⟨x,b⟩; simp [rev]

def unitL (a : L A) := FreeGroup.mk [a]
@[simp] theorem unit_rev (a : L A) : unitL (rev a) = (unitL a)⁻¹ := rfl

def nextV (x : FreeGroup A) (a : L A) := x * unitL a

@[simp] theorem back (x : FreeGroup A) (a : L A) : nextV (nextV x a) (rev a) = x := by
  simp [nextV]

variable [DecidableEq A]

def level (x y : FreeGroup A) := (y⁻¹ * x).toWord.length

def cone (x : FreeGroup A) (a : L A) : Set (FreeGroup A) :=
  {y | (x⁻¹ * y).toWord.head? = some a}

variable {x y w : FreeGroup A} {a b : L A}

@[simp] theorem not_self (x : FreeGroup A) (a : L A) : x ∉ cone x a := by simp [cone]

theorem direction_eq (ha : y ∈ cone x a) (hb : y ∈ cone x b) : a = b :=
  Option.some.inj (Eq.trans (Eq.symm ha) hb)

theorem dir_other (h : y ∈ cone x a) (he : a ≠ b) : y ∉ cone x b := fun hh => he (direction_eq h hh)

theorem direction (h : y ≠ x) : ∃ a : L A, y ∈ cone x a := by
  have hn : (x⁻¹ * y).toWord ≠ [] := by simp [toWord_eq_nil_iff,inv_mul_eq_one,h.symm]
  exact ⟨_,List.head?_eq_some_head hn⟩

@[simp] theorem near (x : FreeGroup A) (a : L A) : nextV x a ∈ cone x a := by
  simp [cone,nextV,unitL,FreeGroup.toWord_mk]

theorem back_word (x y : FreeGroup A) (a : L A) :
    ((nextV x a)⁻¹ * y).toWord = if (x⁻¹ * y).toWord.head? = some a then (x⁻¹ * y).toWord.tail
      else rev a :: (x⁻¹ * y).toWord := by
  rw [nextV,mul_inv_rev,mul_assoc,← unit_rev]
  rcases a with ⟨i,b⟩
  simp only [unitL,rev,toWord_mk_mul_eq,Bool.not_not]

theorem inside (h : y ∈ cone x a) : level y (nextV x a) < level y x := by
  have hh : (x⁻¹ * y).toWord.head? = some a := h
  unfold level
  rw [back_word,ite_eq_left hh]
  cases he : (x⁻¹ * y).toWord <;> simp_all

theorem outside (h : y ∉ cone x a) : level y (nextV x a) = level y x + 1 ∧
    y ∈ cone (nextV x a) (rev a) := by
  have hh : (x⁻¹ * y).toWord.head? ≠ some a := h
  simp only [level,cone,Set.mem_ofPred_eq,back_word,hh,ite_false,List.length_cons,List.head?_cons]
  trivial

theorem compl (x : FreeGroup A) (a : L A) : (cone x a)ᶜ = cone (nextV x a) (rev a) := by
  ext y
  apply Iff.intro (fun h => (outside h).2)
  intro h h'
  have h1 := inside h
  rw [back] at h1
  exact (not_lt.mpr (inside h').le) h1

theorem up_level {y : FreeGroup A} {a : L A} (hx : x ∈ cone y a) (hw : w ∉ cone y a) :
    level x y ≤ level x w ∧ (y ≠ w → level x y < level x w) := by
  by_cases h : w = y
  · subst w; simp
  obtain ⟨b,hb⟩ := direction h
  have hn : x ∉ cone y b := dir_other hx (fun h => hw (h ▸ hb))
  have h1 := outside hn
  have h2 : w ∉ cone (nextV y b) (rev b) := by rw [← compl]; simpa
  have h3 := (up_level h1.2 h2).1
  rw [h1.1] at h3
  exact ⟨by omega,fun _ => by omega⟩
termination_by level w y
decreasing_by exact inside hb

theorem level_ne (h : x ≠ y) : 0 < level x y := by
  unfold level
  exact List.length_pos_of_ne_nil (by simp [toWord_eq_nil_iff,inv_mul_eq_one,h.symm])

theorem stay (h : y ∈ cone x a) {b : L A} (hne : nextV y b ≠ x) : nextV y b ∈ cone x a := by
  by_contra hn
  have hd : y ≠ x := fun e => not_self x a (e ▸ h)
  have h1 := (up_level h hn).2 hne.symm
  have h2 := (outside (not_self y b)).1
  have h3 := level_ne hd
  rw [show level y y = 0 by simp [level]] at h2
  omega

theorem crosses {y : FreeGroup A} (hx : y ∈ cone x a) (hw : w ∉ cone x a) :
    ∀ b, w ∈ cone y b → x ∈ cone y b := by
  intro b hb
  by_contra hn
  have hy : nextV y b ∈ cone x a := stay hx (fun h => hn (h ▸ near y b))
  obtain ⟨d,hd⟩ := direction (show w ≠ nextV y b from fun he => hw (he ▸ hy))
  have hd' := direction_eq (crosses hy hw d hd) (outside hn).2
  rw [hd',← compl] at hd
  exact hd hb
termination_by level w y
decreasing_by apply inside; assumption

theorem sector_subset (hx : y ∈ cone x a) (hy : x ∈ cone y b) : (cone y b)ᶜ ⊆ cone x a := by
  intro z hz
  by_contra hn
  obtain ⟨c,hc⟩ := direction (show z ≠ y from fun he => hn (he ▸ hx))
  exact hz (direction_eq (crosses hx hn _ hc) hy ▸ hc)

theorem nested (hx : y ∈ cone x a) (hy : x ∉ cone y b) : cone y b ⊆ cone x a := by
  intro z hz
  by_contra hn
  exact hy (crosses hx hn _ hz)

theorem cone_infinite (x : FreeGroup A) (a : L A) : (cone x a).Infinite := by
  let s (n : ℕ) := x * (unitL a) ^ n
  have h (n : ℕ) : level x (s (n+1)) = n+1 ∧ s (n+1) ∈ cone x a ∧
      x ∈ cone (s (n+1)) (rev a) := by
    induction n with
    | zero =>
      have hx := outside (not_self x a)
      rw [show level x x = 0 by simp [level]] at hx
      simpa only [s,nextV, Nat.zero_add,pow_one] using And.intro hx.1 (And.intro (near x a) hx.2)
    | succ n ih =>
      have h1 := outside (dir_other ih.2.2 (rev_ne a))
      have he : s (n+1+1) = nextV (s (n+1)) a := by simp [s,nextV,pow_succ,mul_assoc]
      rw [he]
      refine ⟨by rw [h1.1,ih.1],stay ih.2.1 ?_,h1.2⟩
      intro hh
      exact not_self _ _ (hh ▸ h1.2 : x ∈ cone x (rev a))
  apply Set.infinite_of_injective_forall_mem (f := fun n => s (n+1))
  · intro i j hij
    have hh := congrArg (level x) hij
    change level x (s (i+1)) = level x (s (j+1)) at hh
    rw [(h i).1,(h j).1] at hh; omega
  · exact fun n => (h n).2.1

end Kourovka1256.Tree
