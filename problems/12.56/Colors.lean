module
public import Mathlib

@[expose] public section
namespace Kourovka1256.Colors
open Classical

abbrev Pattern := ℤ → Prop
abbrev Tag := List (Pattern × ℕ)
abbrev Label := Pattern × Tag
abbrev Lamp := Label × ℤ
abbrev Row (a : ℕ) := Label × Fin a

def color (p : Lamp) := p.1.1 p.2

def mark (f : Pattern) (z : ℤ) : Lamp := ((f,[]), z)

def move (k : ℤ) : Equiv.Perm Lamp := Equiv.prodCongr (Equiv.refl _) (Equiv.addLeft k)

theorem move_act (k : ℤ) (p : Lamp) : move k p = (p.1,k + p.2) := rfl

variable {a c : ℕ}

/-- Stride-a coordinates with arbitrary offset. -/
def grid (ha : 0 < a) (b : ℕ) : (Row a × ℤ) ≃ Lamp where
  toFun x := (x.1.1, x.1.2.val + (a:ℤ) * x.2 + b)
  invFun p := ((p.1, ⟨((p.2-b) % (a:ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr (Int.emod_lt_of_pos _ (by positivity))⟩),
      (p.2-b) / a)
  left_inv := by
    rintro ⟨⟨l,i⟩,z⟩
    have hi : (i.val:ℤ) < a := by exact_mod_cast i.isLt
    simp only [add_sub_cancel_right, Int.add_mul_ediv_left _ _ (by positivity : (a:ℤ) ≠ 0),
      Int.ediv_eq_zero_of_lt (by positivity) hi, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) hi,zero_add,Int.toNat_natCast]
  right_inv := by
    intro p
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (a:ℤ) ≠ 0)),
      Int.emod_add_mul_ediv,sub_add_cancel]

theorem grid_succ (ha : 0 < a) (b : ℕ) (r : Row a) (z : ℤ) :
    grid ha b (r,z+1) = move a (grid ha b (r,z)) := by
  rw [move_act]
  simp [grid]
  ring

def view (ha : 0 < a) (b : ℕ) (r : Row a) (z : ℤ) := color (grid ha b (r,z))

/-- Store the old pattern and residue in the tag so the new row is unique. -/
theorem inject_rows (ha : 0 < a) (hc : 0 < c) (b d : ℕ) :
    ∃ f : Row a → Row c, Function.Injective f ∧ ∀ r, view ha b r = view hc d (f r) := by
  let f (r : Row a) : Row c :=
    ((fun z => view ha b r ((z-d)/c), (r.1.1,r.2.val)::r.1.2),⟨0,hc⟩)
  refine ⟨f,?_,?_⟩
  · rintro ⟨⟨u,t⟩,i⟩ ⟨⟨v,s⟩,j⟩ he
    have hf := congrArg (fun x : Row c => x.1.2) he
    simp only [f,List.cons.injEq,Prod.mk.injEq] at hf
    exact Prod.ext (Prod.ext hf.1.1 hf.2) (Fin.ext hf.1.2)
  · intro r
    funext z
    change _ = view ha b r (((↑(0:ℕ) + (c:ℤ) * z + d) - d)/c)
    rw [Nat.cast_zero,zero_add,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by positivity)]

theorem biject_rows (ha : 0 < a) (hc : 0 < c) (b d : ℕ)
    (r : Row a) (s : Row c) (hrs : view ha b r = view hc d s) :
    ∃ f : Row a ≃ Row c, f r = s ∧ ∀ i, view ha b i = view hc d (f i) := by
  obtain ⟨_,hf,hf'⟩ := inject_rows ha hc b d
  obtain ⟨_,hg,hg'⟩ := inject_rows hc ha d b
  obtain ⟨u,hu,he⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun i j => view ha b i = view hc d j) hf' (fun j => (hg' j).symm)
  refine ⟨(Equiv.ofBijective u hu).trans (Equiv.swap (u r) s), Equiv.swap_apply_left _ _,?_⟩
  intro i
  rw [he i]
  change _ = view hc d (Equiv.swap (u r) s (u i))
  have heq := (he r).symm.trans hrs
  by_cases h : u i = u r
  · rw [h,Equiv.swap_apply_left]; exact heq
  by_cases h' : u i = s
  · rw [h',Equiv.swap_apply_right]; exact heq.symm
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem controller (ha : 0 < a) (hc : 0 < c) (b d : ℕ) (u v : Pattern)
    (h : ∀ i : ℤ, u (a*i+b) ↔ v (c*i+d)) :
    ∃ t : Equiv.Perm Lamp, (∀ p, color p = color (t p)) ∧
      (∀ p, t (move a p) = move c (t p)) ∧ t (mark u b) = mark v d := by
  let r : Row a := ((u,[]),⟨0,ha⟩)
  let s : Row c := ((v,[]),⟨0,hc⟩)
  have he : view ha b r = view hc d s := by
    funext i; apply propext; simpa [view,grid,r,s,color] using h i
  obtain ⟨f,hf,hf'⟩ := biject_rows ha hc b d r s he
  let t := (grid ha b).symm.trans ((Equiv.prodCongr f (Equiv.refl ℤ)).trans (grid hc d))
  have ht (i : Row a) (z : ℤ) : t (grid ha b (i,z)) = grid hc d (f i,z) := by simp [t]
  refine ⟨t,?_,?_,?_⟩
  · intro p
    obtain ⟨⟨i,z⟩,rfl⟩ := (grid ha b).surjective p
    rw [ht]; exact congrFun (hf' i) z
  · intro p
    obtain ⟨⟨i,z⟩,rfl⟩ := (grid ha b).surjective p
    rw [← grid_succ,ht,ht,grid_succ]
  · have h0 := ht r 0
    rw [hf] at h0
    simpa [grid,r,s,mark] using h0

end Kourovka1256.Colors
