module
public import Hyper
@[expose] public section
noncomputable section
namespace KV
open Module LinearMap Submodule
open scoped Pointwise
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {f : Dual F V} {T : End F V} {H W : Submodule F V} {k : ℕ} {x : V}

def Lev (f : Dual F V) (T : End F V) (k : ℕ) : Submodule F V where
  carrier := {x | ∀ i < k, f ((T ^ i) x) = 0}
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  zero_mem' := by intro i _; simp
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

theorem lev_iff : x ∈ Lev f T k ↔ ∀ i < k, f ((T ^ i) x) = 0 := Iff.rfl

@[simp] theorem lev_zero : Lev f T 0 = ⊤ := by ext; simp [lev_iff]
@[simp] theorem lev_one : Lev f T 1 = ker f := by ext; simp [lev_iff]

theorem lev_le {k l : ℕ} (h : k ≤ l) : Lev f T l ≤ Lev f T k :=
  fun _ hx i hi => hx i (hi.trans_le h)

theorem lev_push (hx : x ∈ Lev f T (k+1)) : T x ∈ Lev f T k := by
  intro i hi
  simpa [pow_succ] using hx (i+1) (by omega)

theorem lev_pull (hx : f x = 0) (ht : T x ∈ Lev f T k) : x ∈ Lev f T (k+1) := by
  rintro (_|i) hi
  · simpa using hx
  · simpa [pow_succ] using ht i (by omega)

theorem Stable.iter (h : Stable T W) {x : V} (hx : x ∈ W) (i : ℕ) : (T ^ i) x ∈ W := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ',End.mul_apply]; exact h _ ih

theorem Stable.lev (h : Stable T W) (hw : W ≤ ker f) (k : ℕ) : W ≤ Lev f T k :=
  fun _ hx i _ => hw (h.iter hx i)

theorem lev_head (hk : 0 < k) (hx : x ∈ Lev f T k) : f x = 0 := by simpa using hx 0 hk

theorem lev_succ_iff : x ∈ Lev f T (k+1) ↔ x ∈ Lev f T k ∧ f ((T ^ k) x) = 0 := by
  refine ⟨fun hx => ⟨lev_le (Nat.le_succ k) hx, hx k (by omega)⟩,?_⟩
  rintro ⟨hx,hy⟩ i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · exact hx i h
  · exact hy

def Tall (f : Dual F V) (T : End F V) (k : ℕ) : Prop := ∃ x ∈ Lev f T k, f ((T ^ k) x) ≠ 0

theorem Tall.prev (h : Tall f T (k+1)) : Tall f T k := by
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨T x,lev_push hx, by simpa [pow_succ] using hx'⟩

theorem Stable.of_not_tall (h : ¬Tall f T k) : Stable T (Lev f T k) := by
  intro x hx
  exact lev_push (lev_succ_iff.mpr ⟨hx,by_contradiction fun he => h ⟨x,hx,he⟩⟩)

variable [FiniteDimensional F V]

theorem Tall.hyp (h : Tall f T k) : Hyp (Lev f T (k+1)) (Lev f T k) := by
  obtain ⟨v,hv,hv'⟩ := h
  have he : Lev f T (k+1) ⊔ F ∙ v = Lev f T k := by
    refine le_antisymm (sup_le (lev_le (Nat.le_succ k)) ((span_singleton_le_iff_mem _ _).mpr hv)) ?_
    intro x hx
    let a := f ((T ^ k) x) / f ((T ^ k) v)
    refine mem_sup.mpr ⟨x-a • v,lev_succ_iff.mpr ⟨(Lev f T k).sub_mem hx ((Lev f T k).smul_mem _ hv),
      by simp [a,div_mul_cancel₀ _ hv']⟩,a • v,mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  have h' : v ∉ Lev f T (k+1) := fun hm => hv' (lev_succ_iff.mp hm).2
  exact ⟨lev_le (Nat.le_succ k), by rw [← finrank_sup_span_singleton h',he]⟩

theorem Tall.dim (h : Tall f T k) : finrank F (Lev f T (k+1)) + (k+1) = finrank F V := by
  induction k with
  | zero => have he := h.hyp.2; rw [lev_zero,finrank_top] at he; exact he
  | succ k ih => rw [← ih h.prev,← h.hyp.2]; omega

theorem Tall.lt (h : Tall f T k) : k < finrank F V := by have := h.dim; omega

theorem Hyp.dual (hh : Hyp H ⊤) : ∃ f : Dual F V, f ≠ 0 ∧ H = ker f := by
  obtain ⟨x,hx,hx'⟩ := hh.out
  obtain ⟨f,hf,hp⟩ := hh.form hx hx'
  exact ⟨f,fun h => by simp [h] at hf, by ext y; exact (hp y (mem_top)).symm⟩

omit [FiniteDimensional F V] in
theorem tall_zero (hf : f ≠ 0) : Tall f T 0 := by
  by_contra! h
  unfold Tall at h
  push Not at h
  exact hf (LinearMap.ext fun x => by simpa using h x (by simp))

theorem hyp_kernel (hf : f ≠ 0) : Hyp (ker f) ⊤ := by simpa using (tall_zero (T := 1) hf).hyp

theorem depth (hf : f ≠ 0) (T : End F V) : ∃ k, Tall f T k ∧ ¬Tall f T (k+1) := by
  have aux : ∀ n : ℕ, Tall f T n → ∃ k, Tall f T k ∧ ¬Tall f T (k+1) := by
    intro n hn
    induction d : finrank F V - n using Nat.strong_induction_on generalizing n with
    | h _ ih =>
      by_cases hh : Tall f T (n+1)
      · have := hh.lt
        exact ih _ (by omega : finrank F V - (n+1) < _) _ hh rfl
      exact ⟨n,hn,hh⟩
  exact aux _ (tall_zero hf)

theorem core_exists (hh : Hyp H ⊤) (T : End F V) : ∃ W, W ≤ H ∧ Stable T W ∧ Clear T H W := by
  obtain ⟨f,hf,rfl⟩ := hh.dual
  obtain ⟨k,_,hk⟩ := depth hf T
  exact ⟨Lev f T (k+1),fun _ hx => lev_head (by omega) hx,Stable.of_not_tall hk,
    fun _ hl hs => hs.lev hl _⟩
