module
public import Boxes

/-
Transfer by a rank contradiction. A function with a period of positive height
has all its values on F already on the outer boundary: maximize height in each
fiber. Finite sums retain a linear bound in the size of that boundary.

In the absence of two-torsion, independent mod-two tests on the values of v
force the doubled values to be integrally independent. Indeed a relation can
be halved, tested, and then divided through by two, indefinitely. Applying
this in a Følner window contradicts the boundary bound for twice v.
-/

@[expose] public section
noncomputable section
namespace K20
open Finset
open scoped Classical
variable {U M : Type} [Group U] [AddCommGroup M]

/-- The translates in a finite window lie in a span controlled by its boundary. -/
def Small (v : U → M) : Prop :=
  ∃ (S : Finset U) (k : ℕ), ∀ (F T : Finset U), F ⊆ T →
    (∀ x ∈ F, ∀ s ∈ S, x*s ∈ T) → ∃ L : Finset M,
      L.card ≤ k*(T.card-F.card) ∧ ∀ x ∈ F, v x ∈ Submodule.span ℤ (L : Set M)

lemma smallPeriod (v : U → M) (s : U) (e : U → ℤ)
    (he : ∀ u, e u < e (u*s)) (hv : ∀ u, v (u*s) = v u) : Small v := by
  refine ⟨{s},1,fun F T h h' => ⟨(T \ F).image v,?_,?_⟩⟩
  · rw [one_mul, ← card_sdiff_of_subset h]
    exact card_image_le
  intro x hx
  obtain ⟨y,hy,hm⟩ := (F.filter fun u => v u = v x).exists_max_image e
    ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨hy,eq⟩ := mem_filter.mp hy
  apply Submodule.subset_span
  have eq' := (hv y).trans eq
  exact mem_image.mpr ⟨y*s,mem_sdiff.mpr ⟨h' y hy s (mem_singleton_self _),
    fun hi => (he y).not_ge (hm _ (mem_filter.mpr ⟨hi,eq'⟩))⟩,eq'⟩

lemma smallZero : Small (fun _ : U => (0:M)) :=
  ⟨∅,0,fun _ _ _ _ => ⟨∅,by simp,fun _ _ => Submodule.zero_mem _⟩⟩

lemma Small.neg {v : U → M} (h : Small v) : Small (fun x => -v x) := by
  obtain ⟨S,k,h⟩ := h
  refine ⟨S,k,fun F T a b => ?_⟩
  obtain ⟨L,c,d⟩ := h F T a b
  exact ⟨L,c,fun x hx => Submodule.neg_mem _ (d x hx)⟩

lemma Small.add {v w : U → M} (h : Small v) (g : Small w) : Small (fun x => v x + w x) := by
  obtain ⟨S,k,h⟩ := h
  obtain ⟨R,l,g⟩ := g
  refine ⟨S∪R,k+l,fun F T a b => ?_⟩
  obtain ⟨L,c,d⟩ := h F T a (fun x hx s hs => b x hx s (mem_union_left _ hs))
  obtain ⟨N,m,n⟩ := g F T a (fun x hx s hs => b x hx s (mem_union_right _ hs))
  refine ⟨L∪N,by rw [add_mul]; exact (card_union_le ..).trans (Nat.add_le_add c m),?_⟩
  intro x hx
  rw [coe_union]
  exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left (d x hx))
    (Submodule.span_mono Set.subset_union_right (n x hx))

lemma indepTwo {I : Type} [Fintype I] (v : I → M)
    (f : I → M →+ ZMod 2) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0)
    (ht : ∀ x : M, x + x = 0 → x = 0) : LinearIndependent ℤ (fun i => v i + v i) := by
  have halve (g : I → ℤ) (e : ∑ i, g i • (v i + v i) = 0) : ∑ i, g i • v i = 0 := by
    apply ht
    simpa only [smul_add,Finset.sum_add_distrib] using e
  rw [Fintype.linearIndependent_iff]
  intro g e i
  suffices ∀ n : ℕ, ∀ b : I → ℤ, (∑ j, b j • (v j + v j)) = 0 → (b i).natAbs = n → b i = 0 from
    this _ g e rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb hn
    have hd (j : I) : (2:ℤ) ∣ b j := by
      have h := congrArg (f j) (halve b hb)
      apply (show (↑(b j) : ZMod 2) = 0 ↔ (2:ℤ) ∣ b j by simpa using ZMod.intCast_zmod_eq_zero_iff_dvd (b j) 2).mp
      simpa [map_sum,map_zsmul,hf,smul_ite] using h
    choose c hc using hd
    have ec : ∑ j, c j • (v j + v j) = 0 := by
      rw [← halve b hb]
      apply sum_congr rfl
      intro j _
      rw [hc j, mul_smul,two_smul,smul_add]
    rw [hc i] at hn ⊢
    rw [Int.natAbs_mul] at hn
    by_cases hz : (c i).natAbs = 0
    · simp [Int.natAbs_eq_zero.mp hz]
    · rw [ih (c i).natAbs (by norm_num at hn; omega) c ec rfl,mul_zero]

lemma hasTwo (a : Boxes U) (v : U → M) (h : Small (fun i => v i + v i))
    (f : U → M →+ ZMod 2) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0) :
    ∃ x : M, x + x = 0 ∧ x ≠ 0 := by
  by_contra! ht
  obtain ⟨S,k,h⟩ := h
  obtain ⟨F,T,he,hs,hb⟩ := a S k
  obtain ⟨L,hc,hl⟩ := h F T he hs
  let b (i : F) : Submodule.span ℤ (L : Set M) := ⟨_,hl i i.property⟩
  have hi : LinearIndependent ℤ b := by
    apply LinearIndependent.of_comp (Submodule.subtype _)
    exact indepTwo (fun i : F => v i) (fun i => f i) (by intro i j; simp [hf]) ht
  have r : F.card ≤ L.card := by
    simpa using hi.fintype_card_le_finrank.trans (finrank_span_finset_le_card L (R := ℤ))
  rw [Nat.mul_sub] at hc
  rw [add_mul,one_mul] at hb
  have := Nat.mul_le_mul_left k (card_le_card he)
  omega
