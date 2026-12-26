module
public import Mathlib

/-
A right Følner condition with an explicit outer window T. For an abelian group
the images of boxes have polynomially bounded size, so they cannot grow by a
fixed ratio at every step. In an extension, take boxes downstairs first and
then include all the changes of representatives among the steps upstairs.
-/

@[expose] public section
noncomputable section
namespace K20
open Finset Filter
open scoped Classical

variable {U : Type} [Group U]

def Boxes (U : Type) [Group U] : Prop :=
  ∀ (S : Finset U) (k : ℕ), ∃ F T : Finset U, F ⊆ T ∧
    (∀ x ∈ F, ∀ s ∈ S, x * s ∈ T) ∧ k * T.card < (k+1) * F.card

lemma boxSeq [IsMulCommutative U] (S : Finset U) :
    ∃ B : ℕ → Finset U, ∀ n, (0 < n → (B n).Nonempty) ∧ B n ⊆ B (n+1) ∧
      (∀ x ∈ B n, ∀ s ∈ S, x * s ∈ B (n+1)) ∧ (B n).card ≤ n ^ S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => {1}, by simp⟩
  | @insert s S hs ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨fun n => image₂ (fun x (i : ℕ) => x * s^i) (B n) (range n), ?_⟩
    intro n
    obtain ⟨hn,hm,ha,hc⟩ := h n
    refine ⟨?_,?_,?_, (card_image₂_le ..).trans ?_⟩
    · intro hn0
      obtain ⟨x,hx⟩ := hn hn0
      exact ⟨_,mem_image₂.mpr ⟨x,hx,0,mem_range.mpr hn0,rfl⟩⟩
    · intro x hx
      obtain ⟨y,hy,i,hi,rfl⟩ := mem_image₂.mp hx
      exact mem_image₂.mpr ⟨y,hm hy,i,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),rfl⟩
    · intro x hx a ha'
      obtain ⟨y,hy,i,hi,rfl⟩ := mem_image₂.mp hx
      rcases mem_insert.mp ha' with rfl|h'
      · exact mem_image₂.mpr ⟨y,hm hy,i+1, mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)), by rw [pow_succ,mul_assoc]⟩
      · exact mem_image₂.mpr ⟨y*a,ha y hy a h', i,
          mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),by rw [mul_assoc, mul_assoc, IsMulCommutative.is_comm.comm a]⟩
    · rw [card_insert_of_notMem hs, card_range,pow_succ]
      exact Nat.mul_le_mul_right _ hc

lemma boxesAb [IsMulCommutative U] : Boxes U := by
  intro S k
  obtain ⟨B,h⟩ := boxSeq S
  by_cases hk : k = 0
  · subst k
    exact ⟨B 1,B 2,(h 1).2.1,(h 1).2.2.1,by simpa using ((h 1).1 (by decide)).card_pos⟩
  let r := ((k : ℝ) + 1) / k
  have hk' : (0:ℝ) < k := by positivity
  have hr : 1 < r := (one_lt_div hk').mpr (by linarith)
  by_contra! hbad
  have lower (n : ℕ) : r ^ n ≤ (B (n+1)).card := by
    induction n with
    | zero => simpa using (show (1 : ℝ) ≤ (B 1).card by exact_mod_cast ((h 1).1 (by decide)).card_pos)
    | succ n ih =>
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ r)).trans ?_
      dsimp [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ hk',mul_comm _ (k:ℝ)]
      exact_mod_cast hbad (B (n+1)) (B (n+2)) (h _).2.1 (h _).2.2.1
  obtain ⟨n,hn,hlt⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_pow_const_div_const_pow_of_one_lt S.card hr).eventually
      (gt_mem_nhds (by positivity : 0 < r⁻¹)))).exists
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hr0 : 0 < r := by linarith
  have hu : ((m+1 : ℕ) : ℝ) ^ S.card < r^m := by
    simpa [pow_succ,mul_left_comm,hr0.ne'] using (div_lt_iff₀ (pow_pos hr0 (m+1))).mp hlt
  exact hu.not_ge ((lower m).trans (by exact_mod_cast (h _).2.2.2))

lemma boxesExt {V : Type} [Group V] (p : U →* V) (hp : Function.Surjective p)
    (a : Boxes V) (b : Boxes p.ker) : Boxes U := by
  intro S k
  let m := 3*k+1
  obtain ⟨F,T,hf,hs,ht⟩ := a (S.image p) m
  choose r hr using hp
  let c (xs : V × U) : p.ker := ⟨r xs.1 * xs.2 * (r (xs.1 * p xs.2))⁻¹,
    by simp [MonoidHom.mem_ker,hr]⟩
  obtain ⟨G,W,hg,hd,hw⟩ := b ((F ×ˢ S).image c) m
  let f (yx : p.ker × V) := yx.1.val * r yx.2
  have fi : Function.Injective f := by
    rintro ⟨y,x⟩ ⟨z,w⟩ he
    have : x = w := by simpa [f,hr,MonoidHom.mem_ker.mp y.property,
      MonoidHom.mem_ker.mp z.property] using congrArg p he
    subst w
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  refine ⟨(G ×ˢ F).image f,(W ×ˢ T).image f,image_mono f (product_subset_product hg hf),?_,?_⟩
  · intro x hx s he
    obtain ⟨⟨y,u⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hu⟩ := mem_product.mp hy
    refine mem_image.mpr ⟨(y*c (u,s),u*p s),mem_product.mpr ⟨hd y hy _
      (mem_image_of_mem c (mem_product.mpr ⟨hu,he⟩)), hs u hu _ (mem_image_of_mem _ he)⟩,?_⟩
    simp [f,c,mul_assoc]
  · rw [card_image_of_injective _ fi,card_image_of_injective _ fi,card_product,card_product]
    have e := Nat.mul_lt_mul_of_lt_of_lt hw ht
    have he : k * (m+1)^2 < (k+1) * m^2 := by dsimp [m]; nlinarith [Nat.zero_le (k^2)]
    apply lt_of_mul_lt_mul_left (a := m^2) _ (by positivity)
    calc
      m^2*(k*(W.card*T.card)) = k * (m * W.card * (m * T.card)) := by ring
      _ ≤ k * ((m+1) * G.card * ((m+1) * F.card)) := Nat.mul_le_mul_left _ e.le
      _ = k * (m+1)^2 * (G.card * F.card) := by ring
      _ < (k+1)*m^2*(G.card*F.card) := Nat.mul_lt_mul_of_pos_right he (Nat.mul_pos (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hw)) (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt ht)))
      _ = _ := by ring

lemma boxesTwo (h : derivedSeries U 2 = ⊥) : Boxes U := by
  refine boxesExt (Abelianization.of (G := U)) (QuotientGroup.mk_surjective) boxesAb ?_
  rw [Abelianization.ker_of]
  have := Subgroup.commutator_self_eq_bot_iff.mp (show ⁅commutator U,commutator U⁆ = ⊥ from h)
  exact boxesAb
