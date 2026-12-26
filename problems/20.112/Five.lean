module
public import Layers

@[expose] public section
namespace Kourovka20112.Big
universe u
open Subgroup
open scoped commutatorElement

def fifth : Subgroup Big.{u} where
  carrier := {x | x.t = 0 ∧ x.v = 0 ∧ x.n = 0 ∧ x.s = 1}
  one_mem' := ⟨rfl,rfl,rfl,rfl⟩
  mul_mem' := by
    rintro x y ⟨ht,hv,hn,hs⟩ ⟨kt,kv,kn,ks⟩
    exact ⟨by simp [ht,kt],by funext i; simp [hv,kv],by funext i; simp [hn,kn,kv], by simp [hs,ks]⟩
  inv_mem' := by
    rintro x ⟨ht,hv,hn,hs⟩
    exact ⟨by simp [ht],by funext i; simp [hv],by funext i; simp [hn,hv], by simp [hs]⟩

lemma mem_fifth {x : Big.{u}} :
    x ∈ fifth ↔ x.t = 0 ∧ x.v = 0 ∧ x.n = 0 ∧ x.s = 1 := Iff.rfl

lemma card_fifth : Nat.card fifth.{u} = 5 := by
  let e : fifth.{u} ≃ ZMod 5 := {
    toFun x := x.val.a
    invFun a := ⟨five a,rfl,rfl,rfl,rfl⟩
    left_inv x := by
      obtain ⟨ht,hv,hn,hs⟩ := mem_fifth.mp x.2
      apply Subtype.ext
      change five x.val.a = x.val
      apply Big.ext <;> simp [five,ht,hv,hn,hs]
    right_inv _ := rfl }
  exact (Nat.card_congr e).trans (Nat.card_zmod 5)

def syl : Sylow 5 Big.{u} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (IsPGroup.of_card (p := 5) (n := 1) card_fifth).toSylow (by
    have he := fifth.{u}.index_mul_card
    rw [card_fifth,orderBig] at he
    omega)

lemma perm_norm (s : S) : sectionS s ∈ normalizer (syl.{u} : Set Big) := by
  apply centralizer_le_normalizer
  refine mem_centralizer_iff.mpr ?_
  intro x hx
  obtain ⟨ht,hv,hn,hs⟩ := mem_fifth.mp hx
  change x * perm s = perm s * x
  apply Big.ext <;> simp [perm,ht,hv,hn,hs]

def root : V := ⟨![1,-1,0,0], by simp [Fin.sum_univ_four]⟩
/-- The last-layer translation by the difference of the first two basis vectors.
The flip inverts it, but it does not normalize the five-factor. -/
def bad : Big.{u} := last root

lemma bad_pow' (k : ℕ) : bad.{u} ^ k = last ⟨fun i => (k : K) * root.1 i,
    by rw [← Finset.mul_sum, root.2, mul_zero]⟩ := by
  induction k with
  | zero => rw [pow_zero]; apply Big.ext <;> simp [last]
  | succ k ih => rw [pow_succ,ih]; apply Big.ext <;> simp [bad,last,add_mul]

lemma bad_pow : bad.{u} ^ 11 = 1 := by
  rw [bad_pow']
  have h : (11 : K) = 0 := by decide
  apply Big.ext <;> simp [last,h]

lemma bad_flip : ⁅bad.{u},sectionS flip4⁆ = bad ^ 2 := by
  change ⁅bad,perm flip4⁆ = bad ^ 2
  have he : ∀ i, root.val (flip4.symm i) = -root.val i := by intro i; fin_cases i <;> decide
  apply comm_eq
  rw [pow_two]
  apply Big.ext <;> intros <;> simp [bad,last,perm,he]

lemma bad_out : bad.{u} ∉ normalizer (syl : Set Big) := by
  intro h
  have hc : five 1 ∈ (syl.{u} : Set Big) := ⟨rfl,rfl,rfl,rfl⟩
  have h' := (mem_normalizer_iff.mp h (five 1)).mp hc
  have hn := (mem_fifth.mp h').2.2.1
  have he := congrFun hn 0
  simp [bad,last,five] at he
  exact (by decide : root.val 0 + 3 * -root.val 0 ≠ 0) he

lemma bad_persistent {H : Subgroup Big.{u}} (h : normalizer (syl : Set Big) ≤ H) (hb : bad ∈ H)
    (n : ℕ) : bad ∈ third H n :=
  forced_third H sectionS (fun s => h (perm_norm s)) hb bad_flip bad_pow n

end Kourovka20112.Big
