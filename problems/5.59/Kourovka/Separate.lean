module
public import Kourovka.Paths

/-
Increasing the length detected by a finite p-group. Keep the old group as the
permutation part of a wreath product, and let the new generator also change one
lamp of order p. A nontrivial contribution at a lamp in a path must come from a
step at that lamp. The support lemma locates an endpoint of such a step by a
shorter or equal initial segment. In upgrade, a cancellation of the very first
lamp would force a return in the tail, hence an immediate reversal. This proves
the needed finite separation without a general theorem on free products.
-/

@[expose] public section
namespace K559.Route
universe v
open RegularWreathProduct
variable {D K : Type v} [Group D] [Group K] {p : ℕ}

abbrev Lamp (p : ℕ) := Multiplicative (ZMod p)

noncomputable def lit (p : ℕ) (t : K) : Lamp p ≀ᵣ K := by
  classical
  exact ⟨fun k => if k = 1 then Multiplicative.ofAdd 1 else 1, t⟩

def marker (t : K) (b : Bool) := if b then (1 : K) else t⁻¹

theorem fires (t : K) (b : Bool) (k : K) :
    (step (lit p t) b).left k ≠ 1 → k = marker t b := by
  classical
  contrapose!
  cases b <;> simp [step,marker,lit, mul_eq_one_iff_eq_inv', eq_comm] <;> tauto

theorem on [Fact p.Prime] (t : K) (b : Bool) :
    (step (lit p t) b).left (marker t b) ≠ 1 := by
  classical
  cases b <;> simp [step,marker,lit]

theorem support (p : ℕ) (j : D →* K) (t : K) (b : Bool) (w : Route D) (k : K)
    (hc : w.clean)
    (h : (ev (inl.comp j) (lit p t) w).left k ≠ 1) :
    ∃ u : Route D, u.clean ∧ u.len ≤ w.len ∧ ev j t u = k * (marker t b)⁻¹ ∧
      (∀ c, w.ok c → u.ok c) ∧ (u.len = 0 → ∃ a v, w = cons a b v ∧ u = nil a) := by
  induction w generalizing k with
  | nil => exact False.elim (h rfl)
  | cons a c w ih =>
    have r : (step (lit p t) c).right = step t c := by cases c <;> rfl
    let l := step t c
    let x := (j a * l)⁻¹ * k
    change (((inl (j a) * step (lit p t) c) * ev (inl.comp j) (lit p t) w).left k) ≠ 1 at h
    simp only [mul_left,mul_right,Pi.mul_apply,left_inl,right_inl,one_mul,r] at h
    by_cases hx : (step (lit p t) c).left ((j a)⁻¹ * k) = 1
    · rw [hx, one_mul] at h
      obtain ⟨u,hu,hlen,he,ho,_⟩ := ih x hc.2 h
      have hok : u.ok c := ho c hc.1
      refine ⟨cons a c u, ⟨hok,hu⟩, Nat.succ_le_succ hlen, ?_, (fun _ hh => hh), by simp [len]⟩
      rw [ev,he]; unfold x l; rw [← mul_assoc,mul_inv_cancel_left]
    · have hk : k = j a * marker t c := (inv_mul_eq_iff_eq_mul.mp (fires _ _ _ hx))
      rw [hk]
      by_cases hbc : b = c
      · subst c
        exact ⟨nil a, trivial, Nat.zero_le _, by simp [ev], fun _ _ => trivial, fun _ => ⟨a,w,rfl,rfl⟩⟩
      · refine ⟨cons a c (nil 1), ⟨trivial,trivial⟩, Nat.succ_le_succ (Nat.zero_le _),
          ?_, (fun _ hh => hh), by simp [len]⟩
        cases b <;> cases c <;> simp_all [step,marker,ev]

theorem upgrade [Fact p.Prime] {j : D →* K} {t : K} {n : ℕ} (hj : Function.Injective j)
    (h : short j t n) : short (inl.comp j) (lit p t) (n+1) := by
  rintro (_ | ⟨a,b,w⟩) hc hl he
  · rfl
  have r : (step (lit p t) b).right = step t b := by cases b <;> rfl
  let k := (step t b)⁻¹ * marker t b
  have hz : (ev (inl.comp j) (lit p t) w).left k ≠ 1 := by
    intro hi
    have e := congrArg (fun z : Lamp p ≀ᵣ K => z.left (j a * marker t b)) he
    simp only [ev,MonoidHom.comp_apply,mul_left,Pi.mul_apply,left_inl,right_inl,
      Pi.one_apply,one_mul,r,inv_mul_cancel_left, mul_assoc, one_left] at e
    rw [show (step t b)⁻¹ * marker t b = k from rfl, hi, mul_one] at e
    exact on t b e
  obtain ⟨u,hu,hlen,he',_,hst⟩ := support p j t (!b) w k hc.2 hz
  have he1 : ev j t u = 1 := by rw [he']; cases b <;> simp [k, step, marker]
  obtain ⟨d,v,hw,hd⟩ := hst (h u hu (hlen.trans (Nat.le_of_succ_le_succ hl)) he1)
  subst u w
  have : d = 1 := hj (he1.trans (map_one j).symm)
  have ht : b = !b := hc.1 this
  cases b <;> contradiction

theorem girth [Fact p.Prime] [Finite D] (hd : IsPGroup p D) (n : ℕ) :
    ∃ (R : Type v) (_ : Group R) (_ : Finite R) (j : D →* R) (t : R),
      Function.Injective j ∧ IsPGroup p R ∧ short j t n := by
  induction n with
  | zero => exact ⟨D, inferInstance,inferInstance, MonoidHom.id _,1,Function.injective_id,hd,
      fun _ _ hl _ => Nat.eq_zero_of_le_zero hl⟩
  | succ n ih =>
    obtain ⟨R,gR,hR,j,t,hj,hr,hs⟩ := ih
    refine ⟨Lamp p ≀ᵣ R,inferInstance,inferInstance,inl.comp j,lit p t,
      fun _ _ e => hj (congrArg RegularWreathProduct.right e), ?_,upgrade hj hs⟩
    obtain ⟨m,hm⟩ := hr.exists_card_eq
    apply IsPGroup.of_card (n := Nat.card R + m)
    rw [RegularWreathProduct.card,pow_add,← hm]
    simp [Lamp,Nat.card_eq_fintype_card]

theorem separate [Fact p.Prime] [Finite D] (hd : IsPGroup p D) (j : D →* K) (t : K)
    (hj : Function.Injective j) (hf : ∀ n, short j t n) (s : Set (spanGen j t)) (hs : s.Finite) :
    ∃ (R : Type v) (_ : Group R) (_ : Finite R) (f : spanGen j t →* R),
      IsPGroup p R ∧ ∀ x ∈ s, f x = 1 → x = 1 := by
  choose w hc he using fun x : spanGen j t => represented j t x x.property
  obtain ⟨n,hn⟩ := (hs.image (fun x => (w x).len)).exists_le
  obtain ⟨R,gR,hR,l,r,hl,hr,hs'⟩ := girth hd n
  obtain ⟨f,hf'⟩ := extend j t hj hf l r
  refine ⟨R,gR,hR,f,hr,?_⟩
  intro x hx ex
  rw [hf' (w x) x (he _).symm] at ex
  have e := hs' _ (hc x) (hn _ (Set.mem_image_of_mem _ hx)) ex
  apply Subtype.ext
  change x.val = (1 : K)
  rw [← he]
  generalize w x = u at ex e ⊢; cases u with
  | nil a =>
    change l a = 1 at ex
    simp [ev,hl (ex.trans (map_one l).symm)]
  | cons => simp [len] at e
end K559.Route
