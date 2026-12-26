module
public import Scalars
@[expose] public section
noncomputable section

/-
From local commutations to the full additive groups. Translating the
commutation at distance n+1 by Y leaves just one unknown pair at distance
n+2. This yields a map out of the polynomial ring. To pass to the localization,
compare elements after multiplying by all sufficiently large powers of the
denominator, using the corresponding automorphism on the target side.
-/
namespace K745
open Polynomial MulAut Filter
variable {G J : Type} [Group G] {x y a b : G}

theorem corner (e : Commute (x*y) (a*b)) (h : Commute x a) (k : Commute y b) (l : Commute y a) :
    Commute x b := by
  have d := e.mul_left (l.mul_right k).inv_left
  rw [mul_inv_cancel_right] at d
  have t := h.inv_right.mul_right d
  rwa [inv_mul_cancel_left] at t

variable (s : Q →* MulAut G) (u : J → G)

structure RowRels : Prop where
  cube : ∀ i, u i ^ 3 = 1
  step : ∀ i, s Yq (u i) = u i * s Xq (u i)
  cm : ∀ i j, Commute (u i) (u j)
  next : ∀ i j, Commute (u i) (s Xq (u j))

theorem commuteAction (a b : Q) (x : G) : s a (s b x) = s b (s a x) := by
  rw [← MulAut.mul_apply,← map_mul,mul_comm, map_mul,MulAut.mul_apply]

theorem baum (h : RowRels s u) (i j : J) (m n : ℕ) :
    Commute (s (Xq^m) (u i)) (s (Xq^n) (u j)) := by
  have step (i j : J) (n : ℕ) : Commute (u i) (s (Xq^n) (u j)) := by
    induction n using Nat.twoStepInduction with
    | zero => rw [pow_zero,map_one,MulAut.one_apply]; exact h.cm i j
    | one => rw [pow_one]; exact h.next i j
    | more n hn hp =>
      have next (m : ℕ) : s (Xq^(m+1)) (u j) = s Xq (s (Xq^m) (u j)) := by
        rw [pow_succ',map_mul,MulAut.mul_apply]
      refine corner (y := s Xq (u i)) (a := s (Xq^(n+1)) (u j)) ?_ hp ?_ ?_
      · have e := hp.map (s Yq)
        rw [h.step i, commuteAction s Yq, h.step j,map_mul,commuteAction s _ Xq,← next] at e
        exact e
      · rw [next]; exact hp.map _
      · rw [next]; exact hn.map _
  have le (i j : J) (m n : ℕ) (e : m ≤ n) : Commute (s (Xq^m) (u i)) (s (Xq^n) (u j)) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [pow_add,map_mul,MulAut.mul_apply]; exact (step i j n).map _
  exact (le_total m n).elim (le i j m n) (fun h => (le j i n m h).symm)

theorem polyAct (h : RowRels s u) (i : J) : ∃ f : A → G,
    (∀ x y, f (x+y) = f x * f y) ∧ f 1 = u i ∧
    (∀ x, f (X*x) = s Xq (f x)) ∧ (∀ x, f ((1+X)*x) = s Yq (f x)) := by
  let g (m : ℕ) (a : Z) := s (Xq^m) (u i) ^ a.val
  have ga (m : ℕ) (a b : Z) : g m (a+b) = g m a * g m b := by
    unfold g; rw [← pow_add]
    rcases lt_or_ge (a.val+b.val) 3 with lt|ge
    · rw [ZMod.val_add_of_lt lt]
    rw [ZMod.val_add_of_le ge]
    have e : s (Xq^m) (u i) ^ 3 = 1 := by rw [← map_pow,h.cube,map_one]
    conv => rhs; rw [← Nat.sub_add_cancel ge,pow_add,e,mul_one]
  obtain ⟨l,la,le⟩ := fsLift g ga (fun m n a b => ((baum s u h i i m n).pow_left _).pow_right _)
  let f (p : A) := l (AddMonoidAlgebra.coeffAddEquiv (Polynomial.toFinsuppIso Z p))
  have fa (p q) : f (p+q) = f p * f q := by unfold f; rw [map_add,map_add,la]
  have fm (m : ℕ) (b : Z) : f (monomial m b) = g m b := by
    unfold f; rw [toFinsuppIso_apply,toFinsupp_monomial]; exact le _ _
  refine ⟨f,fa,?_,?_,?_⟩
  · have e := fm 0 1; unfold g at e; rwa [← X_pow_eq_monomial,pow_zero,pow_zero,map_one,MulAut.one_apply,
      ZMod.val_one,pow_one] at e
  · intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [mul_add,fa,fa,ha,hb,map_mul]
    | monomial m b => rw [X_mul_monomial,fm,fm] ; unfold g; rw [pow_succ',map_mul,MulAut.mul_apply,map_pow (s Xq)]
  intro p
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add,fa,fa,ha,hb,map_mul]
  | monomial m b =>
    rw [add_mul,one_mul,X_mul_monomial,fa,fm,fm]
    unfold g; rw [pow_succ,map_mul,MulAut.mul_apply,
      map_pow (s Yq),commuteAction s Yq,h.step,map_mul,Commute.mul_pow ((h.next i i).map (s _))]

theorem localAct (f : A → G) (fa : ∀ x y, f (x+y) = f x * f y)
    (fx : ∀ x, f (X*x) = s Xq (f x)) (fy : ∀ x, f ((1+X)*x) = s Yq (f x)) :
    ∃ l : R → G, (∀ x y, l (x+y) = l x * l y) ∧ l 1 = f 1 ∧
      ∀ q x, l (mon q * x) = s q (l x) := by
  let d := Xq*Yq
  let P (x : R) (g : G) := ∀ᶠ n : ℕ in atTop, ∃ a, x * am denom ^ n = am a ∧ s (d^n) g = f a
  have more (x : R) (g : G) (n : ℕ) (a : A) (h : x * am denom ^ n = am a) (e : s (d^n) g = f a) :
      P x g := by
    filter_upwards [eventually_ge_atTop n] with m hm
    induction m,hm using Nat.le_induction with
    | base => exact ⟨a,h,e⟩
    | succ m _ ih =>
      obtain ⟨b,hb,eb⟩ := ih
      refine ⟨denom*b,by rw [pow_succ,← mul_assoc,hb,map_mul,mul_comm],?_⟩
      rw [pow_succ',map_mul,MulAut.mul_apply,eb,show d = Xq*Yq from rfl,map_mul,MulAut.mul_apply,
        show denom*b = X*((1+X)*b) from mul_assoc ..,fx,fy]
  have ex (x : R) : ∃ g, P x g := by
    obtain ⟨n,a,h⟩ := IsLocalization.Away.surj denom x
    exact ⟨_,more x _ n a h ((s (d^n)).apply_symm_apply _)⟩
  choose l hl using ex
  have unique {x : R} {g : G} (hg : P x g) : l x = g := by
    obtain ⟨m,⟨a,ha,ea⟩,b,hb,eb⟩ := ((hl x).and hg).exists
    apply (s (d^m)).injective; rw [ea,eb,ainj (ha.symm.trans hb)]
  let H (q : Q) := ∀ x, l (mon q * x) = s q (l x)
  have gen (q : Q) (a : A) (eq : mon q = am a) (act : ∀ x, f (a*x) = s q (f x)) : H q := by
    intro x; apply unique
    filter_upwards [hl x] with n hn
    obtain ⟨b,hb,eb⟩ := hn
    exact ⟨a*b,by rw [mul_assoc,hb,eq,map_mul],by rw [commuteAction,eb,act]⟩
  have base : H 1 := by intro x; rw [map_one,map_one,one_mul,MulAut.one_apply]
  have mul (p q) (a : H p) (b : H q) : H (p*q) := by
    intro x; rw [map_mul,mul_assoc,a,b,map_mul,MulAut.mul_apply]
  have inv (p) (a : H p) : H p⁻¹ := by
    intro x; apply (s p).injective
    rw [← a,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,← MulAut.mul_apply,
      ← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
  have pw (q) (a : H q) (n : ℕ) : H (q^n) := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n h => rw [pow_succ]; exact mul _ _ h a
  have zp (q) (a : H q) (n : ℤ) : H (q^n) := by
    cases n with
    | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact pw q a n
    | negSucc n => rw [zpow_negSucc]; exact inv _ (pw q a _)
  refine ⟨l,?_,unique (more _ _ 0 1 (by simp) (by simp)),?_⟩
  · intro x y; apply unique
    filter_upwards [hl x,hl y] with n hx hy
    obtain ⟨a,ha,ea⟩ := hx; obtain ⟨b,hb,eb⟩ := hy
    exact ⟨a+b,by rw [add_mul,ha,hb,map_add],by rw [map_mul,ea,eb,fa]⟩
  intro q; change H q
  rw [← qform q]; exact mul _ _ (zp _ (gen _ _ mon_X fx) _) (zp _ (gen _ _ (by rw [mon_Y,map_add,map_one]) fy) _)
