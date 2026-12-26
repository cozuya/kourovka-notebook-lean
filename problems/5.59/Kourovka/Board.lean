module
public import Kourovka.Sample
public import Kourovka.Lift

@[expose] public section
namespace K559
universe v
open Equiv Route
variable {H K X : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}
variable {F : Frame A B g K} {p q n : ℕ} {I : Type}

structure Board (F : Frame A B g K) (p q : ℕ) (X : Type v) where
  h : H →* Perm X
  P : Subgroup (Perm X)
  Q : Subgroup (Perm X)
  hp : IsPGroup p P
  hq : IsPGroup q Q
  ha : ∀ a ∈ A, h a ∈ P
  hb : ∀ b ∈ B, h b ∈ Q
  t : Perm X
  s : Perm X
  ht : t ∈ P
  hs : s ∈ Q

namespace Frame
abbrev s (F : Frame A B g K) := F.f g⁻¹ * F.t
end Frame

/-- The labels locally follow the three given actions. -/
structure Atlas (F : Frame A B g K) (p q : ℕ) (X : Type v) (I : Type) (n : ℕ)
    extends Board F p q X where
  L : X → K → I
  clear : ∀ x, F.Clear (size n) (L x)
  ah : ∀ a x, F.Same (size n) (L (h a x)) (look (L x) (F.f a⁻¹))
  atT : ∀ x, F.Same (size n) (L (t x)) (look (L x) F.t)
  atS : ∀ x, F.Same (size n) (L (s x)) (look (L x) F.s)

namespace Frame
variable {c : ℕ} {L : X → K → Fin c}

theorem align {D : Type v} [Group D] [Finite D]
    (j : D →* K) (hj : Function.Injective j) (hs : ∀ d, F.Small (j d))
    (hL : ∀ x : X, F.Clear (n+2) (L x)) (a b : D →* Perm X)
    (ha : ∀ d x, F.Same (n+1) (L (a d x)) (look (L x) (j d⁻¹)))
    (hb : ∀ d x, F.Same (n+1) (L (b d x)) (look (L x) (j d⁻¹))) :
    ∃ e : Perm X, (∀ x, F.Same n (L (e x)) (L x)) ∧ ∀ d, carry e (a d) = b d := by
  let := Fintype.ofFinite D
  choose m _ hm using fun x : X => Finset.exists_min_image Finset.univ (fun d => L x (j d)) Finset.univ_nonempty

  have fixed (f : D →* Perm X) (h : ∀ d x, F.Same (n+1) (L (f d x)) (look (L x) (j d⁻¹)))
      (d : D) (x) : m (f d x) = d * m x := by
    have ev (u) : L (f d x) (j u) = L x (j (d⁻¹*u)) := by
      rw [map_mul]; exact h _ _ (grow (by omega : 1 ≤ n+1) (hs _).inB)
    apply hj
    apply hL (f d x) (grow (by omega : 1 ≤ n+2) (hs _).inB) (grow (by omega) (hs _).inB)
    apply le_antisymm (hm _ _ (Finset.mem_univ _))
    rw [ev,ev,inv_mul_cancel_left]
    exact hm x _ (Finset.mem_univ _)
  let T (r s : D →* Perm X) (x : X) := s (m x) (r (m x)⁻¹ x)
  have go (r s : D →* Perm X) (hr : ∀ d x, m (r d x) = d * m x)
      (ht : ∀ d x, m (s d x) = d * m x) (x) : m (T r s x) = m x := by
    unfold T; rw [ht,hr,inv_mul_cancel,mul_one]
  have rev (r s : D →* Perm X) (hr : ∀ d x, m (r d x) = d * m x)
      (ht : ∀ d x, m (s d x) = d * m x) (x) : T s r (T r s x) = x := by
    unfold T at *
    rw [go r s hr ht]
    simp
  let e : Perm X := ⟨T a b, T b a,rev a b (fixed a ha) (fixed b hb),rev b a (fixed b hb) (fixed a ha)⟩
  refine ⟨e, ?_, ?_⟩
  · intro x
    apply (hb (m x) (a (m x)⁻¹ x) |>.cut (Nat.le_succ n)).trans
    have u := (ha (m x)⁻¹ x).shift (hs (m x)⁻¹)
    simpa using u
  intro d
  apply Equiv.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change e (a d (e.symm (e x))) = b d (e x)
  rw [symm_apply_apply]
  change T a b (a d x) = b d (T a b x)
  simp only [T, fixed a ha, mul_inv_rev, ← Perm.mul_apply]
  simp [mul_assoc]

end Frame
end K559
