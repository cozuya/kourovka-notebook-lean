module
public import Kourovka.Rank
public import Mathlib.Logic.Equiv.Fintype

/-
For one tested action the chart at a group element r has entries indexed by k
in a finite ball. Identify the entry at (r f(u), k) with that at (r, j(u) k).
There are no repetitions in a row by the test, or in a column by injectivity of
j. Thus each entry conflicts with at most the square of the ball size many
entries. Colour greedily and extend each row to a permutation of the palette.
Acting also on the palette permutations lets the three actions use exactly the
same readout function on an enlarged finite set.
-/

@[expose] public section
namespace K559
universe v
open Equiv

theorem latin {U V W : Type v} [Finite U] [Finite V] [Nonempty U]
    (a : U → V → W) (row : ∀ u, Function.Injective (a u))
    (col : ∀ v, Function.Injective fun u => a u v)
    (n : ℕ) (hn : Nat.card V ^ 2 < n) :
    ∃ c : W → Fin n, ∀ u, Function.Injective fun v => c (a u v) := by
  classical
  let := Fintype.ofFinite V
  have aux (s : Set W) (hs : s.Finite) :
      ∃ c : W → Fin n, ∀ u v w, a u v ∈ s → a u w ∈ s → c (a u v) = c (a u w) → v = w := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨fun _ => ⟨0,by omega⟩,fun _ _ _ h => False.elim h⟩
    | @insert x s hx hs ih =>
      obtain ⟨c,hc⟩ := ih
      let f (p : V × V) := c (a (Function.invFun (fun u => a u p.1) x) p.2)
      have hns : ¬ Function.Surjective f := fun hf => by
        have h := Fintype.card_le_of_surjective f hf
        simp [Fintype.card_prod] at h
        rw [Nat.card_eq_fintype_card,sq] at hn
        omega
      unfold Function.Surjective at hns
      push Not at hns
      obtain ⟨k,hk⟩ := hns

      have miss (u v w) (h : a u v = x) : c (a u w) ≠ k := by
        subst x
        have h' := hk (v,w)
        simpa [f, Function.leftInverse_invFun (col v) u] using h'
      refine ⟨Function.update c x k, ?_⟩
      intro u v w hv hw e
      by_cases h : a u v = x
      · by_cases h' : a u w = x
        · exact row _ (h.trans h'.symm)
        rw [Function.update_of_ne h',h,Function.update_self] at e
        exact False.elim (miss _ _ _ h e.symm)
      rw [Function.update_of_ne h] at e
      by_cases h' : a u w = x
      · rw [h',Function.update_self] at e
        exact False.elim (miss _ _ _ h' e)
      rw [Function.update_of_ne h'] at e
      exact hc _ _ _ (hv.resolve_left h) (hw.resolve_left h') e
  obtain ⟨c,hc⟩ := aux _ (Set.finite_range (Function.uncurry a))
  exact ⟨c,fun u v w => hc u v w ⟨(u,v),rfl⟩ ⟨(u,w),rfl⟩⟩

variable {D K R M : Type v} [Group D] [Group K] [Group R] [Group M]

structure Test (j : D →* K) (s : Set K) (f : D →* R) : Prop where
  inj : Function.Injective j
  sep : ∀ d, f d = 1 → ∀ x ∈ s, j d*x ∈ s → j d = 1

namespace Test
variable {j : D →* K} {s : Set K} {f : D →* R} {n : ℕ}

def orb (j : D →* K) (f : D →* R) (r : R) (k : K) :=
  {p : R × K | ∃ u, r * f u = p.1 ∧ j u * p.2 = k}

theorem charts [Finite R] [Finite s] (h : Test j s f) (hn : Nat.card s ^ 2 < n) :
    ∃ L : R → K → Fin n, (∀ r, Set.InjOn (L r) s) ∧
      ∀ u r k, L (r * f u) k = L r (j u * k) := by
  let a (r : R) (k : s) := orb j f r k.val
  have mem (r : R) (k : s) : (r,k.val) ∈ a r k := ⟨1,by simp,by simp⟩
  have row (r) : Function.Injective (a r) := by
    intro k l e
    obtain ⟨d,hd,he⟩ := (show (r,l.val) ∈ a r k by rw [e]; exact mem _ _)
    have hz : f d = 1 := mul_left_cancel (hd.trans (mul_one r).symm)
    change j d * l.val = k.val at he
    have ht := h.sep d hz _ l.property (he.symm ▸ k.property)
    rw [ht,one_mul] at he
    exact Subtype.ext he.symm
  have col (k : s) : Function.Injective (fun r => a r k) := by
    intro r u e
    change a r k = a u k at e
    obtain ⟨d,hd,he⟩ := (show (u,k.val) ∈ a r k by rw [e]; exact mem _ _)
    have hz : d = 1 := h.inj ((mul_right_cancel (he.trans (one_mul k.val).symm)).trans
      (map_one j).symm)
    simpa [hz] using hd
  obtain ⟨c,hc⟩ := latin a row col n hn
  refine ⟨fun r k => c (orb j f r k),fun r x hx y hy e =>
    congrArg Subtype.val (hc r (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) e),?_⟩
  intro u r k
  apply congrArg c
  ext ⟨b,l⟩
  constructor
  · rintro ⟨d,hd,he⟩
    exact ⟨u*d,by rw [map_mul,← mul_assoc,hd], by rw [map_mul,mul_assoc,he]⟩
  · rintro ⟨d,hd,he⟩
    exact ⟨u⁻¹*d,by rw [map_mul,map_inv,mul_assoc,mul_inv_cancel_left,hd],
      by rw [map_mul,map_inv,mul_assoc,he,inv_mul_cancel_left]⟩
end Test

/-- Right regular permutations, indexed so the parameter map is a homomorphism. -/
def rr (M : Type v) [Group M] : M →* Perm M where
  toFun x := Equiv.mulRight x⁻¹
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

abbrev Samples (M : Type v) (n : ℕ) := M × Perm (Fin n)

def readAt {n : ℕ} (l : K → Fin n) (x : Samples M n) (k : K) := x.2 (l k)

def seed {n : ℕ} (e : M → Perm (Fin n)) : Perm (Samples M n) where
  toFun x := (x.1,x.2 * e x.1)
  invFun x := (x.1,x.2 * (e x.1)⁻¹)
  left_inv _ := by simp
  right_inv _ := by simp

def carry {X Y : Type*} (e : X ≃ Y) : Perm X →* Perm Y where
  toFun a := (e.symm.trans a).trans e
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

def up {X Y : Type*} : Perm X →* Perm (X × Y) where
  toFun a := Equiv.prodCongr a (Equiv.refl _)
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

variable {n : ℕ} {j : D →* K} {s : Set K} {f : D →* R}

theorem sample [Finite R] [Finite s] (h : Test j s f) (hn : Nat.card s ^ 2 < n)
    (l : K → Fin n) (hl : Set.InjOn l s)
    (i : R →* M) (p : M →* R) (hp : ∀ r, p (i r) = r) :
    ∃ ρ : R →* Perm (Samples M n), ∀ d x k, k ∈ s → j d * k ∈ s →
      readAt l (ρ (f d)⁻¹ x) k = readAt l x (j d * k) := by
  classical
  obtain ⟨L,hL,he⟩ := h.charts hn
  choose e he' using fun r => Perm.exists_extending_pair (fun x : s => l x) (fun x => L r x)
    (fun x y eq => Subtype.ext (hl x.property y.property eq))
    (fun x y eq => Subtype.ext (hL r x.property y.property eq))
  let a : Perm (Samples M n) := seed (fun m => e (p m))
  refine ⟨(carry a).comp (up.comp ((rr M).comp i)), ?_⟩
  intro d x k hk hk'
  change ((x.2 * (e (p x.1))⁻¹) * e (p (x.1 * (i (f d)⁻¹)⁻¹))) (l k) = x.2 (l (j d*k))
  rw [← map_inv i,inv_inv,map_mul p,hp,Perm.mul_apply,he' _ ⟨k,hk⟩,he,
    ← he' _ ⟨_,hk'⟩,Perm.mul_apply,← Perm.mul_apply (e _)⁻¹,inv_mul_cancel,Perm.one_apply]
end K559
