module
public import Mathlib
public import Presented
public import Embedding
public import RF

@[expose] public section

noncomputable section

namespace Kourovka745

universe u

abbrev A := Polynomial (ZMod 3)

/-- Inverting the product inverts both factors. -/
abbrev R := Localization.Away ((Polynomial.X : A) * (1 + Polynomial.X))

def t : R := algebraMap A R Polynomial.X

abbrev K := GaloisField 2 2
abbrev I := Fin 5
abbrev P := Fin 4 → Multiplicative ℤ

/-- Coordinates in positions (1,2), (2,3), (1,3), in that order. -/
def utMul (x y : R × R × R) : R × R × R :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1)

def scale (a b : Rˣ) (p : P) (x : R × R × R) : R × R × R :=
  let l : Rˣ := a ^ (p 0).toAdd * b ^ (p 1).toAdd
  let r : Rˣ := a ^ (p 2).toAdd * b ^ (p 3).toAdd
  ((l : R) * x.1, (r : R) * x.2.1, (l : R) * (r : R) * x.2.2)

/-- The elementary subgroup of the units of the matrix ring over K[V]. -/
def elementary (V : Type) [Group V] : Subgroup (Matrix I I (MonoidAlgebra K V))ˣ :=
  Subgroup.closure {g | ∃ i j : I, i ≠ j ∧
    ∃ b : MonoidAlgebra K V, g.val = 1 + Matrix.single i j b}

abbrev E (V : Type) [Group V] := ↥(elementary V)

abbrev D {V : Type} [Group V] (ρ : P →* MulAut (I → V)) :=
  SemidirectProduct (I → V) P ρ

/-- In entry (i,j), first act on the basis of K[V] by the P-component,
then multiply on the left and right by the indicated diagonal units.
The coefficient of v moves to the indicated new basis element. -/
def matrixAction {V : Type} [Group V] (τ : P →* MulAut V) (ρ : P →* MulAut (I → V))
    (σ : D ρ →* MulAut (E V)) : Prop :=
  ∀ (d : D ρ) (g : E V) (i j : I) (v : V),
    ((σ d g).val.val i j).coeff (d.left i * τ d.right v * (d.left j)⁻¹) =
      (g.val.val i j).coeff v

def FinitePresentation (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))),
    rels.Finite ∧ Nonempty (PresentedGroup rels ≃* G)

def ResiduallyFinite (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (F : Type) (_ : Group F) (q : G →* F),
    Finite F ∧ Function.Surjective q ∧ q g ≠ 1

def Embeds (H : Type*) [Group H] (G : Type*) [Group G] : Prop :=
  ∃ f : H →* G, Function.Injective f

/-- Homomorphisms from the free group are precisely word evaluations.
The r premises may be empty. -/
def Valid (H : Type*) [Group H] {n r : ℕ} (ws : Fin r → FreeGroup (Fin n))
    (w : FreeGroup (Fin n)) : Prop :=
  ∀ f : FreeGroup (Fin n) →* H, (∀ i, f (ws i) = 1) → f w = 1

theorem bigPresentation : FinitePresentation K745.Big := by
  have := K745.fpBig.presented
  obtain ⟨n,s,hs,⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := K745.Big)
  exact ⟨n,s,hs,⟨e.symm⟩⟩

theorem valid_criterion (G : Type) [Group G] (rf : ResiduallyFinite G)
    (emb : ∀ (H : Type u) [Group H], Finite H → Embeds H G)
    (n r : ℕ) (ws : Fin r → FreeGroup (Fin n)) (w : FreeGroup (Fin n)) :
    Valid G ws w ↔ ∀ (H : Type u) [Group H], Finite H → Valid H ws w := by
  constructor
  · intro h H _ fin f hw
    obtain ⟨e,he⟩ := emb H fin
    apply he
    rw [map_one]
    exact h (e.comp f) (fun i => by rw [MonoidHom.comp_apply,hw,map_one])
  intro h f hw
  by_contra e
  obtain ⟨Q,_,q,fin,_,ne⟩ := rf _ e
  let p : G →* ULift.{u} Q := MulEquiv.ulift.symm.toMonoidHom.comp q
  have en := h (ULift.{u} Q) inferInstance (p.comp f) (fun i => by rw [MonoidHom.comp_apply,hw,map_one])
  exact ne (congrArg ULift.down en)

theorem kourovka_7_45 :
    ∃ (V : Type) (_ : Group V) (c : V ≃ R × R × R)
      (a b : Rˣ) (τ : P →* MulAut V) (ρ : P →* MulAut (I → V))
      (σ : D ρ →* MulAut (E V)),
      (∀ x y : V, c (x * y) = utMul (c x) (c y)) ∧
      (a : R) = t ∧ (b : R) = 1 + t ∧
      (∀ (p : P) (v : V), c (τ p v) = scale a b p (c v)) ∧
      (∀ (p : P) (z : I → V) (i : I), ρ p z i = τ p (z i)) ∧
      matrixAction τ ρ σ ∧
      (let G := SemidirectProduct (E V) (D ρ) σ
       FinitePresentation G ∧ ResiduallyFinite G ∧
       (∀ m : ℕ, 1 ≤ m → Embeds (Equiv.Perm (Fin (5 * 3 ^ m))) G) ∧
       (∀ (H : Type u) [Group H], Finite H → Embeds H G) ∧
       (∀ (n r : ℕ) (ws : Fin r → FreeGroup (Fin n)) (w : FreeGroup (Fin n)),
          Valid G ws w ↔ ∀ (H : Type u) [Group H], Finite H → Valid H ws w)) := by
  have emb : ∀ (H : Type u) [Group H], Finite H → Embeds H K745.Big :=
    fun H _ _ => K745.embedBig H
  exact ⟨K745.V, inferInstance, K745.Tri.coords, K745.ua, K745.ub,
    K745.τ, K745.point K745.τ, K745.sigma K745.τ,
    fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    K745.sigma_coeff K745.τ, bigPresentation, K745.rfBig, fun _ _ => K745.permBig _,
    emb, valid_criterion K745.Big K745.rfBig emb⟩

end Kourovka745

end
