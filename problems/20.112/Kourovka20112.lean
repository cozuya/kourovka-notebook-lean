module
public import Mathlib
public import Maximal
public import Flat
public import Five

@[expose] public section

namespace Kourovka20112

universe u

abbrev GroupProperty := ∀ (X : Type u) [Group X], Prop

/-- A nonempty class of finite groups closed under epimorphic images
and the two-kernel test for subdirect products. -/
def IsFormation (F : GroupProperty.{u}) : Prop :=
  (∃ (X : Type u) (_g : Group X), F X) ∧
  (∀ (X : Type u) [Group X], F X → Finite X) ∧
  (∀ (X Y : Type u) [Group X] [Group Y] (f : X →* Y),
    Function.Surjective f → F X → F Y) ∧
  (∀ (X : Type u) [Group X] [Finite X] (D E : Subgroup X) [D.Normal] [E.Normal],
    F (X ⧸ D) → F (X ⧸ E) → F (X ⧸ (D ⊓ E)))

def IsHereditary (F : GroupProperty.{u}) : Prop :=
  ∀ (X : Type u) [Group X] (Y : Subgroup X), F X → F Y

def IsSaturated (F : GroupProperty.{u}) : Prop :=
  ∀ (X : Type u) [Group X] [Finite X], F (X ⧸ frattini X) → F X

/-- Both intermediate terms are normal in X. Inclusions need not be strict. -/
def nilThree (X : Type u) [Group X] : Prop :=
  Finite X ∧
  ∃ (A B : Subgroup X) (_a : A.Normal) (_b : B.Normal),
    A ≤ B ∧ Group.IsNilpotent A ∧ Group.IsNilpotent (↥B ⧸ A.subgroupOf B) ∧
    Group.IsNilpotent (X ⧸ B)

noncomputable def residual (F : GroupProperty.{u}) (X : Type u) [Group X] : Subgroup X :=
  sInf {D : Subgroup X | ∃ _d : D.Normal, F (X ⧸ D)}

/-- The empty chain is allowed. Each strict step is a cover in the subgroup lattice. -/
def FSubnormal (F : GroupProperty.{u}) {X : Type u} [Group X] (H : Subgroup X) : Prop :=
  Relation.ReflTransGen
    (fun Y Z : Subgroup X => Y ⋖ Z ∧ residual F Z ≤ Y.subgroupOf Z) H ⊤

def wStar (F : GroupProperty.{u}) (X : Type u) [Group X] : Prop :=
  Finite X ∧
  (∀ p : ℕ, p.Prime → p ∣ Nat.card X →
    ∃ (Y : Type u) (_g : Group Y), Finite Y ∧ F Y ∧ p ∣ Nat.card Y) ∧
  (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p X),
    FSubnormal F (Subgroup.normalizer (P : Set X)))

abbrev W := {v : Fin 4 → ZMod 11 // (∑ i, v i) = 0}

/-- Coordinates ((t,v,n),a,s) with a the exponent of the generator of order five. -/
abbrev Coordinates := (ZMod 11 × W × W) × ZMod 5 × Equiv.Perm (Fin 4)

/-- z is the product of x and y in the specified semidirect product. -/
def ProductLaw (x y z : Coordinates) : Prop :=
  let ((t,v,n),a,s) := x
  let ((r,w,m),b,d) := y
  let ((l,h,k),c,f) := z
  let q := (3 : ZMod 11) ^ a.val
  l = t + q * r ∧
  (∀ i, h.val i = v.val i + w.val (s⁻¹ i)) ∧
  (∀ i, k.val i = n.val i + q * m.val (s⁻¹ i) + t * w.val (s⁻¹ i)) ∧
  c = a + b ∧ f = s * d

def InFiveFactor (x : Coordinates) : Prop :=
  let ((t,v,n),_,s) := x
  t = 0 ∧ v.val = 0 ∧ n.val = 0 ∧ s = 1

section
open Subgroup

lemma nilThree_iff {X : Type u} [Group X] :
    nilThree X ↔ Finite X ∧ ∃ n, third (⊤ : Subgroup X) n = ⊥ :=
  and_congr_right' lower_criterion

lemma nilThree_comm (X : Type u) [Group X] [Finite X] [IsMulCommutative X] : nilThree X := by
  refine nilThree_iff.mpr ⟨inferInstance,1,?_⟩
  have he : (⊤ : Subgroup X).lowerCentralSeries 1 = ⊥ :=
    (commutator_eq_bot_iff X).mpr inferInstance
  exact eq_bot_iff.mpr ((lowerCentralSeries_le_self _ 1).trans
    ((lowerCentralSeries_le_self _ 1).trans he.le))

lemma formation : IsFormation nilThree.{u} := by
  refine ⟨⟨PUnit, inferInstance, nilThree_comm _⟩, fun _ _ h => h.1, ?_, ?_⟩
  · intro X Y _ _ f hf h
    obtain ⟨hX,n,hn⟩ := nilThree_iff.mp h
    refine nilThree_iff.mpr ⟨Finite.of_surjective f hf,n,?_⟩
    rw [← map_top_of_surjective f hf, ← third_map,hn,Subgroup.map_bot]
  · intro X _ _ D E _ _ h k
    obtain ⟨-,m,hm⟩ := nilThree_iff.mp h
    obtain ⟨-,n,hn⟩ := nilThree_iff.mp k
    refine nilThree_iff.mpr ⟨inferInstance,max m n,(third_quot _ _).mpr (le_inf ?_ ?_)⟩
    · exact (third_le le_rfl (le_max_left _ _)).trans ((third_quot _ _).mp hm)
    · exact (third_le le_rfl (le_max_right _ _)).trans ((third_quot _ _).mp hn)

lemma hereditary : IsHereditary nilThree.{u} := by
  intro X _ H h
  obtain ⟨hX,n,hn⟩ := nilThree_iff.mp h
  refine nilThree_iff.mpr ⟨inferInstance,n,?_⟩
  apply map_injective H.subtype_injective
  rw [third_sub,Subgroup.map_bot]
  exact eq_bot_iff.mpr ((third_le le_top le_rfl).trans hn.le)

lemma saturated : IsSaturated nilThree.{u} := by
  intro X _ _ h
  obtain ⟨-,n,hn⟩ := nilThree_iff.mp h
  exact nilThree_iff.mpr ⟨inferInstance, third_lift n ((third_quot _ _).mp hn)⟩

lemma spectrum (p : ℕ) (hp : p.Prime) :
    ∃ (Y : Type u) (_g : Group Y), Finite Y ∧ nilThree Y ∧ p ∣ Nat.card Y := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let Y := ULift.{u} (Multiplicative (ZMod p))
  refine ⟨Y,inferInstance,inferInstance,nilThree_comm _,?_⟩
  rw [Nat.card_congr (Equiv.ulift : Y ≃ _)]
  change p ∣ Nat.card (ZMod p)
  rw [Nat.card_zmod]

variable {X : Type u} [Group X]

lemma residual_le_third [Finite X] (n : ℕ) : residual nilThree X ≤ third ⊤ n := by
  have hn := third_normal (⊤ : Subgroup X) n
  exact sInf_le (s := {D : Subgroup X | ∃ _d : D.Normal, nilThree (X ⧸ D)})
    ⟨hn, nilThree_iff.mpr ⟨inferInstance, n, (third_quot _ _).mpr le_rfl⟩⟩

lemma third_residual {H : Subgroup X} {x : X} (hx : x ∈ H) (h : ∀ n, x ∈ third H n) :
    (⟨x,hx⟩ : H) ∈ residual nilThree H := by
  apply mem_sInf.mpr
  intro D hD
  obtain ⟨hd,hq⟩ := hD
  obtain ⟨-,n,hn⟩ := nilThree_iff.mp hq
  apply (third_quot D n).mp hn
  rw [← mem_map_iff_mem H.subtype_injective,third_sub]
  exact h n

abbrev Chain (H L : Subgroup X) := Relation.ReflTransGen
  (fun Y Z : Subgroup X => Y ⋖ Z ∧ residual nilThree Z ≤ Y.subgroupOf Z) H L

/-- The same bound works at every cover in the interval, by monotonicity in
the upper subgroup. Finiteness supplies a chain of covers. -/
lemma interval_chain [Finite X] {L H : Subgroup X} (n : ℕ) (h : H ≤ L) (k : third L n ≤ H) :
    Chain H L := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    rcases h.eq_or_lt with e|hlt
    · exact e ▸ Relation.ReflTransGen.refl
    obtain ⟨Z,hz,hl⟩ := hlt.exists_covby_le
    refine Relation.ReflTransGen.head ⟨hz,?_⟩ (ih Z hz.lt hl (k.trans hz.le))
    apply (residual_le_third n).trans
    change _ ≤ H.comap Z.subtype
    rw [← map_le_iff_le_comap, third_sub]
    exact (third_le hl le_rfl).trans k

lemma flat_star : wStar nilThree Big.Flat.{u} := by
  refine ⟨inferInstance, fun p hp _ => spectrum p hp, ?_⟩
  intro p _ P
  obtain ⟨B,h,k,n,hn⟩ := Big.flat_test p P
  exact (interval_chain n h hn).trans (interval_chain 1 le_top k)

/-- Descend an arbitrary admissible chain. Whenever the upper term contains
the distinguished translation, every quotient in the class kills it, so the
residual condition forces it into the lower term as well. -/
lemma persistence {H L : Subgroup Big.{u}} (h : Chain H L)
    (hH : normalizer (Big.syl : Set Big) ≤ H) (hl : Big.bad ∈ L) : Big.bad ∈ H := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hl
  | @head A B e _ ih =>
    have k := hH.trans e.1.le
    have hb := ih k
    exact e.2 (third_residual hb (Big.bad_persistent k hb))

lemma five_fails : ¬ FSubnormal nilThree (normalizer (Big.syl.{u} : Set Big)) :=
  fun h => Big.bad_out (persistence h le_rfl (mem_top _))

lemma star_fails : ¬ wStar nilThree Big.{u} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact fun h => five_fails (h.2.2 5 Big.syl)

lemma star_phi : wStar nilThree (Big.{u} ⧸ frattini Big) := by
  have h : ∀ (D : Subgroup Big.{u}) [D.Normal], D = Big.deep → wStar nilThree (Big ⧸ D) := by
    intro D _ hd
    subst D
    exact flat_star
  exact h _ Big.phi_eq

end

theorem counterexample :
    IsFormation nilThree.{u} ∧ IsHereditary nilThree.{u} ∧ IsSaturated nilThree.{u} ∧
    ¬ IsSaturated (wStar nilThree.{u}) ∧
    ∃ (G : Type u) (_g : Group G) (e : G ≃ Coordinates) (R : Subgroup G) (C : Sylow 5 G),
      Finite G ∧ Nat.card G = 11 ^ 7 * 120 ∧
      (∀ x y : G, ProductLaw (e x) (e y) (e (x * y))) ∧
      (∀ x : G, x ∈ R ↔ (e x).2 = (0, 1)) ∧
      (∀ x : G, x ∈ (C : Subgroup G) ↔ InFiveFactor (e x)) ∧
      frattini G = ⁅R, R⁆ ∧
      wStar nilThree (G ⧸ frattini G) ∧
      ¬ FSubnormal nilThree (Subgroup.normalizer (C : Set G)) ∧
      ¬ wStar nilThree G := by
  refine ⟨formation, hereditary, saturated, ?_, Big, inferInstance, Big.coords, Big.rad, Big.syl,
    inferInstance, Big.orderBig, ?_, ?_, ?_, Big.phi_eq.trans Big.deep_eq_derived, star_phi,
    five_fails, star_fails⟩
  · exact fun hs => star_fails (hs Big star_phi)
  · intro x y
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl,rfl⟩
  · intro x
    change x ∈ Big.rad ↔ (x.a,x.s) = (0,1)
    rw [Big.mem_rad, Prod.mk.injEq]
  · intro x
    rfl

end Kourovka20112
