module
public import Mixed

@[expose] public section

namespace Mixed102

universe u

open scoped commutatorElement
open Multiplicative (ofAdd)

variable {I J A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- Conjugate every commutator to its inverse. -/
def Reverses {G : Type u} [Group G] (t : G) : Prop :=
  ∀ x y : G, t * ⁅x,y⁆ * t⁻¹ = ⁅x,y⁆⁻¹

def Stage (d : I → A) : Set GrpCat.{u} :=
  {G | ∃ j : Multiplicative A →* G, ∀ i, Reverses (j (ofAdd (d i)))}

theorem stage_mono (d : I → A) (e : J → B) (g : A →+ B)
    (h : ∀ i, ∃ j, g (d i) = e j) : Stage e ⊆ Stage d := by
  rintro G ⟨f, hf⟩
  refine ⟨f.comp (AddMonoidHom.toMultiplicative g), fun i => ?_⟩
  obtain ⟨j, hj⟩ := h i
  change Reverses (f (ofAdd (g (d i))))
  rw [hj]
  exact hf j

theorem stage_stable (d : I → A) : Stable (Stage d) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro G H ⟨j, hj⟩ f hf
    refine ⟨f.comp j, fun i x y => ?_⟩
    obtain ⟨u, rfl⟩ := hf x
    obtain ⟨v, rfl⟩ := hf y
    simpa only [MonoidHom.comp_apply, map_mul, map_inv, map_commutatorElement]
      using congrArg f (hj i u v)
  · intro T G h
    change ∀ t, ∃ j : Multiplicative A →* G t, ∀ i, Reverses (j (ofAdd (d i))) at h
    choose j hj using h
    refine ⟨MonoidHom.pi j, fun i x y => ?_⟩
    funext t
    exact hj t i (x t) (y t)
  · rintro G ⟨j, hj⟩ T S hs
    let k : Multiplicative A →* (T → G) := MonoidHom.pi fun _ => j
    refine ⟨k.codRestrict S (fun a => hs (j a)), fun i x y => ?_⟩
    apply Subtype.ext
    funext t
    exact hj i (x.val t) (y.val t)

section Test

open SemidirectProduct

variable {N : Type u} [CommGroup N]

/-- The commutator lies in the normal factor, where marked elements act by inversion. -/
theorem semi_good (d : I → A) (φ : Multiplicative A →* MulAut N)
    (hφ : ∀ i x, φ (ofAdd (d i)) x = x⁻¹) :
    GrpCat.of (N ⋊[φ] Multiplicative A) ∈ Stage d := by
  refine ⟨inr, fun i (x y : N ⋊[φ] Multiplicative A) => ?_⟩
  have hc : ⁅x,y⁆ ∈ (rightHom : (N ⋊[φ] Multiplicative A) →* Multiplicative A).ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  rw [← range_inl_eq_ker_rightHom] at hc
  obtain ⟨b, hb⟩ := hc
  change inr (ofAdd (d i)) * ⁅x,y⁆ * (inr (ofAdd (d i)))⁻¹ = ⁅x,y⁆⁻¹
  rw [← hb, ← map_inv, ← inl_aut, hφ, map_inv]

/-- A nontrivial commutator of order other than two cannot be reversed by
anything in the normal factor. -/
theorem semi_bad (e : J → B) [Nonempty J] (φ : Multiplicative A →* MulAut N)
    (hn : ∀ f : B →+ A, f = 0) (a : Multiplicative A) (b : N)
    (ha : φ a b = b⁻¹) (hb : b⁻¹ * b⁻¹ ≠ (b⁻¹ * b⁻¹)⁻¹) :
    GrpCat.of (N ⋊[φ] Multiplicative A) ∉ Stage e := by
  rintro ⟨j, hj⟩
  let p : (N ⋊[φ] Multiplicative A) →* Multiplicative A := rightHom
  have hz : p.comp j = 1 := by
    have h := hn (AddMonoidHom.toMultiplicative.symm (p.comp j))
    have k := congrArg AddMonoidHom.toMultiplicative h
    rw [Equiv.apply_symm_apply] at k
    exact k
  obtain ⟨i⟩ := ‹Nonempty J›
  let t := j (ofAdd (e i))
  have ht : t ∈ (inl : N →* N ⋊[φ] Multiplicative A).range := by
    rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    exact DFunLike.congr_fun hz (ofAdd (e i))
  obtain ⟨c, hc⟩ := ht
  have heq : ⁅(inr a : N ⋊[φ] Multiplicative A), (inl b : N ⋊[φ] Multiplicative A)⁆ = inl (b⁻¹ * b⁻¹) := by
    rw [commutatorElement_def, ← map_inv, ← inl_aut, ha, map_mul, map_inv]
  have h : t * ⁅(inr a : N ⋊[φ] Multiplicative A), (inl b : N ⋊[φ] Multiplicative A)⁆ * t⁻¹ =
      ⁅(inr a : N ⋊[φ] Multiplicative A), (inl b : N ⋊[φ] Multiplicative A)⁆⁻¹ := hj i _ _
  rw [heq, ← hc, ← map_inv, ← map_mul, ← map_mul, ← map_inv, inl_inj] at h
  apply hb
  rw [mul_comm c, mul_assoc, mul_inv_cancel, mul_one] at h
  exact h

end Test

section Translation

variable {T : Type u} [AddCommGroup T]

/-- Integer-valued functions on the terminal group, written multiplicatively,
which change sign under translation by k. This replaces the need to extend
a prescribed character to the entire group. -/
def twisted (k : T) : Subgroup (T → Multiplicative ℤ) where
  carrier := {f | ∀ a, f (a + k) = (f a)⁻¹}
  one_mem' := by intro a; simp
  mul_mem' := by
    intro f g hf hg a
    rw [Pi.mul_apply, Pi.mul_apply, hf a, hg a, mul_inv_rev, mul_comm]
  inv_mem' := by
    intro f hf a
    rw [Pi.inv_apply, Pi.inv_apply, hf a]

def translate (k s : T) (f : twisted k) : twisted k :=
  ⟨fun a => f.val (a + s), fun a => by
    dsimp only
    rw [add_right_comm, f.property (a + s)]⟩

def translations (k : T) : Multiplicative T →* MulAut (twisted k) where
  toFun s :=
    { toFun := translate k s.toAdd
      invFun := translate k (-s.toAdd)
      left_inv := fun f => by
        apply Subtype.ext
        funext a
        change f.val (a + -s.toAdd + s.toAdd) = f.val a
        rw [neg_add_cancel_right]
      right_inv := fun f => by
        apply Subtype.ext
        funext a
        change f.val (a + s.toAdd + -s.toAdd) = f.val a
        rw [add_neg_cancel_right]
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext a
    change f.val (a + 0) = f.val a
    rw [add_zero]
  map_mul' := by
    intro s t
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext a
    change f.val (a + (s.toAdd + t.toAdd)) = f.val (a + s.toAdd + t.toAdd)
    rw [add_assoc]

theorem twisted_witness (k : T) (hk : k ∉ AddSubgroup.zmultiples (k + k)) :
    ∃ b : twisted k, b⁻¹ * b⁻¹ ≠ (b⁻¹ * b⁻¹)⁻¹ := by
  classical
  let D := AddSubgroup.zmultiples (k + k)
  let f (a : T) : ℤ := if a ∈ D then 1 else 0
  have hf (a : T) : f (a + k + k) = f a := by
    have h : k + k ∈ D := AddSubgroup.mem_zmultiples _
    simp only [f, add_assoc, D.add_mem_cancel_right h]
  let b : twisted k := ⟨fun a => ofAdd (f a - f (a+k)), fun a => by
    change ofAdd (f (a+k) - f (a+k+k)) = ofAdd (-(f a - f (a+k)))
    rw [hf, neg_sub]⟩
  refine ⟨b, fun h => ?_⟩
  have hb : (b.val 0).toAdd = 1 := by
    change f 0 - f (0+k) = 1
    have h0 : (0 : T) ∈ D := D.zero_mem
    have h1 : k ∉ D := hk
    simp [f, h0, h1]
  have h' := congrArg (fun z : twisted k => (z.val 0).toAdd) h
  change -(b.val 0).toAdd + -(b.val 0).toAdd = -(-(b.val 0).toAdd + -(b.val 0).toAdd) at h'
  omega

/-- Given a common image k for the marks, with k outside the subgroup
generated by its double, the translation action supplies a separating group. -/
theorem separate [Nonempty I] [Nonempty J] (d : I → A) (e : J → B)
    (hn : ∀ f : B →+ A, f = 0) (μ : A →+ T) (k : T)
    (hk : k ∉ AddSubgroup.zmultiples (k + k)) (hd : ∀ i, μ (d i) = k) :
    ∃ G, G ∈ Stage d ∧ G ∉ Stage e := by
  let φ := (translations k).comp (AddMonoidHom.toMultiplicative μ)
  have hφ (i : I) (x : twisted k) : φ (ofAdd (d i)) x = x⁻¹ := by
    change translate k (μ (d i)) x = x⁻¹
    rw [hd i]
    exact Subtype.ext (funext x.property)
  obtain ⟨b, hb⟩ := twisted_witness k hk
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨_, semi_good d φ hφ, semi_bad e φ hn _ b (hφ i b) hb⟩

end Translation

/-- If each value of r lies in the subgroup generated by its double,
doubling is bijective on its image, so r itself can be halved. -/
theorem half_map (r : A →+ B)
    (h : ∀ a, r a ∈ AddSubgroup.zmultiples (r a + r a)) :
    ∃ s : A →+ B, s + s = r := by
  choose m hm using fun a => AddSubgroup.mem_zmultiples_iff.mp (h a)
  have inj (x y : A) (he : r x + r x = r y + r y) : r x = r y := by
    have hh := hm (x - y)
    rw [map_sub, ← add_sub_add_comm, he, sub_self, smul_zero] at hh
    exact sub_eq_zero.mp hh.symm
  let t (a : A) := m a • a
  have ht (a : A) : r (t a) + r (t a) = r a := by
    rw [show t a = m a • a from rfl, map_zsmul, ← zsmul_add, hm]
  have ha (a b : A) : r (t (a+b)) = r (t a) + r (t b) := by
    rw [← map_add]
    apply inj
    rw [ht, map_add, map_add, add_add_add_comm (r (t a)), ht, ht]
  exact ⟨AddMonoidHom.mk' (fun a => r (t a)) ha, AddMonoidHom.ext ht⟩

/-- A basis map cannot be twice a homomorphism. This conclusion about one
value uses no torsion hypothesis on either group. -/
theorem mark_exists {L : Type u} (F : L → A →+ B)
    (h : Function.Bijective (FreeAbelianGroup.lift F)) (v : L) :
    ∃ t, F v t ∉ AddSubgroup.zmultiples (F v t + F v t) := by
  by_contra! he
  obtain ⟨s, hs⟩ := half_map (F v) he
  obtain ⟨w, hw⟩ := h.2 s
  have eq : w + w = FreeAbelianGroup.of v := by
    apply h.1
    rw [map_add, hw, hs, FreeAbelianGroup.lift_apply_of]
  have hi := congrArg (FreeAbelianGroup.lift (fun _ : L => (1 : ℤ))) eq
  rw [map_add, FreeAbelianGroup.lift_apply_of] at hi
  omega

theorem zero_hom {L : Type u} (F : L → A →+ B)
    (h : Function.Bijective (FreeAbelianGroup.lift F)) (hn : ¬ Nonempty L) :
    ∀ f : A →+ B, f = 0 := by
  let : IsEmpty L := not_nonempty_iff.mp hn
  intro f
  obtain ⟨w, rfl⟩ := h.2 f
  rw [Subsingleton.elim w 0, map_zero]

end Mixed102
