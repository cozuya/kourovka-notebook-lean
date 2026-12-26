module
public import Affine

@[expose] public section
noncomputable section
namespace Kourovka1835
open scoped commutatorElement

variable {G : Type*} [Group G]

def pairHom (x y : G) (h : Commute x y) : P →* G where
  toFun p := x ^ p.toAdd.1 * y ^ p.toAdd.2
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    rw [mul_assoc, ← mul_assoc (x ^ q.toAdd.1), (h.zpow_zpow q.toAdd.1 p.toAdd.2).eq]
    simp only [mul_assoc]

-- In the quotient by the normal closure of the basic commutator, the two
-- generators commute. Thus the quotient map factors through the exponent pair.
theorem ker_le_nc {x y : G} (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    {π : G →* P} (hx : π x = X) (hy : π y = Y) :
    π.ker ≤ Subgroup.normalClosure {⁅x,y⁆} := by
  let N := Subgroup.normalClosure {⁅x,y⁆}
  let d := QuotientGroup.mk' N
  have hc : Commute (d x) (d y) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have he : d = (pairHom _ _ hc).comp π := by
    apply MonoidHom.eq_of_eqOn_dense gen
    rintro g (rfl | rfl) <;> simp [pairHom, hx, hy, X, Y]
  intro g hg
  apply (QuotientGroup.eq_one_iff (N := N) _).mp
  change d g = 1
  rw [he, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]

theorem nc_le_derived (x y : G) : Subgroup.normalClosure {⁅x,y⁆} ≤ commutator G := by
  apply Subgroup.normalClosure_le_normal
  rw [Set.singleton_subset_iff, commutator_eq_closure]
  exact Subgroup.subset_closure (commutator_mem_commutatorSet x y)

theorem extend_monomials
    (h : ∀ a ∈ commutator G, ∀ b ∈ commutator G, Commute a b)
    (v : P → G) (hv : ∀ p, v p ∈ commutator G) :
    ∃ F : Multiplicative R →* G, ∀ p, F (Multiplicative.ofAdd (mP p)) = v p := by
  let : CommGroup (commutator G) := { (inferInstance : Group (commutator G)) with
    mul_comm := fun a b => Subtype.ext (h a a.property b b.property).eq }
  let w (p : P) : Additive (commutator G) := Additive.ofMul ⟨v p, hv p⟩
  let t := Finsupp.liftAddHom (fun p => zmultiplesHom _ (w p))
  let F : Multiplicative R →* G := {
    toFun := fun r => (t r.toAdd.coeff).toMul.val
    map_one' := by
      change (t 0).toMul.val = 1
      rw [map_zero]
      rfl
    map_mul' := fun r s => by
      change (t (r.toAdd.coeff + s.toAdd.coeff)).toMul.val = _
      rw [map_add]
      rfl }
  refine ⟨F, fun p => ?_⟩
  change (t (Finsupp.single p 1)).toMul.val = v p
  rw [show t (Finsupp.single p 1) = w p by simp [t]]
  rfl

theorem map_extension (ρ : G →* Aff) (F : Multiplicative R →* G)
    (hm : ∀ p, ρ (F (Multiplicative.ofAdd (mP p))) = tr (mP p * C)) (r : R) :
    ρ (F (Multiplicative.ofAdd r)) = tr (r * C) := by
  induction r using MonoidAlgebra.induction_on with
  | of p => exact hm p
  | add r s hr hs => rw [ofAdd_add, map_mul, map_mul, hr, hs, add_mul, tr_add]
  | smul n r hr => rw [ofAdd_zsmul, map_zpow, map_zpow, hr, smul_mul_assoc, tr_zsmul]

-- Conjugating the basic commutator by a lift of p gives v p. The choice
-- of lift does not matter: the two lifts differ by a derived element.
-- Extending v additively gives a parametrization of the projection kernel
-- whose affine coordinate is multiplication by C.
theorem normal_form {x y : G} (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (h : ∀ a ∈ commutator G, ∀ b ∈ commutator G, Commute a b)
    (ρ : G →* Aff) (hx : ρ x = xx) (hy : ρ y = yy) :
    ∃ F : Multiplicative R →* G,
      (∀ r, ρ (F (Multiplicative.ofAdd r)) = tr (r*C)) ∧ (pr.comp ρ).ker ≤ F.range := by
  let π := pr.comp ρ
  have ex : π x = X := by simp [π,hx]
  have ey : π y = Y := by simp [π,hy]
  let u (p : P) := x ^ p.toAdd.1 * y ^ p.toAdd.2
  have hu : ∀ p, π (u p) = p := by intro p; simp [u,ex,ey,P_decomp]
  let c := ⁅x,y⁆
  have hc : c ∈ commutator G := nc_le_derived x y (Subgroup.subset_normalClosure (Set.mem_singleton _))
  let v (p : P) := u p * c * (u p)⁻¹
  obtain ⟨F,hF⟩ := extend_monomials h v (fun p => Subgroup.Normal.conj_mem inferInstance c hc (u p))
  refine ⟨F, map_extension ρ F ?_, (ker_le_nc gen ex ey).trans ?_⟩
  · intro p
    have he : ρ c = tr C := by rw [show c = ⁅x,y⁆ from rfl, map_commutatorElement,hx,hy,tr_C]
    rw [hF, show v p = u p * c * (u p)⁻¹ from rfl, map_mul, map_inv, map_mul, he, tr_conj]
    rw [show pr (ρ (u p)) = p from hu p]
  · rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro a ha
    obtain ⟨b,hb,hba⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨g,rfl⟩ := isConj_iff.mp hba
    have eb : b = c := hb
    refine ⟨Multiplicative.ofAdd (mP (π g)), ?_⟩
    rw [hF, eb]
    have hk : (u (π g))⁻¹ * g ∈ π.ker := by simp [MonoidHom.mem_ker, hu]
    have hm := h _ (nc_le_derived x y (ker_le_nc gen ex ey hk)) c hc
    unfold v
    calc
      _ = u (π g) * (c * ((u (π g))⁻¹ * g)) * g⁻¹ := by group
      _ = _ := by rw [← hm.eq]; group

-- The data we need from the model: faithful coordinates and all translations
-- by multiples of C. There is no freeness assumption on the source group T.
structure Chart (G : Type*) [Group G] where
  x : G
  y : G
  gen : Subgroup.closure ({x,y} : Set G) = ⊤
  ρ : G →* Aff
  hx : ρ x = xx
  hy : ρ y = yy
  inj : Function.Injective ρ
  trans_mem : ∀ r, tr (r*C) ∈ ρ.range

theorem make_chart {x y : G} (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (h : ∀ a ∈ commutator G, ∀ b ∈ commutator G, Commute a b)
    (ρ : G →* Aff) (hx : ρ x = xx) (hy : ρ y = yy) : Nonempty (Chart G) := by
  obtain ⟨F,hF,hk⟩ := normal_form gen h ρ hx hy
  refine ⟨⟨x,y,gen,ρ,hx,hy,?_,fun r => ⟨_,hF r⟩⟩⟩
  apply ρ.ker_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro g hg
  have hp : g ∈ (pr.comp ρ).ker := by rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
    MonoidHom.mem_ker.mp hg, map_one]
  obtain ⟨r,rfl⟩ := hk hp
  have he := (hF r.toAdd).symm.trans (MonoidHom.mem_ker.mp hg)
  have hr : r.toAdd * C = 0 := congrArg vec he
  have hr' : r = 1 := congrArg Multiplicative.ofAdd ((mul_eq_zero.mp hr).resolve_right C_ne)
  rw [hr',map_one]
  exact Subgroup.one_mem _

variable {B : Type*} [Group B]

theorem Chart.x_mem (h : Chart G) : xx ∈ h.ρ.range := ⟨_,h.hx⟩
theorem Chart.y_mem (h : Chart G) : yy ∈ h.ρ.range := ⟨_,h.hy⟩

theorem Chart.pull (h : Chart G) (f : B →* Aff) (hf : ∀ a, f a ∈ h.ρ.range)
    (hx : xx ∈ f.range) (hy : yy ∈ f.range) :
    ∃ g : B →* G, Function.Surjective g ∧ ∀ b, h.ρ (g b) = f b := by
  choose k hk using hf
  let g : B →* G := {
    toFun := k
    map_one' := h.inj (by simp [hk])
    map_mul' := fun a b => h.inj (by simp [hk]) }
  refine ⟨g, ?_, hk⟩
  apply MonoidHom.range_eq_top.mp
  rw [← top_le_iff, ← h.gen, Subgroup.closure_le]
  rintro a (rfl | rfl)
  · obtain ⟨b,hb⟩ := hx
    exact ⟨b,h.inj ((hk b).trans (hb.trans h.hx.symm))⟩
  · obtain ⟨b,hb⟩ := hy
    exact ⟨b,h.inj ((hk b).trans (hb.trans h.hy.symm))⟩

theorem Chart.onto_pr (h : Chart G) (g : B →* G) (hg : Function.Surjective g) :
    Function.Surjective (pr.comp (h.ρ.comp g)) := by
  intro p
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := gen_P _ h.x_mem h.y_mem p
  obtain ⟨b,rfl⟩ := hg a
  exact ⟨b,ha⟩

theorem Chart.killed_pr (h : Chart G) (g : B →* G) (hg : Function.Surjective g)
    (b : B) (hb : ∀ a : B, Commute b ⁅b,a⁆) : pr (h.ρ (g b)) = 1 := by
  obtain ⟨a,ha⟩ := hg ⁅h.x,h.y⁆
  apply pr_of_double_comm
  have hc := ((hb a).map g).map h.ρ
  rwa [map_commutatorElement, ha, map_commutatorElement, map_commutatorElement,
    h.hx,h.hy,tr_C] at hc

theorem descend {J : Type*} [Group J] (π : B →* J) (f : B →* P)
    (hπ : Function.Surjective π) (hk : ∀ b, π b = 1 → f b = 1) :
    ∃ s : J →* P, ∀ b, f b = s (π b) := by
  choose u hu using hπ
  have he (b : B) : f b = f (u (π b)) := by
    have hh := hk (b * (u (π b))⁻¹) (by simp [hu])
    rwa [map_mul, map_inv, mul_inv_eq_one] at hh
  refine ⟨{ toFun := fun j => f (u j), map_one' := hk _ (hu _), map_mul' := ?_ }, he⟩
  intro a b
  have hh := he (u a * u b)
  rw [map_mul, map_mul, hu, hu] at hh
  exact hh.symm

end Kourovka1835
