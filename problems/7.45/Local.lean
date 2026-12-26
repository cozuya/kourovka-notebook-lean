module
public import Diag
public import Elementary
@[expose] public section
noncomputable section

/-
Each finite support lies in a finite triangular subgroup: close the first
two coordinates under linear combinations, then add their products to the
span used for the last coordinate. The subgroup is a 3-group, so Maschke
applies to its algebra in characteristic two. This proves rigidity over the
full group algebra by the finite-support argument.
-/
namespace K745
open Tri MonoidAlgebra
abbrev K := GaloisField 2 2
abbrev B (W : Type) := MonoidAlgebra K W
abbrev E (W : Type) [Group W] := EL (B W)

theorem charR : CharP R 3 := by
  have : Nontrivial R := Function.Injective.nontrivial ainj
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by
    rw [← map_natCast am,CharP.cast_eq_zero,map_zero])

theorem localV (S : Set V) (hs : S.Finite) : ∃ U : Subgroup V, Finite U ∧ S ⊆ U := by
  have := charR
  let _ := ZMod.algebra R 3
  have span (A : Set R) (h : A.Finite) : ∃ W : Submodule Z R, Finite W ∧ A ⊆ W := by
    let W := Submodule.span Z A
    have : Module.Finite Z W := Module.Finite.of_fg (Submodule.fg_span h)
    exact ⟨W,Module.finite_of_finite Z,Submodule.subset_span⟩
  obtain ⟨X,hx,ex⟩ := span _ (hs.image Tri.x)
  obtain ⟨Y,hy,ey⟩ := span _ (hs.image Tri.y)
  obtain ⟨U,hu,eu⟩ := span _ ((hs.image Tri.z).union
    (Set.Finite.image2 (· * ·) (Set.toFinite (X : Set R)) (Set.toFinite (Y : Set R))))
  have xy {a b} (ha : a ∈ X) (hb : b ∈ Y) : a*b ∈ U := eu (.inr ⟨a,ha,b,hb,rfl⟩)
  let H : Subgroup V :=
    { carrier := {g | g.x ∈ X ∧ g.y ∈ Y ∧ g.z ∈ U}
      one_mem' := ⟨X.zero_mem,Y.zero_mem,U.zero_mem⟩
      mul_mem' := fun h k => ⟨X.add_mem h.1 k.1,Y.add_mem h.2.1 k.2.1,
        U.add_mem (U.add_mem h.2.2 k.2.2) (xy h.1 k.2.1)⟩
      inv_mem' := fun h => ⟨X.neg_mem h.1,Y.neg_mem h.2.1,U.add_mem (U.neg_mem h.2.2) (xy h.1 h.2.1)⟩ }
  let f (v : H) : X × Y × U := (⟨v.val.x,v.2.1⟩,⟨v.val.y,v.2.2.1⟩,⟨v.val.z,v.2.2.2⟩)
  refine ⟨H,Finite.of_injective f ?_,fun v h => ⟨ex ⟨v,h,rfl⟩,ey ⟨v,h,rfl⟩,eu (.inl ⟨v,h,rfl⟩)⟩⟩
  intro v w h; apply Subtype.ext; apply Tri.ext
  · exact congrArg (fun t => t.1.val) h
  · exact congrArg (fun t => t.2.1.val) h
  · exact congrArg (fun t => t.2.2.val) h

theorem finiteB (U : Type) [Finite U] : Finite (B U) :=
  Finite.of_injective _ (Finsupp.equivFunOnFinite.injective.comp coeff_injective)

theorem ctwo : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2

theorem semiB (U : Subgroup V) [Finite U] : IsSemisimpleRing (B U) := by
  have h : IsPGroup 3 U := by
    intro g; exact ⟨1,Subtype.ext (by rw [Subgroup.coe_pow,pow_one,pow_succ,pow_two,cubeV]; rfl)⟩
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp h
  have three : (3:K) = 1 := by rw [show (3:K) = 2+1 by norm_num,ctwo,zero_add]
  have : NeZero (Nat.card U : K) := ⟨by rw [e,Nat.cast_pow]; apply pow_ne_zero; rw [show ((3:ℕ):K) = 1 by simpa using three]; exact one_ne_zero⟩
  infer_instance

theorem rigidB : Rigid (B V) := by
  apply ST.rigidLocal
  intro S hS
  obtain ⟨U,hU,e⟩ := localV _ (hS.biUnion (fun x _ => x.coeff.support.finite_toSet))
  have := semiB U
  have : Finite (B U) := finiteB U
  have : CharP (B U) 2 := CharP.of_ringHom_of_ne_zero (algebraMap K _) 2 (by decide)
  refine ⟨B U,inferInstance,mapDomainRingHom K U.subtype,ST.rigidSemi, mapDomain_injective U.subtype_injective,?_⟩
  intro x hx
  apply Set.mem_range.mpr
  refine ⟨_,mapDomain_comapDomain (f := U.subtype) ?_ U.subtype_injective⟩
  intro v hv
  exact ⟨⟨v,e (Set.mem_biUnion hx hv)⟩,rfl⟩
