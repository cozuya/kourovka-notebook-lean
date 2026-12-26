module
public import Large
public import Action
@[expose] public section
noncomputable section

/-
Embedding permutation groups. Refine the matrix blocks in the actual
elementary group. In characteristic two the scaled swap with parameter one
is an ordinary transposition. This realizes permutations of all positions.
The section of the factor projection acts on elementary generators and
extends by rigidity, with a left inverse on the group. This gives subgroups,
not just quotient groups. Finally apply the regular action.
-/
namespace K745
open Matrix Equiv
variable {T S J G : Type} [Ring T] [Ring S] [Group G]

theorem sectionEL (h : SectionRing S T) (r : Rigid T) : ∃ f : EL T →* EL S, Function.Injective f := by
  obtain ⟨f,hf⟩ := ((roots S).pull h.g h.add h.mul).extend r
  have e : (via h.f).comp f = MonoidHom.id _ := by
    apply extEl; intro i j ij a
    rw [MonoidHom.comp_apply,hf _ _ ij]
    change via h.f (rt i j (h.g a)) = rt i j a
    rw [via_rt _ ij,h.eq]
  exact ⟨f,Function.LeftInverse.injective (g := via h.f) (fun x => DFunLike.congr_fun e x)⟩

variable {F : Type} [Field F] [Fintype J] [DecidableEq J]

theorem permInj : Function.Injective (permMatrixHom (n := J) (R := F)) := by
  intro a b h
  apply inv_injective
  apply DFunLike.ext; intro i
  by_contra ne
  have e := congrArg (fun M : Matrix J J F => M i (a⁻¹ i)) h
  simp [permMatrixHom_apply] at e; exact ne e.symm

theorem realize [CharP F 2] (s : ST J F G) (M : G →* Matrix J J F)
    (h : ∀ {i j}, i ≠ j → ∀ a, M (s.x i j a) = 1 + single i j a)
    (hm : Function.Injective M) : ∃ f : Perm J →* G, Function.Injective f := by
  have ex (p : Perm J) : ∃ g, M g = permMatrixHom p := by
    induction p using Perm.swap_induction_on with
    | one => exact ⟨1,by rw [map_one,map_one]⟩
    | swap_mul p i j ij ih =>
      obtain ⟨g,hg⟩ := ih
      have e : M (s.w i j 1) = permMatrixHom (swap i j) := by
        apply Matrix.ext; intro k l
        rw [← mul_one (s.w _ _ _),s.mw M h ij,map_one,permMatrixHom_apply,swap_inv]
        simp only [Units.val_one,inv_one,one_mul,Perm.permMatrix,PEquiv.toMatrix_apply,
          toPEquiv_apply,Option.mem_def,Option.some.injEq,swap_apply_def,one_apply]
        split_ifs <;> grind
      exact ⟨s.w i j 1*g,by rw [map_mul,map_mul,hg,e]⟩
  choose f hf using ex
  have h1 : f 1 = 1 := hm (by rw [hf,map_one,map_one])
  have h2 (p q) : f (p*q) = f p*f q := hm (by rw [hf,map_mul,map_mul,hf,hf])
  exact ⟨⟨⟨f,h1⟩,h2⟩,fun a b e => permInj ((hf a).symm.trans ((congrArg M e).trans (hf b)))⟩

theorem blockPerm (D F : Type) [Fintype D] [DecidableEq D] [Nonempty D] [Field F] [CharP F 2] :
    ∃ f : Perm (Idx × D) →* EL (Matrix D D F), Function.Injective f := by
  let s := roots (Matrix D D F)
  let f := (compRingEquiv Idx D F).toRingHom.toMonoidHom.comp valM
  have rawM {p q : ST.BJ D} (pq : p.1 ≠ q.1) (v : F) : f (s.raw p q v) = 1 + single p q v := by
    change compRingEquiv Idx D F (valM (rt p.1 q.1 (single p.2 q.2 v))) = _
    rw [val_rt pq,map_add,map_one,ST.flatten_single]
  refine realize s.expand f ?_ ((compRingEquiv Idx D F).injective.comp injM)
  intro p q pq v
  obtain ⟨z,pz,qz,_⟩ := ST.free p q p q
  change f (s.fine p q v) = _
  rw [s.decomp pq pz qz,brMatrix (i := p) (j := z) (k := q) f (fun e => pz (congrArg Prod.fst e))
    (fun e => qz (congrArg Prod.fst e.symm)) pq (rawM (p := p) (q := z) pz v)
    (rawM (p := z) (q := q) qz.symm 1),mul_one]

universe u

theorem permBig (A : Type u) [Finite A] : ∃ f : Perm A →* Big, Function.Injective f := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨U,_,F,_,_,_,d,_,r,largeD⟩ := large (Fintype.card A)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Idx × Fin d) (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega)
  obtain ⟨f,hf⟩ := blockPerm (Fin d) F
  obtain ⟨g,hg⟩ := sectionEL r (by intro H _; exact ST.rigidMatrix (D := Fin d) (F := F))
  let h := via (MonoidAlgebra.mapDomainRingHom K U.subtype)
  have hh : Function.Injective h := via_inj _ (MonoidAlgebra.mapDomain_injective U.subtype_injective)
  refine ⟨SemidirectProduct.inl.comp (h.comp (g.comp (f.comp (Perm.viaEmbeddingHom e)))),?_⟩
  exact SemidirectProduct.inl_injective.comp (hh.comp (hg.comp (hf.comp (Perm.viaEmbeddingHom_injective e))))

theorem embedBig (H : Type u) [Group H] [Finite H] : ∃ f : H →* Big, Function.Injective f := by
  obtain ⟨f,hf⟩ := permBig H
  refine ⟨f.comp (MulAction.toPermHom H H),hf.comp ?_⟩
  intro a b e
  have h : a * 1 = b * 1 := DFunLike.congr_fun e 1
  simpa using h
