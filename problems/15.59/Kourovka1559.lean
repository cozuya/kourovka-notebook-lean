module
public import Mathlib
public import Counting

@[expose] public section

open Filter Topology TopologicalSpace

namespace Kourovka1559

/-- The converging-basis universal property, with a separate universe for
the profinite targets. For a finite index type every assignment tends to one. -/
def IsFreeBasis.{u,v,w} {H : Type u} [Group H] [TopologicalSpace H]
    {X : Type w} (b : X → H) : Prop :=
  Tendsto b cofinite (𝓝 (1 : H)) ∧
    ∀ (T : ProfiniteGrp.{v}) (a : X → T), Tendsto a cofinite (𝓝 (1 : T)) →
      ∃! f : ContinuousMonoidHom H T, ∀ x, f (b x) = a x

/-- The map on quotients induced by the identity of the original group. -/
def bond.{u} {G : Type u} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal]
    (h : M ≤ N) : G ⧸ M →* G ⧸ N :=
  QuotientGroup.map M N (MonoidHom.id G) (by
    intro x hx
    exact h hx)

/-- Compatible tuples with the subspace topology from the product of
quotient groups. The bonding maps go from smaller to larger kernels. -/
def threads.{u} (G : ProfiniteGrp.{u}) {I : Type u} (N : I → Subgroup G)
    [∀ i, (N i).Normal] : Subgroup ((i : I) → G ⧸ N i) where
  carrier := {x | ∀ (i j : I) (h : N i ≤ N j),
    bond (N i) (N j) h (x i) = x j}
  one_mem' := by
    intro i j h
    exact map_one (bond (N i) (N j) h)
  mul_mem' := by
    intro x y hx hy i j h
    exact (map_mul (bond (N i) (N j) h) (x i) (y i)).trans
      (congrArg₂ (· * ·) (hx i j h) (hy i j h))
  inv_mem' := by
    intro x hx i j h
    exact (map_inv (bond (N i) (N j) h) (x i)).trans
      (congrArg (·⁻¹) (hx i j h))

/-- The kernels are directed by reverse inclusion, the finite free ranks
are positive and unbounded, and the comparison is a topological group
isomorphism whose coordinates are the quotient maps. -/
def IsQuotientPresentation.{u,v} (G : ProfiniteGrp.{u}) {I : Type u}
    (N : I → Subgroup G) [∀ i, (N i).Normal] : Prop :=
  Nonempty I ∧
  (∀ i, IsClosed (N i : Set G)) ∧
  (∀ i j, ∃ k, N k ≤ N i ∧ N k ≤ N j) ∧
  (∃ r : I → ℕ,
    (∀ i, 0 < r i ∧ ∃ b : Fin (r i) → G ⧸ N i, IsFreeBasis.{u,v,0} b) ∧
    ∀ n : ℕ, ∃ i, n < r i) ∧
  ∃ e : G ≃* threads G N, Continuous e ∧ Continuous e.symm ∧
    ∀ (g : G) (i : I), (e g).val i = QuotientGroup.mk' (N i) g

/-- A topologically generating finite tuple on a stage transfers to a
free basis on any group topologically isomorphic to that stage. -/
theorem stageBasis.{u,v} {X H : Type u} [Fintype X] [Group H] [TopologicalSpace H]
    (S : Stage X) (e : H ≃* S.D) (hc : Continuous e) (hi : Continuous e.symm) :
    ∃ b : Fin (Fintype.card X) → H, IsFreeBasis.{u,v,0} b := by
  let l := Fintype.equivFin X
  let b (k : Fin (Fintype.card X)) := e.symm (S.b (l.symm k))
  refine ⟨b, by rw [cofinite_eq_bot]; exact tendsto_bot, ?_⟩
  intro T a _
  obtain ⟨f, hf⟩ := S.free T (fun x => a (l x))
  let q : H →ₜ* S.D := ⟨e.toMonoidHom, hc⟩
  let w : S.D →ₜ* H := ⟨e.symm.toMonoidHom, hi⟩
  refine ⟨f.comp q, ?_, ?_⟩
  · intro k
    change f (e (e.symm (S.b (l.symm k)))) = a k
    rw [e.apply_symm_apply, hf, l.apply_symm_apply]
  · intro g hg
    have he : g.comp w = f := by
      apply S.gen.ext
      intro x
      change g (e.symm (S.b x)) = f (S.b x)
      rw [hf, ← hg]
      simp only [b, l.symm_apply_apply]
    apply ContinuousMonoidHom.ext
    intro z
    change g z = f (e z)
    rw [← he]
    exact (congrArg g (e.symm_apply_apply z)).symm

/-- Closed directed cosets of a compatible tuple have a common point. -/
theorem canonicalComparison.{u} (G : ProfiniteGrp.{u}) {I : Type u} [Nonempty I]
    (N : I → Subgroup G) [∀ i, (N i).Normal] (hc : ∀ i, IsClosed (N i : Set G))
    (hd : ∀ i j, ∃ k, N k ≤ N i ∧ N k ≤ N j)
    (hs : ∀ g h : G, (∀ i, QuotientGroup.mk' (N i) g = QuotientGroup.mk' (N i) h) → g = h) :
    ∃ e : G ≃* threads G N, Continuous e ∧ Continuous e.symm ∧
      ∀ (g : G) (i : I), (e g).val i = QuotientGroup.mk' (N i) g := by
  let q (i : I) := QuotientGroup.mk' (N i)
  have ct (i : I) : Continuous (q i) := QuotientGroup.continuous_mk
  have ht (i : I) : T2Space (G ⧸ N i) := by
    have := hc i
    infer_instance
  let m : G →* threads G N :=
    (MonoidHom.pi q).codRestrict (threads G N) (fun _ _ _ _ => rfl)
  have cm : Continuous m := continuous_induced_rng.mpr (continuous_pi ct)
  have inj : Function.Injective m := by
    intro g h hh
    exact hs g h (fun i => congrFun (congrArg Subtype.val hh) i)
  have surj : Function.Surjective m := by
    intro t
    let F (i : I) := {g : G | q i g = t.val i}
    have cl (i : I) : IsClosed (F i) := isClosed_eq (ct i) continuous_const
    have ne (i : I) : (F i).Nonempty := QuotientGroup.mk'_surjective (N i) (t.val i)
    have sub (i j : I) (h : N i ≤ N j) : F i ⊆ F j := by
      intro g hg
      change q i g = t.val i at hg
      exact (congrArg (bond (N i) (N j) h) hg).trans (t.property i j h)
    have dir : Directed (· ⊇ ·) F := by
      intro i j
      obtain ⟨k, hi, hj⟩ := hd i j
      exact ⟨k, sub k i hi, sub k j hj⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F dir ne
      (fun i => (cl i).isCompact) cl
    exact ⟨g, Subtype.ext (funext (Set.mem_iInter.mp hg))⟩
  let e := MulEquiv.ofBijective m ⟨inj, surj⟩
  exact ⟨e, cm, (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) cm).continuous_invFun,
    fun _ _ => rfl⟩

theorem Assembly.presentation.{u,v} {Y : Type u} (B : Assembly Y) :
    IsQuotientPresentation.{u,v} B.G B.ker := by
  have : Nonempty (Index Y) := ⟨⟨0, ∅⟩⟩
  let e (i : Index Y) : B.G ⧸ B.ker i ≃* i.D :=
    QuotientGroup.quotientKerEquivOfSurjective (B.proj i).toMonoidHom (B.onto i)
  have ce (i : Index Y) : Continuous (e i) := by
    apply (QuotientGroup.isQuotientMap_mk (B.ker i)).continuous_iff.mpr
    exact map_continuous (B.proj i)
  refine ⟨this, B.kerClosed, B.directed, ⟨Index.rank, ?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨i.rank_pos, stageBasis i.stage (e i) (ce i)
      (Continuous.homeoOfEquivCompactToT2 (f := (e i).toEquiv) (ce i)).continuous_invFun⟩
  · intro n
    refine ⟨⟨n, ∅⟩, ?_⟩
    rw [Index.rank_eq]
    exact Nat.lt_add_right _ (Nat.lt_succ_self _)
  · apply canonicalComparison B.G B.ker B.kerClosed B.directed
    intro g h he
    exact B.sep g h (fun i => congrArg (e i) (he i))

theorem Assembly.nonfree.{u,v} {Y : Type u} [Uncountable Y] (B : Assembly Y) :
    ¬ ∃ (X : Type u) (b : X → B.G), IsFreeBasis.{u,v,u} b := by
  rintro ⟨X, b, hb, hf⟩
  obtain ⟨C, _, _, _, hc⟩ := cyclicTest.{v} 3 (by decide)
  have : Countable (B.G →ₜ* C) := B.few hc
  have : Countable X := countable_index (T := C) b (fun a ha => (hf C a ha).exists)
  obtain ⟨D, _, _, _, hd⟩ := cyclicTest.{v} 2 (by decide)
  have : Uncountable (B.G →ₜ* D) := B.many hd
  apply (not_countable (α := B.G →ₜ* D))
  apply countable_maps hb
  intro f g h
  exact (hf D (fun x => g (b x)) (tends_map hb g)).unique h (fun _ => rfl)

/-- An affirmative answer to Kourovka Notebook 15.59. -/
theorem exists_nonfree_limit.{u,v} :
    ∃ G : ProfiniteGrp.{u},
      (¬ ∃ (X : Type u) (b : X → G), IsFreeBasis.{u,v,u} b) ∧
      (¬ FirstCountableTopology G) ∧
      ∃ (I : Type u) (N : I → Subgroup G) (hN : ∀ i, (N i).Normal),
        @IsQuotientPresentation.{u,v} G I N hN := by
  let B := Assembly.make (ULift.{u} ℝ)
  exact ⟨B.G, B.nonfree, B.notFirst, Index (ULift.{u} ℝ), B.ker, B.normal, B.presentation⟩

end Kourovka1559
