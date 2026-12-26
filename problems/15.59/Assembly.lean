module
public import Coordinates

/-!
Assemble the group directly inside the product of the desired free
stages. Thus separation is built into the construction. All it takes to
prove directedness is to compare homomorphisms on the generators.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace Kourovka1559
universe u

section Span
variable {X P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

def span (a : X → P) : Subgroup P := (Subgroup.closure (Set.range a)).topologicalClosure

theorem span_closed (a : X → P) : IsClosed (span a : Set P) :=
  Subgroup.isClosed_topologicalClosure _

def letter (a : X → P) (x : X) : span a :=
  ⟨a x, (Subgroup.closure (Set.range a)).le_topologicalClosure
    (Subgroup.subset_closure (Set.mem_range_self x))⟩

theorem letter_gen [T2Space P] [CompactSpace P] (a : X → P) : Generates (letter a) := by
  have : CompactSpace (span a) := isCompact_iff_compactSpace.mp (span_closed a).isCompact
  intro L hc hl g
  have sub : span a ≤ L.map (span a).subtype := by
    apply Subgroup.topologicalClosure_minimal
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      exact ⟨letter a x, hl x, rfl⟩
    · exact (hc.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp (sub g.property)
  exact (Subtype.ext he : x = g) ▸ hx

end Span

structure Assembly (Y : Type u) where
  G : ProfiniteGrp.{u}
  x : ℕ → G
  y : Y → G
  gen : Generates (Sum.elim x y)
  tx : Tendsto x cofinite (𝓝 1)
  ty : Tendsto y cofinite (𝓝 1)
  proj : ∀ i : Index Y, G →ₜ* i.D
  px : ∀ (i : Index Y) k, proj i (x k) = i.ordinary k
  py : ∀ (i : Index Y) z, proj i (y z) = i.special z
  sep : ∀ g h : G, (∀ i, proj i g = proj i h) → g = h

namespace Assembly

def make (Y : Type u) : Assembly Y := by
  let P := (i : Index Y) → i.D
  let a : ℕ ⊕ Y → P := Sum.elim (fun k i => i.ordinary k) (fun y i => i.special y)
  have : CompactSpace (span a) := isCompact_iff_compactSpace.mp (span_closed a).isCompact
  let p (i : Index Y) : span a →ₜ* i.D :=
    ⟨(Pi.evalMonoidHom (fun j : Index Y => j.D) i).comp (span a).subtype,
      (continuous_apply i).comp continuous_subtype_val⟩
  refine ⟨ProfiniteGrp.of (span a), fun k => letter a (.inl k), fun y => letter a (.inr y),
    ?_, ?_, ?_, p, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · have he : Sum.elim (fun k => letter a (.inl k)) (fun y => letter a (.inr y)) = letter a := by
      funext z; cases z <;> rfl
    rw [he]
    exact letter_gen a
  · apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_nhds_of_eventually_eq ((eventually_ge_atTop i.rank).mono fun _ h =>
      i.ordinary_high h)
  · apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    apply eventually_cofinite.mpr
    exact i.A.finite_toSet.subset fun _ h => by_contra fun he => h (i.special_out he)
  · exact fun _ _ h => Subtype.ext (funext h)

variable {Y : Type u} (B : Assembly Y)

theorem fixed (z : Y) : part (B.y z) = B.y z := by
  apply B.sep
  intro i
  rw [map_part, B.py, i.special_fixed]

theorem onto (i : Index Y) : Function.Surjective (B.proj i) := by
  have hc : Continuous (B.proj i) := (B.proj i).continuous_toFun
  apply i.stage.gen (B.proj i).toMonoidHom.range hc.isClosedMap.isClosed_range
  rintro (k | z)
  · exact ⟨B.x k.val, (B.px i k.val).trans (i.ordinary_base k)⟩
  · refine ⟨B.y z.val * B.x (i.slot z), ?_⟩
    change B.proj i _ = i.c z
    rw [map_mul, B.py, B.px, i.recovered]

theorem refineProj {i j : Index Y} (h : i.Covers j) :
    ∃ e : i.D →ₜ* j.D, e.comp (B.proj i) = B.proj j := by
  obtain ⟨e, he, he'⟩ := i.factor h
  refine ⟨e, B.gen.ext ?_⟩
  rintro (k | z)
  · change e (B.proj i (B.x k)) = B.proj j (B.x k)
    rw [B.px, B.px, he]
  · change e (B.proj i (B.y z)) = B.proj j (B.y z)
    rw [B.py, B.py, he']

def ker (i : Index Y) : Subgroup B.G := (B.proj i).toMonoidHom.ker

instance normal (i : Index Y) : (B.ker i).Normal := MonoidHom.normal_ker _

theorem kerClosed (i : Index Y) : IsClosed (B.ker i : Set B.G) :=
  isClosed_singleton.preimage (show Continuous (B.proj i) from (B.proj i).continuous_toFun)

theorem kerLe {i j : Index Y} (h : i.Covers j) : B.ker i ≤ B.ker j := by
  obtain ⟨e, he⟩ := B.refineProj h
  intro g hg
  change B.proj i g = 1 at hg
  change B.proj j g = 1
  rw [← he, ContinuousMonoidHom.comp_toFun, hg, map_one]

theorem directed (i j : Index Y) : ∃ k, B.ker k ≤ B.ker i ∧ B.ker k ≤ B.ker j := by
  obtain ⟨k, hi, hj⟩ := i.refineTwo j
  exact ⟨k, B.kerLe hi, B.kerLe hj⟩

end Assembly
end Kourovka1559
