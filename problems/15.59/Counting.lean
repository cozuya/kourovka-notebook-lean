module
public import Assembly

/-!
Cofinite convergence makes the assignments to discrete targets finitely
supported. The distinction between targets of orders three and two then
rules out a free basis of any size.
-/
@[expose] public section
open Filter Topology TopologicalSpace
namespace Kourovka1559
universe u v

theorem cyclicTest (p : ℕ) (hp : 1 < p) :
    ∃ T : ProfiniteGrp.{v}, Finite T ∧ DiscreteTopology T ∧ Nontrivial T ∧ Nat.card T = p := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  let C := ULift.{v} (Multiplicative (ZMod p))
  let _ : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have : IsTopologicalGroup C := {}
  refine ⟨ProfiniteGrp.of C, inferInstanceAs (Finite C), inferInstanceAs (DiscreteTopology C),
    inferInstanceAs (Nontrivial C), ?_⟩
  exact (Nat.card_congr (Equiv.ulift.trans Multiplicative.toAdd : C ≃ ZMod p)).trans
    (Nat.card_zmod p)

variable {G : ProfiniteGrp.{u}} {T : ProfiniteGrp.{v}} {X : Type*}

theorem tends_map {b : X → G} (hb : Tendsto b cofinite (𝓝 1)) (f : G →ₜ* T) :
    Tendsto (fun x => f (b x)) cofinite (𝓝 1) := by
  simpa only [Function.comp_def, map_one] using ((map_continuous f).tendsto 1).comp hb

theorem countable_maps [Countable X] [Finite T] [DiscreteTopology T] {b : X → G}
    (hb : Tendsto b cofinite (𝓝 1))
    (he : ∀ f g : G →ₜ* T, (∀ x, f (b x) = g (b x)) → f = g) : Countable (G →ₜ* T) := by
  have hs (f : G →ₜ* T) : Set.Finite {x | f (b x) ≠ 1} := by
    have h := tends_map hb f
    rw [nhds_discrete, tendsto_pure, eventually_cofinite] at h
    exact h
  let code (f : G →ₜ* T) := ((hs f).image (fun x => (x, f (b x)))).toFinset
  have hc (f : G →ₜ* T) (x : X) (t : T) :
      (x,t) ∈ code f ↔ f (b x) ≠ 1 ∧ f (b x) = t := by
    simp [code, Set.Finite.mem_toFinset]
  suffices Function.Injective code from this.countable
  intro f g h
  apply he
  intro x
  by_cases hf : f (b x) = 1
  · by_cases hg : g (b x) = 1
    · exact hf.trans hg.symm
    have hm := (hc g x _).mpr ⟨hg, rfl⟩
    rw [← h] at hm
    exact ((hc f x _).mp hm).2
  · have hm := (hc f x _).mpr ⟨hf, rfl⟩
    rw [h] at hm
    exact ((hc g x _).mp hm).2.symm

theorem countable_index [Nontrivial T] [Countable (G →ₜ* T)] (b : X → G)
    (h : ∀ a : X → T, Tendsto a cofinite (𝓝 1) → ∃ f : G →ₜ* T, ∀ x, f (b x) = a x) :
    Countable X := by
  classical
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  let a (z x : X) : T := if x = z then t else 1
  have ha (z : X) : Tendsto (a z) cofinite (𝓝 1) := by
    apply tendsto_nhds_of_eventually_eq
    have hco : ∀ᶠ x in cofinite, x ≠ z := (Set.finite_singleton z).compl_mem_cofinite
    exact hco.mono fun _ hx => ite_eq_right hx
  choose f hf using fun z => h (a z) (ha z)
  suffices Function.Injective f from this.countable
  intro x z he
  by_contra hn
  have hh : a x x = a z x := by rw [← hf, he, hf]
  simp [a, hn, ht] at hh

namespace Assembly
variable {Y : Type u} (B : Assembly Y)

theorem few [Finite T] [DiscreteTopology T] (hc : Nat.card T = 3) : Countable (B.G →ₜ* T) := by
  have kill (f : B.G →ₜ* T) (z : Y) : f (B.y z) = 1 := by
    have hp : f (B.y z) ^ 3 = 1 := by rw [← hc]; exact pow_card_eq_one'
    calc
      f (B.y z) = f (part (B.y z)) := congrArg f (B.fixed z).symm
      _ = 1 := (map_part f _).trans (part_trivial _ hp)
  apply countable_maps B.tx
  intro f g h
  apply B.gen.ext
  rintro (k | z)
  · exact h k
  · exact (kill f z).trans (kill g z).symm

theorem distinguish [Nontrivial T] (hc : Nat.card T = 2) (z : Y) :
    ∃ f : B.G →ₜ* T, f (B.y z) ≠ 1 ∧ ∀ w, w ≠ z → f (B.y w) = 1 := by
  classical
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have hp : t ^ 3 = t := by
    have h : t ^ 2 = 1 := by rw [← hc]; exact pow_card_eq_one'
    rw [pow_succ, h, one_mul]
  let i : Index Y := ⟨0, {z}⟩
  let z' : i.A := ⟨z, Finset.mem_singleton.mpr rfl⟩
  obtain ⟨e, he⟩ := i.stage.free T (fun _ => t)
  refine ⟨e.comp (B.proj i), ?_, ?_⟩
  · have ec : e (i.c z') = t := he (.inr z')
    have hz : i.special z = part (i.c z') := i.special_mem z'
    rw [ContinuousMonoidHom.comp_toFun, B.py, hz, map_part, ec, part_fixed t hp]
    exact ht
  · intro w hw
    have h : w ∉ i.A := fun hm => hw (Finset.mem_singleton.mp hm)
    rw [ContinuousMonoidHom.comp_toFun, B.py, i.special_out h, map_one]

theorem many [Uncountable Y] [Nontrivial T] (hc : Nat.card T = 2) :
    Uncountable (B.G →ₜ* T) := by
  choose f hf hg using B.distinguish hc
  suffices Function.Injective f from this.uncountable
  intro z w he
  by_contra hn
  exact hf z (by rw [he, hg w z hn])

theorem notFirst [Uncountable Y] : ¬ FirstCountableTopology B.G := by
  intro h
  obtain ⟨D, _, _, ht, hc⟩ := cyclicTest.{0} 2 (by decide)
  have hy (z : Y) : B.y z ≠ 1 := by
    obtain ⟨f, hf, _⟩ := B.distinguish hc z
    exact fun he => hf (by rw [he, map_one])
  obtain ⟨U, hu⟩ := (𝓝 (1 : B.G)).exists_antitone_basis
  have hf (n : ℕ) : Set.Finite {z | B.y z ∉ U n} := mem_cofinite.mp (B.ty (hu.mem n))
  apply (not_countable (α := Y))
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion fun n => (hf n).countable).mono
  intro z _
  obtain ⟨n, hn⟩ := hu.mem_iff.mp
    (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr (hy z).symm))
  exact Set.mem_iUnion.mpr ⟨n, fun hm => hn hm rfl⟩

end Assembly
end Kourovka1559
