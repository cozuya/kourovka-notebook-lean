module
public import Mixed

@[expose] public section

namespace Mixed102

universe u

def ByWords (K : Set GrpCat.{u}) : Prop :=
  ∃ (C : Type u) (W : Set (FreeGroup (C ⊕ ℕ))), ∀ G : GrpCat.{u}, G ∈ K ↔ Models W G

def Reaches (G H : GrpCat.{u}) : Prop := ∃ f : G → H, Carries f

theorem outside {K : Set GrpCat.{u}} (hk : Stable K) (hn : ¬ ByWords K) (P : K) :
    ∃ H : K, ¬ Reaches P.1 H.1 := by
  by_contra! h
  apply hn
  refine ⟨P.1, {l | ∀ x : ℕ → P.1, FreeGroup.lift (Sum.elim id x) l = 1}, fun G => ?_⟩
  rw [← principal]
  exact ⟨fun hg => h ⟨G, hg⟩, fun ⟨_, hf⟩ => stable_transfer hk P.2 hf⟩

/-- A product containing each earlier group as well as one obstruction for it. -/
theorem next {K : Set GrpCat.{u}} (hk : Stable K) (hn : ¬ ByWords K)
    (I : Type u) (P : I → K) :
    ∃ Q : K, ∀ i, Reaches Q.1 (P i).1 ∧ ¬ Reaches (P i).1 Q.1 := by
  choose B hB using outside hk hn
  let G : I ⊕ I → GrpCat.{u} := Sum.elim (fun i => (P i).1) (fun i => (B (P i)).1)
  have hg (j) : G j ∈ K := by
    cases j with
    | inl i => exact (P i).2
    | inr i => exact (B (P i)).2
  let Q : K := ⟨_, hk.2.1 _ G hg⟩
  have he (j) : Reaches Q.1 (G j) := by
    let e := Pi.evalMonoidHom (fun i => ↑(G i)) j
    exact ⟨e, carries_onto e (Function.surjective_eval (β := fun i => ↑(G i)) j)⟩
  refine ⟨Q, fun i => ⟨he (Sum.inl i), ?_⟩⟩
  rintro ⟨f, hf⟩
  obtain ⟨g, hg'⟩ := he (Sum.inr i)
  exact hB (P i) ⟨g ∘ f, carries_comp hf hg'⟩

theorem descending {K : Set GrpCat.{u}} (hk : Stable K) (hn : ¬ ByWords K) :
    ∃ G : Ordinal.{u} → GrpCat.{u}, ∀ α β, α < β →
      Reaches (G β) (G α) ∧ ¬ Reaches (G α) (G β) := by
  have step (β : Ordinal.{u}) (P : ∀ α, α < β → K) :
      ∃ Q : K, ∀ α (h : α < β), Reaches Q.1 (P α h).1 ∧ ¬ Reaches (P α h).1 Q.1 := by
    let e := equivShrink.{u} (Set.Iio β)
    obtain ⟨Q, hQ⟩ := next hk hn _ (fun i => P (e.symm i).1 (e.symm i).2)
    refine ⟨Q, fun α h => ?_⟩
    have hs := hQ (e ⟨α, h⟩)
    rw [e.symm_apply_apply] at hs
    exact hs
  choose F hF using step
  let wf : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) := wellFounded_lt
  let p := wf.fix (C := fun _ => K) F
  refine ⟨fun i => (p i).1, fun α β h => ?_⟩
  have eq : p β = F β (fun i _ => p i) := wf.fix_eq F β
  dsimp only
  rw [eq]
  exact hF β _ α h

/-- A strictly increasing ordinal-indexed union is still stable but cannot have
one relatively free generator. -/
theorem union_example (M : Ordinal.{u} → Set GrpCat.{u}) (hs : ∀ α, Stable (M α))
    (hm : ∀ α β, α < β → M α ⊆ M β)
    (ht : ∀ α β, α < β → ∃ G, G ∈ M β ∧ G ∉ M α) :
    ∃ K : Set GrpCat.{u}, Stable K ∧ ¬ ByWords K := by
  let K : Set GrpCat.{u} := {G | ∃ α, G ∈ M α}
  refine ⟨K, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro G H ⟨α, ha⟩ f hf
    exact ⟨α, (hs α).1 G H ha f hf⟩
  · intro I G hg
    change ∀ i, ∃ α, G i ∈ M α at hg
    choose a ha using hg
    let β := ⨆ i, a i
    refine ⟨β, (hs β).2.1 I G (fun i => ?_)⟩
    rcases (Ordinal.le_iSup a i).lt_or_eq with h|h
    · exact hm _ _ h (ha i)
    · exact (congrArg (fun j => G i ∈ M j) h).mp (ha i)
  · rintro G ⟨α, ha⟩ I S hS
    exact ⟨α, (hs α).2.2 G ha I S hS⟩
  · rintro ⟨C, W, hW⟩
    obtain ⟨P, hp, h⟩ := free_model W
    obtain ⟨α, ha⟩ := (hW P).mpr hp
    obtain ⟨G, hg, hn⟩ := ht α _ (Order.lt_succ α)
    obtain ⟨f, hf⟩ := h G ((hW G).mp ⟨_, hg⟩)
    exact hn (stable_transfer (hs α) ha hf)

end Mixed102
