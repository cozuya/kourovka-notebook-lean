module

public import Kourovka1478

/-!
# Verification statements for `kourovka_14_78_components`

Exactly two theorems, both *stated* using only Lean core and Mathlib constants:

* `kourovka_14_78_restatement`: its type is identical to the type of
  `kourovka_14_78_components`, the last theorem of `Kourovka1478.lean`.
* `kourovka_14_78_nonvacuous`: `∃ x₁, …, ∃ xₙ, True`, where `x₁ … xₙ` are all the leading
  `∀`-binders of that type, in the same order and with the same types. Witness: `mem₁` = the
  trivial groups, `mem₂` = all finite groups.

As in the main file, the Gaschütz–Lubeseder–Schmid theorem is NOT formalized: the conclusion
is saturation of the two formations, not locality.
-/

@[expose] public section

universe u

/-- **Restatement of `kourovka_14_78_components`** (same type). -/
theorem kourovka_14_78_restatement
    (mem₁ mem₂ : ∀ (G : Type u) [Group G], Prop)
    -- `mem₁` is a formation of finite groups
    (fin₁ : ∀ {G : Type u} [Group G], mem₁ G → Finite G)
    (iso₁ : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → mem₁ G → mem₁ H)
    (quot₁ : ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], mem₁ G → mem₁ (G ⧸ N))
    (inf₁ : ∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        mem₁ (G ⧸ N₁) → mem₁ (G ⧸ N₂) → mem₁ (G ⧸ (N₁ ⊓ N₂)))
    -- `mem₂` is a formation of finite groups
    (fin₂ : ∀ {G : Type u} [Group G], mem₂ G → Finite G)
    (iso₂ : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → mem₂ G → mem₂ H)
    (quot₂ : ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], mem₂ G → mem₂ (G ⧸ N))
    (inf₂ : ∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        mem₂ (G ⧸ N₁) → mem₂ (G ⧸ N₂) → mem₂ (G ⧸ (N₁ ⊓ N₂)))
    -- the intersection is saturated
    (hH : ∀ (G : Type u) [Group G] [Finite G],
        (mem₁ (G ⧸ frattini G) ∧ mem₂ (G ⧸ frattini G)) → (mem₁ G ∧ mem₂ G))
    -- the ordinary formation join is local
    (hMloc : ∃ f : ℕ → ∀ (G : Type u) [Group G], Prop,
        (∀ p : ℕ,
          (∀ {G : Type u} [Group G], f p G → Finite G) ∧
          (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → f p G → f p H) ∧
          (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], f p G → f p (G ⧸ N)) ∧
          (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
            f p (G ⧸ N₁) → f p (G ⧸ N₂) → f p (G ⧸ (N₁ ⊓ N₂)))) ∧
        ∀ (G : Type u) [Group G],
          (Finite G ∧ ∀ (memK : ∀ (Y : Type u) [Group Y], Prop),
            (∀ {G : Type u} [Group G], memK G → Finite G) →
            (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → memK G → memK H) →
            (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], memK G → memK (G ⧸ N)) →
            (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
              memK (G ⧸ N₁) → memK (G ⧸ N₂) → memK (G ⧸ (N₁ ⊓ N₂))) →
            (∀ (Y : Type u) [Group Y], mem₁ Y → memK Y) →
            (∀ (Y : Type u) [Group Y], mem₂ Y → memK Y) →
            memK G) ↔
          (Finite G ∧ ∀ (A B : Subgroup G) [A.Normal] [B.Normal],
            (B < A ∧ ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A) →
            ∀ p : ℕ, p.Prime → p ∣ B.relIndex A →
              haveI : (A.map (QuotientGroup.mk' B)).Normal :=
                Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective B)
              f p (G ⧸ (Subgroup.centralizer
                ((A.map (QuotientGroup.mk' B) : Subgroup (G ⧸ B)) : Set (G ⧸ B))).comap
                  (QuotientGroup.mk' B))))
    -- the ordinary formation join is saturated
    (hMsat : ∀ (G : Type u) [Group G] [Finite G],
        (Finite (G ⧸ frattini G) ∧ ∀ (memK : ∀ (Y : Type u) [Group Y], Prop),
          (∀ {G : Type u} [Group G], memK G → Finite G) →
          (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → memK G → memK H) →
          (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], memK G → memK (G ⧸ N)) →
          (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
            memK (G ⧸ N₁) → memK (G ⧸ N₂) → memK (G ⧸ (N₁ ⊓ N₂))) →
          (∀ (Y : Type u) [Group Y], mem₁ Y → memK Y) →
          (∀ (Y : Type u) [Group Y], mem₂ Y → memK Y) →
          memK (G ⧸ frattini G)) →
        (Finite G ∧ ∀ (memK : ∀ (Y : Type u) [Group Y], Prop),
          (∀ {G : Type u} [Group G], memK G → Finite G) →
          (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → memK G → memK H) →
          (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], memK G → memK (G ⧸ N)) →
          (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
            memK (G ⧸ N₁) → memK (G ⧸ N₂) → memK (G ⧸ (N₁ ⊓ N₂))) →
          (∀ (Y : Type u) [Group Y], mem₁ Y → memK Y) →
          (∀ (Y : Type u) [Group Y], mem₂ Y → memK Y) →
          memK G)) :
    (∀ (G : Type u) [Group G] [Finite G], mem₁ (G ⧸ frattini G) → mem₁ G) ∧
    (∀ (G : Type u) [Group G] [Finite G], mem₂ (G ⧸ frattini G) → mem₂ G) :=
  kourovka_14_78_components mem₁ mem₂ fin₁ iso₁ quot₁ inf₁ fin₂ iso₂ quot₂ inf₂ hH hMloc hMsat

/-- **Non-vacuity of `kourovka_14_78_components`**: all of its leading binders, hypotheses
included, can be inhabited at once. Witness: `mem₁` = trivial groups, `mem₂` = all finite
groups; the intersection is the class of trivial groups and the join is the class of all finite
groups, which is `LF(f)` for `f(p)` = all finite groups. -/
theorem kourovka_14_78_nonvacuous :
    ∃ (mem₁ mem₂ : ∀ (G : Type u) [Group G], Prop),
    -- `mem₁` is a formation of finite groups
    ∃ (_ : ∀ {G : Type u} [Group G], mem₁ G → Finite G),
    ∃ (_ : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → mem₁ G → mem₁ H),
    ∃ (_ : ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], mem₁ G → mem₁ (G ⧸ N)),
    ∃ (_ : ∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        mem₁ (G ⧸ N₁) → mem₁ (G ⧸ N₂) → mem₁ (G ⧸ (N₁ ⊓ N₂))),
    -- `mem₂` is a formation of finite groups
    ∃ (_ : ∀ {G : Type u} [Group G], mem₂ G → Finite G),
    ∃ (_ : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → mem₂ G → mem₂ H),
    ∃ (_ : ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], mem₂ G → mem₂ (G ⧸ N)),
    ∃ (_ : ∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        mem₂ (G ⧸ N₁) → mem₂ (G ⧸ N₂) → mem₂ (G ⧸ (N₁ ⊓ N₂))),
    -- the intersection is saturated
    ∃ (_ : ∀ (G : Type u) [Group G] [Finite G],
        (mem₁ (G ⧸ frattini G) ∧ mem₂ (G ⧸ frattini G)) → (mem₁ G ∧ mem₂ G)),
    -- the ordinary formation join is local
    ∃ (_ : ∃ f : ℕ → ∀ (G : Type u) [Group G], Prop,
        (∀ p : ℕ,
          (∀ {G : Type u} [Group G], f p G → Finite G) ∧
          (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → f p G → f p H) ∧
          (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], f p G → f p (G ⧸ N)) ∧
          (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
            f p (G ⧸ N₁) → f p (G ⧸ N₂) → f p (G ⧸ (N₁ ⊓ N₂)))) ∧
        ∀ (G : Type u) [Group G],
          (Finite G ∧ ∀ (memK : ∀ (Y : Type u) [Group Y], Prop),
            (∀ {G : Type u} [Group G], memK G → Finite G) →
            (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → memK G → memK H) →
            (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], memK G → memK (G ⧸ N)) →
            (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
              memK (G ⧸ N₁) → memK (G ⧸ N₂) → memK (G ⧸ (N₁ ⊓ N₂))) →
            (∀ (Y : Type u) [Group Y], mem₁ Y → memK Y) →
            (∀ (Y : Type u) [Group Y], mem₂ Y → memK Y) →
            memK G) ↔
          (Finite G ∧ ∀ (A B : Subgroup G) [A.Normal] [B.Normal],
            (B < A ∧ ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A) →
            ∀ p : ℕ, p.Prime → p ∣ B.relIndex A →
              haveI : (A.map (QuotientGroup.mk' B)).Normal :=
                Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective B)
              f p (G ⧸ (Subgroup.centralizer
                ((A.map (QuotientGroup.mk' B) : Subgroup (G ⧸ B)) : Set (G ⧸ B))).comap
                  (QuotientGroup.mk' B)))),
    -- the ordinary formation join is saturated
    ∃ (_ : ∀ (G : Type u) [Group G] [Finite G],
        (Finite (G ⧸ frattini G) ∧ ∀ (memK : ∀ (Y : Type u) [Group Y], Prop),
          (∀ {G : Type u} [Group G], memK G → Finite G) →
          (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → memK G → memK H) →
          (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], memK G → memK (G ⧸ N)) →
          (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
            memK (G ⧸ N₁) → memK (G ⧸ N₂) → memK (G ⧸ (N₁ ⊓ N₂))) →
          (∀ (Y : Type u) [Group Y], mem₁ Y → memK Y) →
          (∀ (Y : Type u) [Group Y], mem₂ Y → memK Y) →
          memK (G ⧸ frattini G)) →
        (Finite G ∧ ∀ (memK : ∀ (Y : Type u) [Group Y], Prop),
          (∀ {G : Type u} [Group G], memK G → Finite G) →
          (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → memK G → memK H) →
          (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], memK G → memK (G ⧸ N)) →
          (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
            memK (G ⧸ N₁) → memK (G ⧸ N₂) → memK (G ⧸ (N₁ ⊓ N₂))) →
          (∀ (Y : Type u) [Group Y], mem₁ Y → memK Y) →
          (∀ (Y : Type u) [Group Y], mem₂ Y → memK Y) →
          memK G)),
    True := by
  have allFin : ∀ {G : Type u} [Group G], Finite G → Finite G := fun h => h
  have allIso : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → Finite G → Finite H :=
    fun e _ => Finite.of_equiv _ e.toEquiv
  have allQuot : ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal],
      Finite G → Finite (G ⧸ N) := fun _ _ h => @Quotient.finite _ h _
  have allInf : ∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
      Finite (G ⧸ N₁) → Finite (G ⧸ N₂) → Finite (G ⧸ (N₁ ⊓ N₂)) :=
    fun N₁ N₂ _ _ _ _ => Formation.finite_quot_inf N₁ N₂
  refine ⟨fun G _ => Subsingleton G, fun G _ => Finite G,
    fun h => Finite.of_subsingleton, fun e h => e.symm.injective.subsingleton,
    fun N _ h => (QuotientGroup.mk_surjective (s := N)).subsingleton, ?_,
    allFin, allIso, allQuot, allInf, ?_, ?_, ?_, trivial⟩
  · -- trivial groups: closure under `G/N₁, G/N₂ ↦ G/(N₁ ⊓ N₂)`
    intro G _ N₁ N₂ _ _ h1 h2
    refine ⟨fun a b => ?_⟩
    rw [← mul_inv_eq_one]
    exact Formation.eq_one_of_proj N₁ N₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · -- the intersection (trivial groups) is saturated: a finite group with trivial Frattini
    -- quotient is trivial
    clear allFin allIso allQuot allInf
    intro G _ _ h
    refine ⟨?_, inferInstance⟩
    have hsub := h.1
    have htop : frattini G = ⊤ := by
      rw [eq_top_iff]
      intro g _
      exact (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim _ _)
    rcases eq_top_or_exists_le_coatom (⊥ : Subgroup G) with h0 | ⟨K, hK, -⟩
    · exact Subgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top h0)
    · exact absurd (top_le_iff.1 (htop ▸ frattini_le_coatom hK)) hK.1
  · -- the join (all finite groups) is `LF(f)` with `f p` = all finite groups
    refine ⟨fun _ G _ => Finite G, fun _ => ⟨allFin, allIso, allQuot, allInf⟩, fun G _ => ?_⟩
    constructor
    · intro h
      exact ⟨h.1, fun A B _ _ _ p _ _ => @Quotient.finite _ h.1 _⟩
    · intro h
      exact ⟨h.1, fun memK _ _ _ _ _ h2 => h2 G h.1⟩
  · -- the join (all finite groups) is saturated
    intro G _ _ _
    exact ⟨inferInstance, fun memK _ _ _ _ _ h2 => h2 G inferInstance⟩
