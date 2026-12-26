module
public import Mathlib

@[expose] public section

namespace Mixed102

universe u v w

open FreeGroup (lift lift_unique lift_apply_of)

/-- The countable relational signature used to detect maps that transport identities. -/
abbrev Label := FreeGroup (ℕ ⊕ ℕ)

def Holds (G : Type u) [Group G] (l : Label) (c : ℕ → G) : Prop :=
  ∀ x : ℕ → G, lift (Sum.elim c x) l = 1

def Carries {G H : Type u} [Group G] [Group H] (f : G → H) : Prop :=
  ∀ l c, Holds G l c → Holds H l (f ∘ c)

def Models {C : Type u} (W : Set (FreeGroup (C ⊕ ℕ))) (G : GrpCat.{u}) : Prop :=
  ∃ c : C → G, ∀ w ∈ W, ∀ x : ℕ → G, lift (Sum.elim c x) w = 1

def Stable (K : Set GrpCat.{u}) : Prop :=
  (∀ G H : GrpCat.{u}, G ∈ K → ∀ f : G →* H, Function.Surjective f → H ∈ K) ∧
  (∀ (I : Type u) (G : I → GrpCat.{u}),
    (∀ i, G i ∈ K) → GrpCat.of ((i : I) → G i) ∈ K) ∧
  (∀ G : GrpCat.{u}, G ∈ K → ∀ (I : Type u) (S : Subgroup (I → G)),
    (∀ g : G, (fun _ : I => g) ∈ S) → GrpCat.of S ∈ K)

theorem post {C : Type u} {V : Type v} {G H : Type w} [Group G] [Group H]
    (f : G →* H) (c : C → G) (x : V → G) (l : FreeGroup (C ⊕ V)) :
    f (lift (Sum.elim c x) l) = lift (Sum.elim (f ∘ c) (f ∘ x)) l := by
  apply lift_unique (f.comp (lift (Sum.elim c x)))
  intro a
  cases a <;> simp

theorem carries_onto {G H : Type u} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) : Carries f := by
  intro l c h x
  obtain ⟨y, rfl⟩ := hf.comp_left x
  rw [← post, h y, map_one]

theorem carries_comp {G H J : Type u} [Group G] [Group H] [Group J]
    {f : G → H} {g : H → J} (hf : Carries f) (hg : Carries g) : Carries (g ∘ f) :=
  fun l c h => hg l _ (hf l c h)

theorem finite_letters {A : Type u} (l : FreeGroup A) :
    ∃ s : Set A, s.Finite ∧ ∀ (G : Type v) [Group G] (a b : A → G),
      Set.EqOn a b s → lift a l = lift b l := by
  induction l using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, by intros; simp⟩
  | of z =>
    refine ⟨{z}, Set.finite_singleton z, ?_⟩
    intro G _ a b h
    rw [lift_apply_of, lift_apply_of, h (Set.mem_singleton z)]
  | inv_of z ih =>
    obtain ⟨s, hs, h⟩ := ih
    refine ⟨s, hs, ?_⟩
    intro G _ a b hab
    rw [map_inv, map_inv, h G a b hab]
  | mul l r ih₁ ih₂ =>
    obtain ⟨s, hs, h⟩ := ih₁
    obtain ⟨t, ht, k⟩ := ih₂
    refine ⟨s ∪ t, hs.union ht, ?_⟩
    intro G _ a b hab
    rw [map_mul, map_mul, h G a b (hab.mono Set.subset_union_left),
      k G a b (hab.mono Set.subset_union_right)]

theorem number_values {A : Type u} {B : Type v} [Nonempty B] (f : A → B)
    {s : Set A} (hs : s.Finite) :
    ∃ (p : A → ℕ) (g : ℕ → B), ∀ a ∈ s, g (p a) = f a := by
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_subset_range.mp (hs.image f).countable
  refine ⟨Function.invFun g ∘ f, g, fun a ha => ?_⟩
  exact Function.invFun_eq (hg (Set.mem_image_of_mem f ha))

theorem reindex {C : Type u} {V : Type v} {G : Type w} [Group G] (p : C → ℕ) (q : V → ℕ)
    (d y : ℕ → G) (l : FreeGroup (C ⊕ V)) :
    lift (Sum.elim d y) (FreeGroup.map (Sum.map p q) l) = lift (Sum.elim (d ∘ p) (y ∘ q)) l := by
  apply lift_unique ((lift (Sum.elim d y)).comp (FreeGroup.map (Sum.map p q)))
  intro a
  cases a <;> simp

/-- Countably many coefficient and variable slots suffice, even when testing
relations in a free group on a much larger alphabet. -/
theorem transfer {C G H : Type u} {V : Type v} [Group G] [Group H] {f : G → H} (hf : Carries f)
    (c : C → G) (l : FreeGroup (C ⊕ V))
    (h : ∀ a : V → G, lift (Sum.elim c a) l = 1) (x : V → H) :
    lift (Sum.elim (f ∘ c) x) l = 1 := by
  obtain ⟨s, hs, he⟩ := finite_letters.{max u v,u} l
  obtain ⟨p, d, hd⟩ := number_values c (hs.preimage (Sum.inl_injective.injOn))
  obtain ⟨q, y, hy⟩ := number_values x (hs.preimage (Sum.inr_injective.injOn))
  have hh : Holds G (FreeGroup.map (Sum.map p q) l) d := by
    intro a
    rw [reindex, ← h (a ∘ q)]
    apply he
    rintro (z|z) hz
    · exact hd z hz
    · rfl
  have ht := hf _ _ hh y
  rw [reindex] at ht
  rw [← ht]
  apply he
  rintro (z|z) hz
  · exact congrArg f (hd z hz).symm
  · exact (hy z hz).symm

theorem of_models {G H : GrpCat.{u}} (f : G → H)
    (hf : ∀ l : FreeGroup (G ⊕ ℕ), (∀ x : ℕ → G, lift (Sum.elim id x) l = 1) →
      ∀ x : ℕ → H, lift (Sum.elim f x) l = 1) : Carries f := by
  intro l c h x
  have step {B : Type u} [Group B] (a : G → B) (z : ℕ → B) :
      lift (Sum.elim a z) (FreeGroup.map (Sum.map c id) l) = lift (Sum.elim (a ∘ c) z) l := by
    apply lift_unique ((lift (Sum.elim a z)).comp (FreeGroup.map (Sum.map c id)))
    intro y
    cases y <;> simp
  rw [← step]
  apply hf
  intro y
  rw [step]
  exact h y

theorem principal (G H : GrpCat.{u}) :
    (∃ f : G → H, Carries f) ↔ Models {l : FreeGroup (G ⊕ ℕ) |
      ∀ x : ℕ → G, lift (Sum.elim id x) l = 1} H := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun l h => transfer hf id l h⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, of_models f hf⟩


/-- Realize a target as an image of a subgroup of term functions. -/
theorem stable_transfer {K : Set GrpCat.{u}} (hk : Stable K) {G H : GrpCat.{u}}
    (hg : G ∈ K) {f : G → H} (hf : Carries f) : H ∈ K := by
  let t : FreeGroup (G ⊕ H) →* ((H → G) → G) :=
    MonoidHom.pi fun a => lift (Sum.elim id a)
  let e : FreeGroup (G ⊕ H) →* H := lift (Sum.elim f id)
  have hs : GrpCat.of t.range ∈ K := by
    apply hk.2.2 G hg (H → G) t.range
    intro g
    refine ⟨FreeGroup.of (Sum.inl g), ?_⟩
    funext a
    exact lift_apply_of
  have hker : t.rangeRestrict.ker ≤ e.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro l hl
    exact transfer hf id l (fun a => congrFun (MonoidHom.mem_ker.mp hl) a) id
  let q := t.rangeRestrict.liftOfSurjective t.rangeRestrict_surjective ⟨e, hker⟩
  apply hk.1 _ _ hs q
  intro y
  refine ⟨t.rangeRestrict (FreeGroup.of (Sum.inr y)), ?_⟩
  dsimp only [q, MonoidHom.liftOfSurjective]
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  exact lift_apply_of

open Filter

theorem eventual_eval {A : Type v} {G : Type u} [Group G]
    (a : ℕ → A → G) (b : A → G) (h : ∀ i, ∀ᶠ n in atTop, a n i = b i) (l : FreeGroup A) :
    ∀ᶠ n in atTop, lift (a n) l = lift b l := by
  induction l using FreeGroup.induction_on with
  | one => simp
  | of i => simpa only [lift_apply_of] using h i
  | inv_of _ ih =>
    filter_upwards [ih] with n hn
    rw [map_inv, map_inv, hn]
  | mul _ _ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂] with n hn hm
    rw [map_mul, map_mul, hn, hm]

/-- Sending all free variables to one gives a map transporting identities:
for a fixed word, a sufficiently late tail of variables can be freely reassigned. -/
theorem fresh {C : Type u} {P H : GrpCat.{u}} (p : FreeGroup (C ⊕ ℕ) →* P)
    (hp : Function.Surjective p) (c : C → H) (e : (ℕ → H) → P →* H)
    (he : ∀ y l, e y (p l) = lift (Sum.elim c y) l) : Carries (e (fun _ => 1)) := by
  intro l d h x
  let y (n i : ℕ) : H := if i < n then 1 else x (i - n)
  have hval (z : P) : ∀ᶠ n in atTop, e (y n) z = e (fun _ => 1) z := by
    obtain ⟨w, rfl⟩ := hp z
    simp only [he]
    apply eventual_eval (fun n => Sum.elim c (y n))
    rintro (i|i)
    · exact Eventually.of_forall fun _ => rfl
    · filter_upwards [eventually_gt_atTop i] with n hn
      exact ite_eq_left hn
  have hs : ∀ᶠ n in atTop, lift (Sum.elim (e (y n) ∘ d) x) l =
      lift (Sum.elim (e (fun _ => 1) ∘ d) x) l := by
    apply eventual_eval (fun n => Sum.elim (e (y n) ∘ d) x)
    rintro (i|i)
    · exact hval (d i)
    · exact Eventually.of_forall fun _ => rfl
  obtain ⟨n, hn⟩ := hs.exists
  let z (i : ℕ) := p (FreeGroup.of (Sum.inr (i + n)))
  have hz : e (y n) ∘ z = x := by
    funext i
    simp [z, he, y]
  rw [← hn, ← hz, ← post, h z, map_one]

/-- A relatively free model and the single-generator property, for an arbitrary
small system of mixed words. -/
theorem free_model {C : Type u} (W : Set (FreeGroup (C ⊕ ℕ))) :
    ∃ P : GrpCat.{u}, Models W P ∧ ∀ H : GrpCat.{u}, Models W H → ∃ f : P → H, Carries f := by
  let T := FreeGroup (C ⊕ ℕ)
  let b : C → T := FreeGroup.of ∘ Sum.inl
  let R : Set T := {r | ∃ l ∈ W, ∃ x : ℕ → T, lift (Sum.elim b x) l = r}
  let N := Subgroup.normalClosure R
  let P := GrpCat.of (T ⧸ N)
  let p : T →* P := QuotientGroup.mk' N
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  refine ⟨P, ⟨p ∘ b, ?_⟩, ?_⟩
  · intro l hl x
    obtain ⟨y, rfl⟩ := hp.comp_left x
    rw [← post]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨l, hl, y, rfl⟩)
  · rintro H ⟨c, hc⟩
    have hk (y : ℕ → H) : N ≤ (lift (Sum.elim c y)).ker := by
      apply Subgroup.normalClosure_le_normal
      rintro r ⟨l, hl, x, rfl⟩
      apply MonoidHom.mem_ker.mpr
      rw [post]
      have eq : lift (Sum.elim c y) ∘ b = c := by
        funext i
        exact lift_apply_of
      rw [eq]
      exact hc l hl _
    let e (y : ℕ → H) : P →* H := QuotientGroup.lift N _ (hk y)
    exact ⟨_, fresh p hp c e (fun y l => QuotientGroup.lift_mk N (hk y) l)⟩

end Mixed102
