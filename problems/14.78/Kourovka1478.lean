module

public import Mathlib

/-!
Kourovka Notebook 14.78 — Lean 4 formalization of the argument recorded at
https://coldharvest.io/run/35 (proof.md).

Checked with Lean 4.35.0 (leanprover/lean4:v4.35.0) and Mathlib commit
56a005855ea17e0b0958f73ec801ae140b0a1679.

Main results
* `Formation.kourovka_14_78`: if `F₁`, `F₂` are formations of finite groups whose intersection
  is saturated and whose ordinary formation join is local and saturated, then `F₁` and `F₂`
  are saturated.
* `kourovka_14_78_components` (last theorem of the file): the same statement with every
  definition of this file unfolded, so that it mentions Lean core and Mathlib constants only.
* `Formation.kourovka_14_78_saturated`: the same with "local" replaced by the single
  consequence of locality the proof uses (`Formation.PrimeClosed`).

NOT formalized: the Gaschütz–Lubeseder–Schmid theorem (a formation of finite groups is local
iff it is nonempty and saturated). It is what converts the statements above into
"`H`, `M` local ⟹ `F₁`, `F₂` local", the form asked in the Notebook.

Correspondence with proof.md
* §1 (residuals commute on the join): `Formation.map_res`, `Formation.commClass`,
  `Formation.comm_res_of_mem_join`.
* §2 (Frattini cover of `G × C_p` inside `(ℤ/p²)^G ⋊ G`): `exists_frattini_cover`,
  `Cover.rho`, `Cover.no_cover`, `sum_eq_zero_of_right_invariant`, `Formation.res_inf_eq_bot`.
  (`C_p ∈ M` from locality: `Formation.primeClosed_of_isLocal`.)
* §3 (saturation of each complement): `Formation.saturated_of_sep`.
-/

@[expose] public section


open scoped Pointwise

universe u

/-! ## Frattini covers inside a finite group -/

/-- Inside a finite group `A` mapping onto `T`, there is a subgroup `E` still mapping onto `T`
whose kernel lies in the Frattini subgroup of `E` (take `E` minimal). -/
theorem exists_frattini_cover {A T : Type*} [Group A] [Finite A] [Group T]
    (ρ : A →* T) (hρ : Function.Surjective ρ) :
    ∃ E : Subgroup A, Function.Surjective (ρ.comp E.subtype) ∧
      (ρ.comp E.subtype).ker ≤ frattini E := by
  classical
  let S : Set (Subgroup A) := {E | Function.Surjective (ρ.comp E.subtype)}
  have hne : S.Nonempty := ⟨⊤, fun t => by
    obtain ⟨a, rfl⟩ := hρ t
    exact ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩⟩
  obtain ⟨E, hE, hmin⟩ := wellFounded_lt.has_min S hne
  refine ⟨E, hE, ?_⟩
  set K := (ρ.comp E.subtype).ker with hK
  simp only [frattini, Order.radical, le_iInf_iff]
  intro L hL
  by_contra hKL
  have htop : L ⊔ K = ⊤ := hL.2 _ (lt_of_le_of_ne le_sup_left (fun h => hKL (h ▸ le_sup_right)))
  -- `L`, viewed inside `A`, still maps onto `T`
  have hmem : L.map E.subtype ∈ S := by
    intro t
    obtain ⟨e, rfl⟩ := hE t
    have he : e ∈ L ⊔ K := htop ▸ Subgroup.mem_top e
    obtain ⟨l, hl, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 he
    refine ⟨⟨(l : A), Subgroup.mem_map_of_mem _ hl⟩, ?_⟩
    have hk' : ρ (k : A) = 1 := hk
    simp [hk']
  have hlt : L.map E.subtype < E := by
    refine lt_of_le_of_ne (Subgroup.map_subtype_le L) ?_
    intro heq
    apply hL.1
    rw [eq_top_iff]
    intro e _
    have : (e : A) ∈ L.map E.subtype := by rw [heq]; exact e.2
    obtain ⟨l, hl, hle⟩ := Subgroup.mem_map.1 this
    have : l = e := Subtype.ext hle
    exact this ▸ hl
  exact hmin _ hmem hlt

/-! ## The orbit-sum computation -/

/-- A function to `ZMod p` that is invariant under right translation by an element of
order `p` has total sum zero. -/
theorem sum_eq_zero_of_right_invariant {G : Type*} [Group G] [Fintype G] (p : ℕ)
    (x : G) (hx : orderOf x = p) (w : G → ZMod p) (hw : ∀ h, w (h * x) = w h) :
    ∑ h, w h = 0 := by
  classical
  let S := Subgroup.zpowers x
  have hpow : ∀ (k : ℤ) (h : G), w (h * x ^ k) = w h := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => intro h; rw [zpow_add_one, ← mul_assoc, hw, ih]
    | pred n ih =>
      intro h
      rw [zpow_sub_one, ← mul_assoc, ← hw (h * x ^ (-(n : ℤ)) * x⁻¹), inv_mul_cancel_right, ih]
  have hinv : ∀ (h : G) (s : S), w (h * s) = w h := by
    rintro h ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
    exact hpow k h
  have hout : ∀ g : G, (Quotient.out (g : G ⧸ S))⁻¹ * g ∈ S := fun g =>
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ S))
  let e : G ≃ (G ⧸ S) × S :=
    { toFun := fun g => ((g : G ⧸ S), ⟨(Quotient.out (g : G ⧸ S))⁻¹ * g, hout g⟩)
      invFun := fun qs => Quotient.out qs.1 * qs.2
      left_inv := fun g => by simp
      right_inv := by
        rintro ⟨q, s⟩
        have hq : ((Quotient.out q * (s : G) : G) : G ⧸ S) = q := by
          rw [QuotientGroup.mk_mul_of_mem _ s.2, QuotientGroup.out_eq']
        refine Prod.ext hq (Subtype.ext ?_)
        show (Quotient.out ((Quotient.out q * (s : G) : G) : G ⧸ S))⁻¹ * (Quotient.out q * s) = s
        rw [hq, inv_mul_cancel_left] }
  have hcard : Fintype.card S = p := by
    rw [← hx, Fintype.card_zpowers]
  calc ∑ h, w h = ∑ qs : (G ⧸ S) × S, w (e.symm qs) := (Equiv.sum_comp e.symm w).symm
    _ = ∑ q : G ⧸ S, ∑ s : S, w (e.symm (q, s)) := Fintype.sum_prod_type _
    _ = ∑ q : G ⧸ S, ∑ _s : S, w (Quotient.out q) := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
        exact hinv (Quotient.out q) s
    _ = 0 := by
        simp [hcard]

/-- If `p * r = 0` in `ZMod (p^2)` then `r` reduces to `0` modulo `p`. -/
theorem cast_eq_zero_of_mul_eq_zero (p : ℕ) [Fact p.Prime] (r : ZMod (p ^ 2))
    (h : (p : ZMod (p ^ 2)) * r = 0) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) r = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp⟩
  have h1 : ((p * r.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, h]
  have h1' : p * p ∣ p * r.val := by
    rw [← pow_two]; exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  have h2 : p ∣ r.val := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hp) h1'
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
  exact h2

/-! ## Formations of finite groups -/

/-- A formation of finite groups (living in universe `u`): a class of finite groups closed
under isomorphism, quotients, and `G/N₁, G/N₂ ∈ F → G/(N₁ ⊓ N₂) ∈ F`
(equivalently: closed under subdirect products). The empty class is allowed. -/
structure Formation : Type (u + 1) where
  mem : ∀ (G : Type u) [Group G], Prop
  finite : ∀ {G : Type u} [Group G], mem G → Finite G
  iso : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → mem G → mem H
  quot : ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], mem G → mem (G ⧸ N)
  inf : ∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
    mem (G ⧸ N₁) → mem (G ⧸ N₂) → mem (G ⧸ (N₁ ⊓ N₂))

namespace Formation

variable (F F₁ F₂ M : Formation.{u})

/-- Inclusion of formations. -/
def Sub (F K : Formation.{u}) : Prop := ∀ (X : Type u) [Group X], F.mem X → K.mem X

/-- A formation is nonempty. -/
def Nonempty : Prop := ∃ (X : Type u) (_ : Group X), F.mem X

/-- A formation is saturated: `G/Φ(G) ∈ F → G ∈ F`. -/
def Saturated : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], F.mem (G ⧸ frattini G) → F.mem G

section basic

variable {F}
variable {G H : Type u} [Group G] [Group H]

theorem of_surjective (f : G →* H) (hf : Function.Surjective f) (h : F.mem G) : F.mem H :=
  F.iso (QuotientGroup.quotientKerEquivOfSurjective f hf) (F.quot _ h)

/-- Key lemma A: pushing a quotient forward along a surjection. -/
theorem mem_quot_map (f : G →* H) (hf : Function.Surjective f)
    (N : Subgroup G) [N.Normal] (K : Subgroup H) [K.Normal] (hNK : N ≤ K.comap f)
    (h : F.mem (G ⧸ N)) : F.mem (H ⧸ K) := by
  refine of_surjective (QuotientGroup.map N K f hNK) ?_ h
  intro q
  induction q using QuotientGroup.induction_on with
  | H y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨(x : G ⧸ N), rfl⟩

theorem mem_quot_of_le {N K : Subgroup G} [N.Normal] [K.Normal] (hNK : N ≤ K)
    (h : F.mem (G ⧸ N)) : F.mem (G ⧸ K) :=
  mem_quot_map (MonoidHom.id G) Function.surjective_id N K hNK h

/-- Key lemma B: pulling a quotient back along a surjection. -/
theorem mem_quot_comap (f : G →* H) (hf : Function.Surjective f)
    (K : Subgroup H) [K.Normal] (h : F.mem (H ⧸ K)) : F.mem (G ⧸ K.comap f) := by
  have hbij : Function.Bijective (QuotientGroup.map (K.comap f) K f le_rfl) := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro q
      induction q using QuotientGroup.induction_on with
      | H x =>
        intro hx
        rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hx
        rw [QuotientGroup.eq_one_iff]
        exact hx
    · intro q
      induction q using QuotientGroup.induction_on with
      | H y =>
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨(x : G ⧸ K.comap f), rfl⟩
  exact F.iso (MulEquiv.ofBijective _ hbij).symm h

theorem mem_of_subsingleton (hF : F.Nonempty) [Subsingleton G] : F.mem G := by
  obtain ⟨X, _, hX⟩ := hF
  refine of_surjective (1 : X →* G) ?_ hX
  intro g
  exact ⟨1, Subsingleton.elim _ _⟩

theorem mem_of_quot_bot (h : F.mem (G ⧸ (⊥ : Subgroup G))) : F.mem G :=
  F.iso QuotientGroup.quotientBot h

theorem mem_quot_bot (h : F.mem G) : F.mem (G ⧸ (⊥ : Subgroup G)) :=
  F.iso QuotientGroup.quotientBot.symm h

/-- Direct products. -/
theorem mem_prod (hG : F.mem G) (hH : F.mem H) : F.mem (G × H) := by
  have h1 : F.mem ((G × H) ⧸ (MonoidHom.fst G H).ker) :=
    F.iso (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst G H)
      Prod.fst_surjective).symm hG
  have h2 : F.mem ((G × H) ⧸ (MonoidHom.snd G H).ker) :=
    F.iso (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H)
      Prod.snd_surjective).symm hH
  have h3 := F.inf _ _ h1 h2
  have hbot : (MonoidHom.fst G H).ker ⊓ (MonoidHom.snd G H).ker ≤ ⊥ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change a = 1 at ha
    change b = 1 at hb
    subst ha hb
    exact Subgroup.mem_bot.2 rfl
  exact mem_of_quot_bot (mem_quot_of_le hbot h3)

end basic

/-! ## Quotients by an intersection -/

section quotInf

variable {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal]

/-- The canonical map `G/(N₁ ⊓ N₂) → G/N₁`. -/
def projL : G ⧸ (N₁ ⊓ N₂) →* G ⧸ N₁ :=
  QuotientGroup.map (N₁ ⊓ N₂) N₁ (MonoidHom.id G) (fun _ h => h.1)

/-- The canonical map `G/(N₁ ⊓ N₂) → G/N₂`. -/
def projR : G ⧸ (N₁ ⊓ N₂) →* G ⧸ N₂ :=
  QuotientGroup.map (N₁ ⊓ N₂) N₂ (MonoidHom.id G) (fun _ h => h.2)

theorem projL_surjective : Function.Surjective (projL N₁ N₂) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H x => exact ⟨(x : G ⧸ (N₁ ⊓ N₂)), rfl⟩

theorem projR_surjective : Function.Surjective (projR N₁ N₂) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H x => exact ⟨(x : G ⧸ (N₁ ⊓ N₂)), rfl⟩

theorem eq_one_of_proj (q : G ⧸ (N₁ ⊓ N₂)) (h1 : projL N₁ N₂ q = 1) (h2 : projR N₁ N₂ q = 1) :
    q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change ((x : G ⧸ N₁)) = 1 at h1
    change ((x : G ⧸ N₂)) = 1 at h2
    rw [QuotientGroup.eq_one_iff] at h1 h2
    rw [QuotientGroup.eq_one_iff]
    exact ⟨h1, h2⟩

theorem finite_quot_inf [Finite (G ⧸ N₁)] [Finite (G ⧸ N₂)] : Finite (G ⧸ (N₁ ⊓ N₂)) := by
  have hinj : Function.Injective ((projL N₁ N₂).prod (projR N₁ N₂)) := by
    rw [injective_iff_map_eq_one]
    intro q hq
    rw [MonoidHom.prod_apply, Prod.mk_eq_one] at hq
    exact eq_one_of_proj N₁ N₂ q hq.1 hq.2
  exact Finite.of_injective _ hinj

end quotInf

/-! ## Meet and join of formations -/

/-- Intersection of two formations. -/
def meet : Formation.{u} where
  mem G _ := F₁.mem G ∧ F₂.mem G
  finite h := F₁.finite h.1
  iso e h := ⟨F₁.iso e h.1, F₂.iso e h.2⟩
  quot N _ h := ⟨F₁.quot N h.1, F₂.quot N h.2⟩
  inf N₁ N₂ _ _ h h' := ⟨F₁.inf N₁ N₂ h.1 h'.1, F₂.inf N₁ N₂ h.2 h'.2⟩

/-- The ordinary formation join: the smallest formation containing `F₁` and `F₂`. -/
def join : Formation.{u} where
  mem G _ := Finite G ∧ ∀ K : Formation.{u}, F₁.Sub K → F₂.Sub K → K.mem G
  finite h := h.1
  iso e h := ⟨@Finite.of_equiv _ _ h.1 e.toEquiv, fun K h1 h2 => K.iso e (h.2 K h1 h2)⟩
  quot N _ h := ⟨@Quotient.finite _ h.1 _, fun K h1 h2 => K.quot N (h.2 K h1 h2)⟩
  inf N₁ N₂ _ _ h h' :=
    ⟨@finite_quot_inf _ _ N₁ N₂ _ _ h.1 h'.1, fun K h1 h2 => K.inf N₁ N₂ (h.2 K h1 h2) (h'.2 K h1 h2)⟩

theorem sub_join_left : F₁.Sub (join F₁ F₂) :=
  fun _ _ h => ⟨F₁.finite h, fun _ h1 _ => h1 _ h⟩

theorem sub_join_right : F₂.Sub (join F₁ F₂) :=
  fun _ _ h => ⟨F₂.finite h, fun _ _ h2 => h2 _ h⟩

theorem join_sub {K : Formation.{u}} (h1 : F₁.Sub K) (h2 : F₂.Sub K) : (join F₁ F₂).Sub K :=
  fun _ _ h => h.2 K h1 h2

/-! ## Residuals -/

/-- The `F`-residual of `G`: the intersection of all normal `N` with `G/N ∈ F`. -/
def res (G : Type u) [Group G] : Subgroup G :=
  sInf {N | ∃ _ : N.Normal, F.mem (G ⧸ N)}

section res

variable {F}
variable {G H : Type u} [Group G] [Group H]

instance res_normal : (F.res G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [res, Subgroup.mem_sInf] at hn ⊢
  rintro N ⟨hN, hmem⟩
  exact hN.conj_mem n (hn N ⟨hN, hmem⟩) g

theorem res_le {N : Subgroup G} [hN : N.Normal] (h : F.mem (G ⧸ N)) : F.res G ≤ N :=
  sInf_le ⟨hN, h⟩

theorem res_eq_bot (h : F.mem G) : F.res G = ⊥ :=
  le_bot_iff.1 (res_le (mem_quot_bot h))

/-- `G / res G ∈ F` (for nonempty `F` and finite `G`). -/
theorem mem_quot_res (hF : F.Nonempty) [Finite G] : F.mem (G ⧸ F.res G) := by
  classical
  let S : Set (Subgroup G) := {N | ∃ _ : N.Normal, F.mem (G ⧸ N)}
  have hne : S.Nonempty :=
    ⟨⊤, inferInstance, @mem_of_subsingleton F _ _ hF QuotientGroup.subsingleton_quotient_top⟩
  obtain ⟨N₀, hN₀, hmin⟩ := wellFounded_lt.has_min S hne
  obtain ⟨hN₀n, hN₀m⟩ := hN₀
  have hle : N₀ ≤ F.res G := by
    refine le_sInf ?_
    rintro N ⟨hNn, hNm⟩
    have hmem : N₀ ⊓ N ∈ S := ⟨inferInstance, F.inf N₀ N hN₀m hNm⟩
    have hnot := hmin (N₀ ⊓ N) hmem
    have heq : N₀ ⊓ N = N₀ := by
      by_contra hne'
      exact hnot (lt_of_le_of_ne inf_le_left hne')
    exact heq ▸ inf_le_right
  exact mem_quot_of_le hle hN₀m

theorem mem_of_res_eq_bot (hF : F.Nonempty) [Finite G] (h : F.res G = ⊥) : F.mem G :=
  mem_of_quot_bot (mem_quot_of_le (le_of_eq h) (mem_quot_res hF))

theorem map_res_le (f : G →* H) (hf : Function.Surjective f) :
    (F.res G).map f ≤ F.res H := by
  rw [Subgroup.map_le_iff_le_comap]
  intro x hx
  rw [Subgroup.mem_comap, res, Subgroup.mem_sInf]
  rintro K ⟨hKn, hKm⟩
  have : F.res G ≤ K.comap f := res_le (mem_quot_comap f hf K hKm)
  exact this hx

/-- Residuals map onto residuals under epimorphisms. -/
theorem map_res (hF : F.Nonempty) [Finite G] (f : G →* H) (hf : Function.Surjective f) :
    (F.res G).map f = F.res H := by
  refine le_antisymm (map_res_le f hf) ?_
  have : ((F.res G).map f).Normal := Subgroup.Normal.map inferInstance f hf
  exact res_le (mem_quot_map f hf (F.res G) _ (Subgroup.le_comap_map f _) (mem_quot_res hF))

end res

/-! ## Step 1: residuals commute throughout the join -/

section commClass

variable {F₁ F₂}

theorem comm_map (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty)
    {G H : Type u} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) :
    (⁅F₁.res G, F₂.res G⁆).map f = ⁅F₁.res H, F₂.res H⁆ := by
  rw [← map_res h₁ f hf, ← map_res h₂ f hf, ← Subgroup.map_commutator]

theorem comm_of_surjective (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty)
    {G H : Type u} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (h : ⁅F₁.res G, F₂.res G⁆ = ⊥) :
    ⁅F₁.res H, F₂.res H⁆ = ⊥ := by
  rw [← comm_map h₁ h₂ f hf, h, Subgroup.map_bot]

/-- The class of finite groups in which the two residuals commute is a formation. -/
def commClass (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty) : Formation.{u} where
  mem G _ := Finite G ∧ ⁅F₁.res G, F₂.res G⁆ = ⊥
  finite h := h.1
  iso e h := by
    have := h.1
    exact ⟨Finite.of_equiv _ e.toEquiv,
      comm_of_surjective h₁ h₂ e.toMonoidHom e.surjective h.2⟩
  quot N _ h := by
    have := h.1
    exact ⟨inferInstance,
      comm_of_surjective h₁ h₂ (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) h.2⟩
  inf N₁ N₂ _ _ h h' := by
    have := h.1
    have := h'.1
    have : Finite (_ ⧸ (N₁ ⊓ N₂)) := finite_quot_inf N₁ N₂
    refine ⟨inferInstance, ?_⟩
    rw [eq_bot_iff]
    intro q hq
    rw [Subgroup.mem_bot]
    have e1 : projL N₁ N₂ q ∈ (⁅F₁.res _, F₂.res _⁆).map (projL N₁ N₂) :=
      Subgroup.mem_map_of_mem _ hq
    have e2 : projR N₁ N₂ q ∈ (⁅F₁.res _, F₂.res _⁆).map (projR N₁ N₂) :=
      Subgroup.mem_map_of_mem _ hq
    rw [comm_map h₁ h₂ _ (projL_surjective N₁ N₂), h.2, Subgroup.mem_bot] at e1
    rw [comm_map h₁ h₂ _ (projR_surjective N₁ N₂), h'.2, Subgroup.mem_bot] at e2
    exact eq_one_of_proj N₁ N₂ q e1 e2

theorem sub_commClass_left (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty) :
    F₁.Sub (commClass h₁ h₂) := fun X _ h =>
  ⟨F₁.finite h, by rw [res_eq_bot h, Subgroup.commutator_bot_left]⟩

theorem sub_commClass_right (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty) :
    F₂.Sub (commClass h₁ h₂) := fun X _ h =>
  ⟨F₂.finite h, by rw [res_eq_bot h, Subgroup.commutator_bot_right]⟩

/-- **Step 1.** In every group of the join, the two residuals commute. -/
theorem comm_res_of_mem_join (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty)
    {G : Type u} [Group G] (hG : (join F₁ F₂).mem G) : ⁅F₁.res G, F₂.res G⁆ = ⊥ :=
  (hG.2 (commClass h₁ h₂) (sub_commClass_left h₁ h₂) (sub_commClass_right h₁ h₂)).2

end commClass

end Formation

/-! ## Step 2: the cover `(ℤ/p²)^G ⋊ G` -/

namespace Cover

variable (G : Type u) [Group G] (p : ℕ)

/-- The base group `V = (ℤ/p²)^G`, written multiplicatively. -/
abbrev V : Type u := G → Multiplicative (ZMod (p ^ 2))

/-- `G` acts on `V` by translating coordinates. -/
def shift : G →* MulAut (V G p) where
  toFun g :=
    { toFun := fun f h => f (h * g)
      invFun := fun f h => f (h * g⁻¹)
      left_inv := fun f => by funext h; simp
      right_inv := fun f => by funext h; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext; intro f; funext h
    show f (h * 1) = f h
    rw [mul_one]
  map_mul' g₁ g₂ := by
    apply MulEquiv.ext; intro f; funext h
    show f (h * (g₁ * g₂)) = f (h * g₁ * g₂)
    rw [mul_assoc]

variable {G p}

@[simp] theorem shift_apply (g : G) (f : V G p) (h : G) : shift G p g f h = f (h * g) := rfl

variable (p) in
/-- Reduction modulo `p`, multiplicatively. -/
def red : Multiplicative (ZMod (p ^ 2)) →* Multiplicative (ZMod p) :=
  AddMonoidHom.toMultiplicative
    (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).toAddMonoidHom

variable [Fintype G]

/-- The augmentation `ε : V → C_p`: sum of the coordinates modulo `p`. -/
def eps : V G p →* Multiplicative (ZMod p) where
  toFun f := ∏ h, red p (f h)
  map_one' := by simp
  map_mul' f g := by simp [Finset.prod_mul_distrib]

theorem eps_shift (g : G) (f : V G p) : eps (shift G p g f) = eps f :=
  Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

/-- The epimorphism `ρ : V ⋊ G → G × C_p`, `(v, g) ↦ (g, ε v)`. -/
def rho : V G p ⋊[shift G p] G →* G × ULift.{u} (Multiplicative (ZMod p)) where
  toFun a := (a.right, ULift.up (eps a.left))
  map_one' := by
    refine Prod.ext rfl ?_
    apply ULift.ext
    show eps (1 : V G p) = 1
    exact map_one _
  map_mul' a b := by
    refine Prod.ext rfl ?_
    apply ULift.ext
    show eps (a.left * shift G p a.right b.left) = eps a.left * eps b.left
    rw [map_mul, eps_shift]

theorem rho_surjective : Function.Surjective (rho (G := G) (p := p)) := by
  classical
  rintro ⟨g, ⟨c⟩⟩
  obtain ⟨r, hr⟩ := ZMod.castHom_surjective (dvd_pow_self p two_ne_zero) (Multiplicative.toAdd c)
  refine ⟨⟨fun h => if h = 1 then Multiplicative.ofAdd r else 1, g⟩, ?_⟩
  refine Prod.ext rfl ?_
  apply ULift.ext
  show (∏ h, red p (if h = 1 then Multiplicative.ofAdd r else 1)) = c
  simp only [apply_ite, map_one, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg Multiplicative.ofAdd hr

omit [Fintype G] in
/-- Conjugating an element of the (abelian) base by `a` applies the action of `a.right`. -/
theorem conj_inl (a : V G p ⋊[shift G p] G) (n : V G p) :
    a * SemidirectProduct.inl n * a⁻¹ = SemidirectProduct.inl (shift G p a.right n) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.inv_left,
      mul_one, map_inv, MulAut.apply_inv_self]
    rw [mul_comm a.left, mul_assoc, mul_inv_cancel, mul_one]
  · simp

/-- **The key computation.** Inside a subgroup `E ≤ V ⋊ G`, two commuting normal-ish subgroups
cannot both contain a lift of an element `x` of order `p`, as soon as `E` contains a vector
`v ∈ V` with `ε(v) = 1`. -/
theorem no_cover [Fact p.Prime] (x : G) (hx : orderOf x = p)
    (E : Subgroup (V G p ⋊[shift G p] G)) (R₁ R₂ : Subgroup E) [R₁.Normal]
    (hcomm : ⁅R₁, R₂⁆ = ⊥)
    (a b : E) (ha : a ∈ R₁) (hb : b ∈ R₂)
    (hax : (a : V G p ⋊[shift G p] G).right = x) (hbx : (b : V G p ⋊[shift G p] G).right = x)
    (e : E) (he : (e : V G p ⋊[shift G p] G).right = 1)
    (heps : eps (e : V G p ⋊[shift G p] G).left = Multiplicative.ofAdd 1) : False := by
  set v : V G p := (e : V G p ⋊[shift G p] G).left with hv
  have hev : (e : V G p ⋊[shift G p] G) = SemidirectProduct.inl v :=
    SemidirectProduct.ext rfl he
  -- `d = a e a⁻¹ e⁻¹ ∈ R₁`
  have hd : a * e * a⁻¹ * e⁻¹ ∈ R₁ := by
    have h1 : e * a⁻¹ * e⁻¹ ∈ R₁ :=
      (inferInstance : R₁.Normal).conj_mem _ (R₁.inv_mem ha) e
    have h2 : a * e * a⁻¹ * e⁻¹ = a * (e * a⁻¹ * e⁻¹) := by group
    rw [h2]
    exact R₁.mul_mem ha h1
  -- `b` commutes with `d`
  have hbd : b * (a * e * a⁻¹ * e⁻¹) * b⁻¹ = a * e * a⁻¹ * e⁻¹ := by
    have hc := (Subgroup.commutator_eq_bot_iff_le_centralizer.1 hcomm) hd
    rw [Subgroup.mem_centralizer_iff] at hc
    rw [hc b hb, mul_inv_cancel_right]
  set δ : V G p := shift G p x v * v⁻¹ with hδ
  have hdval : (a : V G p ⋊[shift G p] G) * (e : V G p ⋊[shift G p] G) *
      (a : V G p ⋊[shift G p] G)⁻¹ * (e : V G p ⋊[shift G p] G)⁻¹ = SemidirectProduct.inl δ := by
    rw [hev, conj_inl, hax, ← map_inv, ← map_mul]
  have hfix : shift G p x δ = δ := by
    have hbd' : (b : V G p ⋊[shift G p] G) * ((a : V G p ⋊[shift G p] G) *
        (e : V G p ⋊[shift G p] G) * (a : V G p ⋊[shift G p] G)⁻¹ *
        (e : V G p ⋊[shift G p] G)⁻¹) * (b : V G p ⋊[shift G p] G)⁻¹ =
        (a : V G p ⋊[shift G p] G) * (e : V G p ⋊[shift G p] G) *
        (a : V G p ⋊[shift G p] G)⁻¹ * (e : V G p ⋊[shift G p] G)⁻¹ :=
      congrArg Subtype.val hbd
    rw [hdval, conj_inl, hbx] at hbd'
    exact SemidirectProduct.inl_injective hbd'
  -- pass to additive notation
  let w : G → ZMod (p ^ 2) := fun h => Multiplicative.toAdd (v h)
  let D : G → ZMod (p ^ 2) := fun h => Multiplicative.toAdd (δ h)
  have hDw : ∀ h, D h = w (h * x) - w h := by
    intro h
    simp [D, w, hδ, sub_eq_add_neg]
  have hD : ∀ h, D (h * x) = D h := fun h =>
    congrArg Multiplicative.toAdd (congrFun hfix h)
  have hDpow : ∀ (k : ℕ) (h : G), D (h * x ^ k) = D h := by
    intro k
    induction k with
    | zero => intro h; rw [pow_zero, mul_one]
    | succ k ih => intro h; rw [pow_succ x k, ← mul_assoc, hD, ih]
  have hxp : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
  have hpD : ∀ h, (p : ZMod (p ^ 2)) * D h = 0 := by
    intro h
    have hsum : ∑ k ∈ Finset.range p, D (h * x ^ k) = w (h * x ^ p) - w (h * x ^ 0) := by
      rw [← Finset.sum_range_sub (fun k => w (h * x ^ k)) p]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hDw, pow_succ x k, mul_assoc]
    rw [hxp, pow_zero, sub_self] at hsum
    rw [← hsum]
    simp [hDpow]
  let c := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hu : ∀ h, c (w (h * x)) = c (w h) := by
    intro h
    have := cast_eq_zero_of_mul_eq_zero p (D h) (hpD h)
    rwa [hDw, map_sub, sub_eq_zero] at this
  have hzero : ∑ h, c (w h) = 0 := sum_eq_zero_of_right_invariant p x hx _ hu
  have hone : ∑ h, c (w h) = 1 := by
    have := congrArg Multiplicative.toAdd heps
    rw [eps, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_prod] at this
    exact this
  rw [hzero] at hone
  exact zero_ne_one hone

end Cover

namespace Formation

variable {F₁ F₂ : Formation.{u}}

/-- The one consequence of locality of the join that the proof uses directly:
if `p` divides the order of a group in `M`, then `M` contains the groups of order `p`. -/
def PrimeClosed (M : Formation.{u}) : Prop :=
  ∀ (G : Type u) [Group G], M.mem G → ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
    ∀ (C : Type u) [Group C], Nat.card C = p → M.mem C

/-- **Step 2.** If the join is saturated (and prime-closed), the two residuals intersect
trivially in every group of the join. -/
theorem res_inf_eq_bot (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty)
    (hsat : (join F₁ F₂).Saturated) (hpc : (join F₁ F₂).PrimeClosed)
    {G : Type u} [Group G] (hG : (join F₁ F₂).mem G) : F₁.res G ⊓ F₂.res G = ⊥ := by
  classical
  have hfin : Finite G := hG.1
  by_contra hne
  have hcard : Nat.card (F₁.res G ⊓ F₂.res G : Subgroup G) ≠ 1 := fun h =>
    hne (Subgroup.card_eq_one.1 h)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  set x : G := (y : G) with hxdef
  have hx : orderOf x = p := by rw [hxdef, Subgroup.orderOf_coe, hy]
  have hpG : p ∣ Nat.card G := hx ▸ orderOf_dvd_natCard x
  have hp2 : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  -- `C_p ∈ M`, hence `T = G × C_p ∈ M`
  have hC : (join F₁ F₂).mem (ULift.{u} (Multiplicative (ZMod p))) := by
    refine hpc G hG p hp hpG _ ?_
    rw [Nat.card_congr (Equiv.ulift.trans Multiplicative.toAdd), Nat.card_zmod]
  have hT := mem_prod hG hC
  cases nonempty_fintype G
  have : Finite (Cover.V G p ⋊[Cover.shift G p] G) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨E, hEsurj, hEker⟩ := exists_frattini_cover (Cover.rho (G := G) (p := p)) Cover.rho_surjective
  -- `E ∈ M` by saturation
  have hE : (join F₁ F₂).mem E := by
    apply hsat
    refine mem_quot_of_le hEker ?_
    exact (join F₁ F₂).iso (QuotientGroup.quotientKerEquivOfSurjective _ hEsurj).symm hT
  have hcomm := comm_res_of_mem_join h₁ h₂ hE
  -- projection `E → G`
  let π : E →* G := (MonoidHom.fst G _).comp (Cover.rho.comp E.subtype)
  have hπ : Function.Surjective π := Prod.fst_surjective.comp hEsurj
  have hx1 : x ∈ (F₁.res E).map π := by
    rw [map_res h₁ π hπ]; exact y.2.1
  have hx2 : x ∈ (F₂.res E).map π := by
    rw [map_res h₂ π hπ]; exact y.2.2
  obtain ⟨a, ha, hax⟩ := Subgroup.mem_map.1 hx1
  obtain ⟨b, hb, hbx⟩ := Subgroup.mem_map.1 hx2
  obtain ⟨e, he⟩ := hEsurj (1, ULift.up (Multiplicative.ofAdd 1))
  exact Cover.no_cover x hx E (F₁.res E) (F₂.res E) hcomm a b ha hb hax hbx e
    (congrArg Prod.fst he) (congrArg (fun t => t.2.down) he)

/-- **Step 3.** Trivial intersection of the residuals transfers saturation from the two
endpoints to `F₁`. -/
theorem saturated_of_sep (F₁ F₂ M : Formation.{u}) (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty)
    (hsub : F₁.Sub M) (hH : (meet F₁ F₂).Saturated) (hM : M.Saturated)
    (hsep : ∀ (G : Type u) [Group G], M.mem G → F₁.res G ⊓ F₂.res G = ⊥) :
    F₁.Saturated := by
  intro G _ _ hq
  have hGM : M.mem G := hM G (hsub _ hq)
  have hY2 : F₂.mem (G ⧸ F₂.res G) := mem_quot_res h₂
  have hsurj := QuotientGroup.mk'_surjective (F₂.res G)
  have hYq1 : F₁.mem ((G ⧸ F₂.res G) ⧸ frattini (G ⧸ F₂.res G)) :=
    mem_quot_map (QuotientGroup.mk' (F₂.res G)) hsurj (frattini G) (frattini _)
      (frattini_le_comap_frattini_of_surjective hsurj) hq
  have hYq2 := F₂.quot (frattini (G ⧸ F₂.res G)) hY2
  have hY : (meet F₁ F₂).mem (G ⧸ F₂.res G) := hH _ ⟨hYq1, hYq2⟩
  have hle : F₁.res G ≤ F₂.res G := res_le hY.1
  have hbot : F₁.res G = ⊥ := le_bot_iff.1 (hsep G hGM ▸ le_inf le_rfl hle)
  exact mem_of_res_eq_bot h₁ hbot

/-- **Kourovka 14.78, saturated form.** If the intersection and the ordinary formation join
of `F₁` and `F₂` are saturated, and the join is prime-closed, then `F₁` and `F₂` are
saturated. -/
theorem kourovka_14_78_saturated (F₁ F₂ : Formation.{u})
    (hH : (meet F₁ F₂).Saturated) (hM : (join F₁ F₂).Saturated)
    (hpc : (join F₁ F₂).PrimeClosed) : F₁.Saturated ∧ F₂.Saturated := by
  by_cases h₁ : F₁.Nonempty
  · by_cases h₂ : F₂.Nonempty
    · refine ⟨saturated_of_sep F₁ F₂ _ h₁ h₂ (sub_join_left F₁ F₂) hH hM
        (fun G _ hG => res_inf_eq_bot h₁ h₂ hM hpc hG),
        saturated_of_sep F₂ F₁ _ h₂ h₁ (sub_join_right F₁ F₂)
          (fun G _ _ h => (hH G ⟨h.2, h.1⟩).symm) hM
          (fun G _ hG => by rw [inf_comm]; exact res_inf_eq_bot h₁ h₂ hM hpc hG)⟩
    · refine ⟨fun G _ _ hq => ?_, fun G _ _ h => absurd ⟨_, _, h⟩ h₂⟩
      exact (hM G (sub_join_left F₁ F₂ _ hq)).2 F₁ (fun _ _ h => h)
        (fun X _ h => absurd ⟨X, _, h⟩ h₂)
  · refine ⟨fun G _ _ h => absurd ⟨_, _, h⟩ h₁, fun G _ _ hq => ?_⟩
    exact (hM G (sub_join_right F₁ F₂ _ hq)).2 F₂ (fun X _ h => absurd ⟨X, _, h⟩ h₁)
      (fun _ _ h => h)

end Formation

/-! ## Local formations (chief-factor definition) -/

namespace Formation

/-- `A/B` is a chief factor of `G`: `B < A` are normal and no normal subgroup lies strictly
between them. -/
def IsChief {G : Type u} [Group G] (A B : Subgroup G) : Prop :=
  B < A ∧ ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A

/-- The centralizer `C_G(A/B)` of a section `A/B`. -/
def sectionCentralizer {G : Type u} [Group G] (A B : Subgroup G) [B.Normal] : Subgroup G :=
  (Subgroup.centralizer ((A.map (QuotientGroup.mk' B) : Subgroup (G ⧸ B)) : Set (G ⧸ B))).comap
    (QuotientGroup.mk' B)

instance sectionCentralizer_normal {G : Type u} [Group G] (A B : Subgroup G) [A.Normal]
    [B.Normal] : (sectionCentralizer A B).Normal := by
  have : (A.map (QuotientGroup.mk' B)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective B)
  unfold sectionCentralizer
  infer_instance

/-- Membership in the local formation `LF(f)` defined by the formation function `f`
(a formation, possibly empty, for each prime): `G` is finite and for every chief factor
`A/B` of `G` and every prime `p` dividing `|A/B|`, `G / C_G(A/B) ∈ f(p)`. -/
def LocalMem (f : ℕ → Formation.{u}) (G : Type u) [Group G] : Prop :=
  Finite G ∧ ∀ (A B : Subgroup G) [A.Normal] [B.Normal], IsChief A B →
    ∀ p : ℕ, p.Prime → p ∣ B.relIndex A → (f p).mem (G ⧸ sectionCentralizer A B)

/-- A formation is local if it is `LF(f)` for some formation function `f`. -/
def IsLocal (M : Formation.{u}) : Prop :=
  ∃ f : ℕ → Formation.{u}, ∀ (G : Type u) [Group G], M.mem G ↔ LocalMem f G

/-- A local formation is prime-closed. -/
theorem primeClosed_of_isLocal {M : Formation.{u}} (hM : M.IsLocal) : M.PrimeClosed := by
  classical
  obtain ⟨f, hf⟩ := hM
  intro G _ hG p hp hpG C _ hC
  rw [hf] at hG ⊢
  have hfin : Finite G := hG.1
  have : Fact p.Prime := ⟨hp⟩
  -- a chief factor `A/B` of `G` of order divisible by `p`
  let S : Set (Subgroup G) := {N | N.Normal ∧ p ∣ Nat.card N}
  have hS : S.Nonempty := ⟨⊤, inferInstance, by rwa [Subgroup.card_top]⟩
  obtain ⟨A, ⟨hAn, hAp⟩, hAmin⟩ := wellFounded_lt.has_min S hS
  have hAbot : A ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hAp
    exact hp.one_lt.ne' (Nat.dvd_one.1 hAp)
  let S' : Set (Subgroup G) := {N | N.Normal ∧ N < A}
  have hS' : S'.Nonempty := ⟨⊥, inferInstance, bot_lt_iff_ne_bot.2 hAbot⟩
  obtain ⟨B, ⟨hBn, hBA⟩, hBmax⟩ := wellFounded_gt.has_min S' hS'
  have hchief : IsChief A B := by
    refine ⟨hBA, fun N hN hBN hNA => ?_⟩
    by_cases h : N = A
    · exact Or.inr h
    · left
      by_contra hne
      exact hBmax N ⟨hN, lt_of_le_of_ne hNA h⟩ (lt_of_le_of_ne hBN (Ne.symm hne))
  have hpAB : p ∣ B.relIndex A := by
    have hmul := Subgroup.relIndex_mul_card (H := B) (K := A)
    rw [inf_eq_left.2 hBA.le] at hmul
    rw [← hmul] at hAp
    rcases (Nat.Prime.dvd_mul hp).1 hAp with h | h
    · exact h
    · exact absurd hBA (hAmin B ⟨hBn, h⟩)
  have hfp : (f p).Nonempty := ⟨_, _, hG.2 A B hchief p hp hpAB⟩
  -- the cyclic group of order `p`
  have hCfin : Finite C := Nat.finite_of_card_ne_zero (hC ▸ hp.ne_zero)
  refine ⟨hCfin, fun A' B' _ _ _ q hq hqdvd => ?_⟩
  have hcyc : IsCyclic C := isCyclic_of_prime_card hC
  have hcomm : ∀ a b : C, a * b = b * a := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
    intro a b
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg a)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg b)
    exact (Commute.zpow_zpow_self g m n).eq
  have htop : ∀ g : C, g ∈ sectionCentralizer A' B' := by
    intro g
    rw [sectionCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    rintro _ ⟨a, _, rfl⟩
    show ((a * g : C) : C ⧸ B') = ((g * a : C) : C ⧸ B')
    rw [hcomm]
  have hsub : Subsingleton (C ⧸ sectionCentralizer A' B') := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.2 (htop _)
  have hqp : q = p := by
    have h1 : q ∣ Nat.card C :=
      (hqdvd.trans (Subgroup.relIndex_dvd_card B' A')).trans (Subgroup.card_subgroup_dvd_card A')
    rw [hC] at h1
    exact (Nat.prime_dvd_prime_iff_eq hq hp).1 h1
  subst hqp
  exact mem_of_subsingleton hfp

/-- The join of two formations, in unfolded form. -/
theorem join_mem_iff (F₁ F₂ : Formation.{u}) (X : Type u) [Group X] :
    (join F₁ F₂).mem X ↔
      (Finite X ∧ ∀ (memK : ∀ (Y : Type u) [Group Y], Prop),
        (∀ {G : Type u} [Group G], memK G → Finite G) →
        (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → memK G → memK H) →
        (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal], memK G → memK (G ⧸ N)) →
        (∀ {G : Type u} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
          memK (G ⧸ N₁) → memK (G ⧸ N₂) → memK (G ⧸ (N₁ ⊓ N₂))) →
        (∀ (Y : Type u) [Group Y], F₁.mem Y → memK Y) →
        (∀ (Y : Type u) [Group Y], F₂.mem Y → memK Y) →
        memK X) :=
  ⟨fun h => ⟨h.1, fun memK hfin hiso hquot hinf h1 h2 =>
      h.2 ⟨memK, hfin, hiso, hquot, hinf⟩ h1 h2⟩,
    fun h => ⟨h.1, fun K h1 h2 => h.2 K.mem K.finite K.iso K.quot K.inf h1 h2⟩⟩

/-- **Kourovka 14.78** (modulo the Gaschütz–Lubeseder–Schmid theorem). Let `F₁`, `F₂` be
formations of finite groups whose intersection `H` is saturated and whose ordinary formation
join `M` is local and saturated. Then `F₁` and `F₂` are saturated.

By Gaschütz–Lubeseder–Schmid (not formalized), a formation of finite groups is local iff it is
nonempty and saturated; so: if `H` and `M` are local then `F₁` and `F₂` are local. -/
theorem kourovka_14_78 (F₁ F₂ : Formation.{u})
    (hH : (meet F₁ F₂).Saturated)
    (hMloc : (join F₁ F₂).IsLocal) (hMsat : (join F₁ F₂).Saturated) :
    F₁.Saturated ∧ F₂.Saturated :=
  kourovka_14_78_saturated F₁ F₂ hH hMsat (primeClosed_of_isLocal hMloc)

end Formation

/-! ## Statement in Lean core + Mathlib terms -/

/-- **Kourovka 14.78, stated with Lean core and Mathlib constants only** (modulo the
Gaschütz–Lubeseder–Schmid theorem, which is NOT formalized).

This is `Formation.kourovka_14_78` with every definition of this file unfolded; a `Formation`
is replaced by its membership predicate and its four closure fields.

`mem₁`, `mem₂` are classes of groups in `Type u`; `fin`, `iso`, `quot`, `inf` say that each is
a formation of finite groups. `hH`: the intersection is saturated. `hMloc`: the ordinary
formation join (the smallest formation containing both) is local, i.e. equals `LF(f)` for some
formation function `f` (chief-factor definition). `hMsat`: the join is saturated.
Conclusion: both classes are saturated. -/
theorem kourovka_14_78_components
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
    (∀ (G : Type u) [Group G] [Finite G], mem₂ (G ⧸ frattini G) → mem₂ G) := by
  let F₁ : Formation.{u} := ⟨mem₁, fin₁, iso₁, quot₁, inf₁⟩
  let F₂ : Formation.{u} := ⟨mem₂, fin₂, iso₂, quot₂, inf₂⟩
  refine Formation.kourovka_14_78 F₁ F₂ hH ?_ ?_
  · obtain ⟨f, hf, hiff⟩ := hMloc
    exact ⟨fun p => ⟨f p, (hf p).1, (hf p).2.1, (hf p).2.2.1, (hf p).2.2.2⟩,
      fun G _ => (Formation.join_mem_iff F₁ F₂ G).trans (hiff G)⟩
  · intro G _ _ h
    exact (Formation.join_mem_iff F₁ F₂ G).2 (hMsat G ((Formation.join_mem_iff F₁ F₂ _).1 h))
