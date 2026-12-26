module
public import Mathlib

@[expose] public section

universe u

namespace Kourovka1430

abbrev GroupClass := ∀ (G : Type u) [Group G] [Finite G], Prop

def HasMember (F : GroupClass.{u}) : Prop :=
  ∃ (G : Type u) (g : Group G) (h : Finite G), @F G g h

def IsFittingClass (F : GroupClass.{u}) : Prop :=
  (∀ (G H : Type u) [Group G] [Group H] [Finite G] [Finite H],
    (G ≃* H) → F G → F H) ∧
  (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G),
    N.Normal → F G → F ↥N) ∧
  (∀ (G : Type u) [Group G] [Finite G] (H K : Subgroup G),
    H.Normal → K.Normal → F ↥H → F ↥K → F ↥(H ⊔ K))

def primes (G : Type u) : Set ℕ :=
  {r | Nat.Prime r ∧ r ∣ Nat.card G}

def classPrimes (F : GroupClass.{u}) : Set ℕ :=
  {r | ∃ (G : Type u) (g : Group G) (h : Finite G), @F G g h ∧ r ∈ primes G}

/-- The quotient by the largest normal A-subgroup must belong to B. -/
def fittingProduct (A B : GroupClass.{u}) (G : Type u) [Group G] [Finite G] : Prop :=
  ∃ (R : Subgroup G) (_hR : R.Normal), A ↥R ∧
    (∀ N : Subgroup G, N.Normal → A ↥N → N ≤ R) ∧ B (G ⧸ R)

def pGroups (r : ℕ) (G : Type u) [Group G] [Finite G] : Prop :=
  IsPGroup r G

def primeToGroups (r : ℕ) (G : Type u) [Group G] [Finite G] : Prop :=
  Nat.Coprime (Nat.card G) r

/-- A local definition with prime set σ and defining classes f(r). -/
def LocallyDefinedBy (L : GroupClass.{u}) (σ : Set ℕ) (f : ℕ → GroupClass.{u}) : Prop :=
  (∀ r ∈ σ, Nat.Prime r ∧ HasMember (f r) ∧ IsFittingClass (f r)) ∧
  ∀ (G : Type u) [Group G] [Finite G], L G ↔
    primes G ⊆ σ ∧
    ∀ r ∈ σ, fittingProduct (fittingProduct (f r) (pGroups r)) (primeToGroups r) G

/-- Intersection of all local Fitting classes containing A. -/
def lFit (A : GroupClass.{u}) (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ L : GroupClass.{u}, IsFittingClass L →
    (∃ (σ : Set ℕ) (f : ℕ → GroupClass.{u}), LocallyDefinedBy L σ f) →
    (∀ (X : Type u) [Group X] [Finite X], A X → L X) → L G

def isoClass (G : Type u) [Group G] [Finite G] (X : Type u) [Group X] [Finite X] : Prop :=
  Nonempty (G ≃* X)

/-- A chain of normal inclusions, allowing the chain of length zero. -/
def IsSubnormal {G : Type u} [Group G] (S : Subgroup G) : Prop :=
  Relation.ReflTransGen (fun H K : Subgroup G => H ≤ K ∧ (H.subgroupOf K).Normal) S ⊤

def Admissible {G : Type u} [Group G] [Finite G] (N : Subgroup G) : Prop :=
  N.Normal ∧ ∀ S : Subgroup G, IsSubnormal S →
    lFit (isoClass ↥(S ⊓ N)) = lFit (isoClass ↥S)

/-- The admissible subgroups include the whole group and are closed under intersections. -/
noncomputable def psi (G : Type u) [Group G] [Finite G] : Subgroup G :=
  sInf {N : Subgroup G | Admissible N}

noncomputable def pElementSpan (r : ℕ) (G : Type u) [Group G] : Subgroup G :=
  Subgroup.closure {x : G | ∃ n : ℕ, orderOf x = r ^ n}

noncomputable def primeToElementSpan (r : ℕ) (G : Type u) [Group G] : Subgroup G :=
  Subgroup.closure {x : G | Nat.Coprime (orderOf x) r}

/-- Tᵣ(G) = O^r(O^{r'}(G)), viewed in G. -/
noncomputable def residual (r : ℕ) (G : Type u) [Group G] : Subgroup G :=
  let H := pElementSpan r G
  (primeToElementSpan r ↥H).map H.subtype

/-- Ordinary Fitting generation from all Tᵣ(A) with A in F. -/
def residualFit (F : GroupClass.{u}) (r : ℕ) (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ D : GroupClass.{u}, IsFittingClass D →
    (∀ (A : Type u) [Group A] [Finite A], F A → D ↥(residual r A)) → D G

/-
We work with order spans and their images in an ambient group. To put the
local tests back into F, it suffices to treat a minimal failure. The main
construction uses a single seed at a time: subnormal subgroups of a fibre
product allow two seeds to be combined. In the wreath product we prescribe
the product of the images of the coordinates rather than a specific lift.
-/

open Subgroup

/-! Normal factors, subnormal restriction and Fitting class operations -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

/-- A factor embedding together with a projection describing conjugation. -/
structure Factor (i : H →* G) (p : G →* H) : Prop where
  left : Function.LeftInverse p i
  conj : ∀ (g : G) (x : H), g * i x * g⁻¹ = i (p g * x * (p g)⁻¹)

lemma Factor.normal {i : H →* G} {p : G →* H} (h : Factor i p)
    {U : Subgroup H} (hn : U.Normal) : (U.map i).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ g
  exact ⟨_, hn.conj_mem x hx (p g), (h.conj g x).symm⟩

lemma Factor.rangeNormal {i : H →* G} {p : G →* H} (h : Factor i p) : i.range.Normal := by
  rw [← Subgroup.map_top]
  exact h.normal normal_top

lemma factorLeft : Factor (MonoidHom.inl G H) (MonoidHom.fst G H) := by
  exact ⟨fun _ => rfl, by intro g x; ext <;> simp⟩

lemma factorRight : Factor (MonoidHom.inr G H) (MonoidHom.snd G H) := by
  exact ⟨fun _ => rfl, by intro g x; ext <;> simp⟩

lemma Factor.comp {i : H →* G} {p : G →* H} (h : Factor i p)
    {j : X →* H} {r : H →* X} (k : Factor j r) : Factor (i.comp j) (r.comp p) := by
  exact ⟨fun x => by simp [h.left _, k.left _], fun g x => by
    simp only [MonoidHom.comp_apply, h.conj, k.conj]⟩

omit [Group X] in
lemma factorSingle [DecidableEq X] (x : X) :
    Factor (MonoidHom.mulSingle (fun _ : X => G) x) (Pi.evalMonoidHom (fun _ : X => G) x) := by
  refine ⟨fun y => by simp, ?_⟩
  intro g y
  funext z
  by_cases h : z = x
  · subst z; simp
  · simp [Pi.mulSingle_eq_of_ne h]

lemma toSN {S : Subgroup G} (h : IsSubnormal S) : S.IsSubnormal := by
  have aux : ∀ C, Relation.ReflTransGen
      (fun L K : Subgroup G => L ≤ K ∧ (L.subgroupOf K).Normal) S C →
      C.IsSubnormal → S.IsSubnormal := by
    intro C hr
    induction hr with
    | refl => exact id
    | tail _ hstep ih => exact fun hC => ih (.step _ _ hstep.1 hC hstep.2)
  exact aux _ h .top

variable [Finite G] [Finite H]

lemma subCardLt {S : Subgroup G} (h : S ≠ ⊤) : Nat.card S < Nat.card G := by
  simpa only [card_top] using card_lt_of_lt h.lt_top

lemma IsFittingClass.iso (h : IsFittingClass F) (e : G ≃* H) (hG : F G) : F H := h.1 G H e hG

lemma IsFittingClass.unit (h : IsFittingClass F) (hne : HasMember F) (X : Type u)
    [Group X] [Finite X] [Subsingleton X] : F X := by
  obtain ⟨A,g,t,hA⟩ := hne
  let : Unique X := uniqueOfSubsingleton 1
  let : Unique (⊥ : Subgroup A) := uniqueOfSubsingleton 1
  exact h.iso MulEquiv.ofUnique (h.2.1 _ ⊥ normal_bot hA)

lemma IsFittingClass.top (h : IsFittingClass F) (hG : F (⊤ : Subgroup G)) : F G :=
  h.iso topEquiv hG

lemma IsFittingClass.down (h : IsFittingClass F) {S T : Subgroup G} (hle : S ≤ T)
    (hn : (S.subgroupOf T).IsSubnormal) (hT : F T) : F S := by
  have aux {A : Type u} [Group A] [Finite A] {R : Subgroup A} (hr : R.IsSubnormal)
      (ha : F A) : F R := by
    induction hr with
    | top => exact h.iso topEquiv.symm ha
    | step L K lk _ hl ih => exact h.iso (subgroupOfEquivOfLe lk) (h.2.1 _ _ hl ih)
  exact h.iso (subgroupOfEquivOfLe hle) (aux hn hT)

lemma IsFittingClass.sn (h : IsFittingClass F) {S : Subgroup G} (hs : S.IsSubnormal)
    (hG : F G) : F S := h.down le_top hs.subgroupOf (h.iso topEquiv.symm hG)

lemma IsFittingClass.inside (h : IsFittingClass F) {S T : Subgroup G} (hle : S ≤ T)
    (hn : S.IsSubnormal) (hT : F T) : F S := h.down hle hn.subgroupOf hT

lemma IsFittingClass.image (h : IsFittingClass F) {S : Subgroup G} (f : G →* H)
    (hf : Function.Injective f) : F (S.map f) ↔ F S :=
  ⟨h.iso (S.equivMapOfInjective f hf).symm, h.iso (S.equivMapOfInjective f hf)⟩

lemma IsFittingClass.prod (h : IsFittingClass F) (hG : F G) (hH : F H) : F (G × H) := by
  have a := @factorLeft G H _ _
  have b := @factorRight G H _ _
  have hm := h.2.2 _ _ _ a.rangeNormal b.rangeNormal
    (h.iso (MonoidHom.ofInjective a.left.injective) hG)
    (h.iso (MonoidHom.ofInjective b.left.injective) hH)
  have ht : (MonoidHom.inl G H).range ⊔ (MonoidHom.inr G H).range = ⊤ := by
    apply top_unique
    rintro ⟨g,k⟩ _
    have ma : (MonoidHom.inl G H) g ∈ (MonoidHom.inl G H).range := ⟨g,rfl⟩
    have mb : (MonoidHom.inr G H) k ∈ (MonoidHom.inr G H).range := ⟨k,rfl⟩
    simpa using Subgroup.mul_mem ((MonoidHom.inl G H).range ⊔ (MonoidHom.inr G H).range)
      (mem_sup_left ma) (mem_sup_right mb)
  exact h.top (h.iso (MulEquiv.subgroupCongr ht) hm)

lemma IsFittingClass.prodSub (h : IsFittingClass F) {S : Subgroup G} {T : Subgroup H}
    (hs : F S) (ht : F T) : F (S.prod T) := h.iso (S.prodEquiv T).symm (h.prod hs ht)

lemma IsFittingClass.right (h : IsFittingClass F) (hP : F (G × H)) : F H :=
  h.iso (MonoidHom.ofInjective factorRight.left.injective).symm
    (h.2.1 _ _ factorRight.rangeNormal hP)

lemma IsFittingClass.rad (h : IsFittingClass F) (hne : HasMember F) (X : Type u)
    [Group X] [Finite X] : ∃ R : Subgroup X, R.Normal ∧ F R ∧
    ∀ N : Subgroup X, N.Normal → F N → N ≤ R := by
  let s := {N : Subgroup X | N.Normal ∧ F N}
  obtain ⟨R,hR⟩ := (Set.toFinite s).exists_maximal ⟨⊥, normal_bot, h.unit hne _⟩
  have h1 := hR.prop.1
  refine ⟨R,h1,hR.prop.2, fun N hn hf => ?_⟩
  exact le_sup_right.trans (hR.le_of_ge (y := R ⊔ N)
    ⟨sup_normal _ _, h.2.2 _ _ _ h1 hn hR.prop.2 hf⟩ le_sup_left)

lemma IsFittingClass.pi (h : IsFittingClass F) (hG : F G) (I : Type u) [Finite I] :
    F (I → G) := by
  classical
  obtain ⟨R,_,hr,hm⟩ := h.rad ⟨G, inferInstance, inferInstance, hG⟩ (I → G)
  have ht : Subgroup.pi Set.univ (fun _ : I => (⊤ : Subgroup G)) ≤ R := by
    rw [pi_le_iff]
    intro i
    rw [Subgroup.map_top]
    have a := factorSingle (G := G) i
    exact hm _ a.rangeNormal (h.iso (MonoidHom.ofInjective a.left.injective) hG)
  have e : R = ⊤ := top_unique fun _ _ => ht (fun _ _ => trivial)
  exact h.top (h.iso (MulEquiv.subgroupCongr e) hr)

end

/-! Order spans and their quotient tests -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

/-- Spans by order conditions, including their embedded versions. -/
noncomputable def spanOrd (t : ℕ → Prop) (G : Type u) [Group G] : Subgroup G :=
  closure {x | t (orderOf x)}

noncomputable def within (t : ℕ → Prop) (H : Subgroup G) : Subgroup G :=
  (spanOrd t H).map H.subtype

def powerTest (p n : ℕ) := ∃ k : ℕ, n = p ^ k
def awayTest (p n : ℕ) := n.Coprime p

variable {t : ℕ → Prop} {S T : Subgroup G}

lemma map_spanOrd_le (t : ℕ → Prop) {f : G →* H} (hf : Function.Injective f) :
    (spanOrd t G).map f ≤ spanOrd t H := by
  rw [map_le_iff_le_comap]
  apply (closure_le _).mpr
  intro x hx
  exact subset_closure (show t (orderOf (f x)) from (orderOf_injective f hf x).symm ▸ hx)

lemma map_spanOrd_eq (t : ℕ → Prop) (e : G ≃* H) :
    (spanOrd t G).map e.toMonoidHom = spanOrd t H := by
  apply le_antisymm (map_spanOrd_le t e.injective)
  intro x hx
  exact ⟨e.symm x, map_spanOrd_le t (f := e.symm.toMonoidHom) e.symm.injective ⟨x,hx,rfl⟩, e.apply_symm_apply x⟩

instance spanChar (t : ℕ → Prop) : (spanOrd t G).Characteristic :=
  characteristic_iff_map_eq.mpr (map_spanOrd_eq t)
instance pChar (p : ℕ) : (pElementSpan p G).Characteristic := spanChar (powerTest p)
instance qChar (p : ℕ) : (primeToElementSpan p G).Characteristic := spanChar (awayTest p)
instance resChar (p : ℕ) : (residual p G).Characteristic := by
  unfold residual
  infer_instance
instance withinNormal (t : ℕ → Prop) [S.Normal] : (within t S).Normal := by
  unfold within
  infer_instance

lemma within_le_iff : within t S ≤ T ↔ ∀ x ∈ S, t (orderOf x) → x ∈ T := by
  unfold within spanOrd
  rw [map_le_iff_le_comap, closure_le]
  constructor
  · intro h x hx ht
    exact h (a := (⟨x,hx⟩ : S)) (show t (orderOf (⟨x,hx⟩ : S)) by
      rw [← orderOf_injective S.subtype S.subtype_injective]; exact ht)
  · intro h x hx
    apply h x x.property
    rw [← show S.subtype x = x.val from rfl, orderOf_injective _ S.subtype_injective]
    exact hx

lemma within_mem {x : G} (hx : x ∈ S) (ht : t (orderOf x)) : x ∈ within t S :=
  within_le_iff.mp le_rfl x hx ht

lemma within_le (t : ℕ → Prop) (S : Subgroup G) : within t S ≤ S :=
  within_le_iff.mpr fun _ h _ => h

lemma span_stays (h : spanOrd t G ≤ S) : within t S = spanOrd t G := by
  refine le_antisymm (map_spanOrd_le t S.subtype_injective) ((closure_le _).mpr ?_)
  exact fun _ hx => within_mem (h (subset_closure hx)) hx

lemma span_full (t : ℕ → Prop) (G : Type u) [Group G] :
    spanOrd t ↥(spanOrd t G) = ⊤ := by
  apply map_injective (spanOrd t G).subtype_injective
  rw [Subgroup.map_top, range_subtype]
  exact span_stays le_rfl

variable {p : ℕ}

lemma res_le (p : ℕ) (G : Type u) [Group G] : residual p G ≤ primeToElementSpan p G :=
  map_spanOrd_le (awayTest p) (pElementSpan p G).subtype_injective

lemma res_full (h : pElementSpan p G = ⊤) : residual p G = primeToElementSpan p G :=
  span_stays (t := awayTest p) (by rw [h]; exact le_top)

lemma IsFittingClass.res_iff [Finite G] (h : IsFittingClass F) (p : ℕ) :
    F (residual p G) ↔ F (primeToElementSpan p (pElementSpan p G)) :=
  h.image _ (pElementSpan p G).subtype_injective

lemma power_eq_one {x : G} (hx : powerTest p (orderOf x))
    (hc : Nat.Coprime (orderOf x) p) : x = 1 := by
  obtain ⟨k,hk⟩ := hx
  exact orderOf_eq_one_iff.mp ((hc.pow_right k).eq_one_of_dvd hk.dvd)

lemma away_map_one {f : G →* H} (h : IsPGroup p H) {x : G}
    (hx : (orderOf x).Coprime p) : f x = 1 := by
  obtain ⟨k,hk⟩ := h (f x)
  exact orderOf_eq_one_iff.mp (((hx.of_dvd_left (orderOf_map_dvd f x)).pow_right k).eq_one_of_dvd
    (orderOf_dvd_of_pow_eq_one hk))

lemma power_ne_prime {x : G} {r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r ≠ p)
    (hx : powerTest r (orderOf x)) : (orderOf x).Coprime p := by
  obtain ⟨k,hk⟩ := hx
  rw [hk]
  exact ((Nat.coprime_primes hr hp).mpr hne).pow_left k

lemma kill_away {f : G →* H} (h : IsPGroup p H) : primeToElementSpan p G ≤ f.ker :=
  (closure_le _).mpr fun _ hx => away_map_one h hx

lemma kill_power [Finite H] {f : G →* H} (h : (Nat.card H).Coprime p) :
    pElementSpan p G ≤ f.ker := by
  apply (closure_le _).mpr
  rintro x ⟨n,hn⟩
  have hc := h.of_dvd_left (orderOf_dvd_natCard (f x))
  exact orderOf_eq_one_iff.mp ((hc.pow_right n).eq_one_of_dvd ((orderOf_map_dvd f x).trans hn.dvd))

variable [Finite G]

lemma parts (hp : p.Prime) (x : G) : ∃ m k : ℕ, m.Coprime p ∧ x ^ (m * p ^ k) = 1 := by
  refine ⟨_,(orderOf x).factorization p, (Nat.coprime_ordCompl hp (orderOf_pos x).ne').symm, ?_⟩
  rw [Nat.mul_comm, Nat.ordProj_mul_ordCompl_eq_self, pow_orderOf_eq_one]

lemma image_pGroup (hp : p.Prime) {f : G →* H} (hk : primeToElementSpan p G ≤ f.ker)
    (hf : Function.Surjective f) : IsPGroup p H := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨m,k,hc,he⟩ := parts hp x
  rw [Nat.mul_comm, pow_mul] at he
  refine ⟨k, ?_⟩
  rw [← map_pow]
  exact hk (subset_closure (hc.of_dvd_left (orderOf_dvd_of_pow_eq_one he)))

omit [Finite G] in
lemma power_outside (h : ¬pElementSpan p G ≤ S) :
    ∃ x : G, powerTest p (orderOf x) ∧ x ∉ S := by
  by_contra! hn
  exact h ((closure_le _).mpr fun x hx => hn x hx)

lemma image_away (hp : p.Prime) [Finite H] {f : G →* H} (hk : pElementSpan p G ≤ f.ker)
    (hf : Function.Surjective f) : (Nat.card H).Coprime p := by
  have : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite H
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd, Nat.card_eq_fintype_card]
  intro hd
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card (G := H) p hd
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨m,k,hc,he⟩ := parts hp x
  rw [pow_mul] at he
  have hx : f (x ^ m) = 1 := hk (subset_closure (exists_orderOf_eq_prime_pow_iff.mpr ⟨k,he⟩))
  rw [map_pow] at hx
  exact (hp.coprime_iff_not_dvd.mp hc.symm) (hy ▸ orderOf_dvd_of_pow_eq_one hx)

lemma away_le (hp : p.Prime) (N : Subgroup G) [N.Normal] :
    primeToElementSpan p G ≤ N ↔ IsPGroup p (G ⧸ N) := by
  have hk := QuotientGroup.ker_mk' N
  exact ⟨fun h => image_pGroup hp (h.trans hk.ge) (QuotientGroup.mk'_surjective N),
    fun h => (kill_away h).trans hk.le⟩

lemma power_le (hp : p.Prime) (N : Subgroup G) [N.Normal] :
    pElementSpan p G ≤ N ↔ (Nat.card (G ⧸ N)).Coprime p := by
  have hk := QuotientGroup.ker_mk' N
  exact ⟨fun h => image_away hp (h.trans hk.ge) (QuotientGroup.mk'_surjective N),
    fun h => (kill_power h).trans hk.le⟩

end

/-! The iterated radical test is exactly the residual test -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

variable {p : ℕ} {S T : Subgroup G}

lemma away_image [Finite G] (hp : p.Prime) (f : G →* H) :
    within (awayTest p) S ≤ f.ker ↔ IsPGroup p (S.map f) := by
  let r : S →* S.map f := (f.comp S.subtype).codRestrict _ fun x => ⟨x,x.property,rfl⟩
  have hr : Function.Surjective r := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  constructor
  · intro h
    refine image_pGroup hp ?_ hr
    exact fun x hx => Subtype.ext (h ⟨x,hx,rfl⟩)
  · intro h
    rintro _ ⟨x,hx,rfl⟩
    exact congrArg Subtype.val (show r x = 1 from kill_away h hx)

lemma away_join [Finite G] (hp : p.Prime) [S.Normal] [T.Normal] :
    within (awayTest p) (S ⊔ T) ≤ within (awayTest p) S ⊔ within (awayTest p) T := by
  let f := QuotientGroup.mk' (within (awayTest p) S ⊔ within (awayTest p) T)
  have hk : f.ker = _ := QuotientGroup.ker_mk' _
  refine le_trans ((away_image hp f).mpr ?_) hk.le
  rw [Subgroup.map_sup]
  have htn : (T.map f).Normal := Subgroup.Normal.map (by infer_instance) f (QuotientGroup.mk'_surjective _)
  exact ((away_image hp f).mp (le_sup_left.trans hk.ge)).to_sup_of_normal_right
    ((away_image hp f).mp (le_sup_right.trans hk.ge))

variable [Finite G] [Finite H]

lemma IsFittingClass.test_le (h : IsFittingClass D) {t : ℕ → Prop}
    (hS : S.Normal) (hG : D (spanOrd t G)) : D (spanOrd t S) := by
  apply (h.image _ S.subtype_injective).mp
  exact h.inside (map_spanOrd_le t S.subtype_injective)
    (withinNormal (S := S) t).isSubnormal hG

lemma IsFittingClass.testFit (h : IsFittingClass D) (hp : p.Prime) :
    IsFittingClass (fun A _ _ => D (primeToElementSpan p A)) := by
  refine ⟨fun A B _ _ _ _ e ha => ?_, fun _ _ _ N hn hx => h.test_le (t := awayTest p) hn hx, ?_⟩
  · exact h.iso ((e.subgroupMap _).trans (MulEquiv.subgroupCongr (map_spanOrd_eq (awayTest p) e))) ha
  · intro A _ _ J K hn kn hj hk
    apply (h.image _ (J ⊔ K).subtype_injective).mp
    change D (within (awayTest p) (J ⊔ K))
    apply h.inside (away_join (S := J) (T := K) hp) (Subgroup.Normal.isSubnormal inferInstance)
    apply h.2.2 _ _ _ inferInstance inferInstance
    · exact (h.image _ J.subtype_injective).mpr hj
    · exact (h.image _ K.subtype_injective).mpr hk

lemma IsFittingClass.res_down (h : IsFittingClass D) (hp : p.Prime) (hS : S.Normal)
    (hG : D (residual p G)) : D (residual p S) :=
  (h.res_iff p).mpr ((h.testFit hp).test_le (t := powerTest p) hS ((h.res_iff p).mp hG))

/-- If the right class is tested by killing an order span, one need not
compute the radical. Being normal, the span belongs to D exactly when it
is contained in the radical. -/
lemma fitting_span {t : ℕ → Prop} (h : IsFittingClass D) (hne : HasMember D)
    (hB : ∀ N : Subgroup G, ∀ _ : N.Normal, spanOrd t G ≤ N ↔ F (G ⧸ N)) :
    fittingProduct D F G ↔ D (spanOrd t G) := by
  constructor
  · rintro ⟨R,hn,hr,_,hf⟩
    exact h.inside ((hB R hn).mpr hf) (Subgroup.Normal.isSubnormal inferInstance) hr
  · intro ht
    obtain ⟨R,hn,hr,hm⟩ := h.rad hne G
    exact ⟨R,hn,hr,hm,(hB R hn).mp (hm _ inferInstance ht)⟩

lemma fitting_res (hp : p.Prime) (h : IsFittingClass D) (hne : HasMember D) :
    fittingProduct (fittingProduct D (pGroups p)) (primeToGroups p) G ↔ D (residual p G) := by
  have he : fittingProduct D (pGroups p) = (fun A _ _ => D (primeToElementSpan p A) : GroupClass.{u}) := by
    funext A g t
    exact propext (fitting_span (G := A) (F := pGroups p) (t := awayTest p) h hne (fun N _ => away_le hp N))
  rw [he, h.res_iff]
  apply fitting_span (t := powerTest p) (h.testFit hp)
  · obtain ⟨A,g,t,ha⟩ := hne
    exact ⟨A,g,t,h.2.1 _ _ inferInstance ha⟩
  · exact fun N _ => power_le hp N

lemma resFit_fitting (F : GroupClass.{u}) (p : ℕ) : IsFittingClass (residualFit F p) := by
  constructor
  · intro A B _ _ _ _ e ha L hl hh
    exact hl.iso e (ha L hl hh)
  constructor
  · intro A _ _ N hn ha L hl hh
    exact hl.2.1 A N hn (ha L hl hh)
  · intro A _ _ J K j k hj hk L hl hh
    exact hl.2.2 A J K j k (hj L hl hh) (hk L hl hh)

lemma resFit_self (hG : F G) (p : ℕ) : residualFit F p (residual p G) :=
  fun _ _ hh => hh _ hG

lemma resFit_member (hne : HasMember F) (p : ℕ) : HasMember (residualFit F p) := by
  obtain ⟨A,g,t,ha⟩ := hne
  exact ⟨_,_,_,resFit_self ha p⟩

lemma resFit_le (h : IsFittingClass F) (hG : residualFit F p G) : F G :=
  hG F h fun _ _ _ ha => h.2.1 _ _ inferInstance ha

lemma member_primes (hG : F G) : primes G ⊆ classPrimes F := fun _ hp =>
  ⟨G,_,_,hG,hp⟩

lemma prime_class {r : ℕ} (h : r ∈ classPrimes F) : Nat.Prime r := by
  obtain ⟨A,_,_,_,hr⟩ := h
  exact hr.1

omit [Finite G] in
lemma primes_sub (S : Subgroup G) : primes S ⊆ primes G := fun _ h =>
  ⟨h.1,h.2.trans (card_subgroup_dvd_card S)⟩

lemma LocallyDefinedBy.test {L : GroupClass.{u}} {σ : Set ℕ} {f : ℕ → GroupClass.{u}}
    (h : LocallyDefinedBy L σ f) : L G ↔ primes G ⊆ σ ∧ ∀ r ∈ σ, f r (residual r G) := by
  rw [h.2 G]
  apply and_congr_right
  intro _
  exact forall_congr' fun r => forall_congr' fun hr =>
    fitting_res (h.1 r hr).1 (h.1 r hr).2.2 (h.1 r hr).2.1

end

/-! Soluble groups generated by p-elements and prime quotients -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

variable {M : Subgroup G} {p : ℕ}

/-- Every proper normal subgroup lies under M. -/
def Last (M : Subgroup G) : Prop :=
  M ≠ ⊤ ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ M

lemma maximalSimple [M.Normal] (hne : M ≠ ⊤)
    (hm : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → M ≤ N → N ≤ M) :
    IsSimpleGroup (G ⧸ M) := by
  let f := QuotientGroup.mk' M
  have hf := QuotientGroup.mk'_surjective M
  have hk : f.ker = M := QuotientGroup.ker_mk' M
  have : Nontrivial (G ⧸ M) := by
    by_contra! h
    exact hne (hk.symm.trans (top_unique fun x _ => Subsingleton.elim (f x) 1))
  refine ⟨fun N hn => ?_⟩
  by_cases e : N.comap f = ⊤
  · exact Or.inr (comap_injective hf (e.trans (Subgroup.comap_top f).symm))
  left
  apply comap_injective hf
  have hb : (⊥ : Subgroup (G ⧸ M)).comap f = M := hk
  rw [hb]
  have inc : M ≤ N.comap f := hb.ge.trans (Subgroup.comap_mono bot_le)
  exact le_antisymm (hm _ (hn.comap f) e inc) inc

lemma Last.simple [M.Normal] (h : Last M) : IsSimpleGroup (G ⧸ M) :=
  maximalSimple h.1 fun N hn he _ => h.2 N hn he

lemma IsFittingClass.last_of_failure [Finite G] (h : IsFittingClass F) (hne : HasMember F)
    (hG : ¬F G) (ih : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → F N) :
    ∃ M : Subgroup G, M.Normal ∧ F M ∧ Last M := by
  obtain ⟨M,hn,hm,hmax⟩ := h.rad hne G
  refine ⟨M,hn,hm,?_, fun N hi he => hmax _ hi (ih _ hi he)⟩
  exact fun e => hG (h.top (h.iso (MulEquiv.subgroupCongr e) hm))

lemma primeQuot [Finite G] (hp : p.Prime) (h : pElementSpan p G = ⊤) [M.Normal]
    [IsSimpleGroup (G ⧸ M)] [Group.IsSolvable G] : Nat.card (G ⧸ M) = p := by
  have : IsMulCommutative (G ⧸ M) :=
    IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance)
  apply ((Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup (G ⧸ M))).dvd_iff_eq
    hp.ne_one).mp
  rw [hp.dvd_iff_not_coprime]
  intro hc
  have ht := (power_le hp M).mpr hc.symm
  rw [h, top_le_iff] at ht
  obtain ⟨y,hy⟩ := exists_ne (1 : G ⧸ M)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M y
  exact hy ((QuotientGroup.eq_one_iff x).mpr (ht.symm ▸ mem_top x))

variable {C : Type u} [Group C] {f : G →* C}

lemma ontoPrime [Finite C] (hc : Nat.Prime (Nat.card C)) {x : G} (hx : f x ≠ 1) :
    Function.Surjective f := by
  have : Fact (Nat.card C).Prime := ⟨hc⟩
  apply MonoidHom.range_eq_top.mp
  exact f.range.eq_bot_or_eq_top_of_prime_card.resolve_left fun h =>
    hx (show f x ∈ (⊥ : Subgroup C) from h ▸ (show f x ∈ f.range from ⟨x,rfl⟩))

lemma full_onto [Finite G] [Finite C] (hp : p.Prime) (hc : Nat.card C = p)
    (hf : Function.Surjective f) : ¬pElementSpan p G ≤ f.ker := by
  intro h
  have hn := image_away hp h hf
  rw [hc] at hn
  exact hp.dvd_iff_not_coprime.mp (dvd_refl p) hn

/-- A seed group carries a distinguished prime quotient, trivial on every proper normal. -/
structure Seed (f : G →* C) : Prop where
  onto : Function.Surjective f
  small : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ f.ker

lemma Seed.projects (hf : Seed f) {S : Subgroup H} (hs : S.IsSubnormal)
    {r : H →* G} (hr : Function.Surjective r) {s : H} (h : s ∈ S) (hn : f (r s) ≠ 1) :
    S.map r = ⊤ := by
  by_contra he
  obtain ⟨M,hm,hl,ht⟩ := (hs.map hr).exists_normal_and_le_and_lt_top_of_ne he
  exact hn (hf.small M hm ht.ne (hl ⟨s,h,rfl⟩))

lemma Seed.full [Finite G] [Finite C] (hf : Seed f) (hp : p.Prime) (hc : Nat.card C = p) :
    pElementSpan p G = ⊤ := by
  by_contra he
  exact full_onto hp hc hf.onto (hf.small _ inferInstance he)

/-- Choose a minimal subnormal subgroup still mapping onto the prime group.
A proper normal subgroup of this choice cannot have nontrivial image. -/
lemma shrinkSeed [Finite G] [Finite C] (hc : Nat.Prime (Nat.card C)) (hf : Function.Surjective f) :
    ∃ S : Subgroup G, S.IsSubnormal ∧ Seed (f.comp S.subtype) := by
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp hc.one_lt
  let s := {N : Subgroup G | N.IsSubnormal ∧ Function.Surjective (f.comp N.subtype)}
  have ht : (⊤ : Subgroup G) ∈ s := by
    refine ⟨.top, fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨⟨x,mem_top _⟩,rfl⟩
  obtain ⟨S,hS⟩ := (Set.toFinite s).exists_minimal ⟨_,ht⟩
  refine ⟨S,hS.prop.1,hS.prop.2,?_⟩
  intro T hn ht x hx
  by_contra he
  have hm : T.map S.subtype ∈ s :=
    ⟨hn.isSubnormal.trans' hS.prop.1, ontoPrime (x := ⟨x, x, hx,rfl⟩) hc he⟩
  have hle := hS.le_of_le hm (show T.map S.subtype ≤ S from by
    rintro _ ⟨y,_,rfl⟩; exact y.property)
  exact ht (map_injective S.subtype_injective <| by
    rw [Subgroup.map_top, range_subtype]
    exact le_antisymm (by rintro _ ⟨y,_,rfl⟩; exact y.property) hle)

lemma ontoOver [Finite G] [Group.IsSolvable G] {R : Subgroup G} (hr : R.Normal) (he : R ≠ ⊤)
    (hp : p.Prime) (hc : Nat.card C = p) (h : pElementSpan p G = ⊤) :
    ∃ f : G →* C, Function.Surjective f ∧ R ≤ f.ker := by
  have : Fact p.Prime := ⟨hp⟩
  let s := {N : Subgroup G | N.Normal ∧ N ≠ ⊤ ∧ R ≤ N}
  obtain ⟨M,hm⟩ := (Set.toFinite s).exists_maximal ⟨R,hr,he,le_rfl⟩
  have hn := hm.prop.1
  have hs := maximalSimple hm.prop.2.1 (fun N hN hne l => hm.le_of_ge ⟨hN,hne,hm.prop.2.2.trans l⟩ l)
  let e : (G ⧸ M) ≃* C := mulEquivOfPrimeCardEq (primeQuot hp h) hc
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), e.surjective.comp (QuotientGroup.mk'_surjective M), ?_⟩
  intro x hx
  change e (QuotientGroup.mk x) = 1
  rw [(QuotientGroup.eq_one_iff (N := M) x).mpr (hm.prop.2.2 hx), map_one]

lemma seedExists [Finite C] (h : IsFittingClass F)
    (hsol : ∀ (G : Type u) [Group G] [Finite G], F G → Group.IsSolvable G)
    (hp : p ∈ classPrimes F) (hc : Nat.card C = p) :
    ∃ (A : Type u) (_ : Group A) (_ : Finite A), F A ∧ ∃ f : A →* C, Seed f := by
  obtain ⟨X,g,t,hX,hp,hd⟩ := hp
  let A := pElementSpan p X
  have hA : F A := h.2.1 _ _ (by unfold A; infer_instance) hX
  have : Nontrivial A := by
    rw [A.nontrivial_iff_ne_bot]
    intro he
    have hh : A ≤ (MonoidHom.id X).ker := he.le.trans bot_le
    exact hp.dvd_iff_not_coprime.mp hd (image_away hp hh Function.surjective_id).symm
  have hs : Group.IsSolvable A := hsol A hA
  obtain ⟨f,hf,_⟩ := @ontoOver A _ p C _ _ hs ⊥ normal_bot bot_ne_top hp hc (span_full (powerTest p) X)
  obtain ⟨S,hS,hf'⟩ := shrinkSeed (hc.symm ▸ hp) hf
  exact ⟨S,_,_,h.sn hS hA,_,hf'⟩

end

/-! Descent of the embedded residual along a subnormal chain -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

open scoped commutatorElement
variable {p : ℕ} {C : Type u} [Group C] {f : G →* C}

lemma nilImage [Finite H] [Group.IsNilpotent H] (hp : p.Prime)
    (h : pElementSpan p G = ⊤) {r : G →* H} (hr : Function.Surjective r) : IsPGroup p H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain P : Sylow p H := Classical.arbitrary _
  have hc : (Nat.card (H ⧸ P.toSubgroup)).Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← index_eq_card]
    exact P.not_dvd_index
  have hl := kill_power (f := (QuotientGroup.mk' P.toSubgroup).comp r) hc
  rw [h, top_le_iff] at hl
  have e : P.toSubgroup = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hr y
    exact (QuotientGroup.eq_one_iff _).mp (hl.ge (mem_top x))
  exact (P.isPGroup'.to_le (show (⊤ : Subgroup H) ≤ P.toSubgroup from e.ge)).of_equiv topEquiv

/-- For a group generated by p-elements, the p-residual is generated normally
by its commutators with the whole group. -/
lemma force_away [Finite G] (hp : p.Prime) (h : pElementSpan p G = ⊤)
    (N : Subgroup G) [N.Normal]
    (hn : ∀ g : G, ∀ x ∈ primeToElementSpan p G, ⁅g,x⁆ ∈ N) :
    primeToElementSpan p G ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  let r := QuotientGroup.mk' N
  let s := QuotientGroup.mk' (center (G ⧸ N))
  have hr := QuotientGroup.mk'_surjective N
  have hs := QuotientGroup.mk'_surjective (center (G ⧸ N))
  have ha : primeToElementSpan p G ≤ (s.comp r).ker := by
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mpr
    apply mem_center_iff.mpr
    intro y
    obtain ⟨g,rfl⟩ := hr y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    change ⁅r g, r x⁆ = 1
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hn g x hx)
  have hnil := (image_pGroup hp ha (hs.comp hr)).isNilpotent
  have : Group.IsNilpotent (G ⧸ N) := isNilpotent_of_ker_le_center s (QuotientGroup.ker_mk' _).le
  exact (away_le hp N).mpr (nilImage hp h hr)

/-- Descend from T to its normal subgroup S. Since S projects onto G,
commutators with its elements realize all the required commutators in
the embedded factor. No coprimality assumption on the residual is needed. -/
lemma Factor.catchStep [Finite G] (hp : p.Prime) (h : pElementSpan p G = ⊤)
    {i : G →* H} {r : H →* G} (a : Factor i r) {S T : Subgroup H}
    (hs : S.map r = ⊤) (hle : S ≤ T) (hn : (S.subgroupOf T).Normal)
    (hT : (primeToElementSpan p G).map i ≤ T) : (primeToElementSpan p G).map i ≤ S := by
  have lift (g : G) : ∃ y ∈ S, r y = g := by
    exact show g ∈ S.map r from hs.symm ▸ mem_top g
  have : (S.comap i).Normal := by
    constructor
    intro x hx g
    obtain ⟨y,hy,rfl⟩ := lift g
    change i (r y * x * (r y)⁻¹) ∈ S
    exact (a.conj y x) ▸ (S.mul_mem (S.mul_mem hy (show i x ∈ S from hx)) (S.inv_mem hy))
  rw [map_le_iff_le_comap]
  apply force_away hp h
  intro g x hx
  obtain ⟨y,hy,rfl⟩ := lift g
  have hy' : (⟨y,hle hy⟩ : T) ∈ S.subgroupOf T := hy
  have hi : i x ∈ T := hT ⟨x,hx,rfl⟩
  have hb : i x * y⁻¹ * (i x)⁻¹ ∈ S :=
    hn.conj_mem _ ((S.subgroupOf T).inv_mem hy') ⟨i x,hi⟩
  change i ⁅r y,x⁆ ∈ S
  rw [commutatorElement_def, map_mul, ← a.conj, map_inv, mul_assoc y, mul_assoc y]
  exact S.mul_mem hy hb

lemma Seed.capture [Finite G] [Finite C] (hf : Seed f) (hp : p.Prime) (hc : Nat.card C = p)
    {i : G →* H} {r : H →* G} (a : Factor i r) {S : Subgroup H} (h : S.IsSubnormal)
    {s : H} (hs : s ∈ S) (hn : f (r s) ≠ 1) : (primeToElementSpan p G).map i ≤ S := by
  induction h with
  | top => exact le_top
  | step U T le sn n ih =>
    have e := hf.projects (.step U T le sn n) a.left.surjective hs hn
    exact a.catchStep hp (hf.full hp hc) e le n (ih (le hs))

lemma Seed.transfer [Finite G] [Finite C] [Finite H] (hf : Seed f) (hp : p.Prime)
    (hc : Nat.card C = p) {i : G →* H} {r : H →* G} (a : Factor i r)
    {S : Subgroup H} (h : S.IsSubnormal) {s : H} (hs : s ∈ S) (hn : f (r s) ≠ 1)
    (hd : IsFittingClass D) (hdS : D (primeToElementSpan p S)) : D (primeToElementSpan p G) := by
  have hl := hf.capture hp hc a h hs hn
  have inc : (primeToElementSpan p G).map i ≤ within (awayTest p) S := by
    rw [map_le_iff_le_comap]
    apply (closure_le _).mpr
    intro x hx
    change i x ∈ within (awayTest p) S
    apply within_mem (hl ⟨x,subset_closure hx,rfl⟩)
    rw [orderOf_injective _ a.left.injective]
    exact hx
  exact (hd.image i a.left.injective).mp (hd.inside inc (a.normal inferInstance).isSubnormal
    ((hd.image _ S.subtype_injective).mpr hdS))

end

/-! Reduction to a single seed by directedness and order induction -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

variable {p : ℕ} {C : Type u} [CommGroup C] [Finite C] [Finite G] [Finite H]

def tested (D : GroupClass.{u}) (p : ℕ) (A : Type u) [Group A] [Finite A] :=
  D (primeToElementSpan p A)

/-- One seed suffices, even for a normal product of consequences. -/
def Covered (F : GroupClass.{u}) (C : Type u) [CommGroup C] (p : ℕ)
    (V : Type u) [Group V] [Finite V] : Prop :=
  ∃ (A : Type u) (_ : Group A) (_ : Finite A), F A ∧ (∃ f : A →* C, Seed f) ∧
    ∀ D : GroupClass.{u}, IsFittingClass D → tested D p A → D V

/-- Match the two prime images in the direct product and shrink to a seed.
Its subnormal image in the product sees both original factors, so its
p-residual forces both of theirs in any Fitting class. -/
lemma combineSeeds (h : IsFittingClass F) (hp : p.Prime) (hc : Nat.card C = p)
    (hG : F G) (hH : F H) {f : G →* C} {g : H →* C} (hf : Seed f) (hg : Seed g) :
    ∃ (A : Type u) (_ : Group A) (_ : Finite A), F A ∧ (∃ r : A →* C, Seed r) ∧
      ∀ D : GroupClass.{u}, IsFittingClass D → tested D p A → tested D p G ∧ tested D p H := by
  have hcp : Nat.Prime (Nat.card C) := hc.symm ▸ hp
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp hcp.one_lt
  let a := f.comp (MonoidHom.fst G H)
  let b := g.comp (MonoidHom.snd G H)
  let L := (a / b).ker
  have hl : L.Normal := MonoidHom.normal_ker _
  have hs : Function.Surjective (a.comp L.subtype) := by
    intro y
    obtain ⟨x,hx⟩ := hf.onto y
    obtain ⟨z,hz⟩ := hg.onto y
    have hm : (x,z) ∈ L := show f x / g z = 1 from div_eq_one.mpr (hx.trans hz.symm)
    exact ⟨⟨(x,z),hm⟩,hx⟩
  obtain ⟨S,hS,hfS⟩ := shrinkSeed hcp hs
  refine ⟨S,_,_,h.sn hS (h.2.1 _ _ hl (h.prod hG hH)),⟨_,hfS⟩,?_⟩
  intro D hd ht
  have ht' : tested D p (S.map L.subtype) :=
    ((hd.testFit hp).image L.subtype L.subtype_injective).mpr ht
  obtain ⟨c,hc'⟩ := exists_ne (1 : C)
  obtain ⟨s,he⟩ := hfS.onto c
  have hm : L.subtype s ∈ S.map L.subtype := ⟨s,s.property,rfl⟩
  have ha : a s.val ≠ 1 := he ▸ hc'
  have heq : a s.val = b s.val := div_eq_one.mp (show a s.val / b s.val = 1 from s.val.property)
  have hb : b s.val ≠ 1 := heq ▸ ha
  have hn := hS.trans' hl.isSubnormal
  exact ⟨hf.transfer hp hc factorLeft hn hm ha hd ht', hg.transfer hp hc factorRight hn hm hb hd ht'⟩

lemma coveredFit (h : IsFittingClass F) (hp : p.Prime) (hc : Nat.card C = p) :
    IsFittingClass (Covered F C p) := by
  constructor
  · rintro A B _ _ _ _ e ⟨X,g,t,hX,hs,ht⟩
    exact ⟨X,g,t,hX,hs,fun D hd hh => hd.iso e (ht D hd hh)⟩
  constructor
  · rintro A _ _ N hn ⟨X,g,t,hX,hs,ht⟩
    exact ⟨X,g,t,hX,hs,fun D hd hh => hd.2.1 _ _ hn (ht D hd hh)⟩
  · rintro A _ _ N M hn hm ⟨X,g,t,hX,⟨f,hf⟩,ht⟩ ⟨Y,g',t',hY,⟨f',hf'⟩,ht'⟩
    obtain ⟨Z,k,l,hZ,hs,hc'⟩ := combineSeeds h hp hc hX hY hf hf'
    refine ⟨Z,k,l,hZ,hs,?_⟩
    intro D hd hh
    obtain ⟨a,b⟩ := hc' D hd hh
    exact hd.2.2 _ _ _ hn hm (ht D hd a) (ht' D hd b)

lemma coveredMember (h : IsFittingClass F)
    (hsol : ∀ (G : Type u) [Group G] [Finite G], F G → Group.IsSolvable G)
    (hp : p ∈ classPrimes F) (hc : Nat.card C = p) : HasMember (Covered F C p) := by
  obtain ⟨A,g,t,ha,hs⟩ := seedExists h hsol hp hc
  exact ⟨primeToElementSpan p A,_,_,A,g,t,ha,hs,fun _ _ hu => hu⟩

/-- Work in a p-generated group and take the radical R for the test on the
p-residual. If the test fails, there is a prime quotient killing R. By
induction R contains the p-element spans of all proper normal subgroups.
Consequently all these subgroups vanish in the quotient: the group is
itself a seed, contradicting failure of the test. -/
lemma reduceSeed (h : IsFittingClass F) (hp : p.Prime) (hc : Nat.card C = p)
    (hne : HasMember (Covered F C p)) (hG : F G) [Group.IsSolvable G]
    (hg : pElementSpan p G = ⊤)
    (ih : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → Covered F C p (residual p N)) :
    Covered F C p (primeToElementSpan p G) := by
  let E := Covered F C p
  have he : IsFittingClass E := coveredFit h hp hc
  have hd : IsFittingClass (tested E p) := he.testFit hp
  have hm : HasMember (tested E p) := by
    obtain ⟨A,g,t,ha⟩ := hne
    exact ⟨A,g,t,he.2.1 _ _ inferInstance ha⟩
  by_contra hg'
  obtain ⟨R,hn,hr,hmax⟩ := hd.rad hm G
  have hl : R ≠ ⊤ := fun e => hg' (hd.top (hd.iso (MulEquiv.subgroupCongr e) hr))
  obtain ⟨f,hf,hk⟩ := ontoOver hn hl hp hc hg
  apply hg'
  refine ⟨G,_,_,hG,⟨f,hf,?_⟩,fun _ _ hu => hu⟩
  intro N hN hNt x hx
  by_contra hx'
  have hs : Function.Surjective (f.comp N.subtype) := ontoPrime (x := ⟨x,hx⟩) (hc.symm ▸ hp) hx'
  apply full_onto hp hc hs
  have h1 : tested E p (pElementSpan p N) := (he.res_iff p).mp (ih N hN hNt)
  have h2 : tested E p (within (powerTest p) N) := (hd.image _ N.subtype_injective).mpr h1
  have h3 := (hmax _ (withinNormal _ ) h2).trans hk
  exact fun y hy => h3 ⟨y,hy,rfl⟩

lemma coveredAll (h : IsFittingClass F)
    (hsol : ∀ (G : Type u) [Group G] [Finite G], F G → Group.IsSolvable G)
    (hp : p ∈ classPrimes F) (hc : Nat.card C = p) (hG : F G) : Covered F C p (residual p G) := by
  have hn := coveredMember h hsol hp hc
  have hq := prime_class hp
  have he := coveredFit h hq hc
  induction hncard : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    have step (N : Subgroup G) (hN : N.Normal) (ht : N ≠ ⊤) : Covered F C p (residual p N) :=
      ih _ (by rw [← hncard]; exact subCardLt ht) (h.2.1 G N hN hG) rfl
    by_cases hg : pElementSpan p G = ⊤
    · have : Group.IsSolvable G := hsol G hG
      exact he.iso (MulEquiv.subgroupCongr (res_full hg).symm) (reduceSeed h hq hc hn hG hg step)
    · have hx := step _ inferInstance hg
      have eq : pElementSpan p (pElementSpan p G) = ⊤ := span_full (powerTest p) G
      exact (he.res_iff p).mpr (he.iso (MulEquiv.subgroupCongr (res_full eq)) hx)

lemma coveredOfFit (h : IsFittingClass F)
    (hsol : ∀ (G : Type u) [Group G] [Finite G], F G → Group.IsSolvable G)
    (hp : p ∈ classPrimes F) (hc : Nat.card C = p) (hG : residualFit F p G) : Covered F C p G :=
  hG _ (coveredFit h (prime_class hp) hc) fun _ _ _ ha => coveredAll h hsol hp hc ha

end

/-! A wreath product with prescribed coordinate product in the prime quotient -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

variable {A Y C : Type u} [Group A] [Group Y] [CommGroup C] {p : ℕ}

/-- The kernel embeds normally in a power of A. The p-th power of any
lift of a nonidentity element retains a nontrivial image in one slot. -/
structure Bridge (p : ℕ) (f : A →* C) (a : Y →* C) (j : a.ker →* (C → A)) : Prop where
  onto : Function.Surjective a
  inj : Function.Injective j
  normal : j.range.Normal
  signal : ∀ y : Y, a y ≠ 1 → ∀ h : y ^ p ∈ a.ker, f (j ⟨y ^ p,h⟩ 1) ≠ 1

open RegularWreathProduct

variable [Fintype C]

def total (f : A →* C) : A ≀ᵣ C →* C where
  toFun x := ∏ c : C, f (x.left c)
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_left, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    rw [show (∏ c : C, f (y.left (x.right⁻¹ * c))) = ∏ c : C, f (y.left c) from
      Equiv.prod_comp (Equiv.mulLeft x.right⁻¹) (fun c => f (y.left c))]

lemma total_onto {f : A →* C} (hf : Function.Surjective f) (y : C) :
    ∃ x : A ≀ᵣ C, total f x = y ∧ x.right = y := by
  classical
  obtain ⟨z,rfl⟩ := hf y
  refine ⟨⟨Pi.mulSingle (1 : C) z, f z⟩, ?_, rfl⟩
  change (∏ c : C, f (Pi.mulSingle (M := fun _ : C => A) 1 z c)) = f z
  rw [Fintype.prod_eq_single 1]
  · simp
  · intro c hc; simp [Pi.mulSingle_eq_of_ne hc]

omit [Fintype C] in
lemma slot_pow (f : A →* C) (x : A ≀ᵣ C) (n : ℕ) :
    f ((x ^ n).left 1) = ∏ k ∈ Finset.range n, f (x.left ((x.right ^ k)⁻¹)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (x ^ n).right = x.right ^ n := map_pow rightHom x n
    rw [pow_succ, mul_left, Pi.mul_apply, map_mul, ih, Finset.prod_range_succ, e, mul_one]

/-- The nonidentity shift cycles through every position. In the abelian
prime quotient we can multiply their images in any order. -/
lemma slot_total (f : A →* C) (hp : p.Prime) (hc : Nat.card C = p)
    (x : A ≀ᵣ C) (hx : x.right ≠ 1) : f ((x ^ p).left 1) = total f x := by
  have : Fact p.Prime := ⟨hp⟩
  have e : orderOf x.right = p := (orderOf_eq_card_of_forall_mem_zpowers
    (fun _ => mem_zpowers_of_prime_card hc hx)).trans hc
  let r : Fin p → C := fun k => (x.right ^ (k : ℕ))⁻¹
  have hr : Function.Bijective r := by
    rw [Nat.bijective_iff_injective_and_card, Nat.card_fin, hc]
    refine ⟨fun a b h => Fin.ext ?_,rfl⟩
    have eq : x.right ^ (a : ℕ) = x.right ^ (b : ℕ) := inv_injective h
    exact pow_injOn_Iio_orderOf (show a.val < orderOf x.right from e.symm ▸ a.isLt)
      (show b.val < orderOf x.right from e.symm ▸ b.isLt) eq
  rw [slot_pow, ← Fin.prod_univ_eq_prod_range]
  exact (Equiv.ofBijective r hr).prod_comp (fun c => f (x.left c))

def tower (f : A →* C) : Subgroup (A ≀ᵣ C) := (total f / rightHom).ker

def shift (f : A →* C) : tower f →* C := rightHom.comp (tower f).subtype

def baseHom (f : A →* C) : (shift f).ker →* (C → A) where
  toFun y := y.val.val.left
  map_one' := rfl
  map_mul' x y := by
    change (x.val.val * y.val.val).left = x.val.val.left * y.val.val.left
    rw [mul_left, show x.val.val.right = 1 from x.property]
    simp

lemma base_inj (f : A →* C) : Function.Injective (baseHom f) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply RegularWreathProduct.ext
  · exact he
  · exact (show x.val.val.right = 1 from x.property).trans (show y.val.val.right = 1 from y.property).symm

lemma base_normal (f : A →* C) : (baseHom f).range.Normal := by
  let norm : (C → A) →* C :=
    { toFun := fun g => ∏ c : C, f (g c)
      map_one' := by simp
      map_mul' := by intro a b; simp [Finset.prod_mul_distrib] }
  suffices e : (baseHom f).range = norm.ker by rw [e]; infer_instance
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    have h : total f x.val.val / x.val.val.right = 1 := x.val.property
    exact (div_eq_one.mp h).trans (show x.val.val.right = 1 from x.property)
  · intro h
    have hx : (⟨g,1⟩ : A ≀ᵣ C) ∈ tower f :=
      show norm g / 1 = 1 from div_eq_one.mpr h
    exact ⟨⟨⟨⟨g,1⟩,hx⟩,rfl⟩,rfl⟩

lemma makeBridge (hp : p.Prime) (hc : Nat.card C = p) {f : A →* C}
    (hf : Function.Surjective f) : Bridge p f (shift f) (baseHom f) := by
  refine ⟨?_,base_inj f,base_normal f,?_⟩
  · intro c
    obtain ⟨x,hx,he⟩ := total_onto hf c
    have hm : x ∈ tower f := show total f x / x.right = 1 from div_eq_one.mpr (hx.trans he.symm)
    exact ⟨⟨x,hm⟩,he⟩
  · intro y hy h
    have ht : total f y.val = y.val.right := div_eq_one.mp (show total f y.val / y.val.right = 1 from y.property)
    change f (((y : A ≀ᵣ C) ^ p).left 1) ≠ 1
    rw [slot_total f hp hc y.val hy, ht]
    exact hy

end

/-! Restriction to subnormal subgroups that still reach the prime quotient -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

variable {A B C : Type u} [Group A] [Group B] [Group C] {p : ℕ}

lemma embedSN {j : G →* H} (hj : j.range.IsSubnormal) {T : Subgroup G} (ht : T.IsSubnormal) :
    (T.map j).IsSubnormal := by
  have h := (ht.map j.rangeRestrict_surjective).trans' hj
  rwa [map_map, MonoidHom.subtype_comp_rangeRestrict] at h

lemma ker_inter (b : G →* C) (S : Subgroup G) :
    (b.comp S.subtype).ker.map S.subtype = S ⊓ b.ker := by
  rw [inf_comm]
  exact subgroupOf_map_subtype b.ker S

/-- Information about the p-th powers transmitted to the seed factor. -/
structure Channel (p : ℕ) (f : A →* C) (b : G →* C) (j : b.ker →* B)
    (i : A →* B) (r : B →* A) : Prop where
  inj : Function.Injective j
  sn : j.range.IsSubnormal
  slot : Factor i r
  signal : ∀ x : G, b x ≠ 1 → ∀ h : x ^ p ∈ b.ker, f (r (j ⟨x ^ p,h⟩)) ≠ 1

variable {f : A →* C} {b : G →* C} {j : b.ker →* B} {i : A →* B} {r : B →* A}

lemma Channel.restrict (h : Channel p f b j i r) {S : Subgroup G} (hs : S.IsSubnormal) :
    ∃ k : (b.comp S.subtype).ker →* B, Channel p f (b.comp S.subtype) k i r := by
  let T := (b.comp S.subtype).ker
  let u : T →* b.ker := (S.subtype.comp T.subtype).codRestrict b.ker (fun x => x.property)
  have hu : Function.Injective u := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg b.ker.subtype hxy))
  have he : u.range = S.subgroupOf b.ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact y.val.property
    · intro hx; exact ⟨⟨⟨x,hx⟩,x.property⟩,rfl⟩
  refine ⟨j.comp u,h.inj.comp hu,?_,h.slot,?_⟩
  · rw [← MonoidHom.map_range,he]
    exact embedSN h.sn hs.subgroupOf
  · intro x hx ht
    exact h.signal x hx (show (x : G) ^ p ∈ b.ker from ht)

lemma Channel.detect [Finite G] [Finite C] (h : Channel p f b j i r)
    (hp : p.Prime) (hc : Nat.card C = p) (hb : Function.Surjective b) :
    p ∣ Nat.card b.ker ∧ ∃ w : b.ker, w ∈ pElementSpan p b.ker ∧ f (r (j w)) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hb'⟩ := power_outside (full_onto hp hc hb)
  have hm : x ^ p ∈ b.ker := by
    change b _ = 1
    rw [map_pow, ← hc]
    exact pow_card_eq_one'
  let w : b.ker := ⟨x ^ p,hm⟩
  have hn : f (r (j w)) ≠ 1 := h.signal x hb' hm
  have hw : powerTest p (orderOf w) := by
    obtain ⟨k,hk⟩ := hx
    have eq : w ^ (p ^ k) = 1 := by
      apply Subtype.ext
      change (x ^ p) ^ (p ^ k) = 1
      rw [pow_right_comm, ← hk, pow_orderOf_eq_one, one_pow]
    exact exists_orderOf_eq_prime_pow_iff.mpr ⟨k,eq⟩
  refine ⟨dvd_trans ?_ (orderOf_dvd_natCard w), w, subset_closure hw, hn⟩
  apply hp.dvd_iff_not_coprime.mpr
  intro hwc
  apply hn
  rw [power_eq_one hw hwc.symm, map_one, map_one, map_one]

variable [Finite A] [Finite G] [Finite B] [Finite C]

/-- The p-element span in the kernel sees the seed in the distinguished
factor via the p-th power found above. Apply subnormal descent there. -/
lemma Channel.recover (h : Channel p f b j i r) (hp : p.Prime) (hc : Nat.card C = p)
    (hf : Seed f) (hb : Function.Surjective b) (hd : IsFittingClass D)
    (ht : D (residual p b.ker)) : tested D p A := by
  obtain ⟨w,hw,hn⟩ := (h.detect hp hc hb).2
  have ht' : tested D p (pElementSpan p b.ker) := (hd.res_iff p).mp ht
  have ht'' : tested D p ((pElementSpan p b.ker).map j) := ((hd.testFit hp).image j h.inj).mpr ht'
  have hs : (pElementSpan p b.ker).IsSubnormal := Subgroup.Normal.isSubnormal inferInstance
  exact hf.transfer hp hc h.slot (embedSN h.sn hs) ⟨w,hw,rfl⟩ hn hd ht''

end

/-! Local membership and the bound on the intersection defining ψ -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

variable {A B C : Type u} [Group A] [Group B] [Group C] {p : ℕ}
    {f : A →* C} {b : G →* C} {j : b.ker →* B} {i : A →* B} {r : B →* A}

lemma group_prime (hc : Nat.card C = p) : IsPGroup p C :=
  IsPGroup.of_card (n := 1) (hc.trans (pow_one p).symm)

variable [Finite G] [Finite H]

lemma IsFittingClass.tested_up (h : IsFittingClass D) (hc : Nat.card C = p)
    (hu : tested D p b.ker) : tested D p G := by
  have hl := kill_away (f := b) (group_prime hc)
  have he : within (awayTest p) b.ker = primeToElementSpan p G := span_stays hl
  exact h.iso (MulEquiv.subgroupCongr he) ((h.image _ b.ker.subtype_injective).mpr hu)

lemma res_other (hp : p.Prime) (hc : Nat.card C = p) {q : ℕ} (hq : q.Prime)
    (hne : q ≠ p) (h : IsFittingClass D) (hk : D (residual q b.ker)) : D (residual q G) := by
  have hl : pElementSpan q G ≤ b.ker := by
    apply (closure_le _).mpr
    exact fun _ hx => away_map_one (f := b) (group_prime hc) (power_ne_prime hp hq hne hx)
  have he : within (powerTest q) b.ker = pElementSpan q G := span_stays hl
  apply (h.res_iff q).mpr
  have ht := h.testFit hq
  exact ht.iso (MulEquiv.subgroupCongr he) ((ht.image _ b.ker.subtype_injective).mpr
    ((h.res_iff q).mp hk))

lemma single_eq {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
    (hs : ∀ L : GroupClass.{u}, IsFittingClass L →
    (∃ (σ : Set ℕ) (d : ℕ → GroupClass.{u}), LocallyDefinedBy L σ d) → (L G ↔ L H)) :
    lFit (isoClass G) = lFit (isoClass H) := by
  funext X g t
  apply propext
  constructor
  · intro h L hl he hh
    exact h L hl he fun B _ _ hB => hl.iso (Classical.choice hB)
      ((hs L hl he).mpr (hh H ⟨MulEquiv.refl _⟩))
  · intro h L hl he hh
    exact h L hl he fun B _ _ hB => hl.iso (Classical.choice hB)
      ((hs L hl he).mp (hh G ⟨MulEquiv.refl _⟩))

omit [Finite G] in
lemma no_new_prime (hc : Nat.card C = p) (hb : Function.Surjective b)
    (hk : p ∣ Nat.card b.ker) : primes G ⊆ primes b.ker := by
  rintro q ⟨hq,hd⟩
  have he := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective b hb).toEquiv
  rw [card_eq_card_quotient_mul_card_subgroup b.ker, he, hc] at hd
  refine ⟨hq,?_⟩
  exact (hq.dvd_mul.mp hd).elim (fun h => h.trans hk) id

variable [Finite A] [Finite B] [Finite C]

lemma Channel.grow (h : Channel p f b j i r) (hp : p.Prime) (hc : Nat.card C = p)
    (hf : Seed f) (hb : Function.Surjective b)
    (hs : ∀ D : GroupClass.{u}, IsFittingClass D → tested D p A → tested D p G)
    {L : GroupClass.{u}} {σ : Set ℕ} {d : ℕ → GroupClass.{u}} (hl : LocallyDefinedBy L σ d)
    (hk : L b.ker) : L G := by
  obtain ⟨hπ,hr⟩ := hl.test.mp hk
  refine hl.test.mpr ⟨(no_new_prime hc hb (h.detect hp hc hb).1).trans hπ, ?_⟩
  intro q hq
  obtain ⟨hqp,_,hd⟩ := hl.1 q hq
  by_cases he : q = p
  · subst q
    have ha := h.recover hp hc hf hb hd (hr p hq)
    exact hd.inside (res_le p G) (Subgroup.Normal.isSubnormal inferInstance) (hs _ hd ha)
  · exact res_other hp hc hqp he hd (hr q hq)

/-- For each subnormal S, compare the two groups in every local Fitting
class separately. A proper intersection means S still surjects onto C. -/
lemma Channel.admissible (h : Channel p f b j i r) (hp : p.Prime) (hc : Nat.card C = p)
    (hf : Seed f) (hs : ∀ D : GroupClass.{u}, IsFittingClass D → tested D p A → tested D p G) :
    Admissible b.ker := by
  refine ⟨inferInstance,?_⟩
  intro S hsn
  by_cases ht : S ≤ b.ker
  · exact congrArg (fun T : Subgroup G => lFit (isoClass T)) (inf_eq_left.mpr ht)
  have sn := toSN hsn
  obtain ⟨k,hk⟩ := h.restrict sn
  have hb : Function.Surjective (b.comp S.subtype) := by
    obtain ⟨x,hx,hne⟩ := Set.not_subset.mp (show ¬(S : Set G) ⊆ b.ker from ht)
    exact ontoPrime (x := ⟨x,hx⟩) (hc.symm ▸ hp) hne
  have hs' : ∀ D : GroupClass.{u}, IsFittingClass D → tested D p A → tested D p S :=
    fun D hd ha => (hd.testFit hp).sn sn (hs D hd ha)
  apply single_eq
  rintro L hl ⟨σ,d,hdef⟩
  let e : (b.comp S.subtype).ker ≃* ↥(S ⊓ b.ker) :=
    ((b.comp S.subtype).ker.equivMapOfInjective _ S.subtype_injective).trans
      (MulEquiv.subgroupCongr (ker_inter b S))
  exact ⟨fun hm => hk.grow hp hc hf hb hs' hdef (hl.iso e.symm hm),
    fun hm => hl.iso e (hl.2.1 _ _ inferInstance hm)⟩

instance psiNormal : (psi G).Normal := by
  constructor
  intro x hx y
  exact mem_sInf.mpr fun T ht => (show Admissible T from ht).1.conj_mem x (mem_sInf.mp hx T ht) y

lemma of_bound (h : IsFittingClass F)
    (hsat : ∀ (G : Type u) [Group G] [Finite G], F ↥(psi G) → F G)
    {N : Subgroup G} (hn : Admissible N) (hf : F N) : F G :=
  hsat G (h.inside (sInf_le hn) (psiNormal.isSubnormal) hf)

end

/-! Two normal subgroups in the direct product -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

variable {A Y C : Type u} [Group A] [Group Y] [CommGroup C] {p : ℕ}
    {f : A →* C} {a : Y →* C} {j : a.ker →* (C → A)}

def first (a : Y →* C) (G : Type u) [Group G] : Y × G →* C := a.comp (MonoidHom.fst Y G)

def basePair (G : Type u) [Group G] (a : Y →* C) (j : a.ker →* (C → A)) :
    (first a G).ker →* ((C → A) × G) where
  toFun x := (j ⟨x.val.1,x.property⟩, x.val.2)
  map_one' := Prod.ext (map_one j) rfl
  map_mul' x y := Prod.ext (map_mul j ⟨x.val.1,x.property⟩ ⟨y.val.1,y.property⟩) rfl

lemma Bridge.pair (h : Bridge p f a j) (G : Type u) [Group G] :
    ∃ (i : A →* (C → A) × G) (r : (C → A) × G →* A),
    Channel p f (first a G) (basePair G a j) i r := by
  classical
  let hl := @factorLeft (C → A) G _ _
  have he : (basePair G a j).range = j.range.prod ⊤ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨⟨⟨y.val.1,y.property⟩,rfl⟩,mem_top _⟩
    · rintro ⟨⟨z,hz⟩,_⟩
      exact ⟨⟨(z,x.2),z.property⟩,Prod.ext hz rfl⟩
  have hn := h.normal
  refine ⟨_,_,?_,he.symm ▸ (prod_normal j.range (⊤ : Subgroup G)).isSubnormal,
    hl.comp (factorSingle (G := A) (1 : C)),?_⟩
  · intro x y heq
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg a.ker.subtype (h.inj (congrArg Prod.fst heq))
    · exact congrArg (fun u : (C → A) × G => u.2) heq
  · intro x hx hm
    exact h.signal x.1 hx hm

variable [Finite A] [Finite G] [Finite Y] [Finite C]

lemma Bridge.base (h : Bridge p f a j) (hd : IsFittingClass D) (ha : D A) : D a.ker :=
  hd.iso (MonoidHom.ofInjective h.inj).symm (hd.2.1 _ _ h.normal (hd.pi ha C))

lemma Bridge.test (h : Bridge p f a j) (hp : p.Prime) (hc : Nat.card C = p)
    (hd : IsFittingClass D) (ha : tested D p A) : tested D p Y :=
  hd.tested_up (b := a) hc (h.base (hd.testFit hp) ha)

omit [Finite C] in
lemma two_normals (h : IsFittingClass F) (g : G →* C) (ho : Function.Surjective a)
    (hstep : ∀ K : Subgroup (Y × G), K.Normal →
       K ⊓ (first a G).ker = a.ker.prod g.ker → F K) : F G := by
  let b := first a G
  let c := g.comp (MonoidHom.snd Y G)
  have h0 : F c.ker := hstep c.ker c.normal_ker (by
    ext x
    exact and_comm)
  have h1 : F (b / c).ker := hstep _ (b / c).normal_ker (by
    ext x
    change (b x / c x = 1 ∧ b x = 1) ↔ b x = 1 ∧ c x = 1
    rw [div_eq_one]; exact ⟨fun ⟨e,hx⟩ => ⟨hx,e.symm.trans hx⟩,fun ⟨e,hx⟩ => ⟨e.trans hx.symm,e⟩⟩)
  have ht : c.ker ⊔ (b / c).ker = ⊤ := by
    apply top_unique
    rintro ⟨y,x⟩ _
    obtain ⟨z,hz⟩ := ho (g x)
    have he : (y,x) = (y * z⁻¹, (1 : G)) * (z,x) := Prod.ext (inv_mul_cancel_right _ _).symm (one_mul _).symm
    rw [he]
    apply Subgroup.mul_mem
    · exact mem_sup_left (show (y * z⁻¹, (1 : G)) ∈ c.ker from map_one g)
    · exact mem_sup_right (show (z,x) ∈ (b / c).ker from div_eq_one.mpr hz)
  exact h.right (G := Y) (h.top (h.iso (MulEquiv.subgroupCongr ht)
    (h.2.2 _ _ _ c.normal_ker (b / c).normal_ker h0 h1)))

/-- Use the two conditions g(x) = 1 and g(x) = a(y) on pairs (y,x).
In either subgroup the kernel of the first-coordinate test is the same
product of kernels. It belongs to F and bounds ψ, so saturation applies. -/
lemma Bridge.glue (h : Bridge p f a j) (hp : p.Prime) (hc : Nat.card C = p)
    (hf : Seed f) (hF : IsFittingClass F)
    (hsat : ∀ (G : Type u) [Group G] [Finite G], F ↥(psi G) → F G)
    (ha : F A) {g : G →* C} (hg : F g.ker)
    (force : ∀ D : GroupClass.{u}, IsFittingClass D → tested D p A → tested D p G) : F G := by
  apply two_normals hF g h.onto
  intro K hn he
  obtain ⟨i,r,hc'⟩ := h.pair G
  obtain ⟨k,hk⟩ := hc'.restrict hn.isSubnormal
  have hstep : ∀ D : GroupClass.{u}, IsFittingClass D → tested D p A → tested D p K := by
    intro D hd ht
    have hl : IsFittingClass (tested D p) := hd.testFit hp
    exact hl.2.1 _ _ hn (hl.prod (h.test hp hc hd ht) (force _ hd ht))
  apply of_bound hF hsat (hk.admissible hp hc hf hstep)
  apply (hF.image _ K.subtype_injective).mp
  exact hF.iso (MulEquiv.subgroupCongr ((ker_inter (first a G) K).trans he).symm)
    (hF.prodSub (h.base hF ha) hg)

lemma liftCovered (hp : p.Prime) (hc : Nat.card C = p) (h : IsFittingClass F)
    (hsat : ∀ (G : Type u) [Group G] [Finite G], F ↥(psi G) → F G)
    {g : G →* C} (hg : F g.ker) (hu : Covered F C p (primeToElementSpan p G)) : F G := by
  obtain ⟨A,t,m,ha,⟨f,hf⟩,force⟩ := hu
  let _ := Fintype.ofFinite C
  exact (makeBridge hp hc hf.onto).glue hp hc hf h hsat ha hg force

end

/-! The minimal failure and conclusion -/

section

variable {F D : GroupClass.{u}} {G H X : Type u} [Group G] [Group H] [Group X]

variable [Finite G]

/-- The missing group is not assumed soluble. For a prime dividing the simple
quotient, the prime-power elements generate the group, and its p-residual
belongs to F. Thus the simple quotient is a p-group and has order p. -/
lemma quotientPrime {M : Subgroup G} [M.Normal] (hm : Last M) (h : IsFittingClass F)
    (hG : ¬ F G) (hs : primes G ⊆ classPrimes F)
    (ht : ∀ p ∈ classPrimes F, residualFit F p (residual p G)) :
    ∃ p ∈ classPrimes F, Nat.card (G ⧸ M) = p ∧ pElementSpan p G = ⊤ := by
  have hi := hm.simple
  obtain ⟨p,hp,hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp (Finite.one_lt_card (α := G ⧸ M)).ne'
  have : Fact p.Prime := ⟨hp⟩
  have hq : p ∈ classPrimes F := hs ⟨hp,hd.trans (card_quotient_dvd_card M)⟩
  have he : pElementSpan p G = ⊤ := by
    by_contra hn
    exact hp.dvd_iff_not_coprime.mp hd ((power_le hp M).mp (hm.2 _ inferInstance hn)).symm
  have hu : F (primeToElementSpan p G) := h.iso (MulEquiv.subgroupCongr (res_full he))
    (resFit_le h (ht p hq))
  have hn : primeToElementSpan p G ≠ ⊤ := fun e => hG (h.top (h.iso (MulEquiv.subgroupCongr e) hu))
  have hg := (away_le hp M).mp (hm.2 _ inferInstance hn)
  exact ⟨p,hq,hg.isSimpleGroup_iff_card_eq.mp hi,he⟩

open scoped IsMulCommutative in
lemma finalLift (h : IsFittingClass F)
    (hsol : ∀ (G : Type u) [Group G] [Finite G], F G → Group.IsSolvable G)
    (hsat : ∀ (G : Type u) [Group G] [Finite G], F ↥(psi G) → F G)
    {M : Subgroup G} [M.Normal] (hm : F M) {p : ℕ} (hq : p ∈ classPrimes F)
    (hc : Nat.card (G ⧸ M) = p) (hg : pElementSpan p G = ⊤)
    (ht : residualFit F p (residual p G)) : F G := by
  have hp := prime_class hq
  have : Fact p.Prime := ⟨hp⟩
  have hc' := (isCyclic_of_prime_card hc).isMulCommutative
  have hu := (resFit_fitting F p).iso (MulEquiv.subgroupCongr (res_full hg)) ht
  have hh := coveredOfFit h hsol hq hc hu
  have hk := h.iso (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' M).symm) hm
  exact liftCovered hp hc h hsat hk hh

lemma local_to_member (hne : HasMember F) (h : IsFittingClass F)
    (hsol : ∀ (G : Type u) [Group G] [Finite G], F G → Group.IsSolvable G)
    (hsat : ∀ (G : Type u) [Group G] [Finite G], F ↥(psi G) → F G)
    (hs : primes G ⊆ classPrimes F)
    (ht : ∀ p ∈ classPrimes F, residualFit F p (residual p G)) : F G := by
  induction hncard : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_contra hg
    have step (N : Subgroup G) (hN : N.Normal) (he : N ≠ ⊤) : F N := by
      apply ih _ (by rw [← hncard]; exact subCardLt he) ((primes_sub N).trans hs) _ rfl
      intro p hp
      exact (resFit_fitting F p).res_down (prime_class hp) hN (ht p hp)
    obtain ⟨M,hn,hm,hmax⟩ := h.last_of_failure hne hg step
    obtain ⟨p,hq,hc,he⟩ := quotientPrime hmax h hg hs ht
    exact hg (finalLift h hsol hsat hm hq hc he (ht p hq))

end

theorem saturated_is_local (F : GroupClass.{u})
    (hne : HasMember F) (hfit : IsFittingClass F)
    (hsol : ∀ (G : Type u) [Group G] [Finite G], F G → Group.IsSolvable G)
    (hsat : ∀ (G : Type u) [Group G] [Finite G], F ↥(psi G) → F G) :
    F = lFit F ∧ LocallyDefinedBy F (classPrimes F) (residualFit F) := by
  have hl : LocallyDefinedBy F (classPrimes F) (residualFit F) := by
    refine ⟨fun p hp => ⟨prime_class hp,resFit_member hne p,resFit_fitting F p⟩,?_⟩
    intro G _ _
    constructor
    · intro hg
      refine ⟨member_primes hg,?_⟩
      intro p hp
      exact (fitting_res (prime_class hp) (resFit_fitting F p) (resFit_member hne p)).mpr
        (resFit_self hg p)
    · rintro ⟨hs,ht⟩
      apply local_to_member hne hfit hsol hsat hs
      intro p hp
      exact (fitting_res (prime_class hp) (resFit_fitting F p) (resFit_member hne p)).mp (ht p hp)
  refine ⟨?_,hl⟩
  funext G g t
  exact propext ⟨fun h L _ _ hi => hi G h, fun h => h F hfit ⟨_,_,hl⟩ (fun _ _ _ => id)⟩

end Kourovka1430
