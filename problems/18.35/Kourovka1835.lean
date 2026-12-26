module
public import Mathlib
public import Model
public import Specialize
public import Denominators

@[expose] public section

noncomputable section

namespace Kourovka1835

universe u

def Metabelian (M : Type*) [Group M] : Prop :=
  ∀ a ∈ commutator M, ∀ b ∈ commutator M, Commute a b

def FreeMetabelianRankTwo (G : Type u) [Group G] : Prop :=
  Metabelian G ∧
    ∃ x y : G, Subgroup.closure ({x, y} : Set G) = ⊤ ∧
      ∀ (H : Type u) [Group H], Metabelian H → ∀ a b : H,
        ∃! f : G →* H, f x = a ∧ f y = b

abbrev Q := Multiplicative (Fin 3 → ℤ)
abbrev S := MonoidAlgebra ℤ Q
abbrev L := FractionRing S

def U (j : Fin 3) : Q :=
  Multiplicative.ofAdd (fun k => if k = j then 1 else 0)

def mon : Q →* S := MonoidAlgebra.of ℤ Q

def H (e : Fin 2) (n : ℕ) : S :=
  1 + ∏ i ∈ Finset.range n, (mon (U 0 * U 1 ^ (i + 1) * U 2 ^ e.val) - 1)

def D (e : Fin 2) (n : ℕ) : S :=
  ∏ k ∈ Finset.range n, H e (k + 1)

def A (e : Fin 2) : Set L :=
  {a | ∃ (n : ℕ) (p : S), algebraMap S L (D e n) * a = algebraMap S L p}

-- Use the full fraction fields in the ambient group, restricting the generators below.
abbrev Vectors := (Fin 3 → S) × (Fin 2 → L)

def act (q : Q) : MulAut (Multiplicative Vectors) where
  toFun v := Multiplicative.ofAdd (mon q • v.toAdd)
  invFun v := Multiplicative.ofAdd (mon (q⁻¹) • v.toAdd)
  left_inv v := by
    change mon (q⁻¹) • (mon q • v.toAdd) = v.toAdd
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  right_inv v := by
    change mon q • (mon (q⁻¹) • v.toAdd) = v.toAdd
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  map_mul' v w := by
    change mon q • (v.toAdd + w.toAdd) = mon q • v.toAdd + mon q • w.toAdd
    exact smul_add _ _ _

def action : Q →* MulAut (Multiplicative Vectors) where
  toFun := act
  map_one' := by
    apply MulEquiv.ext
    intro v
    change mon 1 • v.toAdd = v.toAdd
    rw [map_one, one_smul]
  map_mul' q r := by
    apply MulEquiv.ext
    intro v
    change mon (q * r) • v.toAdd = mon q • (mon r • v.toAdd)
    rw [map_mul, mul_smul]

abbrev Ambient := SemidirectProduct (Multiplicative Vectors) Q action

def z (j : Fin 3) : Ambient :=
  ⟨Multiplicative.ofAdd ((fun k => if k = j then 1 else 0), 0), U j⟩

def tau (e : Fin 2) (a : L) : Ambient :=
  ⟨Multiplicative.ofAdd (0, fun k => if k = e then a else 0), 1⟩

def generators : Set Ambient :=
  {g | (∃ j : Fin 3, g = z j) ∨ ∃ (e : Fin 2) (a : L), a ∈ A e ∧ g = tau e a}

def T : Subgroup Ambient := Subgroup.closure generators

def b (e : Fin 2) : T :=
  ⟨tau e 1, Subgroup.subset_closure
    (show tau e 1 ∈ generators from Or.inr ⟨e, 1, ⟨0, 1, by simp [D]⟩, rfl⟩)⟩

def IsCounterexample.{v} (M : Type) [Group M] (b₀ b₁ : M) : Prop :=
  Countable M ∧ Metabelian M ∧ ¬ Group.FG M ∧
  (∀ t : M, t ≠ 1 → ∀ x y : M, Commute x t → Commute y t → Commute x y) ∧
  b₀ ≠ 1 ∧ b₁ ≠ 1 ∧ b₀ ≠ b₁ ∧
  ∀ (G : Type v) [Group G], FreeMetabelianRankTwo G →
    (∀ t : M, t ≠ 1 → ∃ f : M →* G, Function.Surjective f ∧ f t ≠ 1) ∧
    (∀ f : M →* G, Function.Surjective f → f b₀ = 1 ∨ f b₁ = 1) ∧
    ¬ ∃ F : Set (M →* G), (∀ f ∈ F, Function.Surjective f) ∧
      ∀ s : Finset M, (∀ t ∈ s, t ≠ 1) → ∃ f ∈ F, ∀ t ∈ s, f t ≠ 1

open scoped commutatorElement

-- Apply the universal property in the prescribed universe, then work in
-- the same small affine group for all subsequent coordinate calculations.
theorem get_chart {G : Type u} [Group G] (h : FreeMetabelianRankTwo G) : Nonempty (Chart G) := by
  obtain ⟨hm,x,y,gen,hf⟩ := h
  obtain ⟨f,⟨hx,hy⟩,_⟩ := hf (ULift.{u} Aff) aff_lift_comm (ULift.up xx) (ULift.up yy)
  exact make_chart gen hm ((MulEquiv.ulift : ULift.{u} Aff ≃* Aff).toMonoidHom.comp f)
    (congrArg ULift.down hx) (congrArg ULift.down hy)

theorem U_decomp (q : Q) : U 0 ^ q.toAdd 0 * U 1 ^ q.toAdd 1 * U 2 ^ q.toAdd 2 = q := by
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i <;> simp [U]

theorem one_relation (s : Q →* P) (hs : Function.Surjective s) (i j : ℕ)
    (hi : s (U 0 * U 1 ^ i * U 2 ^ (0 : Fin 2).val) = 1)
    (hj : s (U 0 * U 1 ^ j * U 2 ^ (1 : Fin 2).val) = 1) : False := by
  change s (U 0 * U 1 ^ i * U 2 ^ (0:ℕ)) = 1 at hi
  change s (U 0 * U 1 ^ j * U 2 ^ (1:ℕ)) = 1 at hj
  simp only [pow_zero, mul_one, pow_one, map_mul, map_pow] at hi hj
  obtain ⟨a,b,ha,hb⟩ := collapse _ _ _ i j hi hj
  apply P_not_cyclic (s (U 1))
  intro p
  obtain ⟨q,rfl⟩ := hs p
  refine ⟨a * q.toAdd 0 + q.toAdd 1 + b * q.toAdd 2, ?_⟩
  conv => lhs; rw [← U_decomp q]
  simp only [map_mul, map_zpow, ha, hb, zpow_add, zpow_mul]

@[simp] theorem spec_mon (s : Q →* P) (q : Q) : spec s (mon q) = mP (s q) := spec_monomial s q

theorem spec_H (s : Q →* P) (e : Fin 2) (n : ℕ) : spec s (H e n) =
    1 + ∏ i ∈ Finset.range n, (mP (s (U 0 * U 1 ^ (i + 1) * U 2 ^ e.val)) - 1) := by
  simp only [H, map_add, map_one, map_prod, map_sub, spec_mon]

theorem aug_H (s : Q →* P) (e : Fin 2) (n : ℕ) : aug (spec s (H e (n+1))) = 1 := by
  rw [spec_H, map_add, map_one, map_prod, Finset.prod_range_succ]
  simp only [map_sub, map_one, aug_mP, sub_self, mul_zero, add_zero]

theorem H_ne (e : Fin 2) (n : ℕ) : H e (n+1) ≠ 0 := by
  intro h
  have he := aug_H axis e n
  simp [h] at he

theorem H_nonunit (e : Fin 2) (n : ℕ) (hn : 2 ≤ n) : ¬ IsUnit (H e n) := by
  intro h
  have hu := h.map (spec axis)
  rw [spec_H] at hu
  obtain ⟨i,hi⟩ := factor_unit (fun i => axis (U 0 * U 1 ^ (i+1) * U 2 ^ e.val)) n hn hu
  have he := congrArg (fun p : P => p.toAdd.1) hi
  simp [axis,U] at he

theorem D_succ (e : Fin 2) (n : ℕ) : D e (n+1) = D e n * H e (n+1) :=
  Finset.prod_range_succ _ _

theorem D_dvd (e : Fin 2) {n m : ℕ} (h : n ≤ m) : D e n ∣ D e m := by
  induction m, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ m _ ih => rw [D_succ]; exact dvd_mul_of_dvd_left ih _

theorem D_spec_ne (s : Q →* P) (e : Fin 2) (n : ℕ) : spec s (D e n) ≠ 0 := by
  have h : aug (spec s (D e n)) = 1 := by simp only [D, map_prod, aug_H, Finset.prod_const_one]
  intro he
  simp [he] at h

theorem D_ne (e : Fin 2) (n : ℕ) : D e n ≠ 0 := by
  intro h
  exact D_spec_ne axis e n (by rw [h, map_zero])

@[simp] theorem slice_U1 (e i : ℕ) : slice e i (U 1) = X := by simp [slice,U,X]
@[simp] theorem slice_U2 (e i : ℕ) : slice e i (U 2) = Y := by simp [slice,U,Y]

theorem slice_rel (e i : ℕ) : slice e i (U 0 * U 1 ^ (i+1) * U 2 ^ e) = 1 := by
  apply Multiplicative.toAdd.injective
  simp [slice,U]

theorem slice_H (e : Fin 2) (i n : ℕ) (h : i < n) : spec (slice e.val i) (H e n) = 1 := by
  rw [spec_H, Finset.prod_eq_zero (Finset.mem_range.mpr h) (by rw [slice_rel,map_one,sub_self]),
    add_zero]

-- The substitution for i makes every factor past i equal to one. Thus a
-- single multiplier, the image of D e i, clears all specialized denominators.
theorem slice_dvd (e : Fin 2) (i n : ℕ) :
    spec (slice e.val i) (D e n) ∣ spec (slice e.val i) (D e i) := by
  rcases le_total n i with h | h
  · exact map_dvd _ (D_dvd e h)
  · induction n, h using Nat.le_induction with
    | base => exact dvd_refl _
    | succ n hn ih => rw [D_succ, map_mul, slice_H e i (n+1) (by omega), mul_one]; exact ih

-- The union of the increasing denominator levels is an S-submodule.
def added (e : Fin 2) : Submodule S L where
  carrier := A e
  zero_mem' := ⟨0, (level (D e 0)).zero_mem⟩
  add_mem' := by
    rintro a b ⟨n,ha⟩ ⟨m,hb⟩
    exact ⟨max n m, (level _).add_mem (level_le (D_dvd e (le_max_left n m)) ha)
      (level_le (D_dvd e (le_max_right n m)) hb)⟩
  smul_mem' := by
    rintro c a ⟨n,ha⟩
    exact ⟨n,(level (D e n)).smul_mem c ha⟩

theorem recip_D (e : Fin 2) (n : ℕ) : recip (D e n) ∈ added e :=
  ⟨n,recip_mem (D_ne e n)⟩

theorem choose_slice (e : Fin 2) {a : L} (ha : a ∈ added e) (hna : a ≠ 0) :
    ∃ i, fracVal (spec (slice e.val i)) (spec (slice e.val i) (D e i)) a ≠ 0 := by
  obtain ⟨n,p,hp⟩ := ha
  have hp' : p ≠ 0 := by
    intro h
    have hD : algebraMap S L (D e n) ≠ 0 := fun he =>
      D_ne e n (IsFractionRing.injective S L (he.trans (map_zero _).symm))
    exact mul_ne_zero hD hna (hp.trans (by rw [h,map_zero]))
  obtain ⟨i,hi,_⟩ := pick_slice e.val p hp'
  exact ⟨i,fracVal_ne hp (D_spec_ne _ _ _) (slice_dvd e i n) (D_spec_ne _ _ _) hi⟩

-- Coordinates on the source and the two kinds of generators.
def base : T →* Q := SemidirectProduct.rightHom.comp T.subtype
def tv (t : T) : Vectors := t.val.left.toAdd
def poly (t : T) (j : Fin 3) : S := (tv t).1 j
def extra (t : T) (e : Fin 2) : L := (tv t).2 e

def Zt (j : Fin 3) : T := ⟨z j, Subgroup.subset_closure (show z j ∈ generators from Or.inl ⟨j,rfl⟩)⟩

theorem T_ext {g h : T} (hv : tv g = tv h) (hb : base g = base h) : g = h :=
  Subtype.ext (SemidirectProduct.ext (congrArg Multiplicative.ofAdd hv) hb)

@[simp] theorem tv_one : tv 1 = 0 := rfl
@[simp] theorem tv_mul (g h : T) : tv (g*h) = tv g + mon (base g) • tv h := rfl
@[simp] theorem poly_mul (g h : T) (j : Fin 3) :
    poly (g*h) j = poly g j + mon (base g) * poly h j := rfl
@[simp] theorem extra_mul (g h : T) (e : Fin 2) :
    extra (g*h) e = extra g e + mon (base g) • extra h e := rfl
@[simp] theorem extra_inv (g : T) (e : Fin 2) :
    extra (g⁻¹) e = mon ((base g)⁻¹) • (-extra g e) := rfl
@[simp] theorem poly_one (j : Fin 3) : poly 1 j = 0 := rfl
@[simp] theorem extra_one (e : Fin 2) : extra 1 e = 0 := rfl
@[simp] theorem base_Zt (j : Fin 3) : base (Zt j) = U j := rfl
@[simp] theorem poly_Zt (i j : Fin 3) : poly (Zt i) j = if j = i then 1 else 0 := rfl
@[simp] theorem extra_Zt (j : Fin 3) (e : Fin 2) : extra (Zt j) e = 0 := rfl

theorem onto_base : Function.Surjective base := by
  intro q
  refine ⟨Zt 0 ^ q.toAdd 0 * Zt 1 ^ q.toAdd 1 * Zt 2 ^ q.toAdd 2, ?_⟩
  simp [U_decomp]

def put (e : Fin 2) : Multiplicative (added e) →* T where
  toFun a := ⟨tau e a.toAdd.val, Subgroup.subset_closure (show tau e a.toAdd.val ∈ generators
    from Or.inr ⟨e,_,a.toAdd.property,rfl⟩)⟩
  map_one' := by
    refine T_ext ?_ rfl
    show ((0 : Fin 3 → S), fun k => if k = e then (0:L) else 0) = 0
    simp; rfl
  map_mul' a b := by
    apply T_ext
    · rw [tv_mul]
      change ((0 : Fin 3 → S), fun k => if k = e then a.toAdd.val + b.toAdd.val else 0) =
        (0, fun k => if k = e then a.toAdd.val else 0) +
        mon 1 • ((0 : Fin 3 → S), fun k => if k = e then b.toAdd.val else 0)
      rw [map_one, one_smul]
      apply Prod.ext (zero_add _).symm
      funext i
      by_cases h : i = e <;> simp [h]
    · exact (one_mul _).symm

def insertA (e : Fin 2) (a : added e) := put e (Multiplicative.ofAdd a)

@[simp] theorem base_insert (e : Fin 2) (a : added e) : base (insertA e a) = 1 := rfl
@[simp] theorem poly_insert (e : Fin 2) (a : added e) (j : Fin 3) : poly (insertA e a) j = 0 := rfl
@[simp] theorem extra_insert (e : Fin 2) (a : added e) (k : Fin 2) :
    extra (insertA e a) k = if k = e then a.val else 0 := rfl

theorem insert_conj (t : T) (e : Fin 2) (a : added e) :
    t * insertA e a * t⁻¹ = insertA e (mon (base t) • a) := by
  have hv : tv (insertA e (mon (base t) • a)) = mon (base t) • tv (insertA e a) := by
    apply Prod.ext
    · change (0 : Fin 3 → S) = mon (base t) • (0 : Fin 3 → S)
      rw [smul_zero]
    · funext k
      change extra (insertA e (mon (base t) • a)) k = mon (base t) • extra (insertA e a) k
      by_cases h : k = e <;> simp [h]
  rw [mul_inv_eq_iff_eq_mul]
  apply T_ext <;> simp [hv,add_comm]

theorem extra_mem (t : T) (e : Fin 2) : extra t e ∈ added e := by
  change (t.val.left.toAdd).2 e ∈ added e
  have ht : t.val ∈ Subgroup.closure generators := t.property
  generalize t.val = g at ht ⊢
  induction ht using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨j,rfl⟩ | ⟨k,a,ha,rfl⟩
    · exact (added e).zero_mem
    · change (if e = k then a else 0) ∈ added e
      split
      · subst k; exact ha
      · exact (added e).zero_mem
  | one => exact (added e).zero_mem
  | mul g h _ _ hg hh => exact (added e).add_mem hg ((added e).smul_mem (mon g.right) hh)
  | inv g _ hg => exact (added e).smul_mem (mon (g.right⁻¹)) ((added e).neg_mem hg)

theorem T_countable : Countable T := by
  have : Countable Q := .of_equiv (Fin 3 → ℤ) Multiplicative.ofAdd
  have : Countable L := fractions_countable S
  have : Countable (Multiplicative Vectors) := .of_equiv Vectors Multiplicative.ofAdd
  have : Countable Ambient := .of_equiv _ SemidirectProduct.equivProd.symm
  infer_instance

theorem kernel_comm {g h : T} (hg : base g = 1) (hh : base h = 1) : Commute g h := by
  show g*h = h*g
  apply T_ext <;> simp [hg,hh,add_comm]

theorem T_met : Metabelian T := fun _ hg _ hh =>
  kernel_comm (derived_killed base hg) (derived_killed base hh)

theorem kernel_double {t : T} (ht : base t = 1) (g : T) : Commute t ⁅t,g⁆ :=
  kernel_comm ht (by simp [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm])

theorem no_fixed {q : Q} (hq : q ≠ 1) {v : Vectors} (hv : mon q • v = v) : v = 0 := by
  have hm : mon q - 1 ≠ 0 := sub_ne_zero.mpr fun he =>
    hq (MonoidAlgebra.of_injective (R := ℤ) (he.trans (map_one mon).symm))
  have hz : (mon q - 1) • v = 0 := by rw [sub_smul, one_smul, hv, sub_self]
  apply (smul_eq_zero.mp hz).resolve_left hm

theorem kernel_self {g t : T} (ht : base t = 1) (he : t ≠ 1) (hg : Commute g t) : base g = 1 := by
  by_contra hn
  have hv := congrArg tv hg.eq
  rw [tv_mul, tv_mul, ht, map_one, one_smul, add_comm (tv t)] at hv
  exact he (T_ext (no_fixed hn (add_left_cancel hv)) (ht.trans (map_one _).symm))

-- A nonidentity translation has only translations in its centralizer.
-- Otherwise the commutator of two centralizing elements is a translation
-- centralizing t, and must itself be trivial.
theorem T_ca (t : T) (ht : t ≠ 1) (x y : T) (hx : Commute x t) (hy : Commute y t) : Commute x y := by
  by_cases hk : base t = 1
  · exact kernel_comm (kernel_self hk ht hx) (kernel_self hk ht hy)
  rw [← commutatorElement_eq_one_iff_commute]
  by_contra he
  have hc : Commute ⁅x,y⁆ t := ((hx.mul_left hy).mul_left hx.inv_left).mul_left hy.inv_left
  have hb : base ⁅x,y⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact hk (kernel_self hb he hc.symm)

theorem b_ne (e : Fin 2) : b e ≠ 1 := by
  intro h
  have he := congrArg (fun t => extra t e) h
  change (if e = e then (1:L) else 0) = 0 at he
  simp at he

theorem b_distinct : b 0 ≠ b 1 := by
  intro h
  have he := congrArg (fun t => extra t 0) h
  exact one_ne_zero (α := L) he

-- Finitely many generators have a common denominator bound, preserved
-- by products and inverses. The next reciprocal contradicts that bound.
open Filter in
theorem T_not_fg : ¬ Group.FG T := by
  intro h
  obtain ⟨s,hs,hfin⟩ := Group.fg_iff.mp h
  have hev : ∀ᶠ n in atTop, ∀ t ∈ s, extra t 0 ∈ level (D 0 n) := by
    refine (eventually_all_finite hfin).mpr fun t _ => ?_
    obtain ⟨m,hm⟩ := extra_mem t 0
    exact (eventually_ge_atTop m).mono fun n hn => level_le (D_dvd 0 hn) hm
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop 1).and hev).exists
  have hall (t : T) : extra t 0 ∈ level (D 0 n) := by
    have ht : t ∈ Subgroup.closure s := by rw [hs]; exact Subgroup.mem_top _
    induction ht using Subgroup.closure_induction with
    | mem g hg' => exact hg g hg'
    | one => exact (level _).zero_mem
    | mul g f _ _ h₁ h₂ => exact (level _).add_mem h₁ ((level _).smul_mem (mon (base g)) h₂)
    | inv g _ h₁ => rw [extra_inv]; exact (level (D 0 n)).smul_mem (mon ((base g)⁻¹)) ((level (D 0 n)).neg_mem h₁)
  have he := hall (insertA 0 ⟨_,recip_D 0 (n+1)⟩)
  rw [extra_insert, ite_eq_left rfl] at he
  change recip (D 0 (n+1)) ∈ level (D 0 n) at he
  rw [D_succ] at he
  exact H_nonunit _ _ (by omega : 2 ≤ n+1) (recip_unit (D_ne 0 n) (H_ne 0 n) he)

-- Any epimorphism has an induced surjection between the exponent groups.
theorem factor_projection {G : Type*} [Group G] (h : Chart G) (f : T →* G)
    (hf : Function.Surjective f) :
    ∃ s : Q →* P, Function.Surjective s ∧ ∀ t, pr (h.ρ (f t)) = s (base t) := by
  obtain ⟨s,hs⟩ := descend base (pr.comp (h.ρ.comp f)) onto_base
    (fun b hb => h.killed_pr f hf b (kernel_double hb))
  refine ⟨s, ?_, hs⟩
  intro p
  obtain ⟨b,hb⟩ := h.onto_pr f hf p
  exact ⟨base b, (hs b).symm.trans hb⟩

theorem insert_add (e : Fin 2) (a b : added e) :
    insertA e (a+b) = insertA e a * insertA e b :=
  map_mul (put e) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

theorem insert_zsmul (e : Fin 2) (n : ℤ) (a : added e) :
    insertA e (n • a) = insertA e a ^ n :=
  map_zpow (put e) (Multiplicative.ofAdd a) n

theorem insert_map (F : T →* Aff) (s : Q →* P) (hs : ∀ t, pr (F t) = s (base t))
    (e : Fin 2) (a : added e) (r : S) :
    F (insertA e (r • a)) = tr (spec s r * vec (F (insertA e a))) := by
  induction r using MonoidAlgebra.induction_on with
  | of q =>
    obtain ⟨t,rfl⟩ := onto_base q
    change F (insertA e (mon (base t) • a)) = tr (spec s (mon (base t)) * _)
    have ha : pr (F (insertA e a)) = 1 := by rw [hs, base_insert, map_one]
    rw [← insert_conj, map_mul, map_inv, map_mul, spec_mon, ← hs, ← tr_conj, ← eq_tr ha]
  | add r u hr hu =>
    rw [add_smul, insert_add, map_mul, hr, hu, map_add, add_mul, tr_add]
  | smul n r hr =>
    rw [smul_assoc, insert_zsmul, map_zpow, hr, map_zsmul, smul_mul_assoc, tr_zsmul]

def tailA (e : Fin 2) (n : ℕ) : added e := ⟨_,recip_D e n⟩

theorem tail_zero (e : Fin 2) : insertA e (tailA e 0) = b e := by
  have he : (tailA e 0).val = 1 := by simp [tailA, recip, D]
  apply Subtype.ext
  change tau e (tailA e 0).val = tau e 1
  rw [he]

theorem tail_step (e : Fin 2) (n : ℕ) : tailA e n = H e (n+1) • tailA e (n+1) := by
  apply Subtype.ext
  change recip (D e n) = H e (n+1) • recip (D e (n+1))
  rw [D_succ,recip_mul (H_ne e n)]

-- The coordinates of the images of the successive reciprocals generate
-- an ascending chain of principal ideals. If the initial coordinate is nonzero,
-- stabilization forces a unit factor, hence one of the exponent relations.
theorem survival (F : T →* Aff) (s : Q →* P) (hs : ∀ t, pr (F t) = s (base t))
    (e : Fin 2) (he : F (b e) ≠ 1) : ∃ i : ℕ, s (U 0 * U 1 ^ i * U 2 ^ e.val) = 1 := by
  let v (n : ℕ) := vec (F (insertA e (tailA e n)))
  have hv : v 0 ≠ 0 := by
    intro hz
    apply he
    rw [← tail_zero]
    exact aff_ext hz (by simp [hs])
  have step (n : ℕ) : v n = spec s (H e (n+1)) * v (n+1) := by
    unfold v
    rw [tail_step e n, insert_map F s hs, vec_tr]
  obtain ⟨n,hn,hu⟩ := chain_unit v (fun n => spec s (H e (n+1))) hv step
  rw [spec_H] at hu
  obtain ⟨i,hi⟩ := factor_unit (fun i => s (U 0 * U 1 ^ (i+1) * U 2 ^ e.val))
    (n+1) (by omega) hu
  exact ⟨i+1,hi⟩

theorem obstruction {G : Type*} [Group G] (h : Chart G) (f : T →* G)
    (hf : Function.Surjective f) : f (b 0) = 1 ∨ f (b 1) = 1 := by
  obtain ⟨s,hs,hf'⟩ := factor_projection h f hf
  by_contra! hn
  obtain ⟨i,hi⟩ := survival (h.ρ.comp f) s hf' 0 (fun he =>
    hn.1 (h.inj (he.trans (map_one _).symm)))
  obtain ⟨j,hj⟩ := survival (h.ρ.comp f) s hf' 1 (fun he =>
    hn.2 (h.inj (he.trans (map_one _).symm)))
  exact one_relation s hs i j hi hj

section

-- Moving from the ambient formulas back to homomorphisms into G.
theorem T_generated (M : Subgroup T) (hz : ∀ j, Zt j ∈ M)
    (ha : ∀ e a, insertA e a ∈ M) (t : T) : t ∈ M := by
  have ht : T ≤ M.map T.subtype := by
    change Subgroup.closure generators ≤ M.map T.subtype
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with ⟨j,rfl⟩ | ⟨e,a,he,rfl⟩
    · exact ⟨Zt j,hz _,rfl⟩
    · exact ⟨insertA e ⟨a,he⟩,ha _ _,rfl⟩
  obtain ⟨b,hb,he⟩ := ht t.property
  exact (show b = t from Subtype.ext he) ▸ hb

-- Additional translation coordinate, measured in multiples of C. It is
-- either identically zero or supplied by one entire denominator module.
structure Contribution (s : Q →* P) where
  val : T → R
  one : val 1 = 0
  mul : ∀ t u, val (t*u) = val t + mP (s (base t)) * val u
  free : ∀ j, val (Zt j) = 0

def blank (s : Q →* P) : Contribution s where
  val _ := 0
  one := rfl
  mul _ _ := by simp
  free _ := rfl

theorem extra_rep (e : Fin 2) (i : ℕ) (t : T) :
    Rep (spec (slice e.val i)) (spec (slice e.val i) (D e i)) (extra t e)
      (fracVal (spec (slice e.val i)) (spec (slice e.val i) (D e i)) (extra t e)) := by
  obtain ⟨n,hn⟩ := extra_mem t e
  exact fracVal_rep hn (D_spec_ne _ e n) (slice_dvd e i n)

def loaded (e : Fin 2) (i : ℕ) : Contribution (slice e.val i) where
  val t := fracVal (spec (slice e.val i)) (spec (slice e.val i) (D e i)) (extra t e)
  one := fracVal_zero _ _
  mul t u := by
    have h := ((extra_rep e i t).add ((extra_rep e i u).smul (mon (base t)))).value
    rw [spec_mon] at h
    exact h
  free _ := fracVal_zero _ _

def send (s : Q →* P) (w : Aff) (j : Fin 3) (d : Contribution s) : T →* Aff where
  toFun t := ⟨Multiplicative.ofAdd (spec s (poly t 0) * vec w + spec s (poly t j) + d.val t * C),
    s (base t)⟩
  map_one' := by
    apply aff_ext
    · change spec s (poly 1 0) * vec w + spec s (poly 1 j) + d.val 1 * C = 0
      simp [d.one]
    · exact (congrArg s (map_one base)).trans (map_one s)
  map_mul' t u := by
    apply aff_ext
    · rw [vec_mul]
      change spec s (poly (t*u) 0) * vec w + spec s (poly (t*u) j) + d.val (t*u) * C =
        (spec s (poly t 0) * vec w + spec s (poly t j) + d.val t * C) +
        mP (s (base t)) * (spec s (poly u 0) * vec w + spec s (poly u j) + d.val u * C)
      simp only [poly_mul, d.mul, map_add, map_mul, spec_mon]
      ring
    · rw [map_mul]
      change s (base (t*u)) = s (base t) * s (base u)
      rw [map_mul,map_mul]

@[simp] theorem vec_send (s : Q →* P) (w : Aff) (j : Fin 3) (d : Contribution s) (t : T) :
    vec (send s w j d t) = spec s (poly t 0) * vec w + spec s (poly t j) + d.val t * C := rfl

@[simp] theorem pr_send (s : Q →* P) (w : Aff) (j : Fin 3) (d : Contribution s) (t : T) :
    pr (send s w j d t) = s (base t) := rfl

variable {G : Type*} [Group G]

-- Send Zt 0 to w and the other generators Zt j, Zt k to xx, yy. The latter
-- two guarantee surjectivity. Record the constraints on an element killed
-- by every surjection, for every permissible choice of w and contribution.
theorem test_map (h : Chart G) (t : T) (ht : ∀ f : T →* G, Function.Surjective f → f t = 1)
    (s : Q →* P) (w : Aff) (hw : w ∈ h.ρ.range) (hp : pr w = s (U 0))
    (j k : Fin 3) (hj : j ≠ 0) (hk : k ≠ 0) (hne : j ≠ k)
    (hx : s (U j) = X) (hy : s (U k) = Y) (d : Contribution s) :
    s (base t) = 1 ∧ spec s (poly t 0) * vec w + spec s (poly t j) + d.val t * C = 0 := by
  let F := send s w j d
  have h0 : F (Zt 0) = w := by apply aff_ext <;> simp [F,d.free,hj,hp]
  have h1 : F (Zt j) = xx := by apply aff_ext <;> simp [F,d.free,hj.symm,hx]
  have h2 : F (Zt k) = yy := by apply aff_ext <;> simp [F,d.free,hk.symm,hne,hy]
  have hall (u : T) : F u ∈ h.ρ.range := by
    apply T_generated (h.ρ.range.comap F) _ _ u
    · intro l
      change F (Zt l) ∈ h.ρ.range
      rcases (show l = 0 ∨ l = j ∨ l = k by omega) with rfl | rfl | rfl
      · exact h0.symm ▸ hw
      · rw [h1]; exact h.x_mem
      · rw [h2]; exact h.y_mem
    · intro e a
      change F (insertA e a) ∈ h.ρ.range
      have he : F (insertA e a) = tr (d.val (insertA e a) * C) := by
        apply aff_ext <;> simp [F]
      rw [he]; exact h.trans_mem _
  obtain ⟨f,hf,he⟩ := h.pull F hall ⟨_,h1⟩ ⟨_,h2⟩
  have hz : F t = 1 := by rw [← he, ht f hf, map_one]
  exact ⟨(congrArg pr hz).trans (map_one _), congrArg vec hz⟩

-- Changing w to tr C * w leaves the substitution unchanged and isolates
-- the coefficient of the first generator.
theorem test_slice (h : Chart G) (t : T) (ht : ∀ f : T →* G, Function.Surjective f → f t = 1)
    (e i : ℕ) (d : Contribution (slice e i)) :
    slice e i (base t) = 1 ∧ spec (slice e i) (poly t 0) = 0 ∧
      spec (slice e i) (poly t 1) + d.val t * C = 0 := by
  obtain ⟨w,hw,hp⟩ := gen_P _ h.x_mem h.y_mem (slice e i (U 0))
  have aux (v : Aff) (hv : v ∈ h.ρ.range) (hv' : pr v = slice e i (U 0)) :=
    test_map h t ht _ v hv hv' 1 2 (by decide) (by decide) (by decide)
      (slice_U1 e i) (slice_U2 e i) d
  obtain ⟨h1,h2⟩ := aux w hw hp
  have hc : tr C ∈ h.ρ.range := by simpa using h.trans_mem 1
  have h3 := (aux (tr C * w) (h.ρ.range.mul_mem hc hw) (by simp [hp])).2
  simp only [vec_mul, vec_tr, pr_tr, map_one, one_mul] at h3
  have h0 : spec (slice e i) (poly t 0) = 0 := by
    apply Or.resolve_right _ C_ne
    apply mul_eq_zero.mp
    linear_combination h3 - h2
  rw [h0,zero_mul,zero_add] at h2
  exact ⟨h1,h0,h2⟩

-- First test the exponent and polynomial coordinates, interchanging X and Y
-- to test the last polynomial. Then activate each extra module separately.
theorem separation (h : Chart G) (t : T) (ht : t ≠ 1) :
    ∃ f : T →* G, Function.Surjective f ∧ f t ≠ 1 := by
  by_contra! hall
  apply ht
  have tests (i : ℕ) := test_slice h t hall 0 i (blank _)
  have hb : base t = 1 := slice_collide 0 0 1 (by decide) _ _
    ((tests 0).1.trans (map_one _).symm) ((tests 1).1.trans (map_one _).symm)
  have hp0 : poly t 0 = 0 := by
    by_contra hn
    obtain ⟨i,hi,_⟩ := pick_slice 0 _ hn
    exact hi (tests i).2.1
  have hp1 : poly t 1 = 0 := by
    by_contra hn
    obtain ⟨i,hi,_⟩ := pick_slice 0 _ hn
    exact hi (by simpa [blank] using (tests i).2.2)
  have hp2 : poly t 2 = 0 := by
    by_contra hn
    obtain ⟨i,_,hi⟩ := pick_slice 0 _ hn
    let s := flipP.comp (slice 0 i)
    obtain ⟨w,hw,hp⟩ := gen_P _ h.x_mem h.y_mem (s (U 0))
    have hx : s (U 2) = X := by unfold s; rw [MonoidHom.comp_apply, slice_U2]; rfl
    have hy : s (U 1) = Y := by unfold s; rw [MonoidHom.comp_apply, slice_U1]; rfl
    have he := (test_map h t hall s w hw hp 2 1 (by decide) (by decide) (by decide) hx hy (blank _)).2
    exact hi (by simpa [hp0,blank,s] using he)
  have ha (e : Fin 2) : extra t e = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := choose_slice e (extra_mem t e) hn
    have he := (test_slice h t hall e.val i (loaded e i)).2.2
    rw [hp1,map_zero,zero_add] at he
    exact mul_ne_zero hi C_ne he
  refine T_ext ?_ (hb.trans (map_one _).symm)
  apply Prod.ext
  · funext j
    fin_cases j
    · exact hp0
    · exact hp1
    · exact hp2
  · exact funext ha

end

theorem counterexample :
    ∃ (M : Type) (g : Group M) (b₀ b₁ : M), @IsCounterexample.{u} M g b₀ b₁ := by
  refine ⟨T, inferInstance, b 0, b 1, ?_⟩
  refine ⟨T_countable, T_met, T_not_fg, T_ca, b_ne 0, b_ne 1, b_distinct, ?_⟩
  intro G _ hG
  obtain ⟨h⟩ := get_chart hG
  refine ⟨separation h, obstruction h, ?_⟩
  classical
  rintro ⟨F, hF, hd⟩
  have hn : ∀ t ∈ ({b 0, b 1} : Finset T), t ≠ 1 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact b_ne _
  obtain ⟨f,hf,hs⟩ := hd _ hn
  rcases obstruction h f (hF f hf) with he | he
  · exact hs (b 0) (by simp) he
  · exact hs (b 1) (by simp) he

end Kourovka1835

end
