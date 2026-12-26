module
public import Mathlib
public import Alternating

@[expose] public section

namespace Kourovka647

noncomputable section

universe u

def a : FreeGroup Bool := FreeGroup.of true
def b : FreeGroup Bool := FreeGroup.of false

def value {G : Type u} [Group G] (w : FreeGroup Bool) (x y : G) : G :=
  FreeGroup.lift (fun i : Bool => if i then x else y) w

def verbal (G : Type u) [Group G] (w : FreeGroup Bool) : Subgroup G :=
  Subgroup.closure {z : G | ∃ x y : G, value w x y = z}

def stComm (invFirst : Bool) (x y : FreeGroup Bool) : FreeGroup Bool :=
  if invFirst then x⁻¹ * y⁻¹ * x * y else x * y * x⁻¹ * y⁻¹

def stBlock (c t : FreeGroup Bool) (m : ℕ) : FreeGroup Bool :=
  (c * t ^ (m + 1)) * (c * t ^ (m + 2)) * (c * t ^ (m + 3)) *
  (c⁻¹ * t ^ (m + 4)) * (c * t ^ (m + 5)) * (c * t ^ (m + 6)) *
  (c⁻¹ * t ^ (m + 7)) * (c⁻¹ * t ^ (m + 8)) * (c⁻¹ * t ^ (m + 9)) *
  (c⁻¹ * t ^ (m + 10))

def stWord (c t : FreeGroup Bool) (n k : ℕ) : FreeGroup Bool :=
  (c * t ^ n) * ((List.range k).map (fun j => stBlock c t (n + 10 * j))).prod

def storozhevInclusion : Prop :=
  ∃ (d n k : ℕ) (invFirst : Bool),
    let c := stComm invFirst a b
    let v₀ := (a ^ d * b ^ d) ^ d * a ^ d
    let v₁ := stComm invFirst (v₀ ^ d) (a ^ d)
    let v₂ := stComm invFirst (v₁ ^ d) (a ^ d)
    let v₃ := stComm invFirst (v₂ ^ d) (a ^ d)
    let U₁ := verbal (FreeGroup ℕ) (stWord c v₂ n k)
    let U₂ := verbal (FreeGroup ℕ) (stWord c v₃ n k)
    U₁ ⊓ U₂ ≤ ⁅(⊤ : Subgroup (FreeGroup ℕ)), U₁ ⊔ U₂⁆

def third : Subgroup (FreeGroup Bool) :=
  ⁅(⊤ : Subgroup (FreeGroup Bool)), commutator (FreeGroup Bool)⁆

def goodPair (w₁ w₂ : FreeGroup Bool) : Prop :=
  let c := a * b * a⁻¹ * b⁻¹
  c⁻¹ * w₁ ∈ third ∧ c⁻¹ * w₂ ∈ third ∧
  verbal (FreeGroup Bool) w₁ ⊓ verbal (FreeGroup Bool) w₂ ≤ third

def realizes {G : Type u} (changed : Group G) [original : Group G]
    (w₁ w₂ : FreeGroup Bool) : Prop :=
  let v := a * b * w₁⁻¹
  ∃ p : FreeGroup Bool →* G,
    let A := p a
    let B := p b
    let z := value w₁ A B
    Function.Surjective p ∧
    p.ker = verbal (FreeGroup Bool) w₂ ⊔ (verbal (FreeGroup Bool) w₁ ⊓ third) ∧
    Subgroup.closure ({A, B} : Set G) = ⊤ ∧
    z ∈ Subgroup.center G ∧ orderOf z = 0 ∧
    changed.one = (1 : G) ∧
    (∀ x : G, changed.inv x = x⁻¹) ∧
    (∀ (x : G) (m : ℤ), changed.zpow m x = x ^ m) ∧
    (∀ x y : G, changed.mul x y = value v x y) ∧
    (∀ x y : G, @value G changed v x y = x * y) ∧
    (∀ x y : G, value w₂ x y = 1) ∧
    @value G changed w₂ A B = z ^ (-2 : ℤ) ∧
    @value G changed w₂ A B ≠ changed.one ∧
    ∃ q : G →* Multiplicative (ℤ × ℤ),
      Multiplicative.toAdd (q A) = (1, 0) ∧
      Multiplicative.toAdd (q B) = (0, 1) ∧
      ∀ x y : G,
        let X := Multiplicative.toAdd (q x)
        let Y := Multiplicative.toAdd (q y)
        let D := X.1 * Y.2 - X.2 * Y.1
        value w₁ x y = z ^ D ∧
        @value G changed w₁ x y = z ^ (-D) ∧
        @value G changed w₂ x y = z ^ (-2 * D)

open scoped commutatorElement

abbrev F := FreeGroup Bool

section Evaluation

variable {G H : Type*} [Group G] [Group H]

def ev (x y : G) : F →* G := FreeGroup.lift (fun i : Bool => if i then x else y)

@[simp] theorem ev_a (x y : G) : ev x y a = x := by simp [ev, a]
@[simp] theorem ev_b (x y : G) : ev x y b = y := by simp [ev, b]

theorem ev_unique (p : F →* G) : ev (p a) (p b) = p := by
  apply FreeGroup.ext_hom
  intro i
  cases i
  · exact ev_b _ _
  · exact ev_a _ _

theorem comp_ev (p : G →* H) (x y : G) : p.comp (ev x y) = ev (p x) (p y) := by
  rw [← ev_unique (p.comp (ev x y))]
  simp

theorem map_ev (p : G →* H) (x y : G) (w : F) : p (ev x y w) = ev (p x) (p y) w :=
  DFunLike.congr_fun (comp_ev p x y) w

theorem ev_mem (x y : G) (w : F) : ev x y w ∈ verbal G w :=
  Subgroup.subset_closure ⟨x, y, rfl⟩

theorem word_mem (w : F) : w ∈ verbal F w := by
  have h := ev_mem a b w
  have he : ev a b = MonoidHom.id F := ev_unique (MonoidHom.id F)
  rw [he] at h
  exact h

theorem map_verbal (p : G →* H) (w : F) : verbal G w ≤ (verbal H w).comap p := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x, y, rfl⟩
  change p (ev x y w) ∈ verbal H w
  rw [map_ev]
  exact ev_mem _ _ _

instance verbal_normal (w : F) : (verbal G w).Normal where
  conj_mem _ hx g := map_verbal (MulAut.conj g).toMonoidHom w hx

instance third_normal : third.Normal := by unfold third; infer_instance

theorem comm_mem (x y : G) : ⁅x, y⁆ ∈ commutator G :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

theorem map_derived (p : G →* H) : commutator G ≤ (commutator H).comap p := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  change p ⁅x, y⁆ ∈ commutator H
  rw [map_commutatorElement]
  exact comm_mem _ _

theorem map_third (p : F →* F) : third ≤ third.comap p := by
  apply Subgroup.commutator_le.mpr
  intro x _ y hy
  change p ⁅x, y⁆ ∈ third
  rw [map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (map_derived p hy)

theorem in_derived {w : F} (h : ⁅a, b⁆⁻¹ * w ∈ third) : w ∈ commutator F := by
  have h' : third ≤ commutator F := Subgroup.commutator_le_right _ _
  exact ((commutator F).mul_mem_cancel_left ((commutator F).inv_mem (comm_mem a b))).mp (h' h)

theorem verbal_derived {w : F} (h : ⁅a, b⁆⁻¹ * w ∈ third) : verbal G w ≤ commutator G := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x, y, rfl⟩
  exact map_derived (ev x y) (in_derived h)

theorem eq_of_third (p : F →* G) (hp : third ≤ p.ker) {s t : F}
    (h : s⁻¹ * t ∈ third) : p s = p t := by
  have hh := MonoidHom.mem_ker.mp (hp h)
  rwa [map_mul, map_inv, inv_mul_eq_one] at hh

end Evaluation

/- Commutator calculus modulo the third lower central subgroup. -/
def coords : F →* Plane := ev e₁ e₂

def reduce : F →* F ⧸ third := QuotientGroup.mk' third

theorem reduce_eq (s t : F) : reduce s = reduce t ↔ s⁻¹ * t ∈ third := QuotientGroup.eq

theorem reduce_one (s : F) : reduce s = 1 ↔ s ∈ third := QuotientGroup.eq_one_iff s

theorem reduce_comm_mul (x y t : F) :
    reduce ⁅x * y, t⁆ = reduce ⁅y, t⁆ * reduce ⁅x, t⁆ := by
  have h : reduce ⁅x, ⁅y, t⁆⁆ = 1 := (reduce_one _).mpr
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (comm_mem y t))
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
  rw [commutatorElement_mul_left_eq_conj_mul, map_mul, map_mul, map_inv, map_mul, h,
    mul_inv_cancel_right]

def detRule (s t : F) : Prop :=
  reduce ⁅s, t⁆ = reduce ⁅a, b⁆ ^ det (coords s) (coords t)

theorem detRule.swap {s t : F} (h : detRule s t) : detRule t s := by
  unfold detRule at *
  rw [← commutatorElement_inv, map_inv, h, det_swap (coords t), zpow_neg]

theorem detRule.extend {t : F} (ha : detRule a t) (hb : detRule b t) (s : F) :
    detRule s t := by
  induction s using FreeGroup.induction_on with
  | one => simp [detRule]
  | of i => cases i; exact hb; exact ha
  | inv_of i ih =>
    have h := reduce_comm_mul (FreeGroup.of i)⁻¹ (FreeGroup.of i) t
    rw [inv_mul_cancel, commutatorElement_one_left, map_one, eq_comm,
      mul_eq_one_iff_inv_eq] at h
    unfold detRule at *
    rw [← h, ih, map_inv, det_inv_left, zpow_neg]
  | mul x y hx hy =>
    unfold detRule at *
    rw [reduce_comm_mul, hx, hy, map_mul, det_mul_left, add_comm, zpow_add]

theorem reduce_comm (s t : F) :
    reduce ⁅s, t⁆ = reduce ⁅a, b⁆ ^ det (coords s) (coords t) := by
  have haa : detRule a a := by simp [detRule]
  have hbb : detRule b b := by simp [detRule]
  have hab : detRule a b := by simp [detRule, coords, det_basis]
  exact detRule.extend (detRule.extend haa hab.swap t).swap
    (detRule.extend hab hbb t).swap s

/- The cited hypothesis only enters here: reduce the two defining words,
   then include the two generators into countable rank and retract. -/
theorem stComm_inv (x y : F) : stComm true x y = ⁅x⁻¹, y⁻¹⁆ := by
  simp [stComm, commutatorElement_def]

theorem stComm_derived (f : Bool) (x y : F) : stComm f x y ∈ commutator F := by
  cases f
  · exact comm_mem x y
  · rw [stComm_inv]; exact comm_mem _ _

theorem stComm_third (f : Bool) {x : F} (hx : x ∈ commutator F) (y : F) :
    stComm f x y ∈ third := by
  rw [third, Subgroup.commutator_comm]
  cases f
  · exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
  · rw [stComm_inv]
    exact Subgroup.commutator_mem_commutator ((commutator F).inv_mem hx) (Subgroup.mem_top _)

theorem reduce_stComm (f : Bool) : reduce (stComm f a b) = reduce ⁅a, b⁆ := by
  cases f
  · rfl
  · rw [stComm_inv, reduce_comm]
    simp [coords, det_basis]

theorem reduce_stBlock (c t : F) (ht : reduce t = 1) (m : ℕ) :
    reduce (stBlock c t m) = 1 := by
  simp only [stBlock, map_mul, map_pow, ht, one_pow, mul_one, map_inv]
  group

theorem stWord_congr (f : Bool) {t : F} (ht : t ∈ third) (n k : ℕ) :
    ⁅a, b⁆⁻¹ * stWord (stComm f a b) t n k ∈ third := by
  apply (reduce_eq ..).mp
  have h := (reduce_one _).mpr ht
  simp [stWord, h, reduce_stComm, MonoidHom.map_list_prod, List.map_map,
    Function.comp_def, reduce_stBlock _ t h]

theorem retract_intersection {w₁ w₂ : F} (h₁ : ⁅a, b⁆⁻¹ * w₁ ∈ third)
    (h₂ : ⁅a, b⁆⁻¹ * w₂ ∈ third)
    (h : verbal (FreeGroup ℕ) w₁ ⊓ verbal (FreeGroup ℕ) w₂ ≤
      ⁅(⊤ : Subgroup (FreeGroup ℕ)), verbal (FreeGroup ℕ) w₁ ⊔ verbal (FreeGroup ℕ) w₂⁆) :
    verbal F w₁ ⊓ verbal F w₂ ≤ third := by
  let i := FreeGroup.map (fun j : Bool => if j then 1 else 0 : Bool → ℕ)
  let r := FreeGroup.map (fun n : ℕ => decide (n = 1))
  have hri : r.comp i = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro j
    cases j <;> simp [r, i]
  have hr : verbal (FreeGroup ℕ) w₁ ⊔ verbal (FreeGroup ℕ) w₂ ≤
      (commutator F).comap r :=
    sup_le (fun _ hx => verbal_derived h₁ (map_verbal r w₁ hx))
      (fun _ hx => verbal_derived h₂ (map_verbal r w₂ hx))
  have hc : ⁅(⊤ : Subgroup (FreeGroup ℕ)), verbal (FreeGroup ℕ) w₁ ⊔ verbal (FreeGroup ℕ) w₂⁆ ≤
      third.comap r := by
    apply Subgroup.commutator_le.mpr
    intro x _ y hy
    change r ⁅x, y⁆ ∈ third
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (hr hy)
  intro x hx
  have hs : r.comp i x ∈ third := hc (h ⟨map_verbal i w₁ hx.1, map_verbal i w₂ hx.2⟩)
  rw [hri] at hs
  exact hs

theorem goodPair_exists (h : storozhevInclusion) : ∃ w₁ w₂ : F, goodPair w₁ w₂ := by
  obtain ⟨d, n, k, f, h⟩ := h
  let v₀ := (a ^ d * b ^ d) ^ d * a ^ d
  let v₁ := stComm f (v₀ ^ d) (a ^ d)
  let v₂ := stComm f (v₁ ^ d) (a ^ d)
  let v₃ := stComm f (v₂ ^ d) (a ^ d)
  have hv₁ : v₁ ∈ commutator F := stComm_derived _ _ _
  have hv₂ : v₂ ∈ commutator F := stComm_derived _ _ _
  have h₂ : v₂ ∈ third := stComm_third f ((commutator F).pow_mem hv₁ d) _
  have h₃ : v₃ ∈ third := stComm_third f ((commutator F).pow_mem hv₂ d) _
  have hs := stWord_congr f h₂ n k
  have ht := stWord_congr f h₃ n k
  exact ⟨_, _, hs, ht, retract_intersection hs ht h⟩

/- A single class-two model detects the order and computes the correction
   for arbitrary words under the change of multiplication. -/
theorem heis_third (p : F →* Heis) : third ≤ p.ker := by
  apply Subgroup.commutator_le.mpr
  intro x _ y hy
  rw [MonoidHom.mem_ker, map_commutatorElement]
  exact Heis.comm_of_base_one _ _
    (MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker (Heis.proj.comp p) hy))

def testMap (X Y : Plane) : F →* Heis := ev ⟨X, 0⟩ ⟨Y, 0⟩

theorem test_base (X Y : Plane) (w : F) : (testMap X Y w).base = ev X Y w :=
  map_ev Heis.proj ⟨X, 0⟩ ⟨Y, 0⟩ w

theorem test_ht {w : F} (hw : ⁅a, b⁆⁻¹ * w ∈ third) (X Y : Plane) :
    (testMap X Y w).ht = 2 * det X Y := by
  rw [← eq_of_third _ (heis_third (testMap X Y)) hw, map_commutatorElement, Heis.ht_comm,
    test_base, test_base, ev_a, ev_b]

theorem pow_in_third {w : F} (hw : ⁅a, b⁆⁻¹ * w ∈ third) {n : ℕ}
    (hn : w ^ n ∈ third) : n = 0 := by
  have h := congrArg Heis.ht (MonoidHom.mem_ker.mp (heis_third (testMap e₁ e₂) hn))
  rw [map_pow, Heis.ht_pow, test_ht hw, det_basis, Heis.ht_one] at h
  omega

section ChangedValues

variable {G : Type*} [Group G]

theorem value_mul (s t : F) (x y : G) : value (s * t) x y = value s x y * value t x y :=
  map_mul (ev x y) _ _

theorem value_inv (s : F) (x y : G) : value s⁻¹ x y = (value s x y)⁻¹ :=
  map_inv (ev x y) _

theorem value_v (w : F) (x y : G) : value (a * b * w⁻¹) x y = x * y * (value w x y)⁻¹ := by
  change ev x y (a * b * w⁻¹) = x * y * (ev x y w)⁻¹
  rw [map_mul, map_mul, map_inv, ev_a, ev_b]

variable (q : G →* Plane) (z : G) (hz : z ∈ Subgroup.center G) (hq : q z = 1)

theorem twist_value_all (w : F) (x y : G) :
    @value G (twist q z hz hq) w x y =
      value w x y * z ^ (-(testMap (q x) (q y) w).ht) := by
  induction w using FreeGroup.induction_on with
  | one => simp [value]
  | of i => cases i <;> simp [testMap, value, ev]
  | inv_of i _ =>
    rw [@value_inv G (twist q z hz hq), value_inv]
    cases i <;> simp [testMap, value, ev]
  | mul s t hs ht =>
    rw [@value_mul G (twist q z hz hq), hs, ht, value_mul, map_mul, Heis.ht_mul,
      test_base, test_base, ← map_ev, ← map_ev]
    exact twistMul_shift q z hz hq _ _ _ _

theorem twist_value {w : F} (hw : ⁅a, b⁆⁻¹ * w ∈ third) (x y : G) :
    @value G (twist q z hz hq) w x y = value w x y * z ^ (-2 * det (q x) (q y)) := by
  rw [twist_value_all, test_ht hw, neg_mul]

end ChangedValues

/- Relations imposed on the two-generator group. -/
abbrev rels (w₁ w₂ : F) : Subgroup F := verbal F w₂ ⊔ (verbal F w₁ ⊓ third)

theorem intersection_third {w₁ w₂ : F} (h : goodPair w₁ w₂) :
    verbal F w₁ ⊓ rels w₁ w₂ ≤ third := by
  intro x hx
  obtain ⟨h₁, hN⟩ := hx
  obtain ⟨y, hy, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hN
  have hy' := ((verbal F w₁).mul_mem_cancel_right ht.1).mp h₁
  exact third.mul_mem (h.2.2 ⟨hy', hy⟩) ht.2

theorem rels_coords {w₁ w₂ : F} (h : goodPair w₁ w₂) : rels w₁ w₂ ≤ coords.ker :=
  le_trans (sup_le (verbal_derived h.2.1) (inf_le_left.trans (verbal_derived h.1)))
    (Abelianization.commutator_subset_ker coords)

theorem eval_congr {w : F} (hw : ⁅a, b⁆⁻¹ * w ∈ third) (s t : F) :
    (w ^ det (coords s) (coords t))⁻¹ * ev s t w ∈ third := by
  have h : ev s t (⁅a, b⁆⁻¹ * w) ∈ third := map_third (ev s t) hw
  rw [map_mul, map_inv, map_commutatorElement, ev_a, ev_b] at h
  apply (reduce_eq ..).mp
  rw [map_zpow, ← (reduce_eq ..).mpr hw, ← reduce_comm]
  exact (reduce_eq ..).mpr h

section Image

variable {G : Type*} [Group G] (p : F →* G) (hp : Function.Surjective p)

include hp in
theorem generates : Subgroup.closure ({p a, p b} : Set G) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨s, rfl⟩ := hp x
  induction s using FreeGroup.induction_on with
  | one => rw [map_one]; exact Subgroup.one_mem _
  | of i =>
    apply Subgroup.subset_closure
    cases i
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exact Set.mem_insert _ _
  | inv_of i ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  | mul s t hs ht => rw [map_mul]; exact Subgroup.mul_mem _ hs ht

variable {w₁ w₂ : F} (h : goodPair w₁ w₂) (hk : p.ker = rels w₁ w₂)

include hp hk in
theorem second_value (x y : G) : value w₂ x y = 1 := by
  obtain ⟨s, rfl⟩ := hp x
  obtain ⟨t, rfl⟩ := hp y
  change ev (p s) (p t) w₂ = 1
  rw [← map_ev, ← MonoidHom.mem_ker, hk]
  exact Subgroup.mem_sup_left (ev_mem s t w₂)

include hp hk h in
theorem central_word : p w₁ ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨s, rfl⟩ := hp x
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
    ← MonoidHom.mem_ker, hk]
  have hs : ⁅s, w₁⁆ ∈ ⁅(⊤ : Subgroup F), verbal F w₁⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (word_mem w₁)
  exact Subgroup.mem_sup_right ⟨Subgroup.commutator_le_right _ _ hs,
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (in_derived h.1)⟩

include hk h in
theorem infinite_word : orderOf (p w₁) = 0 := by
  apply pow_in_third h.1
  apply intersection_third h
  refine ⟨(verbal F w₁).pow_mem (word_mem w₁) _, ?_⟩
  rw [← hk]
  apply MonoidHom.mem_ker.mpr
  rw [map_pow, pow_orderOf_eq_one]

include hp hk h in
theorem first_value (q : G →* Plane) (hqp : ∀ s, q (p s) = coords s) (x y : G) :
    value w₁ x y = (p w₁) ^ det (q x) (q y) := by
  obtain ⟨s, rfl⟩ := hp x
  obtain ⟨t, rfl⟩ := hp y
  change ev (p s) (p t) w₁ = _
  rw [← map_ev, hqp, hqp, ← map_zpow, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul,
    ← MonoidHom.mem_ker, hk]
  apply Subgroup.mem_sup_right
  refine ⟨?_, eval_congr h.1 s t⟩
  exact (verbal F w₁).mul_mem ((verbal F w₁).inv_mem ((verbal F w₁).zpow_mem (word_mem w₁) _))
    (ev_mem s t w₁)

end Image

theorem twist_back {G : Type*} [Group G] (q : G →* Plane) (z : G)
    (hz : z ∈ Subgroup.center G) (hq : q z = 1) (w : F) (x y : G)
    (h : @value G (twist q z hz hq) w x y = z ^ (-det (q x) (q y))) :
    @value G (twist q z hz hq) (a * b * w⁻¹) x y = x * y := by
  rw [@value_v G (twist q z hz hq), h]
  change twistMul q z (twistMul q z x y) (z ^ (-det (q x) (q y)))⁻¹ = x * y
  simp [twistMul, hq]

theorem realization_from_image {G : Type*} [original : Group G] {w₁ w₂ : F} (h : goodPair w₁ w₂)
    (p : F →* G) (hp : Function.Surjective p) (hk : p.ker = rels w₁ w₂)
    (q : G →* Plane) (hqp : ∀ s, q (p s) = coords s) :
    ∃ changed : Group G, @realizes G changed original w₁ w₂ := by
  have hz := central_word p hp h hk
  have hinf := infinite_word p h hk
  have hq : q (p w₁) = 1 := by
    rw [hqp]
    exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker coords (in_derived h.1))
  have hA : q (p a) = e₁ := (hqp a).trans (ev_a e₁ e₂)
  have hB : q (p b) = e₂ := (hqp b).trans (ev_b e₁ e₂)
  have orig₁ := first_value p hp h hk q hqp
  have orig₂ := second_value p hp hk
  have new₁ (x y : G) : @value G (twist q (p w₁) hz hq) w₁ x y = (p w₁) ^ (-det (q x) (q y)) := by
    rw [twist_value q (p w₁) hz hq h.1, orig₁, ← zpow_add]
    congr 1
    ring
  have new₂ (x y : G) : @value G (twist q (p w₁) hz hq) w₂ x y = (p w₁) ^ (-2 * det (q x) (q y)) := by
    rw [twist_value q (p w₁) hz hq h.2.1, orig₂, one_mul]
  have fail : @value G (twist q (p w₁) hz hq) w₂ (p a) (p b) = (p w₁) ^ (-2 : ℤ) := by
    rw [new₂, hA, hB, det_basis, mul_one]
  have he : value w₁ (p a) (p b) = p w₁ := DFunLike.congr_fun (ev_unique p) w₁
  refine ⟨twist q (p w₁) hz hq, p, ?_⟩
  dsimp only
  rw [he]
  refine ⟨hp, hk, generates p hp, hz, hinf, rfl, fun _ => rfl, fun _ _ => rfl,
    ?_, ?_, orig₂, fail, ?_, q, ?_, ?_, fun x y => ⟨orig₁ x y, new₁ x y, new₂ x y⟩⟩
  · intro x y
    rw [value_v, orig₁, ← zpow_neg]
    rfl
  · intro x y
    exact twist_back q (p w₁) hz hq w₁ x y (new₁ x y)
  · rw [fail]
    change (p w₁) ^ (-2 : ℤ) ≠ 1
    rw [Ne, ← orderOf_dvd_iff_zpow_eq_one, hinf]
    norm_num
  · rw [hA]; rfl
  · rw [hB]; rfl

theorem realization_exists (w₁ w₂ : F) (h : goodPair w₁ w₂) :
    ∃ (G : Type u) (original changed : Group G), @realizes G changed original w₁ w₂ := by
  let N := rels w₁ w₂
  let Q := F ⧸ N
  let E : ULift.{u} Q ≃* Q := MulEquiv.ulift
  let p := E.symm.toMonoidHom.comp (QuotientGroup.mk' N)
  let q := (QuotientGroup.lift N coords (rels_coords h)).comp E.toMonoidHom
  have hp : Function.Surjective p := E.symm.surjective.comp (QuotientGroup.mk'_surjective N)
  have hk : p.ker = N := by
    rw [MonoidHom.ker_comp_of_injective _ _ E.symm.injective, QuotientGroup.ker_mk']
  have hqp : ∀ s, q (p s) = coords s := fun _ => rfl
  exact ⟨ULift.{u} Q, inferInstance, realization_from_image h p hp hk q hqp⟩

theorem counterexample (hStorozhev : storozhevInclusion) :
    (∃ w₁ w₂ : FreeGroup Bool, goodPair w₁ w₂) ∧
    ∀ w₁ w₂ : FreeGroup Bool, goodPair w₁ w₂ →
      ∃ (G : Type u) (original changed : Group G), @realizes G changed original w₁ w₂ := by
  exact ⟨goodPair_exists hStorozhev, realization_exists⟩

end

end Kourovka647
