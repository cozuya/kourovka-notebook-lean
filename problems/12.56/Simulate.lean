module
public import Chart
public import Lamps
public import Center

@[expose] public section
noncomputable section
namespace Kourovka1256.Machine
open Classical

def sites (a : Prog) := insert [a] (insert ([] : PC) ((chart a).image Edge.src ∪ (chart a).image Edge.dst))

abbrev Key (a : Prog) := Bool ⊕ ↥(sites a) ⊕ ↥(chart a)

variable {a : Prog}

def shiftKey (a : Prog) : Key a := .inl true
def testKey (a : Prog) : Key a := .inl false

def site (a : Prog) (q : PC) : Key a :=
  if h : q ∈ sites a then .inr (.inl ⟨q,h⟩) else testKey a

def ctrl (e : ↥(chart a)) : Key a := .inr (.inr e)

variable {G H : Type} [Group G] [Group H]

def point (f : Key a → G) (q : PC) (m : ℕ) : G :=
  f (shiftKey a) ^ m * f (site a q) * (f (shiftKey a) ^ m)⁻¹

def diff (x y : G) := x*y⁻¹

theorem diff_iff (x y : G) : diff x y = 1 ↔ x = y := mul_inv_eq_one

def query (f : Key a → G) (m : ℕ) : G :=
  diff (f (testKey a) * point f [a] m) (point f [a] m * f (testKey a))

def Laws (f : Key a → G) : Prop :=
  f (testKey a) * f (site a []) = f (site a []) * f (testKey a) ∧
  ∀ e : ↥(chart a),
    f (ctrl e) * f (testKey a) = f (testKey a) * f (ctrl e) ∧
    f (ctrl e) * (f (shiftKey a))^e.val.a = (f (shiftKey a))^e.val.c * f (ctrl e) ∧
    f (ctrl e) * point f e.val.src e.val.b = point f e.val.dst e.val.d * f (ctrl e)

def system (a : Prog) : Set (FreeGroup (Key a)) :=
  let g := @FreeGroup.of (Key a)
  {diff (g (testKey a) * g (site a [])) (g (site a []) * g (testKey a))} ∪
  Set.range (fun e : ↥(chart a) => diff (g (ctrl e) * g (testKey a)) (g (testKey a) * g (ctrl e))) ∪
  Set.range (fun e : ↥(chart a) => diff (g (ctrl e) * g (shiftKey a)^e.val.a)
    (g (shiftKey a)^e.val.c * g (ctrl e))) ∪
  Set.range (fun e : ↥(chart a) => diff (g (ctrl e) * point g e.val.src e.val.b)
    (point g e.val.dst e.val.d * g (ctrl e)))

theorem system_finite (a : Prog) : (system a).Finite := by
  exact (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _)

theorem kills_iff (g : FreeGroup (Key a) →* G) :
    (∀ r ∈ system a, g r = 1) ↔ Laws (fun x => g (FreeGroup.of x)) := by
  simp only [system, Set.forall_mem_union, Set.forall_mem_singleton, Set.forall_mem_range,
    diff,map_mul,map_inv,map_pow,mul_inv_eq_one,point,Laws]
  constructor
  · rintro ⟨⟨⟨h,h1⟩,h2⟩,h3⟩; exact ⟨h,fun i => ⟨h1 i,h2 i,h3 i⟩⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨⟨h,fun i => (h' i).1⟩,fun i => (h' i).2.1⟩,fun i => (h' i).2.2⟩

theorem map_query (g : FreeGroup (Key a) →* G) (m : ℕ) :
    g (query FreeGroup.of m) = query (fun x => g (FreeGroup.of x)) m := by
  simp only [query,diff,point,map_mul,map_inv,map_pow]

def atZ (f : Key a → G) (q : PC) (m : ℤ) : G :=
  f (shiftKey a) ^ m * f (site a q) * (f (shiftKey a) ^ m)⁻¹

theorem at_linear (f : Key a → G) (q : PC) (b c : ℕ) (i : ℤ) :
    atZ f q (c*i+b) = (f (shiftKey a)^c)^i * point f q b * ((f (shiftKey a)^c)^i)⁻¹ := by
  rw [atZ,zpow_add,zpow_mul,zpow_natCast,zpow_natCast,point]
  group

theorem transport {z x y t u v : G} (hz : t*z = z*t) (hx : t*x = y*t)
    (hu : t*u = v*t) (i : ℤ) :
    Commute z (x^i * u * (x^i)⁻¹) ↔ Commute z (y^i * v * (y^i)⁻¹) := by
  have h : t*x^i = y^i*t := SemiconjBy.zpow_right (show SemiconjBy t x y from hx) _
  let k := MulAut.conj t
  have h1 : k z = z := mul_inv_eq_iff_eq_mul.mpr hz
  have h2 : k (x^i) = y^i := mul_inv_eq_iff_eq_mul.mpr h
  have h3 : k u = v := mul_inv_eq_iff_eq_mul.mpr hu
  change z * _ = _ * z ↔ z * _ = _ * z
  rw [← k.injective.eq_iff (a := z * (x^i * u * (x^i)⁻¹))]
  simp only [map_mul,map_inv,h1,h2,h3]

theorem yes {f : Key a → G} (hf : Laws f) {x : ℕ} (he : ∃ t, Exec a (initMem x) t) :
    query f (prime 0 ^ x) = 1 := by
  let B (q : PC) (n : ℤ) := Commute (f (testKey a)) (atZ f q n)
  have hr : ∀ e ∈ chart a, respects B e := by
    intro e he i
    obtain ⟨h1,h2,h3⟩ := hf.2 ⟨e,he⟩
    unfold B
    rw [at_linear,at_linear]
    exact transport h1 h2 h3 i
  have h0 : B [] 0 := by simp only [B,atZ,zpow_zero,one_mul,inv_one,mul_one]; exact hf.1
  rw [query,diff_iff]
  have h := chart_forces hr h0 he
  simp only [B,atZ,zpow_natCast] at h
  exact h

open Colors

def assigned (T : ↥(chart a) → Act) : Key a → Act
  | .inl true => permute (move 1)
  | .inl false => meter
  | .inr (.inl q) => light (mark (accepts q.val) 0)
  | .inr (.inr e) => T e

theorem assigned_site (T : ↥(chart a) → Act) (q : PC) (hq : q ∈ sites a) :
    assigned T (site a q) = light (mark (accepts q) 0) := by
  simp [site,hq,assigned]

theorem assigned_point (T : ↥(chart a) → Act) (q : PC) (hq : q ∈ sites a) (b : ℕ) :
    point (assigned T) q b = light (mark (accepts q) b) := by
  rw [point,assigned_site _ _ hq]; exact mark_step _ _

theorem model (a : Prog) :
    ∃ T : ↥(chart a) → Act, Laws (assigned T) ∧ ∀ i : Key a, rise 1 * assigned T i = assigned T i * rise 1 := by
  choose T hT using fun e : ↥(chart a) =>
    realize e.val.apos e.val.cpos e.val.b e.val.d (accepts e.val.src) (accepts e.val.dst)
      (chart_valid a e.val e.property)
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · rw [assigned_site T [] (by simp [sites])]
    apply mul_inv_eq_one.mp
    have h := meter_light (mark (accepts []) 0)
    rwa [show weight (mark (accepts []) 0) = 0 by simp [weight,mark,color,accepts],rise_zero] at h
  · intro e
    have hs : e.val.src ∈ sites a := by
      unfold sites; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.property)))
    have hd : e.val.dst ∈ sites a := by
      unfold sites; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.property)))
    rw [assigned_point T _ hs,assigned_point T _ hd]
    exact ⟨(hT e).1,(hT e).2.2⟩
  · rintro ((_ | _)|q|e)
    · exact rise_meter
    · exact rise_permute _
    · exact rise_light _
    · exact (hT e).2.1.symm

theorem no {x : ℕ} (he : ¬∃ t, Exec a (initMem x) t) :
    ∃ f : Key a → Act, Laws f ∧ query f (prime 0 ^ x) ≠ 1 ∧
      ∀ i, query f (prime 0 ^ x) * f i = f i * query f (prime 0 ^ x) := by
  obtain ⟨T,ht,hc⟩ := model a
  have hw : weight (mark (accepts [a]) ↑(prime 0 ^ x : ℕ)) = 1 := by
    have h : ¬ color (mark (accepts [a]) ↑(prime 0 ^ x : ℕ)) := mt (accepts_init a x).mp he
    simp only [weight,h,ite_false]
  have h : query (assigned T) (prime 0 ^ x) = rise 1 := by
    rw [query,assigned_point _ _ (by simp [sites]),diff,← hw]
    exact meter_light _
  exact ⟨_,ht,h.symm ▸ rise_ne,by rw [h]; exact hc⟩

theorem intrinsic (a : Prog) (x : ℕ) :
    Nonempty (PresentedGroup (Center.copies (system a)) ≃*
      PresentedGroup (Center.addLaws (Center.copies (system a))
        (Center.place 0 (query (a := a) FreeGroup.of (prime 0 ^ x))))) ↔
      ∃ t, Exec a (initMem x) t := by
  constructor
  · intro hi
    by_contra he
    obtain ⟨f,hf,hne,hc⟩ := no he
    apply Center.iso_no _ _ (FreeGroup.lift f) _ _ _ hi
    · rw [kills_iff]; simpa only [FreeGroup.lift_apply_of] using hf
    · simpa only [map_query,FreeGroup.lift_apply_of] using hne
    · simpa only [map_query,FreeGroup.lift_apply_of] using hc
  · intro he
    apply Center.iso_yes
    rw [map_query]
    exact yes ((kills_iff _).mp (fun _ hr => PresentedGroup.one_of_mem hr)) he

end Kourovka1256.Machine
