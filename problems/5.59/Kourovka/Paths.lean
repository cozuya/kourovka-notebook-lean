module
public import Kourovka.Tower
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Tactic.Group

@[expose] public section
namespace K559
universe v

def step {K : Type*} [Group K] (t : K) (b : Bool) : K := if b then t else t⁻¹

theorem steps {K : Type*} [Group K] (t : K) (b : Bool) : step t b * step t (!b) = 1 := by
  cases b <;> simp [step]

inductive Route (D : Type v)
| nil (a : D)
| cons (a : D) (b : Bool) (w : Route D)

namespace Route
variable {D : Type v} [Group D]

def len : Route D → ℕ
| nil _ => 0
| cons _ _ w => w.len + 1

def ok (b : Bool) : Route D → Prop
| nil _ => True
| cons a c _ => a = 1 → b = c

def clean : Route D → Prop
| nil _ => True
| cons _ b w => w.ok b ∧ w.clean

variable {K : Type v} [Group K]

def ev (j : D →* K) (t : K) : Route D → K
| nil a => j a
| cons a b w => j a * step t b * ev j t w

def short (j : D →* K) (t : K) (n : ℕ) : Prop :=
  ∀ w : Route D, w.clean → w.len ≤ n → ev j t w = 1 → w.len = 0

theorem nonreturn {j : D →* K} {t : K} {n : ℕ} (h : short j t n) (w : Route D) (a : D)
    (hc : w.clean) (hl : w.len ≤ n) (he : ev j t w = j a) : w.len = 0 := by
  cases w with
  | nil => rfl
  | cons d b w =>
    apply h (cons (a⁻¹ * d) b w) hc hl
    simp only [ev, map_mul,map_inv, mul_assoc] at he ⊢
    rw [he, inv_mul_cancel]

theorem combine {j : D →* K} {t : K} (a : D) (w : Route D) (hc : w.clean) :
    ∃ v : Route D, v.clean ∧ ev j t v = j a * ev j t w := by
  cases w with
  | nil x => exact ⟨nil (a*x),trivial,map_mul _ _ _⟩
  | cons x b v => exact ⟨cons (a*x) b v,hc,by simp [ev,mul_assoc]⟩

theorem prepend {j : D →* K} {t : K} (b : Bool) (w : Route D) (hc : w.clean) :
    ∃ v : Route D, v.clean ∧ ev j t v = step t b * ev j t w := by
  by_cases h : w.ok b
  · exact ⟨cons 1 b w, ⟨h,hc⟩, by simp [ev]⟩
  cases w with
  | nil => exact False.elim (h trivial)
  | cons x c v =>
    have hx : x = 1 := by_contra fun hn => h (fun eq => False.elim (hn eq))
    have he : c = !b := by cases b <;> cases c <;> simp_all [ok]
    exact ⟨v, hc.2, by rw [ev, hx, map_one, one_mul, he, ← mul_assoc, steps, one_mul]⟩

def spanGen (j : D →* K) (t : K) : Subgroup K := Subgroup.closure (insert t (Set.range j))

theorem represented (j : D →* K) (t x : K) (hx : x ∈ spanGen j t) :
    ∃ v : Route D, v.clean ∧ ev j t v = x := by
  let C := fun x => ∃ v : Route D, v.clean ∧ ev j t v = x
  have aux : ∀ x ∈ spanGen j t, ∀ y, C y → C (x*y) := by
    intro k hk
    induction hk using Subgroup.closure_induction_left with
    | one => intro y h; simpa using h
    | mul_left x hx z _ ih =>
      intro y hy
      obtain ⟨w,hw,he⟩ := ih y hy
      rw [mul_assoc, ← he]
      rcases hx with rfl | ⟨a,rfl⟩
      · exact prepend (t := x) true w hw
      · exact combine a w hw
    | inv_mul_cancel x hx z _ ih =>
      intro y hy
      obtain ⟨w,hw,he⟩ := ih y hy
      rw [mul_assoc, ← he]
      rcases hx with rfl | ⟨a,rfl⟩
      · exact prepend (t := x) false w hw
      · rw [← map_inv]; exact combine _ w hw
  simpa only [mul_one] using aux x hx 1 ⟨nil 1,trivial,map_one _⟩

variable {R : Type v} [Group R]

theorem map_ev (j : D →* K) (t : K) (f : K →* R) (w : Route D) :
    f (ev j t w) = ev (f.comp j) (f t) w := by
  induction w with
  | nil => rfl
  | cons a b w ih => cases b <;> simp [ev,step,ih]

/-- Extend an arbitrary assignment on the two factors. -/
theorem extend (j : D →* K) (t : K) (hj : Function.Injective j)
    (free : ∀ n, short j t n) (f : D →* R) (r : R) :
    ∃ l : spanGen j t →* R, ∀ w : Route D,
      ∀ x : spanGen j t, x.val = ev j t w → l x = ev f r w := by
  let L := spanGen (j.prod f) (t,r)
  let d : L →* spanGen j t := ((MonoidHom.fst _ _).comp L.subtype).codRestrict _ (by
    intro x
    change x.val.1 ∈ spanGen j t
    exact (show L ≤ (spanGen j t).comap (MonoidHom.fst _ _) from
      (Subgroup.closure_le _).mpr (by
        rintro _ (rfl | ⟨a,rfl⟩)
        · exact Subgroup.subset_closure (Set.mem_insert _ _ : t ∈ insert t (Set.range j))
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem t (Set.mem_range_self a) :
            j a ∈ insert t (Set.range j)))) x.property)
  have xy (w : Route D) : ev (j.prod f) (t,r) w = (ev j t w, ev f r w) :=
    Prod.ext (map_ev (j.prod f) (t,r) (MonoidHom.fst _ _) w) (map_ev (j.prod f) (t,r) (MonoidHom.snd _ _) w)
  have xyL (w : Route D) : (ev j t w, ev f r w) ∈ L := by
    rw [← xy]
    have ha (a : D) : (j.prod f) a ∈ L :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self a))
    have hb : (t,r) ∈ L := Subgroup.subset_closure (Set.mem_insert _ _)
    induction w with
    | nil a => exact ha a
    | cons a b w ih => exact L.mul_mem (L.mul_mem (ha a) (by
        cases b; exact L.inv_mem hb; exact hb)) ih
  have hdi : Function.Injective d := by
    apply (injective_iff_map_eq_one d).mpr
    intro x hx
    have h1 : x.val.1 = 1 := congrArg Subtype.val hx
    apply Subtype.ext
    obtain ⟨w,hc,hw⟩ := represented (j.prod f) (t,r) x.val x.property
    rw [xy] at hw
    rw [← hw] at h1 ⊢
    have hz := free _ w hc le_rfl h1
    cases w with
    | nil a =>
      have ha : a = 1 := hj (h1.trans (map_one j).symm)
      simp [ev,ha]
    | cons => simp [len] at hz
  have hds : Function.Surjective d := by
    intro x
    obtain ⟨w,_,hw⟩ := represented j t x x.property
    exact ⟨⟨_,xyL w⟩, Subtype.ext hw⟩
  let e := MulEquiv.ofBijective d ⟨hdi,hds⟩
  refine ⟨((MonoidHom.snd _ _).comp L.subtype).comp e.symm.toMonoidHom, ?_⟩
  intro w x hx
  have he : e.symm x = ⟨_,xyL w⟩ := e.symm_apply_eq.mpr (Subtype.ext hx)
  change (e.symm x).val.2 = _
  rw [he]
end Route
end K559
