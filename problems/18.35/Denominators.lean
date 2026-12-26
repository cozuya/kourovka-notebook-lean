module
public import Laurent

@[expose] public section
noncomputable section
namespace Kourovka1835

variable {B : Type} [CommRing B]

theorem fractions_countable (B : Type) [CommRing B] [IsDomain B] [Countable B] :
    Countable (FractionRing B) := by
  let f (p : B × B) := algebraMap B (FractionRing B) p.1 / algebraMap B (FractionRing B) p.2
  apply Function.Surjective.countable (f := f)
  intro a
  obtain ⟨x,y,_,h⟩ := IsFractionRing.div_surjective B a
  exact ⟨(x,y),h⟩

def level (d : B) : Submodule B (FractionRing B) where
  carrier := {a | ∃ p : B, algebraMap B (FractionRing B) d * a = algebraMap B (FractionRing B) p}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x + y, by rw [mul_add, hx, hy, map_add]⟩
  smul_mem' := by
    rintro c a ⟨x,hx⟩
    exact ⟨c*x, by rw [Algebra.smul_def, mul_left_comm, hx, map_mul]⟩

theorem level_le {d e : B} (hd : d ∣ e) : level d ≤ level e := by
  obtain ⟨c,rfl⟩ := hd
  rintro a ⟨x,hx⟩
  exact ⟨c*x, by rw [map_mul, mul_comm _ (algebraMap _ _ c), mul_assoc, hx, map_mul]⟩

section
variable [IsDomain B]

def recip (d : B) : FractionRing B := (algebraMap B (FractionRing B) d)⁻¹

theorem recip_mem {d : B} (hd : d ≠ 0) : recip d ∈ level d := by
  have h : algebraMap B (FractionRing B) d ≠ 0 :=
    fun he => hd (IsFractionRing.injective B (FractionRing B) (he.trans (map_zero _).symm))
  exact ⟨1, by rw [recip, mul_inv_cancel₀ h, map_one]⟩

theorem recip_mul {d h : B} (hh : h ≠ 0) : h • recip (d*h) = recip d := by
  have hn : algebraMap B (FractionRing B) h ≠ 0 := fun he =>
    hh (IsFractionRing.injective B (FractionRing B) (he.trans (map_zero _).symm))
  rw [Algebra.smul_def, recip, map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rfl

theorem recip_unit {d h : B} (hd : d ≠ 0) (hh : h ≠ 0) (he : recip (d*h) ∈ level d) :
    IsUnit h := by
  obtain ⟨x,hx⟩ := he
  have hn : algebraMap B (FractionRing B) d ≠ 0 := fun he =>
    hd (IsFractionRing.injective B (FractionRing B) (he.trans (map_zero _).symm))
  apply isUnit_iff_dvd_one.mpr
  refine ⟨x, IsFractionRing.injective B (FractionRing B) ?_⟩
  rw [map_one, map_mul, ← hx, mul_left_comm, ← Algebra.smul_def h, recip_mul hh,
    recip, mul_inv_cancel₀ hn]

end
-- Graph of the scaled specialization; its domain need only contain the specified union.
def Rep (s : B →+* R) (d : R) (a : FractionRing B) (y : R) : Prop :=
  ∃ m p : B, algebraMap B (FractionRing B) m * a = algebraMap B (FractionRing B) p ∧
    s m ≠ 0 ∧ s m * y = d * s p

variable {s : B →+* R} {d : R} {a b : FractionRing B} {y z : R}

theorem Rep.unique (hy : Rep s d a y) (hz : Rep s d a z) : y = z := by
  obtain ⟨m,p,hp,hm,ey⟩ := hy
  obtain ⟨n,q,hq,hn,ez⟩ := hz
  have h : n*p = m*q := IsFractionRing.injective B (FractionRing B) (by
    rw [map_mul, map_mul, ← hp, ← hq, mul_left_comm])
  have hc := congrArg s h
  rw [map_mul, map_mul] at hc
  apply mul_left_cancel₀ (mul_ne_zero hm hn)
  linear_combination s n * ey - s m * ez + d * hc

theorem Rep.add (hy : Rep s d a y) (hz : Rep s d b z) : Rep s d (a+b) (y+z) := by
  obtain ⟨m,p,hp,hm,ey⟩ := hy
  obtain ⟨n,q,hq,hn,ez⟩ := hz
  refine ⟨m*n, n*p + m*q, ?_, by rw [map_mul]; exact mul_ne_zero hm hn, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul]
    linear_combination algebraMap B (FractionRing B) n * hp + algebraMap B (FractionRing B) m * hq
  · rw [map_mul, map_add, map_mul, map_mul]
    linear_combination s n * ey + s m * ez

theorem Rep.smul (hy : Rep s d a y) (c : B) : Rep s d (c • a) (s c * y) := by
  obtain ⟨m,p,hp,hm,ey⟩ := hy
  exact ⟨m,c*p, by rw [Algebra.smul_def, mul_left_comm, hp, map_mul], hm,
    by rw [mul_left_comm, ey, map_mul, mul_left_comm]⟩

def fracVal (s : B →+* R) (d : R) (a : FractionRing B) : R := Classical.epsilon (Rep s d a)

theorem Rep.value (hy : Rep s d a y) : fracVal s d a = y :=
  (Classical.epsilon_spec (show ∃ z, Rep s d a z from ⟨y,hy⟩)).unique hy

theorem fracVal_rep {m : B} (ha : a ∈ level m) (hn : s m ≠ 0) (hd : s m ∣ d) :
    Rep s d a (fracVal s d a) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨t,rfl⟩ := hd
  apply Classical.epsilon_spec
  exact ⟨t * s p, m, p, hp, hn, (mul_assoc _ _ _).symm⟩

theorem fracVal_zero (s : B →+* R) (d : R) : fracVal s d 0 = 0 :=
  Rep.value ⟨1,0,by simp,by simp,by simp⟩

theorem fracVal_ne {m p : B} (hp : algebraMap B (FractionRing B) m * a = algebraMap B (FractionRing B) p)
    (hn : s m ≠ 0) (hd : s m ∣ d) (hd' : d ≠ 0) (hp' : s p ≠ 0) : fracVal s d a ≠ 0 := by
  obtain ⟨t,rfl⟩ := hd
  have hy : Rep s (s m * t) a (t*s p) := ⟨m,p,hp,hn,(mul_assoc _ _ _).symm⟩
  rw [hy.value]
  exact mul_ne_zero (right_ne_zero_of_mul hd') hp'

end Kourovka1835
