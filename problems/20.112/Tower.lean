module
public import Mathlib

@[expose] public section
namespace Kourovka20112
open Subgroup Group

variable {X Y : Type*} [Group X] [Group Y]

/-- Three runs of the lower central series, using the same bound for each run. -/
def third (H : Subgroup X) (n : ℕ) :=
  ((H.lowerCentralSeries n).lowerCentralSeries n).lowerCentralSeries n

lemma third_map (H : Subgroup X) (n : ℕ) (f : X →* Y) :
    (third H n).map f = third (H.map f) n := by
  simp only [third, map_lowerCentralSeries]

lemma lower_le {H K : Subgroup X} {m n : ℕ} (h : H ≤ K) (k : m ≤ n) :
    H.lowerCentralSeries n ≤ K.lowerCentralSeries m :=
  (lowerCentralSeries_mono n h).trans (K.lowerCentralSeries_antitone k)

lemma third_le {H K : Subgroup X} {m n : ℕ} (h : H ≤ K) (k : m ≤ n) :
    third H n ≤ third K m := lower_le (lower_le (lower_le h k) k) k

lemma lower_quot (D : Subgroup X) [D.Normal] :
    IsNilpotent (X ⧸ D) ↔ ∃ n, (⊤ : Subgroup X).lowerCentralSeries n ≤ D := by
  rw [nilpotent_iff_lowerCentralSeries]
  apply exists_congr
  intro n
  have h := Subgroup.map_eq_bot_iff ((⊤ : Subgroup X).lowerCentralSeries n) (f := QuotientGroup.mk' D)
  rwa [map_lowerCentralSeries, map_top_of_surjective _ (QuotientGroup.mk'_surjective D),
    QuotientGroup.ker_mk'] at h

lemma lower_factor (A B : Subgroup X) [A.Normal] :
    IsNilpotent (↥B ⧸ A.subgroupOf B) ↔ ∃ n, B.lowerCentralSeries n ≤ A := by
  rw [lower_quot]
  apply exists_congr
  intro n
  rw [← top_subtype_lowerCentralSeries B, map_le_iff_le_comap]
  rfl

/-- Starting from a normal series, use the largest of the three nilpotency bounds.
Conversely the first two runs themselves give normal intermediate terms. -/
lemma lower_criterion :
    (∃ (A B : Subgroup X) (_a : A.Normal) (_b : B.Normal),
      A ≤ B ∧ IsNilpotent A ∧ IsNilpotent (↥B ⧸ A.subgroupOf B) ∧ IsNilpotent (X ⧸ B)) ↔
    ∃ n, third (⊤ : Subgroup X) n = ⊥ := by
  constructor
  · rintro ⟨A, B, hA, hB, -, ha, hb, hc⟩
    obtain ⟨a, ea⟩ := (isNilpotent_iff_lowerCentralSeries A).mp ha
    obtain ⟨b, eb⟩ := (lower_factor A B).mp hb
    obtain ⟨c, ec⟩ := (lower_quot B).mp hc
    let n := max (max a b) c
    have h : (⊤ : Subgroup X).lowerCentralSeries n ≤ B :=
      (lowerCentralSeries_antitone _ (show c ≤ n by unfold n; omega)).trans ec
    have k := (lower_le h (show b ≤ n by unfold n; omega)).trans eb
    exact ⟨n, eq_bot_iff.mpr ((lower_le k (show a ≤ n by unfold n; omega)).trans ea.le)⟩
  · rintro ⟨n, hn⟩
    let B := (⊤ : Subgroup X).lowerCentralSeries n
    let A := B.lowerCentralSeries n
    exact ⟨A, B, inferInstance, inferInstance, lowerCentralSeries_le_self B n,
      (isNilpotent_iff_lowerCentralSeries A).mpr ⟨n, hn⟩,
      (lower_factor A B).mpr ⟨n, le_rfl⟩, (lower_quot B).mpr ⟨n, le_rfl⟩⟩

lemma third_quot (D : Subgroup X) [D.Normal] (n : ℕ) :
    third (⊤ : Subgroup (X ⧸ D)) n = ⊥ ↔ third (⊤ : Subgroup X) n ≤ D := by
  have h := Subgroup.map_eq_bot_iff (third (⊤ : Subgroup X) n) (f := QuotientGroup.mk' D)
  rwa [third_map, map_top_of_surjective _ (QuotientGroup.mk'_surjective D),
    QuotientGroup.ker_mk'] at h

lemma third_sub (D : Subgroup X) (n : ℕ) :
    (third (⊤ : Subgroup D) n).map D.subtype = third D n := by
  rw [third_map, Subgroup.map_top, subtype_range]

lemma third_normal (H : Subgroup X) [H.Normal] (n : ℕ) : (third H n).Normal := by
  unfold third
  infer_instance

/-- Frattini lifting for a normal nilpotent section. -/
lemma nil_lift [Finite X] (A : Subgroup X) [hA : A.Normal] (h : frattini X ≤ A)
    (hn : IsNilpotent (A.map (QuotientGroup.mk' (frattini X)))) : IsNilpotent A := by
  let f := QuotientGroup.mk' (frattini X)
  let B := A.map f
  have : B.Normal := hA.map _ (QuotientGroup.mk'_surjective _)
  refine (isNilpotent_of_finite_tfae (G := A)).out 1 4 rfl rfl |>.mpr ?_
  intro p hp P
  let Q : Sylow p B := P.mapSurjective (f.subgroupMap_surjective A)
  have : Q.Characteristic := Q.characteristic_of_normal (by infer_instance)
  have hQ : (Q.map B.subtype).Normal := inferInstance
  let T := P.map A.subtype
  let D := T ⊔ frattini X
  have hD : D.Normal := by
    have e : Q.map B.subtype = T.map f := by
      change ((P : Subgroup A).map (f.subgroupMap A)).map B.subtype = (P.map A.subtype).map f
      rw [map_map, map_map]
      rfl
    have hn' := hQ.comap f
    rw [e, comap_map_eq, show f.ker = frattini X from QuotientGroup.ker_mk' _] at hn'
    exact hn'
  have hT : T ≤ D := le_sup_left
  have hDA : D ≤ A := sup_le (map_subtype_le _) h
  have hidx : ¬p ∣ (T.subgroupOf D).index := by
    intro hd
    apply P.not_dvd_index
    have hd' : p ∣ T.relIndex A :=
      dvd_trans hd (dvd_of_mul_right_eq _ (relIndex_mul_relIndex T D A hT hDA))
    have e : T.subgroupOf A = (P : Subgroup A) :=
      comap_map_eq_self_of_injective A.subtype_injective _
    rwa [relIndex, e] at hd'
  let U : Sylow p D := ((P.2.map A.subtype).comap_of_injective D.subtype D.subtype_injective).toSylow hidx
  have ht := U.normalizer_sup_eq_top
  change normalizer (↑((T.subgroupOf D).map D.subtype) : Set X) ⊔ D = ⊤ at ht
  rw [subgroupOf_map_subtype, inf_of_le_left hT] at ht
  change normalizer (T : Set X) ⊔ (T ⊔ frattini X) = ⊤ at ht
  rw [← sup_assoc, sup_eq_left.mpr le_normalizer] at ht
  exact Normal.of_map_subtype (normalizer_eq_top_iff.mp (frattini_nongenerating ht))

/-- Only the last run needs a new bound after lifting through the Frattini subgroup. -/
lemma third_lift [Finite X] (n : ℕ) (hn : third (⊤ : Subgroup X) n ≤ frattini X) :
    ∃ m, third (⊤ : Subgroup X) m = ⊥ := by
  let f := QuotientGroup.mk' (frattini X)
  let A := ((⊤ : Subgroup X).lowerCentralSeries n).lowerCentralSeries n
  have h : IsNilpotent ((A ⊔ frattini X).map f) := by
    have he : f.ker = frattini X := QuotientGroup.ker_mk' _
    rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _ (f := f)).mpr he.ge, sup_bot_eq, isNilpotent_iff_lowerCentralSeries]
    refine ⟨n, ?_⟩
    rw [← map_lowerCentralSeries, Subgroup.map_eq_bot_iff, he]
    exact hn
  obtain ⟨k, hk⟩ := (isNilpotent_iff_lowerCentralSeries _).mp
    (nil_lift (A ⊔ frattini X) le_sup_right h)
  have hl : ((⊤ : Subgroup X).lowerCentralSeries (max n k)).lowerCentralSeries (max n k) ≤ A :=
    lower_le (lowerCentralSeries_antitone _ (le_max_left _ _)) (le_max_left _ _)
  exact ⟨max n k, eq_bot_iff.mpr
    ((lower_le (hl.trans le_sup_left) (le_max_right n k)).trans hk.le)⟩

end Kourovka20112
