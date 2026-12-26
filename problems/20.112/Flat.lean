module
public import Layers

@[expose] public section
namespace Kourovka20112.Big
universe u
open Subgroup
open scoped commutatorElement

abbrev Flat := Big.{u} ⧸ deep
def proj : Big.{u} →* Flat := QuotientGroup.mk' deep
lemma proj_onto : Function.Surjective proj.{u} := QuotientGroup.mk'_surjective _
lemma ker_proj : proj.{u}.ker = deep := QuotientGroup.ker_mk' _

def symmPart : Big.{u} →* S where
  toFun x := x.s
  map_one' := rfl
  map_mul' _ _ := rfl

def forget : Flat.{u} →* S := QuotientGroup.lift deep symmPart (by
  intro x hx
  exact (mem_deep.mp hx).2.2.2)

@[simp] lemma forget_proj (x : Big.{u}) : forget (proj x) = x.s := rfl
lemma forget_onto : Function.Surjective forget.{u} := fun s => ⟨proj (perm s),rfl⟩

lemma third_symm {H : Subgroup Flat.{u}} : third H 1 ≤ forget.ker := by
  rw [← Subgroup.map_eq_bot_iff, third_map]
  exact eq_bot_iff.mpr ((third_le le_top le_rfl).trans S_third.le)

lemma lower_a {H : Subgroup Big.{u}} {n : ℕ} (hn : 1 ≤ n) {x : Big.{u}}
    (hx : x ∈ H.lowerCentralSeries n) : x.a = 0 := by
  let A : Subgroup Big.{u} := {
    carrier := {x | x.a = 0}
    one_mem' := rfl
    mul_mem' := by intro x y hx hy; exact show (x*y).a = 0 by rw [mul_a,hx,hy,add_zero]
    inv_mem' := by intro x hx; exact show (x⁻¹).a = 0 by rw [inv_a,hx,neg_zero] }
  have ha : ⁅H,H⁆ ≤ A := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change (⁅x,y⁆).a = 0
    simp only [commutatorElement_def,mul_a,inv_a]
    abel
  exact ha (H.lowerCentralSeries_antitone hn hx)

lemma third_t {x : Big.{u}} (hx : x ∈ third ⊤ 1) : x.t = 0 ∧ x.a = 0 := by
  let A : Subgroup Big.{u} := {
    carrier := {x | x.t = 0 ∧ x.a = 0}
    one_mem' := ⟨rfl,rfl⟩
    mul_mem' := by rintro x y ⟨h,a⟩ ⟨k,b⟩; exact ⟨by simp [h,k],by simp [a,b]⟩
    inv_mem' := by rintro x ⟨h,a⟩; exact ⟨by simp [h],by simp [a]⟩ }
  let L := ((⊤ : Subgroup Big.{u}).lowerCentralSeries 1).lowerCentralSeries 1
  have ha : ⁅L,L⁆ ≤ A := by
    refine Subgroup.commutator_le.mpr ?_
    intro y hy z hz
    have h := lower_a le_rfl hy
    have k := lower_a le_rfl hz
    exact ⟨by simp [commutatorElement_def,h,k], by simp [commutatorElement_def,h,k]⟩
  exact ha hx

/-- In the quotient the third derived subgroup lies in the vector layer,
which centralizes the kernel of projection onto the symmetric group. -/
lemma third_central {x y : Flat.{u}} (hx : x ∈ third ⊤ 1) (hy : forget y = 1) : x*y = y*x := by
  have hs : forget x = 1 := third_symm hx
  have hm : (third (⊤ : Subgroup Big.{u}) 1).map proj = third ⊤ 1 := by
    rw [third_map, map_top_of_surjective _ proj_onto]
  rw [← hm] at hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,rfl⟩ := proj_onto y
  rw [forget_proj] at hy hs
  obtain ⟨ht,hk⟩ := third_t ha
  rw [← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul,
    ← MonoidHom.mem_ker, ker_proj, pair_deep]
  simp [ht,hk,hs,hy,add_comm]

/-- Two runs suffice on the permutation image. One more kills the abelian
translation layer in the quotient. -/
lemma third_flat_bound {H : Subgroup Flat.{u}} {T : Subgroup S} (h : H ≤ T.comap forget)
    (n : ℕ) (ht : (T.lowerCentralSeries n).lowerCentralSeries n = ⊥) :
    third H (n+1) = ⊥ := by
  let D := H.comap proj
  let L := (D.lowerCentralSeries (n+1)).lowerCentralSeries (n+1)
  have hm : D.map symmPart ≤ T := map_le_iff_le_comap.mpr (fun _ hx => h hx)
  have hL : L.map symmPart = ⊥ := by
    unfold L
    rw [map_lowerCentralSeries, map_lowerCentralSeries]
    exact eq_bot_iff.mpr ((lower_le (lower_le hm (Nat.le_succ n)) (Nat.le_succ n)).trans ht.le)
  have hr : L ≤ rad := by
    intro x hx
    exact mem_rad.mpr ⟨lower_a (Nat.succ_pos n) hx, (Subgroup.map_eq_bot_iff L).mp hL hx⟩
  have hd : third D (n+1) ≤ deep :=
    (lower_le hr (Nat.succ_pos n)).trans derived_deep
  have hz := (Subgroup.map_eq_bot_iff _ (f := proj)).mpr (hd.trans ker_proj.ge)
  rwa [third_map, show D.map proj = H from map_comap_eq_self_of_surjective proj_onto _] at hz

lemma norm_image {X Y : Type*} [Group X] [Group Y] (f : X →* Y) (P : Subgroup X) :
    normalizer (P : Set X) ≤ (normalizer (P.map f)).comap f := by
  intro x hx
  apply mem_normalizer_iff.mpr
  intro y
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨x*g*x⁻¹,(mem_normalizer_iff.mp hx g).mp hg,by simp⟩
  · intro h
    obtain ⟨g,hg,he⟩ := mem_map.mp h
    refine ⟨x⁻¹*g*(x⁻¹)⁻¹,(mem_normalizer_iff.mp ((normalizer (P : Set X)).inv_mem hx) g).mp hg,?_⟩
    simp only [map_mul,he,map_inv]
    group

/-- Each Sylow normalizer in the quotient has a two-interval chain test. -/
lemma flat_test (p : ℕ) [hp : Fact p.Prime] (P : Sylow p Flat.{u}) :
    ∃ B : Subgroup Flat.{u}, normalizer (P : Set Flat) ≤ B ∧ third ⊤ 1 ≤ B ∧
      ∃ n, third B n ≤ normalizer (P : Set Flat) := by
  let Q := P.mapSurjective forget_onto
  by_cases h : p ∣ Nat.card S
  · let T := normalizer (Q : Set S)
    obtain ⟨n,hn⟩ := two_S Q h
    refine ⟨T.comap forget, norm_image forget (P : Subgroup Flat), ?_, n+1,
      (third_flat_bound le_rfl n hn).le.trans bot_le⟩
    intro x hx
    have he : forget x = 1 := third_symm hx
    exact show forget x ∈ T by rw [he]; exact T.one_mem
  · have ht : ∀ y ∈ P, forget y = 1 := by
      intro y hy
      have hy' : forget y ∈ (Q : Subgroup S) := mem_map_of_mem forget hy
      let z : (Q : Subgroup S) := ⟨forget y,hy'⟩
      have hz : z = 1 := by
        by_contra hn
        exact h (((Q.2.dvd_orderOf hn).trans (orderOf_dvd_natCard z)).trans Q.card_subgroup_dvd_card)
      exact congrArg Subtype.val hz
    refine ⟨⊤, le_top, le_top, 1, ?_⟩
    intro x hx
    apply centralizer_le_normalizer
    exact mem_centralizer_iff.mpr fun y hy => (third_central hx (ht y hy)).symm

end Kourovka20112.Big
