module
public import Regular
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A T : End F V} {H W : Submodule F V} {a : F}

theorem avoid_choice (S : Set F) (hs : S.Finite) (hz : 0 ∉ S) (P : F → F → Prop)
    (hp : ∀ b ∈ S, ∀ t u, P b t → P b u → t = u) : ∃ t : F, ∀ b ∈ S, ¬ P b t := by
  by_contra! h
  choose g h1 h2 using h
  have hi : Function.Injective g := by
    intro t u e
    exact hp (g u) (h1 u) t u (e ▸ h2 t) (h2 u)
  have : Finite S := hs
  have : Finite F := Finite.of_injective (fun t => (⟨g t,h1 t⟩ : S))
    (fun _ _ e => hi (congrArg Subtype.val e))
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective hi 0
  exact hz (ht ▸ h1 t)

variable [FiniteDimensional F V]

theorem finite_bad (T : End F V) : {b | ¬Avoids T b}.Finite := by
  apply (End.finite_hasEigenvalue T).subset
  intro b hb
  rw [Set.mem_ofPred,End.hasEigenvalue_iff]
  exact fun he => hb (avoids_iff.mpr fun x hx => (mem_bot F).mp (he ▸ End.mem_eigenspace_iff.mpr hx))

theorem tall_core {f : Dual F V} (hf : f ≠ 0) (hc : Clear T (ker f) ⊥)
    (hn : 1 < finrank F V) : ∃ k : ℕ, 0 < k ∧ Lev f T (k+1) = ⊥ ∧ Tall f T k := by
  obtain ⟨k,hk,hk'⟩ := depth hf T
  have he := eq_bot_iff.mpr (hc (Lev f T (k+1))
    (fun _ hx => lev_head (by omega) hx) (Stable.of_not_tall hk'))
  have hd := hk.dim
  rw [he,finrank_bot] at hd
  exact ⟨k,by omega,he,hk⟩

omit [FiniteDimensional F V] in
theorem deep_out {f : Dual F V} {k : ℕ} {u : V} (hz : Lev f T (k+1) = ⊥)
    (hu : u ∈ Lev f T k) (hu' : f ((T ^ k) u) ≠ 0)
    (hi : Function.Injective T) (ha : a ≠ 0) : T u ∉ (ker f).map (T - a • (1 : End F V)) := by
  rintro ⟨x,hx,he⟩
  change T x - a • x = T u at he
  have he' : T (x-u) = a • x := by rw [map_sub,← he,sub_sub_cancel]
  have hlev : ∀ n ≤ k+1, x-u ∈ Lev f T n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hk : k = 0
      · subst k
        have h0 := hz
        rw [lev_one] at h0
        have hx' : x = 0 := (mem_bot F).mp (h0 ▸ hx)
        have hu0 : u = 0 := hi (by simpa [hx'] using he.symm)
        simp [hx',hu0]
      apply lev_pull (by rw [map_sub,show f x = 0 from hx,lev_head (by omega) hu,sub_self])
      rw [he']
      exact Submodule.smul_mem _ a (by simpa using (Lev f T n).add_mem (ih (by omega)) (lev_le (by omega : n ≤ k) hu))
  have heq : x-u = 0 := (mem_bot F).mp (hz ▸ hlev (k+1) le_rfl)
  rw [heq,map_zero,eq_comm,smul_eq_zero] at he'
  have hx0 := he'.resolve_left ha
  have hu0 : u = 0 := (sub_eq_zero.mp heq).symm.trans hx0
  simp [hu0] at hu'

omit [FiniteDimensional F V] in
theorem normalize_bad {f : Dual F V} {v : V} (hc : Clear T (ker f) ⊥)
    {t : F} (h : ¬ Avoids (T * transvection (t • f) v) a) :
    ∃ x, f x = 1 ∧ T x - a • x = (-t) • T v := by
  rw [avoids_iff] at h
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  have he : T x + (t * f x) • T v = a • x := by simpa [transvection.apply] using hx
  have hz : f x ≠ 0 := fun h0 => hx' (clear_eig hc (show x ∈ ker f from h0) (by simpa [h0] using he))
  refine ⟨(f x)⁻¹ • x,by simp [hz],?_⟩
  rw [map_smul,smul_comm a,← he,smul_add,mul_comm t,mul_smul,inv_smul_smul₀ hz]
  simp

theorem select_reg (hn : 1 < finrank F V) (d : F) (hd : d ≠ 0) (S : Set F) (hs : S.Finite)
    (hz : 0 ∉ S) : ∃ T : End F V, Reg T ∧ det T = d ∧ ∀ a ∈ S, Avoids T a := by
  obtain ⟨T,⟨hi,H,hh,hc⟩,ht,_⟩ := reg_exists F V hn 0 d hd
  obtain ⟨f,hf,rfl⟩ := hh.dual
  obtain ⟨k,hk,he,u,hu,hu'⟩ := tall_core hf hc hn
  let D := fun t : F => T * transvection (t • f) u
  have h1 : ∀ t, det (D t) = d := by
    intro t
    rw [detmul,transvection.det,LinearMap.smul_apply,lev_head hk hu,ht]; simp
  have h2 : ∀ t, Reg (D t) := by
    intro t
    refine ⟨inj_unit (unit_det ((h1 t).trans_ne hd)),_,hh,clear_agree hc ?_⟩
    intro x hx
    simp [D,transvection.apply,show f x = 0 from hx]
  suffices h3 : ∃ t, ∀ a ∈ S, ¬¬ Avoids (D t) a by
    obtain ⟨t,h⟩ := h3
    exact ⟨D t,h2 t,h1 t,fun a ha => not_not.mp (h a ha)⟩
  apply avoid_choice S hs hz (fun a t => ¬Avoids (D t) a)
  intro a ha t s ht hs
  obtain ⟨x,hx,he1⟩ := normalize_bad hc ht
  obtain ⟨y,hy,he2⟩ := normalize_bad hc hs
  by_contra hne
  apply deep_out he hu hu' hi (show a ≠ 0 from fun h0 => hz (h0 ▸ ha))
  apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr (Ne.symm hne))).mp
  refine mem_map.mpr ⟨x-y,by simp [hx,hy],?_⟩
  rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,smul_sub,
    sub_sub_sub_comm,he1,he2,sub_smul]; module
