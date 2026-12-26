module
public import Quad
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  {U : Type w} [AddCommGroup U] [Module F U]
variable {A T : End F V} {n k : ℕ} {x y z w : V} {L H W : Submodule F V} {a b c d : F}

def linfour (x y z w : V) : (Fin 4 → F) →ₗ[F] V where
  toFun v := v 0 • x + v 1 • y + v 2 • z + v 3 • w
  map_add' v v' := by simp [add_smul]; abel
  map_smul' t v := by simp [smul_add,mul_smul]

theorem Four.surj (h : Four F x y z w) : Function.Surjective (linfour (F := F) x y z w) := by
  intro v
  obtain ⟨i,j,k,l,he⟩ := h v
  exact ⟨![i,j,k,l],he⟩

theorem Four.ext {M N : V →ₗ[F] U} (h : Four F x y z w)
    (h1 : M x = N x) (h2 : M y = N y) (h3 : M z = N z) (h4 : M w = N w) : M = N := by
  ext v
  obtain ⟨i,j,k,l,rfl⟩ := h v
  rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h1,h2,h3,h4]
  simp only [map_add,map_smul]

theorem Four.incl {M : Submodule F V} (h : Four F x y z w) (h1 : x ∈ M) (h2 : y ∈ M)
    (h3 : z ∈ M) (h4 : w ∈ M) : M = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨i,j,k,l,rfl⟩ := h v
  exact M.add_mem (M.add_mem (M.add_mem (M.smul_mem _ h1) (M.smul_mem _ h2))
    (M.smul_mem _ h3)) (M.smul_mem _ h4)

variable [FiniteDimensional F V]

omit [FiniteDimensional F V] in
theorem Four.inj (h : Four F x y z w) (hn : finrank F V = 4) :
    Function.Injective (linfour (F := F) x y z w) := by
  rw [← ker_eq_bot,← Submodule.finrank_eq_zero]
  have hd := (linfour (F := F) x y z w).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h.surj,finrank_top,hn,finrank_pi,Fintype.card_fin] at hd
  omega

omit [FiniteDimensional F V] in
theorem Four.assign (h : Four F x y z w) (hn : finrank F V = 4) (p q r s : U) :
    ∃ D : V →ₗ[F] U, D x = p ∧ D y = q ∧ D z = r ∧ D w = s := by
  let e := LinearEquiv.ofBijective (linfour (F := F) x y z w) ⟨h.inj hn,h.surj⟩
  let D := (linfour (F := F) p q r s).comp e.symm.toLinearMap
  have he : ∀ v : Fin 4 → F, D (linfour x y z w v) = linfour p q r s v := by
    intro v
    change linfour p q r s (e.symm (e v)) = _
    rw [e.symm_apply_apply]
  exact ⟨D,by simpa [linfour] using he ![1,0,0,0],by simpa [linfour] using he ![0,1,0,0],
    by simpa [linfour] using he ![0,0,1,0],by simpa [linfour] using he ![0,0,0,1]⟩

theorem Reg.sub_clear (hr : Reg T) (hs : Stable T H) (hd : 0 < finrank F H) : Reg (T.restrict hs) := by
  obtain ⟨hi,K,hk,hc⟩ := hr
  obtain ⟨f,hf,rfl⟩ := hk.dual
  let g := f.comp H.subtype
  have hg : g ≠ 0 := by
    intro he
    have hle : H ≤ ker f := fun x hx => show g ⟨x,hx⟩ = 0 by rw [he]; rfl
    have h0 := Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr (hc H hle hs))
    omega
  refine ⟨(ext_sub hs).inj H.subtype_injective hi,_,hyp_kernel hg,?_⟩
  intro M hm hst x hx
  have hle : M.map H.subtype ≤ ker f := by rintro _ ⟨v,hv,rfl⟩; exact hm hv
  have hst' : Stable T (M.map H.subtype) := by
    rintro _ ⟨y,hy,rfl⟩
    exact mem_map_of_mem (hst _ hy)
  exact (mem_bot F).mpr (Subtype.ext (show H.subtype x = 0 from hc _ hle hst' (mem_map_of_mem hx)))

theorem Reg.avoid_sub (hr : Reg T) (hs : Stable T H) (hx : T x = a • x) (hx' : x ∉ H) :
    Avoids (T.restrict hs) a := by
  obtain ⟨hi,K,hk,hc⟩ := hr
  obtain ⟨f,hf,rfl⟩ := hk.dual
  have hx0 : f x ≠ 0 := fun h0 => hx' (by rw [clear_eig hc h0 hx]; exact zero_mem _)
  apply avoids_iff.mpr
  intro y hy
  let b := f y / f x
  have hmem : (y : V) - b • x ∈ ker f := by simp [b,div_mul_cancel₀ _ hx0]
  have he : T y = a • (y : V) := congrArg Subtype.val hy
  have he' : (y : V) = b • x := sub_eq_zero.mp (clear_eig hc hmem (a := a)
    (by rw [map_sub,he,map_smul,hx,smul_sub,smul_comm b]))
  have hb : b = 0 := by
    by_contra hn; exact hx' ((H.smul_mem_iff hn).mp (he' ▸ y.property))
  exact Subtype.ext (by simpa [hb] using he')

theorem reg_split (hr : Reg A) (hn : 2 < finrank F V) (hx : A x = a • x)
    (hs : Stable A H) (hh : Hyp H ⊤) (hx' : x ∉ H) (ht : NS T) (hi : Function.Injective T)
    (hd : det T = det A * det A) : T ∈ cl A * cl A := by
  have hdim := (slot_sub hh).dim
  have hc := hr.sub_clear hs (by omega)
  have hax : x ∉ range H.subtype := by rwa [range_subtype]
  obtain ⟨e,he⟩ := (slot_sub hh).coords hax
  have heq := det_inter e (block_formula (ext_sub hs) (v := x) (a := a) (y := 0) (by simpa) he)
  rw [det_block hc.1] at heq
  exact split_cover (slot_sub hh) (ext_sub hs) heq hc (hr.avoid_sub hs hx hx') hr ht hi hd
