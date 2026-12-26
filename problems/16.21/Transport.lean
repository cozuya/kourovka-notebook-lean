module
public import Keys
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v w
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  {U : Type w} [AddCommGroup U] [Module F U]
variable {A T : End F V} {n : ℕ} {x y z w : V} {M N : Mat F}

theorem conj_map {G H : Type*} [Monoid G] [Monoid H] (p : G →* H) {a b : G}
    (h : IsConj a b) : IsConj (p a) (p b) := by
  obtain ⟨e,he⟩ := h
  exact ⟨Units.map p e, show p (e : G) * p a = p b * p (e : G) by
    rw [← map_mul,← map_mul,he.eq]⟩

theorem prod_map {G H : Type*} [Monoid G] [Monoid H] (p : G →* H) {a b : G}
    (h : b ∈ cl a ^ n) : p b ∈ cl (p a) ^ n := by
  induction n generalizing b with
  | zero => simp_all
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp h
    rw [map_mul]
    exact Set.mul_mem_mul (ih hx) (conj_map _ hy)

def Realize (T : End F V) (M : Mat F) :=
  ∃ e : Vec F ≃ₗ[F] V, ∀ x, T (e x) = e (Matrix.toLin' M x)

theorem Realize.det_eq (h : Realize T M) : det T = M.det := by
  obtain ⟨e,he⟩ := h
  exact (det_inter e he).trans (LinearMap.det_toLin' _)

theorem Realize.inj (h : Realize T M) (ht : Function.Injective T) : Function.Injective (Matrix.toLin' M) := by
  obtain ⟨e,he⟩ := h
  exact fun x y hxy => e.injective (ht (by rw [he,he,hxy]))

theorem Realize.strong (hA : Realize A M) (hT : Realize T N)
    (h : Strong (Matrix.toLin' M) n (Matrix.toLin' N)) : Strong A n T := by
  obtain ⟨e,he⟩ := hA
  obtain ⟨p,hp⟩ := hT
  let m := (LinearEquiv.conjAlgEquiv F p).toAlgHom.toRingHom.toMonoidHom
  have hm : ∀ (Y : End F (Vec F)) x, m Y (p x) = p (Y x) := by
    intro Y x
    change p (Y (p.symm (p x))) = _; rw [p.symm_apply_apply]
  have ha : IsConj A (m (Matrix.toLin' M)) := by
    let k := e.symm.trans p
    have h1 : ∀ x, k (e x) = p x := fun x => by simp [k]
    have hh : ∀ x, k (A x) = m (Matrix.toLin' M) (k x) := by
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      rw [he,h1,h1,hm]
    exact ⟨⟨k.toLinearMap,k.symm.toLinearMap,by ext; simp,by ext; simp⟩,show
      k.toLinearMap * A = _ * k.toLinearMap from LinearMap.ext hh⟩
  obtain ⟨l,⟨hl,h1,h2⟩,h3⟩ := h
  refine ⟨l.map m,⟨by simp [hl],?_,?_⟩,?_⟩
  · intro Y hy
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hy
    exact ha.trans (conj_map m (h1 _ hx))
  · rw [← MonoidHom.map_list_prod,h2]
    ext x
    obtain ⟨y,rfl⟩ := p.surjective x
    rw [hp,hm]
  intro b f hf
  have h0 : f.comp p.toLinearMap = 0 := h3 b _ (by
    intro Y hy x
    change f (p (Y x)) = b * f (p x)
    rw [← hm,hf _ (List.mem_map_of_mem hy) _])
  ext x
  obtain ⟨y,rfl⟩ := p.surjective x
  exact congrArg (fun z : Dual F (Vec F) => z y) h0

theorem Four.real (h : Four F x y z w) (hn : finrank F V = 4)
    (he : ∀ v : Vec F, T (linfour x y z w v) = linfour x y z w (Matrix.toLin' M v)) :
    Realize T M := ⟨LinearEquiv.ofBijective _ ⟨h.inj hn,h.surj⟩,he⟩

def duoM (a b : F) : Mat F := !![0,a,0,0; 1,b,0,0; 0,0,0,a; 0,0,1,b]

def lineM (a b c : F) : Mat F := !![a,0,0,0; 0,a,0,0; 0,0,0,b; 0,0,1,c]

def cubeM (a b c d : F) : Mat F := !![a,0,0,0; 0,0,0,b; 0,1,0,c; 0,0,1,d]

def quartM (a b c d : F) : Mat F := !![0,0,0,a; 1,0,0,b; 0,1,0,c; 0,0,1,d]

theorem duo_det (a b : F) : (duoM a b).det = a*a := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,duoM,Matrix.det_fin_three,Fin.succAbove]

theorem line_det (a b c : F) : (lineM a b c).det = -(a*a*b) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,lineM,Matrix.det_fin_three,Fin.succAbove]
  ring

theorem cube_det (a b c d : F) : (cubeM a b c d).det = a*b := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,cubeM,Matrix.det_fin_three,Fin.succAbove]

theorem quart_det (a b c d : F) : (quartM a b c d).det = -a := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,quartM,Matrix.det_fin_three,Fin.succAbove]
  ring

theorem duo_real (h : Four F x (A x) z (A z)) (hn : finrank F V = 4)
    {b c : F} (hx : A (A x) = b • x + c • A x) (hz : A (A z) = b • z + c • A z) :
    Realize A (duoM b c) := by
  apply h.real hn
  intro u
  simp [Matrix.toLin'_apply,linfour,dotProduct,Fin.sum_univ_four,duoM,hx,hz]
  module

theorem line_real (h : Four F x y z (A z)) (hn : finrank F V = 4)
    {a b c : F} (hx : A x = a • x) (hy : A y = a • y) (hz : A (A z) = b • z + c • A z) :
    Realize A (lineM a b c) := by
  apply h.real hn
  intro u
  simp [Matrix.toLin'_apply,linfour,dotProduct,Fin.sum_univ_four,lineM,hx,hy,hz]
  module

theorem cube_real (h : Four F x y (A y) (A (A y))) (hn : finrank F V = 4)
    {a b c d : F} (hx : A x = a • x) (hy : A (A (A y)) = b • y + c • A y + d • A (A y)) :
    Realize A (cubeM a b c d) := by
  apply h.real hn
  intro u
  simp [Matrix.toLin'_apply,linfour,dotProduct,Fin.sum_univ_four,cubeM,hx,hy]
  module

theorem quart_real (h : Four F x (A x) (A (A x)) (A (A (A x)))) (hn : finrank F V = 4)
    {a b c d : F} (hx : A (A (A (A x))) = a • x + b • A x + c • A (A x) + d • A (A (A x))) :
    Realize A (quartM a b c d) := by
  apply h.real hn
  intro u
  simp [Matrix.toLin'_apply,linfour,dotProduct,Fin.sum_univ_four,quartM,hx]
  module
