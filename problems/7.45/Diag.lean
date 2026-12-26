module
public import Mixed
public import Fp
public import Blocks
@[expose] public section
noncomputable section

/-
Finite presentability of the diagonal and scaling group. The two families
of root elements in the triangular groups satisfy Mixed. Each of these finitely
many equations transfers to an approximate map, using an exact lift on the
free abelian scaling group. Solving Mixed then supplies the desired lift on
the semidirect product.
-/
namespace K745
open SemidirectProduct Tri MulAut Filter
open scoped commutatorElement
variable {G W J : Type} [Group G] [Group W]

def point (τ : G →* MulAut W) : G →* MulAut (Idx → W) where
  toFun p :=
    { toFun := fun v i => τ p (v i)
      invFun := fun v i => (τ p).symm (v i)
      left_inv := fun _ => funext fun _ => (τ p).left_inv _
      right_inv := fun _ => funext fun _ => (τ p).right_inv _
      map_mul' := fun _ _ => funext fun _ => map_mul (τ p) _ _ }
  map_one' := DFunLike.ext _ _ fun v => funext fun i => by change τ 1 (v i) = v i; rw [map_one]; rfl
  map_mul' := fun a b => DFunLike.ext _ _ fun v => funext fun i => by
    change τ (a*b) (v i) = τ a (τ b (v i)); rw [map_mul]; rfl

abbrev DP (τ : G →* MulAut W) := SemidirectProduct (Idx → W) G (point τ)
abbrev D := DP τ

theorem point_place (t : G →* MulAut W) (p : G) (i : Idx) (v : W) :
    point t p (place i v) = place i (t p v) := by
  funext j; change t p (place i v j) = _
  by_cases ji : j = i
  · subst j; rw [place_eq,place_eq]
  rw [place_ne ji,place_ne ji,map_one]

def co (i : Idx) : V →* D := inl.comp (place i)
abbrev pp : P →* D := inr

theorem co_cm {i j : Idx} (ij : i ≠ j) (a b : V) : Commute (co i a) (co j b) := (place_cm ij a b).map inl

theorem pp_co (p : P) (i : Idx) (v : V) : conj (pp p) (co i v) = co i (τ p v) := by
  unfold co; rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← point_place τ,inl_aut,map_inv]; rfl

theorem cubeV (v : V) : v*v*v = 1 := by
  have h : (3 : A) = 0 := by simpa using CharP.cast_eq_zero A 3
  have e : (3 : R) = 0 := by simpa [map_ofNat] using congrArg am h
  rw [triple,e,zero_mul,zero_mul,zero_mul,one_mk]

theorem cm_ax (x y : R) : Commute (ax x) (ax y) := by
  show _ * _ = _ * _; rw [← ax_add,← ax_add,add_comm]

theorem cm_cy (x y : R) : Commute (cy x) (cy y) := by
  show _ * _ = _ * _; rw [← cy_add,← cy_add,add_comm]

def aD (i : Idx) := co i (ax 1)
def cD (i : Idx) := co i (cy 1)

theorem rowAX : RowRels ((conj.comp pp).comp pa) aD where
  cube i := by unfold aD; rw [pow_succ,pow_two,← map_mul,← map_mul,cubeV,map_one]
  step i := by
    simp only [MonoidHom.comp_apply,aD,pp_co,tauA,mul_one,← map_mul,← ax_add]
    rw [show leftQ (pa Yq) = Yq from rfl, show leftQ (pa Xq) = Xq from rfl,mon_X,mon_Y]
  cm i j := by
    by_cases e : i = j
    · subst i; exact Commute.refl _
    exact co_cm e _ _
  next i j := by
    simp only [MonoidHom.comp_apply,aD,pp_co,tauA]
    by_cases e : i = j
    · subst i; exact (cm_ax ..).map _
    exact co_cm e _ _

theorem rowCY : RowRels ((conj.comp pp).comp pc) cD where
  cube i := by unfold cD; rw [pow_succ,pow_two,← map_mul,← map_mul,cubeV,map_one]
  step i := by
    simp only [MonoidHom.comp_apply,cD,pp_co,tauC,mul_one,← map_mul,← cy_add]
    rw [show rightQ (pc Yq) = Yq from rfl, show rightQ (pc Xq) = Xq from rfl,mon_X,mon_Y]
  cm i j := by
    by_cases e : i = j
    · subst i; exact Commute.refl _
    exact co_cm e _ _
  next i j := by
    simp only [MonoidHom.comp_apply,cD,pp_co,tauC]
    by_cases e : i = j
    · subst i; exact (cm_cy ..).map _
    exact co_cm e _ _

theorem mixedD : Mixed (conj.comp pp) aD cD where
  ha := rowAX
  hc := rowCY
  af i := by simp only [MonoidHom.comp_apply,aD,pp_co,tauA,show ∀ q, leftQ (pc q) = 1 from fun _ => rfl,
    map_one,mul_one,and_self]
  cf i := by simp only [MonoidHom.comp_apply,cD,pp_co,tauC,show ∀ q, rightQ (pa q) = 1 from fun _ => rfl,
    map_one,mul_one,and_self]
  cross i j ij := co_cm ij _ _
  zfix i := by
    have e (q) : conj (pp (bal q)) ⁅aD i,cD i⁆ = ⁅aD i,cD i⁆ := by
      rw [aD,cD,← map_commutatorElement,br,pp_co,tau]
      have hu : leftQ (bal q) = q := by simp [leftQ,bal,pa,pc]
      have hv : rightQ (bal q) = q⁻¹ := by simp [rightQ,bal,pa,pc]; rfl
      simp [dil,zz,hu,hv,← map_mul]
    exact ⟨e _,e _⟩
  zac i := by
    rw [aD,cD,← map_commutatorElement,br]; exact ⟨(central ..).map _,(central ..).map _⟩

section
variable {I : Type} {l : Filter I} {H : I → Type} [∀ i, Group (H i)]
  (F : Approx D l H) {u : ∀ i, P →* H i} (hu : ∀ p, F.Track (pp p) (fun i => u i p))
include hu

theorem evRow (b : Idx → D) (q : Q →* P) (h : RowRels ((conj.comp pp).comp q) b) :
    ∀ᶠ i in l, RowRels ((conj.comp (u i)).comp q) (F.f i ∘ b) := by
  have c : ∀ᶠ i in l, ∀ j, F.f i (b j) ^ 3 = 1 := eventually_all.mpr fun j =>
    (F.atG _).cube (by simpa [pow_succ] using h.cube j)
  have s : ∀ᶠ i in l, ∀ j, conj (u i (q Yq)) (F.f i (b j)) = F.f i (b j)*conj (u i (q Xq)) (F.f i (b j)) :=
    eventually_all.mpr fun j => ((hu _).cj (F.atG _)).eq ((F.atG _).mul ((hu _).cj (F.atG _))) (h.step j)
  have d : ∀ᶠ i in l, ∀ j k, Commute (F.f i (b j)) (F.f i (b k)) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (F.atG _).cm (F.atG _) (h.cm j k)
  have e : ∀ᶠ i in l, ∀ j k, Commute (F.f i (b j)) (conj (u i (q Xq)) (F.f i (b k))) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (F.atG _).cm ((hu _).cj (F.atG _)) (h.next j k)
  filter_upwards [c,s,d,e] with i a b c d; exact ⟨a,b,c,d⟩

theorem evMix : ∀ᶠ i in l, Mixed (conj.comp (u i)) (F.f i ∘ aD) (F.f i ∘ cD) := by
  have af : ∀ᶠ i in l, ∀ j, conj (u i (pc Xq)) (F.f i (aD j)) = F.f i (aD j) ∧
      conj (u i (pc Yq)) (F.f i (aD j)) = F.f i (aD j) := by
    refine eventually_all.mpr fun j => ?_
    exact (((hu _).cj (F.atG _)).eq (F.atG _) (mixedD.af j).1).and
      (((hu _).cj (F.atG _)).eq (F.atG _) (mixedD.af j).2)
  have cf : ∀ᶠ i in l, ∀ j, conj (u i (pa Xq)) (F.f i (cD j)) = F.f i (cD j) ∧
      conj (u i (pa Yq)) (F.f i (cD j)) = F.f i (cD j) := by
    refine eventually_all.mpr fun j => ?_
    exact (((hu _).cj (F.atG _)).eq (F.atG _) (mixedD.cf j).1).and
      (((hu _).cj (F.atG _)).eq (F.atG _) (mixedD.cf j).2)
  let z i j := ⁅F.f i (aD j),F.f i (cD j)⁆
  have hz j : F.Track ⁅aD j,cD j⁆ (fun i => z i j) := (F.atG _).br (F.atG _)
  have zf : ∀ᶠ i in l, ∀ j, conj (u i (bal Xq)) (z i j) = z i j ∧
      conj (u i (bal Yq)) (z i j) = z i j := eventually_all.mpr fun j =>
    (((hu _).cj (hz j)).eq (hz j) (mixedD.zfix j).1).and (((hu _).cj (hz j)).eq (hz j) (mixedD.zfix j).2)
  have zc : ∀ᶠ i in l, ∀ j, Commute (z i j) (F.f i (aD j)) ∧ Commute (z i j) (F.f i (cD j)) :=
    eventually_all.mpr fun j => ((hz j).cm (F.atG _) (mixedD.zac j).1).and ((hz j).cm (F.atG _) (mixedD.zac j).2)
  have cross : ∀ᶠ i in l, ∀ j k, j ≠ k → Commute (F.f i (aD j)) (F.f i (cD k)) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun jk =>
      (F.atG _).cm (F.atG _) (mixedD.cross j k jk)
  filter_upwards [evRow F hu _ _ rowAX,evRow F hu _ _ rowCY,af,cf,cross,zf,zc] with i a b c d e f g
  exact ⟨a,b,c,d,e,f,g⟩
end

theorem fpD : FP D := by
  let x : Idx ⊕ Idx → Idx → V := Sum.elim (fun i => place i (ax 1)) (fun i => place i (cy 1))
  refine semiFP (point τ) fpFree x ?_ ?_
  · intro S h
    refine place_gen S ?_
    intro i
    apply vgen (S.comap (place i))
    · intro p; change place i (τ p (ax 1)) ∈ S; rw [← point_place]; exact h p (.inl i)
    · intro p; change place i (τ p (cy 1)) ∈ S; rw [← point_place]; exact h p (.inr i)
  intro I l H _ F u hu
  filter_upwards [evMix F hu] with i e
  obtain ⟨g,hg,hc,he⟩ := solveMixed e
  refine ⟨join g hc,?_,?_⟩
  · rintro (j|j)
    · exact (join_place g hc j _).trans (hg j).1
    · exact (join_place g hc j _).trans (hg j).2
  intro p
  have t : (join g hc).comp (point τ p).toMonoidHom = (conj (u i p)).toMonoidHom.comp (join g hc) := by
    apply MonoidHom.pi_ext
    intro j v
    change join g hc (point τ p (place j v)) = conj (u i p) (join g hc (place j v))
    rw [point_place,join_place,join_place]; exact (he p j v).symm
  exact DFunLike.congr_fun t
