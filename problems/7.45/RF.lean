module
public import Reduction
@[expose] public section
noncomputable section

/-
Residual finiteness of the specified semidirect product. Specialization
respects both actions and reduces the matrix and diagonal components to
finite groups. A nontrivial scaling component can instead be separated by a
cyclic quotient of a coordinate of the free abelian group.
-/
namespace K745
open SemidirectProduct MonoidAlgebra
variable {F : Type} [Field F]

def redP (f : R →+* F) : P →* MulAut (Tri F) :=
  Tri.aut.comp (((Units.map f.toMonoidHom).comp (unitsQ.comp leftQ)).prod
    ((Units.map f.toMonoidHom).comp (unitsQ.comp rightQ)))

theorem red_eq (f : R →+* F) (p : P) (v : V) :
    Tri.map f (τ p v) = redP f p (Tri.map f v) := by
  change Tri.map f (Tri.dil _ _ _) = Tri.dil (f (mon (leftQ p))) (f (mon (rightQ p))) (Tri.map f v)
  simp [Tri.map,Tri.dil,mon]

abbrev actF (F : Type) [Field F] := MonoidHom.id (MulAut (Tri F))

def redD (f : R →+* F) : D →* DP (actF F) where
  toFun d := ⟨fun i => Tri.map f (d.left i),redP f d.right⟩
  map_one' := SemidirectProduct.ext (funext fun _ => map_one _) (map_one _)
  map_mul' d e := SemidirectProduct.ext (funext fun i => by
    change Tri.map f (d.left i * τ d.right (e.left i)) = _; rw [map_mul,red_eq]; rfl) (map_mul _ _ _)

def redE (f : R →+* F) := via (mapDomainRingHom K (Tri.map f))

theorem redE_rt (f : R →+* F) {i j} (ij : i ≠ j) (v : V) (a : K) :
    redE f (rt i j (atom v a)) = rt i j (atom (Tri.map f v) a) := by
  rw [redE,via_rt _ ij,mapDomainRingHom_apply,mapDomain_single]

theorem red_comm (f : R →+* F) (d : D) (g : E V) :
    redE f (sigma τ d g) = sigma (actF F) (redD f d) (redE f g) := by
  suffices (redE f).comp (sigma τ d).toMonoidHom =
      (sigma (actF F) (redD f d)).toMonoidHom.comp (redE f) from DFunLike.congr_fun this g
  apply extBasis; intro i j ij v a
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,redE_rt f ij,sigma_rt _ _ ij,map_mul,map_inv,red_eq]
  rfl

def red (f : R →+* F) : Big →* Total (actF F) where
  toFun g := ⟨redE f g.left,redD f g.right⟩
  map_one' := SemidirectProduct.ext (map_one _) (map_one _)
  map_mul' g h := SemidirectProduct.ext (by
    change redE f (g.left * sigma τ g.right h.left) = _
    rw [map_mul,red_comm]; rfl) (map_mul _ _ _)

theorem redFinite (F : Type) [Field F] [Finite F] : Finite (Total (actF F)) := by
  have : Finite (MulAut (Tri F)) := Finite.of_injective (fun f : MulAut (Tri F) => (⇑f)) DFunLike.coe_injective
  have : Finite (DP (actF F)) := Finite.of_injective _ SemidirectProduct.equivProd.injective
  have : Finite (B (Tri F)) := finiteB _
  have : Finite (E (Tri F)) := Finite.of_injective _ injM
  exact Finite.of_injective _ SemidirectProduct.equivProd.injective

def Seen (g : Big) := ∃ (W : Type) (_ : Group W) (q : Big →* W), Finite W ∧ q g ≠ 1

theorem seeP (g : Big) (h : g.right.right ≠ 1) : Seen g := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let n := (g.right.right i).toAdd.natAbs + 1
  let _ : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let f := (Pi.evalMonoidHom (fun _ : Fin 4 => L) i).comp
    ((rightHom (φ := point τ)).comp (rightHom (φ := sigma τ)))
  refine ⟨Multiplicative (ZMod n),inferInstance,(AddMonoidHom.toMultiplicative (Int.castAddHom _)).comp f,
    inferInstance,?_⟩
  intro e
  change ((g.right.right i).toAdd : ZMod n) = 0 at e
  have ne : (g.right.right i).toAdd ≠ 0 := fun h => hi (congrArg Multiplicative.ofAdd h)
  have b := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e) ne
  rw [Int.natAbs_natCast] at b; exact Nat.not_succ_le_self _ b

theorem seeD (g : Big) (h : g.right.left ≠ 1) : Seen g := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨F,_,f,hF,e⟩ := injV _ (Set.finite_singleton (1 : V) |>.insert (g.right.left i))
  refine ⟨_,inferInstance,red f,redFinite _,?_⟩
  intro k
  have t := congrArg (fun g : Total (actF F) => g.right.left i) k
  exact hi (e (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    (show Tri.map f (g.right.left i) = Tri.map f 1 from t.trans (map_one _).symm))

theorem seeE (g : Big) (h : g.left ≠ 1) : Seen g := by
  have ne : valM g.left ≠ 1 := fun e => h (injM (e.trans (map_one _).symm))
  obtain ⟨i,j,ij⟩ : ∃ i j, valM g.left i j ≠ (1 : Mat (B V)) i j := by
    by_contra! h; exact ne (Matrix.ext h)
  obtain ⟨F,_,f,hF,e⟩ := sepB _ (sub_ne_zero.mpr ij)
  refine ⟨_,inferInstance,red f,redFinite _,?_⟩
  intro k
  have t : redE f g.left = 1 := congrArg SemidirectProduct.left k
  let a := mapDomainRingHom K (Tri.map f)
  have z : a.mapMatrix (valM g.left) = a.mapMatrix 1 := by rw [← via_val]; exact (congrArg valM t).trans (by simp)
  apply e; rw [map_sub,sub_eq_zero]; exact congrArg (fun m : Mat (B (Tri F)) => m i j) z

theorem rfBig (g : Big) (h : g ≠ 1) : ∃ (W : Type) (_ : Group W) (q : Big →* W),
    Finite W ∧ Function.Surjective q ∧ q g ≠ 1 := by
  have s : Seen g := by
    by_cases a : g.left = 1
    · by_cases b : g.right.left = 1
      · exact seeP g (fun e => h (SemidirectProduct.ext a (SemidirectProduct.ext b e)))
      exact seeD g b
    exact seeE g a
  obtain ⟨W,_,q,_,e⟩ := s
  exact ⟨q.range,inferInstance,q.rangeRestrict,inferInstance,q.rangeRestrict_surjective,
    fun h => e (congrArg Subtype.val h)⟩
