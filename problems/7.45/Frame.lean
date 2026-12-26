module
public import Action
@[expose] public section
noncomputable section

/-
Extending the scalar root system in a candidate presentation. Duplicating
coordinate j into i parametrizes the stabilizer of the scalar root ij. Thus
the image of that root under conjugation depends only on the ratio of these
two coordinates. Simultaneous conjugation gives the relations on single
basis terms. Extend by additivity and apply rigidity to get a homomorphism
on the actual elementary group.
-/
namespace K745
open SemidirectProduct MulAut MonoidAlgebra
open scoped commutatorElement
variable {G : Type} [Group G] {i j k l : Idx}

def dup (i j : Idx) : D →* D where
  toFun d := ⟨fun k => d.left (if k = i then j else k),d.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem dup_eq (ij : i ≠ j) (d : D) : (dup i j d).left i = (dup i j d).left j := by
  simp [dup,ij.symm]

theorem co_decomp (i j : Idx) (d : D) : d = co i (d.left i*(d.left j)⁻¹)*dup i j d := by
  apply SemidirectProduct.ext
  · funext k
    change d.left k = place i _ k * τ 1 (d.left (if k = i then j else k))
    rw [map_one,MulAut.one_apply]
    by_cases ki : k = i
    · subst k; rw [place_eq,ite_eq_left rfl,inv_mul_cancel_right]
    rw [place_ne ki,ite_eq_right ki,one_mul]
  · exact (one_mul _).symm

variable (s : ST Idx K G) (u : D →* G)
def Fixed : Prop := ∀ i j, i ≠ j → ∀ a d, Commute (u (dup i j d)) (s.x i j a)

def y (i j : Idx) (v : V) (a : K) := conj (u (co i v)) (s.x i j a)

theorem y_one (i j : Idx) (a : K) : y s u i j 1 a = s.x i j a := by simp [y]

variable {s u} (h : Fixed s u)
include h

theorem ym (ij : i ≠ j) (d : D) (a : K) :
    conj (u d) (s.x i j a) = y s u i j (d.left i * (d.left j)⁻¹) a := by
  conv => lhs; rw [co_decomp i j d,map_mul,cj_mul,cj (h i j ij a d)]
  rfl

theorem yact (ij : i ≠ j) (d : D) (v : V) (a : K) :
    conj (u d) (y s u i j v a) = y s u i j (d.left i * τ d.right v * (d.left j)⁻¹) a := by
  conv => lhs; rw [y,← cj_mul,← map_mul,ym h ij]
  rw [mul_left,Pi.mul_apply,Pi.mul_apply]
  change y s u i j (d.left i * τ d.right (place i v i) * (d.left j * τ d.right (place i v j))⁻¹) _ = _
  rw [place_eq,place_ne ij.symm,map_one,mul_one]

theorem ybr (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (v w : V) (a b : K) :
    ⁅y s u i j v a,y s u j k w b⁆ = y s u i k (v*w) (a*b) := by
  let d := co i v * co k w⁻¹
  have e (l : Idx) : d.left l = place i v l * place k w⁻¹ l := by
    change _ * τ 1 _ = _; rw [map_one]; rfl
  have t := congrArg (conj (u d)) (s.br ij jk ik a b)
  rwa [map_commutatorElement,ym h ij,ym h jk,ym h ik,e i,e j,e k,place_eq,place_ne ik,
    place_ne ij.symm,place_ne jk,place_ne ik.symm,place_eq,one_mul,one_mul,mul_one,inv_one,one_mul,inv_inv,
    mul_one] at t

theorem ycm' (ij : i ≠ j) (kl : k ≠ l) (jk : j ≠ k) (il : i ≠ l) (ne : i ≠ k ∨ j ≠ l)
    (v w : V) (a b : K) : Commute (y s u i j v a) (y s u k l w b) := by
  by_cases ik : i = k
  · subst k
    have jl := ne.resolve_left (not_not.mpr rfl)
    let d : D := inl (place j v⁻¹ * place l w⁻¹)
    have t := (s.cm ij kl jk il a b).map (conj (u d))
    rw [ym h ij,ym h kl] at t
    have e (p) : d.left p = place j v⁻¹ p * place l w⁻¹ p := rfl
    simpa only [e,place_ne ij,place_ne il,place_ne jl,place_ne jl.symm,place_eq,one_mul,mul_one,inv_inv] using t
  let d : D := inl (place i v * place k w)
  have t := (s.cm ij kl jk il a b).map (conj (u d))
  rw [ym h ij,ym h kl] at t
  have e (p) : d.left p = place i v p * place k w p := rfl
  simpa only [e,place_ne ij.symm,place_ne kl.symm,place_ne jk,place_ne il.symm,place_ne ik,
    place_ne (Ne.symm ik),place_eq,one_mul,mul_one,inv_one] using t

theorem ycm (ij : i ≠ j) (kl : k ≠ l) (jk : j ≠ k) (il : i ≠ l)
    (v w : V) (a b : K) : Commute (y s u i j v a) (y s u k l w b) := by
  by_cases ne : i ≠ k ∨ j ≠ l
  · exact ycm' h ij kl jk il ne _ _ _ _
  push Not at ne; obtain ⟨rfl,rfl⟩ := ne
  obtain ⟨m,im,jm,_⟩ := spare i j i j
  have e := ybr h im jm.symm ij 1 w 1 b
  rw [one_mul,one_mul] at e
  rw [← e]
  exact cm_br (ycm' h ij im ij.symm im (.inr jm) _ _ _ _)
    (ycm' h ij jm.symm jm ij (.inl im) _ _ _ _)

theorem extendST : ∃ r : ST Idx (B V) G, ∀ i j, i ≠ j → ∀ v a, r.x i j (atom v a) = y s u i j v a := by
  have ex (i j : Idx) : ∃ f : B V → G, (∀ x z, f (x+z) = f x * f z) ∧
      (i ≠ j → ∀ v a, f (atom v a) = y s u i j v a) := by
    by_cases ij : i = j
    · exact ⟨fun _ => 1,by simp,by simp [ij]⟩
    obtain ⟨f,fa,fs⟩ := fsLift (y s u i j) (fun v a b => by rw [y,s.add ij,map_mul]; rfl)
      (ycm h ij ij (Ne.symm ij) ij)
    exact ⟨fun b => f b.coeff,fun _ _ => fa _ _,fun _ v a => fs _ _⟩
  choose f fa fs using ex
  have cm {i j k l} (ij : i ≠ j) (kl : k ≠ l) (jk : j ≠ k) (il : i ≠ l) (a b : B V) :
      Commute (f i j a) (f k l b) := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [addzero (fa i j)]; exact Commute.one_left _
    | add a b ha hb => rw [fa]; exact ha.mul_left hb
    | single v a =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => rw [addzero (fa k l)]; exact Commute.one_right _
      | add a b ha hb => rw [fa]; exact ha.mul_right hb
      | single w b => rw [fs _ _ ij,fs _ _ kl]; exact ycm h ij kl jk il _ _ _ _
  refine ⟨⟨f,fun {i j} _ => fa i j,@cm,?_⟩,fs⟩
  intro i j k ij jk ik a b
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [addzero (fa i j),addzero (fa i k),commutatorElement_def]
  | add a c ha hc =>
    rw [add_comm a c,fa,br_mul (by rw [ha]; exact cm ij ik ij.symm ik _ _),ha,hc,add_mul,add_comm (c*b),fa]
  | single v a =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp [addzero (fa j k),addzero (fa i k),commutatorElement_def]
    | add b c hb hc =>
      rw [fa,mul_br (by rw [hc]; exact cm jk ik ik.symm jk _ _),hb,hc,mul_add,fa]
    | single w b =>
      rw [single_mul_single,fs _ _ ij,fs _ _ jk,fs _ _ ik,ybr h ij jk ik]

theorem solveFrame : ∃ v : E V →* G, (∀ i j, i ≠ j → ∀ a, v (rt i j (atom 1 a)) = s.x i j a) ∧
    ∀ d x, v (sigma τ d x) = conj (u d) (v x) := by
  obtain ⟨r,hr⟩ := extendST h
  obtain ⟨v,hv⟩ := r.extend rigidB
  refine ⟨v,?_,?_⟩
  · intro i j ij a; rw [hv _ _ ij,hr _ _ ij,y_one]
  intro d
  have e : v.comp (sigma τ d).toMonoidHom = (conj (u d)).toMonoidHom.comp v := by
    apply extBasis; intro i j ij w a
    change v (sigma τ d (rt i j (atom w a))) = conj (u d) (v (rt i j (atom w a)))
    rw [sigma_rt _ _ ij,hv _ _ ij,hv _ _ ij,hr _ _ ij,hr _ _ ij,yact h ij]
  exact DFunLike.congr_fun e
