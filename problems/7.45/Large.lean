module
public import Local
@[expose] public section
noncomputable section

/-
Producing arbitrarily large matrix factors without prescribing their exact
sizes. In a finite triangular subgroup take a_i,c_j with commutator at degree
i+j. Average over the central subgroup H whose polynomial has zero coefficient
at degree n. Select a simple factor detecting the difference between this sum
and its translate by the degree-n central element.

In that factor the products of the sum with the a_i commute with the c_j for
i+j<n, but not for i+j=n. Centralizing successively more of the c_j gives a
strict chain, so the dimension d² of the matrix factor is at least n. Taking
n=m² gives d at least m. The factor projection has an additive, multiplicative
section, which need not preserve the unit.
-/
namespace K745
open Tri Polynomial MonoidAlgebra
open scoped commutatorElement

/- A finite Heisenberg subgroup with a central filtration that distinguishes
   the last antidiagonal from all earlier ones. -/
def low (n : ℕ) : Subgroup V where
  carrier := {v | ∃ p : A, p.coeff n = 0 ∧ v = zz (am p)}
  one_mem' := ⟨0,by simp,by rw [map_zero]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p+q,by rw [Polynomial.coeff_add,hp,hq,zero_add],by simp [zz,mul_mk]⟩
  inv_mem' := by
    rintro _ ⟨p,hp,rfl⟩; exact ⟨-p,by rw [Polynomial.coeff_neg,hp,neg_zero],by simp [inv_mk,zz]⟩

theorem strip (n : ℕ) : ∃ (U : Subgroup V) (_ : Finite U) (H : Subgroup U)
    (a c : ℕ → U) (d : U), d ∉ H ∧ (∀ h ∈ H, ∀ g, Commute h g) ∧
    (∀ i j, i+j < n → ⁅a i,c j⁆ ∈ H) ∧ (∀ i j, i+j = n → ⁅a i,c j⁆ = d) := by
  classical
  let t (i : ℕ) := am (X^i)
  let s := Set.Iic n
  have hs : s.Finite := Set.finite_Iic _
  obtain ⟨U,fu,hU⟩ := localV _ ((((hs.image t).image ax).union ((hs.image t).image cy)).insert (zz (t n)))
  let a (i : ℕ) : U := if h : i ≤ n then
      ⟨ax (t i), hU (.inr (.inl ⟨_,⟨i,h,rfl⟩,rfl⟩))⟩ else 1
  let c (i : ℕ) : U := if h : i ≤ n then
      ⟨cy (t i), hU (.inr (.inr ⟨_,⟨i,h,rfl⟩,rfl⟩))⟩ else 1
  let d : U := ⟨zz (t n),hU (.inl rfl)⟩
  have e (i j) (h : i+j ≤ n) : U.subtype ⁅a i,c j⁆ = zz (t (i+j)) := by
    rw [map_commutatorElement]; dsimp only [a,c]; rw [dite_eq_left (show i ≤ n by omega),dite_eq_left (show j ≤ n by omega)]
    change ⁅ax (t i),cy (t j)⁆ = _; rw [br]; simp only [t,pow_add,map_mul]
  refine ⟨U,fu,(low n).comap U.subtype,a,c,d,?_,?_,?_,?_⟩
  · rintro ⟨p,hp,e⟩
    have eq : (X:A)^n = p := ainj (congrArg Tri.z e)
    rw [← eq,coeff_X_pow_self] at hp; exact one_ne_zero hp
  · rintro h ⟨p,_,hp⟩ g
    apply Commute.of_map U.subtype_injective; rw [hp]; apply central
  · intro i j h; exact ⟨X^(i+j),by simp [coeff_X_pow,ne_of_gt h],e i j h.le⟩
  · intro i j h; apply U.subtype_injective; rw [e _ _ h.le,h]; rfl

variable {U : Type} [Group U] [Fintype U] (H : Subgroup U)

open scoped Classical in
def avg : B U := ∑ h : H, of K U h

theorem fixed_avg (a : U) : of K U a * avg H = avg H ↔ a ∈ H := by
  classical
  constructor
  · intro e; by_contra ha
    have l : (of K U a * avg H).coeff a = 1 := by
      rw [avg,Finset.mul_sum,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Finset.sum_eq_single (1 : H)]
      · simp [of_apply,coeff_single]
      · intro b _ ne
        rw [← map_mul,of_apply,coeff_single]
        exact Finsupp.single_eq_of_ne (fun h => ne (Subtype.ext (mul_left_cancel (h.symm.trans (mul_one _).symm))))
      simp
    have r : (avg H).coeff a = 0 := by
      rw [avg,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]; apply Finset.sum_eq_zero
      intro b _; rw [of_apply,coeff_single]; exact Finsupp.single_eq_of_ne (fun h => ha (h.symm ▸ b.2))
    rw [e,r] at l; exact zero_ne_one l
  intro ha
  rw [avg,Finset.mul_sum]
  simp_rw [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨a,ha⟩ : H)) (fun b => of K U b)

theorem commute_avg (hc : ∀ h ∈ H, ∀ g, Commute h g) (a : U) : Commute (of K U a) (avg H) := by
  classical
  show _ * _ = _ * _
  rw [avg,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => ((hc b b.2 a).symm.map _).eq

omit [Fintype U] in
theorem br_test {T : Type} [Ring T] (f : U →* T) (x : T) (a b : U) (hb : Commute x (f b)) :
    Commute (x*f a) (f b) ↔ x*f ⁅a,b⁆ = x := by
  change x*f a*f b = f b*(x*f a) ↔ _
  have e : ⁅a,b⁆ * (b*a) = a*b := by rw [commutatorElement_def]; group
  have ei : IsUnit (f (b*a)) := (Group.isUnit _).map f
  rw [mul_assoc,← map_mul,hb.symm.left_comm,← map_mul,← e,map_mul,← mul_assoc]
  exact ⟨ei.mul_right_cancel,fun h => by rw [h]⟩

section
variable {F : Type} [Field F] {n d : ℕ}

theorem chain (A C : ℕ → Matrix (Fin d) (Fin d) F)
    (eq : ∀ i j, i+j < n → Commute (A i) (C j))
    (ne : ∀ i j, i+j = n → ¬Commute (A i) (C j)) : n ≤ d*d := by
  let S (k : ℕ) := (Subalgebra.centralizer F (C '' Set.Iio k)).toSubmodule
  have step (k : ℕ) (hk : k < n) : S (k+1) < S k := by
    apply lt_of_le_not_ge
    · exact Subalgebra.centralizer_le F _ _ (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
    intro e
    have h : A (n-k) ∈ S k := by
      apply (Subalgebra.mem_centralizer_iff F).mpr
      rintro _ ⟨j,hj,rfl⟩
      exact (eq _ _ (show n-k+j < n by have : j < k := hj; omega)).symm.eq
    exact ne _ _ (show n-k+k=n by omega) (Commute.symm ((Subalgebra.mem_centralizer_iff F).mp
      (e h) _ ⟨k,Nat.lt_succ_self k,rfl⟩))
  have len (k : ℕ) (hk : k ≤ n) : k + Module.finrank F (S k) ≤ Module.finrank F (S 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Submodule.finrank_lt_finrank_of_lt (step k hk)
      specialize ih (by omega); omega
  have h := (len n le_rfl).trans (S 0).finrank_le
  rw [Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at h; omega

theorem sizeFactor (a c : ℕ → U) (z : U) (hc : ∀ h ∈ H, ∀ g, Commute h g)
    (eq : ∀ i j, i+j < n → ⁅a i,c j⁆ ∈ H) (ne : ∀ i j, i+j = n → ⁅a i,c j⁆ = z)
    (f : B U →+* Matrix (Fin d) (Fin d) F) (hz : f (of K U z * avg H) ≠ f (avg H)) : n ≤ d*d := by
  let g := f.toMonoidHom.comp (of K U)
  have aux i j : Commute (f (avg H) * g (a i)) (g (c j)) ↔ f (of K U ⁅a i,c j⁆ * avg H) = f (avg H) := by
    rw [br_test g _ _ _ ((commute_avg H hc _).symm.map f),(commute_avg H hc _).eq,map_mul]; rfl
  exact chain (fun i => f (avg H)*g (a i)) (fun j => g (c j))
    (fun i j h => (aux i j).mpr (by rw [(fixed_avg H _).mpr (eq i j h)]))
    (fun i j h e => hz (by simpa only [ne i j h] using (aux i j).mp e))
end

structure SectionRing (S T : Type) [Ring S] [Ring T] where
  f : S →+* T
  g : T → S
  add : ∀ a b, g (a+b) = g a + g b
  mul : ∀ a b, g (a*b) = g a * g b
  eq : ∀ a, f (g a) = a

theorem factorSep {S : Type} [Ring S] [Finite S] [CharP S 2] [IsSemisimpleRing S] {x y : S} (h : x ≠ y) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2) (d : ℕ) (_ : NeZero d)
      (r : SectionRing S (Matrix (Fin d) (Fin d) F)), r.f x ≠ r.f y := by
  obtain ⟨n,D,d,inst,ne,⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing S
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (e.injective.ne h)
  let j := (0 : Fin (d i))
  let f := (Pi.evalRingHom _ i).comp e.toRingHom
  have : Function.Surjective (fun t => f t j j) := by
    intro z
    obtain ⟨t,ht⟩ := e.surjective (Pi.single i (Matrix.single j j z))
    exact ⟨t,by change e t i j j = z; rw [ht,Pi.single_eq_same,Matrix.single_apply_same]⟩
  have := Finite.of_surjective _ this
  have : CharP (D i) 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    have h := congrArg (fun t => f t j j) (CharP.cast_eq_zero S 2)
    simpa only [map_natCast,map_zero,Matrix.natCast_apply,↓reduceIte,Matrix.zero_apply] using h
  refine ⟨D i,inferInstance,inferInstance,inferInstance,d i,ne i,⟨f,fun z => e.symm (Pi.single i z),?_,?_,?_⟩,hi⟩
  · intro a b; rw [Pi.single_add,map_add]
  · intro a b; rw [Pi.single_mul,map_mul]
  intro a; change e (e.symm _) i = a; rw [e.apply_symm_apply,Pi.single_eq_same]

theorem large (m : ℕ) : ∃ (U : Subgroup V) (_ : Finite U) (F : Type) (_ : Field F)
    (_ : Finite F) (_ : CharP F 2) (d : ℕ) (_ : NeZero d)
    (_ : SectionRing (B U) (Matrix (Fin d) (Fin d) F)), m ≤ d := by
  obtain ⟨U,_,H,a,c,z,hz,hc,eq,ne⟩ := strip (m*m)
  let _ := Fintype.ofFinite U
  have := semiB U
  have := finiteB U
  have : CharP (B U) 2 := CharP.of_ringHom_of_ne_zero (algebraMap K _) 2 (by decide)
  obtain ⟨F,_,_,_,d,_,r,h⟩ := factorSep (show of K U z * avg H ≠ avg H from mt (fixed_avg H z).mp hz)
  have len := sizeFactor H a c z hc eq ne r.f h
  exact ⟨U,inferInstance,F,inferInstance,inferInstance,inferInstance,d,inferInstance,r,by nlinarith⟩
