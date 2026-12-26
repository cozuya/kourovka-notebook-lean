module
public import Kourovka.Board

@[expose] public section
namespace K559
universe v
open Equiv Route
variable {K H D R X : Type v} [Group H] [Group K] [Group D] [Group R]
variable {A B : Subgroup H} {g : H} {F : Frame A B g K} {p q n : ℕ}

namespace Frame

theorem finite_test [Fact p.Prime] [Finite D] (hp : IsPGroup p D) (j : D →* K) (t : K)
    (hj : Function.Injective j) (ht : ∀ n, short j t n) (s : Set K) (hs : s.Finite) :
    ∃ (R : Type v) (_ : Group R) (_ : Finite R) (f : spanGen j t →* R),
      IsPGroup p R ∧ Test (spanGen j t).subtype s f := by
  let S := Set.image2 (fun a b : K => a * b⁻¹) s s
  have hf : S.Finite := hs.image2 _ hs
  obtain ⟨R,gR,hR,f,hp',he⟩ := separate hp j t hj ht ((spanGen j t).subtype ⁻¹' S)
    (hf.preimage Subtype.coe_injective.injOn)
  refine ⟨R,gR,hR,f,hp',Subtype.coe_injective,?_⟩
  intro d hd x hx hy
  have eq : d = 1 := he d ⟨_,hy,x,hx,mul_inv_cancel_right _ _⟩ hd
  rw [eq, map_one]

theorem ball_bound (F : Frame A B g K) [Finite H] [Finite F.W] (n) :
    Nat.card (F.ball n) ≤ Nat.card {x // F.Small x} ^ n := by
  let hsma : Finite {x // F.Small x} := F.small_finite.to_subtype
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    let hbal : Finite (F.ball n) := (F.ball_finite n).to_subtype
    let f : {x // F.Small x} × (F.ball n) → F.ball (n+1) :=
      fun x => ⟨_, x.1.property.push x.2.property⟩
    have hf : Function.Surjective f := by
      rintro ⟨z,y,hy,x,hx,rfl⟩
      exact ⟨(⟨y,hy⟩,⟨x,hx⟩),rfl⟩
    refine (Nat.card_le_card_of_surjective f hf).trans ?_
    rw [Nat.card_prod,pow_succ']
    exact Nat.mul_le_mul_left _ ih

theorem palette (F : Frame A B g K) [Finite H] [Finite F.W] :
    ∃ c n : ℕ, Nat.card (F.ball (size n+6)) ^ 2 < c ∧ Nonempty (Priority F (Fin c) n) := by
  let s := Nat.card {x // F.Small x}
  obtain ⟨m,n,hm,hn,hl,hc⟩ := params (s^2) (Nat.card (F.W × F.ball 4))
  obtain ⟨a⟩ := first (F := F) (2^m)
  obtain ⟨b⟩ := shrink a hm le_rfl
  obtain ⟨d⟩ := shrink b hn hl
  let k := (n*2)^Nat.card (F.W × F.ball 4)
  refine ⟨2^m,k,?_,⟨⟨fun L => (d.val L).val,fun L => (d.val L).isLt,
    fun L w hw => congrArg Fin.val (d.stable L w hw),
    fun h => congrArg Fin.val (d.reads h),fun L h k hk hn he => d.adj L h k hk hn (Fin.ext he)⟩⟩⟩
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (F.ball_bound _) _)
  apply lt_of_le_of_lt _ hc
  have hpos : 0 < s := by
    let hsma : Finite {x // F.Small x} := F.small_finite.to_subtype
    have : Nonempty {x // F.Small x} := ⟨1,.one F⟩
    exact Nat.card_pos
  change (s ^ (size k + 6)) ^ 2 ≤ (s ^ 2) ^ (2 * size k)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right hpos (by unfold size; omega)

variable {c : ℕ}

theorem join_action [Finite D] (L : X → K → Fin c) (hL : ∀ x, F.Clear (size n+6) (L x))
    (j : D →* K) (hj : Function.Injective j) (hs : ∀ d, F.Small (j d))
    (t : K) (ht : ∀ x ∈ F.ball (size n), t*x ∈ F.ball (size n+2))
    (a : D →* Perm X) (ha : ∀ d x, F.Same (size n+3) (L (a d x)) (look (L x) (j d⁻¹)))
    (f : spanGen j t →* R) (hp : IsPGroup p R) (ρ : R →* Perm X)
    (hρ : ∀ d x k, k ∈ F.ball (size n+6) → d.val * k ∈ F.ball (size n+6) →
      L (ρ (f d)⁻¹ x) k = L x (d.val * k)) :
    ∃ (P : Subgroup (Perm X)) (v : Perm X), IsPGroup p P ∧ v ∈ P ∧ (∀ u, a u ∈ P) ∧
      ∀ x, F.Same (size n) (L (v x)) (look (L x) t) := by
  let u := j.codRestrict (spanGen j t) (fun d =>
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self d)))
  have hu (d : D) (x : X) : F.Same (size n + 3) (L ((ρ.comp (f.comp u)) d x))
      (look (L x) (j d⁻¹)) := by
    intro k hk
    have h := hρ (u d⁻¹) x k (grow (by omega) hk)
      (grow (by omega) ((hs d⁻¹).push hk))
    rw [← map_inv f,← map_inv u,inv_inv] at h
    exact h
  obtain ⟨e,he,hd⟩ := align j hj hs (fun x => (hL x).cut (by omega)) _ _ hu ha
  let b := (carry e).comp ρ
  let z : spanGen j t := ⟨t,Subgroup.subset_closure (Set.mem_insert _ _)⟩
  refine ⟨b.range, b (f z)⁻¹, hp.of_surjective _ b.rangeRestrict_surjective,
    MonoidHom.mem_range.mpr ⟨_,rfl⟩,fun d => MonoidHom.mem_range.mpr ⟨f (u d),hd d⟩,?_⟩
  intro x
  apply ((he (ρ (f z)⁻¹ (e.symm x))).cut (by omega)).trans
  intro k hk
  have h1 := ht k hk
  rw [hρ _ _ _ (grow (by omega) hk) (grow (by omega) h1)]
  have h2 := he (e.symm x)
  rw [apply_symm_apply] at h2
  exact (h2.symm (ht k hk))

theorem initial [Finite H] [Finite F.W] [Fact p.Prime] [Fact q.Prime]
    (hp : IsPGroup p A) (hq : IsPGroup q B)
    (hl : ∀ n, short (F.f.comp A.subtype) F.t n)
    (hr : ∀ n, short (F.f.comp B.subtype) F.s n) :
    ∃ (I : Type) (n : ℕ) (_ : Priority F I n) (X : Type v) (_ : Finite X) (_ : Nonempty X),
      Nonempty (Atlas F p q X I n) := by
  classical
  obtain ⟨c,n,hc,⟨pr⟩⟩ := F.palette
  let S := F.ball (size n+6)
  have hs : S.Finite := F.ball_finite _
  let fs : Finite S := hs.to_subtype
  obtain ⟨P,gP,hP,f,hp',hf⟩ := finite_test hp _ _ (F.inj.comp Subtype.coe_injective) hl S hs
  obtain ⟨Q,gQ,hQ,l,hq',hl'⟩ := finite_test hq _ _ (F.inj.comp Subtype.coe_injective) hr S hs
  let M := H × P × Q
  let X := Samples M c
  have hH : Test F.f S (MonoidHom.id H) := ⟨F.inj,fun d hd _ _ _ =>
    (congrArg F.f (show d = 1 from hd)).trans (map_one _)⟩
  obtain ⟨u,hu,_⟩ := hH.charts hc
  let L : X → K → Fin c := readAt (u 1)
  have hL (x : X) : F.Clear (size n+6) (L x) := fun _ ha _ hb eq => hu 1 ha hb (x.2.injective eq)
  obtain ⟨a,ha⟩ := sample hH hc (u 1) (hu 1) (MonoidHom.inl H (P × Q)) (MonoidHom.fst _ _) (fun _ => rfl)
  obtain ⟨b,hb⟩ := sample hf hc (u 1) (hu 1)
    ((MonoidHom.inr H (P × Q)).comp (MonoidHom.inl P Q))
    ((MonoidHom.fst P Q).comp (MonoidHom.snd H _)) (fun _ => rfl)
  obtain ⟨d,hd⟩ := sample hl' hc (u 1) (hu 1)
    ((MonoidHom.inr H (P × Q)).comp (MonoidHom.inr P Q))
    ((MonoidHom.snd P Q).comp (MonoidHom.snd H _)) (fun _ => rfl)
  have hx (w : H) (x : X) : F.Same (size n + 3) (L (a w x)) (look (L x) (F.f w⁻¹)) := by
    intro k hk
    have h := ha w⁻¹ x k (grow (by omega) hk)
      (grow (by omega) ((Small.h w⁻¹).push hk))
    rw [MonoidHom.id_apply,inv_inv] at h
    exact h
  obtain ⟨U,t,hU,ht,ha',hat⟩ := join_action L hL (F.f.comp A.subtype)
    (F.inj.comp Subtype.coe_injective) (fun _ => .h _) F.t
    (fun _ hk => grow (by omega) (Small.t.push hk)) (a.comp A.subtype) (fun w => hx w.val) f hp' b hb
  obtain ⟨V,s,hV,ht',hb',has⟩ := join_action L hL (F.f.comp B.subtype)
    (F.inj.comp Subtype.coe_injective) (fun _ => .h _) F.s
    (fun _ hk => by rw [Frame.s,mul_assoc]; exact (Small.h _).push (Small.t.push hk))
    (a.comp B.subtype) (fun w => hx w.val) l hq' d hd
  exact ⟨Fin c,n,pr,X,inferInstance,inferInstance,⟨⟨⟨a,U,V,hU,hV,fun x h => ha' ⟨x,h⟩,
    fun x h => hb' ⟨x,h⟩,t,s,ht,ht'⟩, L,fun x => (hL x).cut (by omega),
    fun w x => (hx w x).cut (by omega),hat,has⟩⟩⟩
end Frame
end K559
