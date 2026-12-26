module
public import Mathlib

@[expose] public section

-- Word
namespace Kourovka961
open FreeGroup (lift of lift_unique)

variable {G H : Type*} [Group G] [Group H] {ι : Type*}

theorem kill {x : G} {m n : ℕ} (h : m.Coprime n) (hm : x ^ m = 1) (hn : x ^ n = 1) :
    x = 1 :=
  orderOf_eq_one_iff.mp ((h.of_dvd_left (orderOf_dvd_of_pow_eq_one hm)).eq_one_of_dvd
    (orderOf_dvd_of_pow_eq_one hn))

theorem eval_map (f : G →* H) (a : ι → G) (v : FreeGroup ι) :
    f (lift a v) = lift (fun i => f (a i)) v :=
  lift_unique (f.comp (lift a)) (by intro i; simp)

theorem eval_one (v : FreeGroup ι) : lift (fun _ => (1 : G)) v = 1 := by
  induction v <;> simp [*]

theorem eval_subst {κ : Type*} (a : κ → G) (f : ι → FreeGroup κ) (v : FreeGroup ι) :
    lift a (lift f v) = lift (fun i => lift a (f i)) v := eval_map _ _ _

theorem commute_eval (x : G) (a : ι → G) (h : ∀ i, Commute x (a i)) (v : FreeGroup ι) :
    Commute x (lift a v) := by
  induction v with
  | one => simp
  | of i => simpa using h i
  | inv_of i ih => rw [map_inv]; exact ih.inv_right
  | mul _ _ ha hb => rw [map_mul]; exact ha.mul_right hb

theorem eval_mul (a b : ι → G) (h : ∀ i j, Commute (a i) (b j)) (v : FreeGroup ι) :
    lift (fun i => a i * b i) v = lift a v * lift b v := by
  induction v with
  | one => simp
  | of i => simp
  | inv_of i ih => simp [mul_inv_rev, (h i i).inv_left.inv_right.eq]
  | mul u v hu hv =>
    simp only [map_mul, hu, hv]
    exact (commute_eval _ a (fun i => (commute_eval _ b (h i) u).symm) v).mul_mul_mul_comm _ _

abbrev Bin := FreeGroup Bool

def op (w : Bin) (x y : G) := lift (fun i : Bool => if i then x else y) w

theorem map_op (w : Bin) (f : G →* H) (x y : G) : f (op w x y) = op w (f x) (f y) := by
  simp [op, eval_map, apply_ite f]

class Valid (w : Bin) (G : Type*) [Group G] : Prop where
  left : ∀ x : G, op w 1 x = x
  right : ∀ x : G, op w x 1 = x
  assoc : ∀ x y z : G, op w (op w x y) z = op w x (op w y z)

variable (w : Bin)

theorem op_comm [Valid w G] {x y : G} (h : Commute x y) : op w x y = x * y := by
  have e := eval_mul (fun i : Bool => if i then x else 1) (fun i : Bool => if i then 1 else y)
    (by intro i j; cases i <;> cases j <;> simp [h]) w
  have u : (fun i : Bool => (if i then x else 1) * (if i then 1 else y)) =
      fun i : Bool => if i then x else y := by funext i; cases i <;> simp
  rw [u] at e
  exact e.trans (congrArg₂ (· * ·) (Valid.right (w := w) x) (Valid.left (w := w) y))

structure Twist (w : Bin) (G : Type*) where
  val : G

def tw (x : G) : Twist w G := ⟨x⟩

omit [Group G] in
theorem tw_inj {x y : G} : tw w x = tw w y ↔ x = y :=
  ⟨fun h => congrArg Twist.val h, congrArg _⟩

instance [Valid w G] : Group (Twist w G) where
  one := tw w 1
  mul x y := tw w (op w x.val y.val)
  inv x := tw w x.val⁻¹
  mul_assoc x y z := congrArg (tw w) (Valid.assoc x.val y.val z.val)
  one_mul x := congrArg (tw w) (Valid.left x.val)
  mul_one x := congrArg (tw w) (Valid.right x.val)
  inv_mul_cancel x := congrArg (tw w) (show op w x.val⁻¹ x.val = 1 by
    rw [op_comm w (Commute.refl x.val).inv_left, inv_mul_cancel])

variable [Valid w G] [Valid w H]

@[simp] theorem tw_one : tw w (1 : G) = 1 := rfl
@[simp] theorem tw_inv (x : G) : tw w x⁻¹ = (tw w x)⁻¹ := rfl
@[simp] theorem tw_eq_one {x : G} : tw w x = 1 ↔ x = 1 := tw_inj w

theorem tw_mul {x y : G} (h : Commute x y) : tw w (x * y) = tw w x * tw w y :=
  congrArg (tw w) (op_comm w h).symm

theorem tw_comm {x y : G} (h : Commute x y) : Commute (tw w x) (tw w y) := by
  rw [Commute, SemiconjBy, ← tw_mul w h, h.eq, tw_mul w h.symm]

@[simp] theorem tw_pow (x : G) (m : ℕ) : tw w (x ^ m) = tw w x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, tw_mul w ((Commute.refl x).pow_left m), ih, pow_succ]

def twisted (f : G →* H) : Twist w G →* Twist w H where
  toFun x := tw w (f x.val)
  map_one' := congrArg (tw w) (map_one f)
  map_mul' x y := congrArg (tw w) (map_op w f x.val y.val)

@[simp] theorem twisted_apply (f : G →* H) (x : G) : twisted w f (tw w x) = tw w (f x) := rfl

theorem tw_hom_comm (f : G →* H) {x y : G} (h : Commute (tw w x) (tw w y)) :
    Commute (tw w (f x)) (tw w (f y)) := h.map (twisted w f)

end Kourovka961

-- Wreath
namespace Kourovka961
open RegularWreathProduct
variable {A B F : Type*} [Group A] [Group B] [Group F]

def base : (F → A) →* (A ≀ᵣ F) where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

@[simp] theorem base_left (f : F → A) : (base f).left = f := rfl
@[simp] theorem base_right (f : F → A) : (base f).right = 1 := rfl

theorem as_base {x : A ≀ᵣ F} (hx : x.right = 1) : base x.left = x := by
  ext <;> simp [hx]

theorem base_pow {x : A ≀ᵣ F} (hx : x.right = 1) {n : ℕ} (h : ∀ a : A, a ^ n = 1) :
    x ^ n = 1 := by
  rw [← as_base hx, ← map_pow]
  have he : x.left ^ n = 1 := funext fun i => h (x.left i)
  rw [he, map_one]

theorem wr_pow {m n : ℕ} (h : ∀ a : A, a ^ n = 1) (hs : ∀ s : F, s ^ m = 1)
    (x : A ≀ᵣ F) : x ^ (m * n) = 1 := by
  rw [pow_mul]
  apply base_pow _ h
  change rightHom (x ^ m) = (1 : F)
  rw [map_pow, hs]

def wrMap (f : A →* B) : (A ≀ᵣ F) →* (B ≀ᵣ F) where
  toFun x := ⟨fun i => f (x.left i), x.right⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] theorem wrMap_inl (f : A →* B) (s : F) : wrMap f (inl s) = inl s := by
  ext <;> simp [wrMap]

@[simp] theorem wrMap_base (f : A →* B) (g : F → A) :
    wrMap f (base g) = base (fun i => f (g i)) := rfl

def shift (r : F) : (A ≀ᵣ F) →* (A ≀ᵣ F) where
  toFun x := ⟨fun i => x.left (i * r⁻¹), x.right⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp [mul_assoc]

@[simp] theorem shift_inl (r s : F) : shift r (inl s : A ≀ᵣ F) = inl s := rfl

@[simp] theorem shift_base (r : F) (f : F → A) :
    shift r (base f) = base (fun i => f (i * r⁻¹)) := rfl

theorem wr_conj (x : A ≀ᵣ F) (f : F → A) :
    x * base f * x⁻¹ = base (fun i => x.left i * f (x.right⁻¹ * i) * (x.left i)⁻¹) := by
  ext <;> simp

section
variable [DecidableEq F]

def lamp (i : F) : A →* (A ≀ᵣ F) where
  toFun a := base (Pi.mulSingle i a)
  map_one' := by simp
  map_mul' a b := by rw [Pi.mulSingle_mul, map_mul]

@[simp] theorem lamp_left (i : F) (a : A) (j : F) :
    (lamp i a).left j = if j = i then a else 1 := Pi.mulSingle_apply i a j

@[simp] theorem lamp_right (i : F) (a : A) : (lamp i a).right = 1 := rfl

@[simp] theorem lamp_eq_one {i : F} {a : A} : lamp i a = 1 ↔ a = 1 := by
  constructor
  · intro h; simpa using congrArg (fun x : A ≀ᵣ F => x.left i) h
  · intro h; rw [h, map_one]

@[simp] theorem wrMap_lamp (f : A →* B) (i : F) (a : A) :
    wrMap f (lamp i a) = lamp i (f a) := by
  ext j <;> simp [wrMap, apply_ite f]

@[simp] theorem shift_lamp (r i : F) (a : A) : shift r (lamp i a) = lamp (i * r) a := by
  ext <;> simp [shift, mul_inv_eq_iff_eq_mul]

theorem inl_lamp (s i : F) (a : A) : inl s * lamp i a * (inl s)⁻¹ = lamp (s * i) a := by
  ext <;> simp [inv_mul_eq_iff_eq_mul]

theorem lamps_comm {i j : F} (h : i ≠ j) (a b : A) : Commute (lamp i a) (lamp j b) := by
  show _ * _ = _ * _
  ext k
  · by_cases e : k = i
    · simp [e, h]
    · simp [e]
  · simp

end

section
variable {C : Type*} [CommGroup C] [Fintype F]

def mass : (C ≀ᵣ F) →* C where
  toFun x := ∏ i, x.left i
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_left, Pi.mul_apply, Finset.prod_mul_distrib]
    rw [Fintype.prod_equiv (Equiv.mulLeft x.right⁻¹) (fun i => y.left (x.right⁻¹ * i))
      y.left (fun _ => rfl)]

@[simp] theorem mass_lamp [DecidableEq F] (i : F) (c : C) : mass (lamp i c) = c := by
  simp [mass]

end
end Kourovka961

-- Regular
namespace Kourovka961
open RegularWreathProduct

-- A single lamp detects every nontrivial element of the acting group,
-- even for the group law given by the binary word.
section
variable {A F : Type*} [CommGroup A] [Group F] [DecidableEq F] [Fintype F]
    (w : Bin) [Valid w F] [Valid w (A ≀ᵣ F)]

theorem lamp_faithful (hp : (Nat.card A).Prime) {d : ℕ} (hd : ∀ t : F, t ^ d = 1)
    (hc : (Nat.card A).Coprime d) {s : F} {a : A} (ha : a ≠ 1)
    (h : Commute (tw w (inl s)) (tw w (lamp (1 : F) a))) : s = 1 := by
  have : Fact (Nat.card A).Prime := ⟨hp⟩
  have hs (i : F) (x : A) : Commute (tw w (inl s)) (tw w (lamp i x)) := by
    have h' := tw_hom_comm w (shift i) h
    simp only [shift_inl, shift_lamp, one_mul] at h'
    obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff x a).mp (mem_powers_of_prime_card rfl ha)
    rw [map_pow, tw_pow]
    exact h'.pow_right m
  have hall (f : F → A) : Commute (tw w (inl s)) (tw w (base f)) := by
    have he : f = ∏ i, Pi.mulSingle i (f i) := by
      funext j; simp [Finset.prod_apply, Pi.mulSingle_apply]
    rw [he]
    suffices ∀ S : Finset F,
        Commute (tw w (inl s)) (tw w (base (∏ i ∈ S, Pi.mulSingle i (f i)))) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, map_mul, tw_mul w ((Commute.all _ _).map base)]
      exact (hs i _).mul_right ih
  let t : A ≀ᵣ F := inl s
  let z := lamp (1 : F) a
  let y := MulAut.conj z t
  let b := tw w y * (tw w t)⁻¹
  have hb : b.val.right = 1 := by
    apply (tw_eq_one w).mp
    change twisted w rightHom b = 1
    simp [b, y, MulAut.conj_apply, z, t]
  have ht : t ^ d = 1 := by rw [show t = inl s from rfl, ← map_pow, hd, map_one]
  have hy : y ^ d = 1 := by rw [show y = MulAut.conj z t from rfl, ← map_pow, ht, map_one]
  have he : b * tw w t = tw w y := by simp [b]
  have hb' : Commute b (tw w t) := by
    have e := (hall b.val.left).symm
    rw [as_base hb] at e
    exact e
  have hb1 : b = 1 := by
    apply kill hc
    · have e := congrArg (tw w) (base_pow hb (fun _ => pow_card_eq_one'))
      rw [tw_pow, tw_one] at e
      exact e
    · have e := congrArg (fun x => x ^ d) he
      change (b * tw w t) ^ d = tw w y ^ d at e
      rwa [hb'.mul_pow, ← tw_pow, ← tw_pow, ht, hy, tw_one, mul_one] at e
  rw [hb1, one_mul] at he
  have hty := (tw_inj w).mp he
  change t = z * t * z⁻¹ at hty
  have htz : t * z * t⁻¹ = z := by
    rw [mul_inv_eq_iff_eq_mul]
    exact (mul_inv_eq_iff_eq_mul.mp hty.symm).symm
  change inl s * lamp (1 : F) a * (inl s)⁻¹ = lamp (1 : F) a at htz
  rw [inl_lamp, mul_one] at htz
  by_contra hn
  exact ha (by simpa [hn] using congrArg (fun x : A ≀ᵣ F => x.left s) htz)
end

section
variable {A B F : Type*} [Group A] [Group B] [Group F] [DecidableEq F]
    (w : Bin) [Valid w F] [Valid w (A ≀ᵣ F)] [Valid w (B ≀ᵣ F)]

def spin (s : F) (a : A) : F → A :=
  (MulAut.conj (tw w (inl s)) (tw w (lamp (1 : F) a))).val.left

theorem spin_eq (s : F) (a : A) :
    tw w (base (spin w s a)) = MulAut.conj (tw w (inl s)) (tw w (lamp (1 : F) a)) := by
  let y := MulAut.conj (tw w (inl s)) (tw w (lamp (1 : F) a))
  have h : y.val.right = 1 := by
    apply (tw_eq_one w).mp
    change twisted w rightHom y = 1
    simp [y, MulAut.conj_apply]
  exact congrArg (tw w) (as_base h)

theorem spin_some (s : F) {a : A} (ha : a ≠ 1) : ∃ i, spin w s a i ≠ 1 := by
  by_contra! h
  have he : spin w s a = 1 := funext h
  have e := (spin_eq w s a).symm
  rw [he, map_one, tw_one] at e
  exact ha (lamp_eq_one.mp ((tw_eq_one w).mp ((MulAut.conj _).injective
    (e.trans (map_one _).symm))))

theorem spin_map (s : F) (f : A →* B) (a : A) (r : F) :
    tw w (base (fun i => f (spin w s a (i * r⁻¹)))) =
      MulAut.conj (tw w (inl s)) (tw w (lamp r (f a))) := by
  have e := congrArg (twisted w (wrMap f)) (spin_eq w s a)
  simp only [MulAut.conj_apply, map_mul, map_inv, twisted_apply, wrMap_inl, wrMap_lamp,
    wrMap_base] at e
  have u := congrArg (twisted w (shift r)) e
  simpa only [map_mul, map_inv, twisted_apply, shift_inl, shift_lamp, shift_base, one_mul,
    MulAut.conj_apply] using u

omit [Valid w F] [DecidableEq F] in
theorem base_tw_comm [Valid w A] (x y : F → A)
    (h : Commute (tw w (base x)) (tw w (base y))) (i : F) :
    Commute (tw w (x i)) (tw w (y i)) := by
  have he := (tw_inj w).mp (show tw w (op w (base x) (base y)) = tw w (op w (base y) (base x))
    from h.eq)
  rw [← map_op, ← map_op] at he
  have hu : op w x y = op w y x := congrArg RegularWreathProduct.left he
  have e := congrArg (Pi.evalMonoidHom (fun _ => A) i) hu
  rw [map_op, map_op] at e
  exact congrArg (tw w) e
end

-- Use two distinct prime lamp groups, and also the wreath of one by
-- the other. The two images cannot overlap off the diagonal: otherwise
-- commuting lamps would give a commuting pair forbidden by lamp_faithful.
section
variable {A B F : Type*} [CommGroup A] [CommGroup B] [Group F]
  [DecidableEq B] [Fintype B] [DecidableEq F] [Fintype F]
  (w : Bin) [Valid w F] [Valid w B] [Valid w A] [Valid w (A ≀ᵣ B)]
  [Valid w (A ≀ᵣ F)] [Valid w (B ≀ᵣ F)] [Valid w ((A ≀ᵣ B) ≀ᵣ F)]

omit [Fintype F] [Valid w A] in
theorem spin_position (hp : (Nat.card A).Prime) (hc : (Nat.card A).Coprime (Nat.card B))
    (s : F) (a : A) (b : B) {i j : F} (hi : spin w s a i ≠ 1) (hj : spin w s b j ≠ 1) :
    i = j := by
  by_contra hn
  let r := j⁻¹ * i
  have hr : (1 : F) ≠ r := fun h => hn (inv_mul_eq_one.mp h.symm).symm
  have he := (tw_comm w (lamps_comm hr (lamp (1 : B) a) (inl b))).map (MulAut.conj (tw w (inl s)))
  rw [← spin_map w s (lamp (1 : B)) a 1, ← spin_map w s inl b r] at he
  have hu := base_tw_comm w _ _ he i
  have e : i * r⁻¹ = j := by simp [r]
  simp only [inv_one, mul_one, e] at hu
  exact hj (lamp_faithful w hp (fun _ => pow_card_eq_one') hc hi hu.symm)

omit [Valid w B] [Valid w (A ≀ᵣ B)] [Valid w (B ≀ᵣ F)] [Valid w ((A ≀ᵣ B) ≀ᵣ F)] in
theorem spin_single (s i : F) (a : A) (h : ∀ j, j ≠ i → spin w s a j = 1) :
    MulAut.conj (tw w (inl s)) (tw w (lamp (1 : F) a)) = tw w (lamp i a) := by
  have e := spin_eq w s a
  have he : base (spin w s a) = lamp i (spin w s a i) := by
    ext j
    · by_cases u : j = i
      · simp [u]
      · simp [u, h _ u]
    · simp
  rw [he] at e
  have u := congrArg (twisted w mass) e
  have h1 : mass (inl s : A ≀ᵣ F) = 1 := by simp [mass]
  simp only [MulAut.conj_apply, map_mul, map_inv, twisted_apply, mass_lamp, h1, tw_one,
    one_mul, inv_one, mul_one, tw_inj] at u
  rw [← e, u]

omit [Valid w B] [Valid w (A ≀ᵣ B)] [Valid w (B ≀ᵣ F)] [Valid w ((A ≀ᵣ B) ≀ᵣ F)]
  [Fintype F] [Valid w A] [Valid w F] in
theorem move_lamp (s i : F) (a : A)
    (h : MulAut.conj (tw w (inl s)) (tw w (lamp (1 : F) a)) = tw w (lamp i a)) (j : F) :
    MulAut.conj (tw w (inl s)) (tw w (lamp j a)) = tw w (lamp (i * j) a) := by
  have u := congrArg (twisted w (shift j)) h
  simpa only [MulAut.conj_apply, map_mul, map_inv, twisted_apply, shift_inl, shift_lamp,
    one_mul] using u

omit [Valid w B] [Valid w (A ≀ᵣ B)] [Valid w (B ≀ᵣ F)] [Valid w ((A ≀ᵣ B) ≀ᵣ F)]
  [Fintype F] [Valid w A] [Valid w F] [Valid w (A ≀ᵣ F)] in
theorem lamp_inj {a : A} (ha : a ≠ 1) {i j : F} (h : tw w (lamp i a) = tw w (lamp j a)) :
    i = j := by
  by_contra hn
  exact ha (by simpa [hn] using congrArg (fun x : A ≀ᵣ F => x.left i) ((tw_inj w).mp h))

theorem recover (hp : (Nat.card A).Prime) (hc : (Nat.card A).Coprime (Nat.card B))
    {d : ℕ} (hd : ∀ t : F, t ^ d = 1) (hcd : (Nat.card A).Coprime d)
    {a : A} (ha : a ≠ 1) {b : B} (hb : b ≠ 1) :
    ∃ f : Twist w F →* F, Function.Surjective f := by
  have hh (s : F) : ∃ i : F,
      MulAut.conj (tw w (inl s)) (tw w (lamp (1 : F) a)) = tw w (lamp i a) := by
    obtain ⟨i, hi⟩ := spin_some w s hb
    exact ⟨i, spin_single w s i a fun j hj => by
      by_contra h; exact hj (spin_position w hp hc s a b h hi)⟩
  choose p h using hh
  have h1 : p 1 = 1 := by
    apply lamp_inj w ha
    rw [← h, map_one, tw_one, map_one, MulAut.one_apply]
  have hm (s t : F) : p (op w s t) = p s * p t := by
    have e := h (op w s t)
    rw [map_op] at e
    have e1 : tw w (op w (inl s : A ≀ᵣ F) (inl t)) = tw w (inl s) * tw w (inl t) := rfl
    rw [e1] at e
    rw [map_mul, MulAut.mul_apply, h, move_lamp w s (p s) a (h s)] at e
    exact lamp_inj w ha e.symm
  let f : Twist w F →* F :=
    { toFun := fun x => p x.val, map_one' := h1, map_mul' := fun x y => hm x.val y.val }
  have hk (x : Twist w F) (hx : f x = 1) : x = 1 := by
    have he := h x.val
    change p x.val = 1 at hx
    rw [hx, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
    exact (tw_eq_one w).mpr (lamp_faithful w hp hd hcd ha he)
  have hin : Function.Injective p := by
    intro x y e
    apply (tw_inj w).mp
    apply mul_inv_eq_one.mp
    apply hk
    rw [map_mul, map_inv, mul_inv_eq_one]; exact e
  refine ⟨f, fun y => ?_⟩
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hin y
  exact ⟨tw w x, hx⟩

end
end Kourovka961

-- Central
namespace Kourovka961
open RegularWreathProduct Subgroup
open FreeGroup (lift)

variable {G H F : Type*} [Group G] [Group H] [Group F]

def delta (k : ℕ) (a b : G) := (a * b) ^ k * (b ^ k)⁻¹ * (a ^ k)⁻¹

theorem delta_eq {k : ℕ} {a b : G} : delta k a b = 1 ↔ (a * b) ^ k = a ^ k * b ^ k := by
  rw [delta, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

@[simp] theorem delta_one (k : ℕ) (a : G) : delta k a 1 = 1 := by simp [delta_eq]
@[simp] theorem one_delta (k : ℕ) (a : G) : delta k 1 a = 1 := by simp [delta_eq]

theorem map_delta (f : G →* H) (k : ℕ) (a b : G) : f (delta k a b) = delta k (f a) (f b) := by
  simp only [delta, map_mul, map_pow, map_inv]

def test (k n : ℕ) (x z y : G) := delta k (x ^ n * z * (x ^ n)⁻¹ * z⁻¹) y

theorem test_center {k n : ℕ} {x : G} (hx : x ^ n ∈ center G) (z y : G) : test k n x z y = 1 := by
  have h : Commute (x ^ n) z := (mem_center_iff.mp hx z).symm
  rw [test, h.mul_inv_cancel, mul_inv_cancel, one_delta]

theorem map_test (f : G →* H) (k n : ℕ) (x z y : G) :
    f (test k n x z y) = test k n (f x) (f z) (f y) := by
  simp only [test, map_delta, map_mul, map_pow, map_inv]

theorem pow_of_multiple {m n : ℕ} {x : G} (h : x ^ m = 1) (hd : m ∣ n) : x ^ n = 1 := by
  obtain ⟨l, rfl⟩ := hd
  rw [pow_mul, h, one_pow]

-- Collapse tuples of central elements whose product is trivial.
def tupleIn : (F → center H) →* (H ≀ᵣ F) where
  toFun f := base (fun i => (f i : H))
  map_one' := rfl
  map_mul' f g := map_mul base (fun i => (f i : H)) (fun i => (g i : H))

theorem tuple_conj (x : H ≀ᵣ F) (f : F → center H) :
    x * tupleIn f * x⁻¹ = tupleIn (fun i => f (x.right⁻¹ * i)) := by
  change x * base (fun i => (f i : H)) * x⁻¹ = base (fun i => (f (x.right⁻¹ * i) : H))
  rw [wr_conj]
  congr 1
  funext i
  exact (show Commute (x.left i) (f (x.right⁻¹ * i) : H) from
    mem_center_iff.mp (f _).property _).mul_inv_cancel

variable [Fintype F]

open scoped IsMulCommutative

def total : (F → center H) →* center H where
  toFun f := ∏ i, f i
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]

theorem total_perm (s : F) (f : F → center H) : total (fun i => f (s⁻¹ * i)) = total f :=
  Fintype.prod_equiv (Equiv.mulLeft s⁻¹) _ f (fun _ => rfl)

def collapse (H F : Type*) [Group H] [Group F] [Fintype F] : Subgroup (H ≀ᵣ F) :=
  total.ker.map tupleIn

instance : (collapse H F).Normal where
  conj_mem y hy x := by
    obtain ⟨f, hf, rfl⟩ := mem_map.mp hy
    rw [tuple_conj]
    exact mem_map.mpr ⟨_, MonoidHom.mem_ker.mpr ((total_perm _ f).trans
      (MonoidHom.mem_ker.mp hf)), rfl⟩

abbrev Crown (H F : Type*) [Group H] [Group F] [Fintype F] := (H ≀ᵣ F) ⧸ collapse H F

def project : (H ≀ᵣ F) →* Crown H F := QuotientGroup.mk' _

theorem onto_project : Function.Surjective (project : (H ≀ᵣ F) →* Crown H F) :=
  QuotientGroup.mk'_surjective _

theorem central_tuple (f : F → center H) : project (tupleIn f) ∈ center (Crown H F) := by
  apply mem_center_iff.mpr
  intro y
  obtain ⟨x, rfl⟩ := onto_project y
  rw [← mul_inv_eq_iff_eq_mul, ← map_inv, ← map_mul, ← map_mul, tuple_conj]
  apply QuotientGroup.eq.mpr
  rw [← map_inv, ← map_mul]
  exact mem_map.mpr ⟨_, MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, total_perm,
    inv_mul_cancel]), rfl⟩

theorem crown_pow_base {n : ℕ} (hn : ∀ x : H, x ^ n ∈ center H)
    {x : H ≀ᵣ F} (hx : x.right = 1) : project x ^ n ∈ center (Crown H F) := by
  rw [← as_base hx, ← map_pow, ← map_pow]
  exact central_tuple (fun i => ⟨x.left i ^ n, hn _⟩)

theorem crown_pow {n d k : ℕ} (hn : ∀ x : H, x ^ n ∈ center H)
    (hd : ∀ s : F, s ^ d = 1) (hk : d * n ∣ k) (x : Crown H F) :
    x ^ k ∈ center (Crown H F) := by
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨x, rfl⟩ := onto_project x
  rw [pow_mul, pow_mul, ← map_pow]
  apply Subgroup.pow_mem
  apply crown_pow_base hn
  change rightHom (x ^ d) = (1 : F)
  rw [map_pow, hd]

theorem crown_exp {n d k r : ℕ} (hn : ∀ x : H, x ^ (n * r) = 1)
    (hd : ∀ s : F, s ^ d = 1) (hk : d * n ∣ k) (x : Crown H F) : x ^ (k * r) = 1 := by
  obtain ⟨x, rfl⟩ := onto_project x
  rw [← map_pow, pow_of_multiple (wr_pow hn hd x) (by rw [← Nat.mul_assoc]; exact mul_dvd_mul hk (dvd_refl r)), map_one]

theorem crown_law {n r : ℕ} (hn : ∀ x : H, x ^ n ∈ center H) (hr : ∀ x : H, x ^ (n * r) = 1)
    {v : FreeGroup ℕ} (hv : ∀ a : ℕ → F, lift a v = 1) (a : ℕ → Crown H F) :
    lift a v ^ n ∈ center (Crown H F) ∧ lift a v ^ (n * r) = 1 := by
  choose b hb using fun i => onto_project (a i)
  have he : project (lift b v) = lift a v := by rw [eval_map]; simp only [hb]
  have hx : (lift b v).right = 1 := by
    change rightHom (lift b v) = (1 : F)
    rw [eval_map, hv]
  rw [← he]
  exact ⟨crown_pow_base hn hx, by rw [← map_pow, base_pow hx hr, map_one]⟩

variable [DecidableEq F]
theorem survives {i : F} {x : H} (hx : x ≠ 1) : project (lamp i x) ≠ 1 := by
  intro h
  obtain ⟨f, hf, he⟩ := mem_map.mp ((QuotientGroup.eq_one_iff (N := collapse H F) _).mp h)
  have hu (j : F) : (f j : H) = if j = i then x else 1 := by
    rw [← lamp_left, ← he]; rfl
  have eq : f = Pi.mulSingle i (f i) := by
    funext j
    by_cases e : j = i
    · simp [e]
    · apply Subtype.ext; rw [Pi.mulSingle_eq_of_ne e, hu, ite_eq_right e]; rfl
  have hh := MonoidHom.mem_ker.mp hf
  rw [eq] at hh
  have hi : f i = 1 := by simpa [total, Pi.mulSingle_apply] using hh
  exact hx (by simpa [hi] using (hu i).symm)

omit [Fintype F] in
theorem lamp_delta (k : ℕ) (a b : H) {t : F} (ht : t ≠ 1) :
    delta k (lamp t a⁻¹ * lamp 1 a) (lamp 1 b) = lamp (1 : F) (delta k a b) := by
  let f : F → H := Pi.mulSingle t a⁻¹ * Pi.mulSingle 1 a
  let g : F → H := Pi.mulSingle 1 b
  have he : delta k f g = Pi.mulSingle 1 (delta k a b) := by
    funext j
    have hu := map_delta (Pi.evalMonoidHom (fun _ => H) j) k f g
    change delta k f g j = delta k (f j) (g j) at hu
    rw [hu]
    by_cases e : j = 1
    · simp [f, g, e, Ne.symm ht]
    · simp [g, e]
  rw [← show base f = lamp t a⁻¹ * lamp 1 a from map_mul base _ _, show lamp (1 : F) b = base g from rfl,
    ← map_delta base k f g, he]
  rfl

theorem crown_failure {n k : ℕ} {a b : H} (hab : delta k a b ≠ 1)
    {v : FreeGroup ℕ} {c : ℕ → F} (hc : lift c v ^ n ≠ 1) :
    ∃ (u : ℕ → Crown H F) (z y : Crown H F), test k n (lift u v) z y ≠ 1 := by
  let l := (project : (H ≀ᵣ F) →* Crown H F).comp inl
  refine ⟨fun i => l (c i), project (lamp 1 a⁻¹), project (lamp 1 b), ?_⟩
  rw [← eval_map, MonoidHom.comp_apply, ← map_test, test, ← map_pow, inl_lamp, mul_one,
    ← map_inv, inv_inv, lamp_delta k a b hc]
  exact survives hab
end Kourovka961

-- Supplies
namespace Kourovka961
universe u
open Subgroup
open FreeGroup (lift)

abbrev Cyc (r : ℕ) := ULift.{u} (Multiplicative (ZMod r))

theorem cyc_card (r : ℕ) : Nat.card (Cyc.{u} r) = r := by
  rw [Cyc, Nat.card_ulift]; exact Nat.card_zmod r

theorem cyc_exp {r : ℕ} (a : Cyc.{u} r) : a ^ r = 1 := by
  simpa only [cyc_card] using (pow_card_eq_one' (x := a))

abbrev Many (r : ℕ) := ULift.{u} (Multiplicative (ℕ →₀ ZMod r))

theorem many_exp {r : ℕ} (x : Many.{u} r) : x ^ r = 1 := by
  apply ULift.down_injective
  apply Multiplicative.toAdd.injective
  ext i
  rw [ULift.pow_down, toAdd_pow, Finsupp.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

-- An elementary abelian kernel with more coordinates than can be
-- covered by any finite generating tuple.
theorem defect {H : Type u} [Group H] {r k : ℕ} (hr : r.Prime) (hk : k ≡ 1 [MOD r])
    (a : Fin 2 → H) (ha : closure (Set.range a) = ⊤)
    (j : Many.{u} r →* H) (hj : Function.Injective j) (he : ∀ x : H, x ^ k ∈ j.range) :
    ∃ x y : H, delta k x y ≠ 1 := by
  have : Fact (1 < r) := ⟨hr.one_lt⟩
  by_contra! h
  let f : H →* H := { toFun := fun x => x ^ k, map_one' := one_pow _,
                      map_mul' := fun x y => delta_eq.mp (h x y) }
  choose b hb using fun i => MonoidHom.mem_range.mp (he (a i))
  obtain ⟨t, ht⟩ := (Finset.univ.biUnion fun i => (b i).down.toAdd.support).exists_notMem
  have hb0 (i : Fin 2) : (b i).down.toAdd t = 0 := by
    by_contra hn
    exact ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hn⟩)
  have hall (x : H) : ∃ z : Many.{u} r, z.down.toAdd t = 0 ∧ j z = f x := by
    have hx : x ∈ closure (Set.range a) := by rw [ha]; trivial
    induction hx using closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨_, hb0 i, hb i⟩
    | one => exact ⟨1, rfl, by rw [map_one, map_one]⟩
    | mul x y _ _ h₁ h₂ =>
      obtain ⟨u, hu, eu⟩ := h₁
      obtain ⟨v, hv, ev⟩ := h₂
      exact ⟨u * v, by simp [hu, hv], by rw [map_mul, eu, ev, map_mul]⟩
    | inv x _ h₁ =>
      obtain ⟨u, hu, eu⟩ := h₁
      exact ⟨u⁻¹, by simp [hu], by rw [map_inv, eu, map_inv]⟩
  let z : Many.{u} r := ULift.up (Multiplicative.ofAdd (Finsupp.single t 1))
  have hf : f (j z) = j z := by
    change (j z) ^ k = _
    rw [← map_pow, pow_eq_pow_of_modEq hk (many_exp z), pow_one]
  obtain ⟨u, hu, eu⟩ := hall (j z)
  rw [hj (eu.trans hf)] at hu
  simp [z] at hu

structure Periods (d : ℕ) where
  n : ℕ
  q : ℕ
  r : ℕ
  k : ℕ
  np : n.Prime
  qp : q.Prime
  rp : r.Prime
  no : Odd n
  nl : 665 ≤ n
  nq : n.Coprime q
  separate : (q * n * r).Coprime d
  bound : d * (q * n) ∣ k
  mod_r : k ≡ 1 [MOD r]
  pos : 0 < k

theorem periods_exist {d : ℕ} (hd : 0 < d) : Nonempty (Periods d) := by
  obtain ⟨n, hn, np⟩ := Nat.exists_infinite_primes (d + 665)
  obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (n + 1)
  obtain ⟨r, hr, rp⟩ := Nat.exists_infinite_primes (q + 1)
  have nd := np.coprime_iff_not_dvd.mpr (show ¬ n ∣ d from fun h => by
    have := Nat.le_of_dvd hd h; omega)
  have qd := qp.coprime_iff_not_dvd.mpr (show ¬ q ∣ d from fun h => by
    have := Nat.le_of_dvd hd h; omega)
  have rd := rp.coprime_iff_not_dvd.mpr (show ¬ r ∣ d from fun h => by
    have := Nat.le_of_dvd hd h; omega)
  have hc : (d * (q * n)).Coprime r := rd.symm.mul_left
    (((Nat.coprime_primes qp rp).mpr (by omega)).mul_left
      ((Nat.coprime_primes np rp).mpr (by omega)))
  refine ⟨⟨n, q, r, (d * (q * n)) ^ r.totient, np, qp, rp, np.odd_of_ne_two (by omega),
    by omega, (Nat.coprime_primes np qp).mpr (by omega), (qd.mul_left nd).mul_left rd,
    dvd_pow_self _ (Nat.totient_pos.mpr rp.pos).ne', Nat.ModEq.pow_totient hc, ?_⟩⟩
  exact pow_pos (Nat.mul_pos hd (Nat.mul_pos qp.pos np.pos)) _

variable {d : ℕ} (P : Periods d)

theorem Periods.dn : d * P.n ∣ P.k :=
  dvd_trans (mul_dvd_mul (dvd_refl _) (dvd_mul_left _ _)) P.bound

theorem Periods.nd : P.n.Coprime d :=
  P.separate.of_dvd_left (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))

theorem Periods.nk : P.n ∣ P.k := dvd_trans (dvd_mul_left _ _) P.dn

theorem Periods.nr : P.n * P.r ∣ P.q * P.n * P.r :=
  mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)

-- Every free group element depends on finitely many variables.
theorem cut_exists (v : FreeGroup ℕ) : ∃ l : ℕ, ∀ (G : Type u) [Group G] (a b : ℕ → G),
    (∀ i, i < l → a i = b i) → lift a v = lift b v := by
  induction v with
  | one => exact ⟨0, by intros; simp⟩
  | of i => exact ⟨i + 1, by intro G _ a b h; simp [h i (by omega)]⟩
  | inv_of _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l, by intro G _ a b h; rw [map_inv, map_inv, hl G a b h]⟩
  | mul x y hx hy =>
    obtain ⟨l, hl⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨l + m, by intro G _ a b h; rw [map_mul, map_mul,
      hl G a b (fun i hi => h i (by omega)), hm G a b (fun i hi => h i (by omega))]⟩

end Kourovka961

-- Remix
namespace Kourovka961
open FreeGroup (lift)
open Subgroup
universe u
variable {G H : Type u} [Group G] [Group H] {k r : ℕ}

def mix (k : ℕ) (x y : G) := x * y * ((x * y) ^ k)⁻¹ * (x ^ k * y ^ k)

structure Respects (k : ℕ) (f : G → H) : Prop where
  unit : f 1 = 1
  rev : ∀ x, f x⁻¹ = (f x)⁻¹
  prod : ∀ x y, f (mix k x y) = f x * f y

-- Word substitution needs neither surjectivity nor an actual splitting.
theorem remix_exists {ι : Type} (k : ℕ) (v : FreeGroup ι) : ∃ t : FreeGroup ι,
    ∀ (G H : Type u) [Group G] [Group H] (f : G → H), Respects k f →
    ∀ a : ι → G, f (lift a t) = lift (fun i => f (a i)) v := by
  induction v with
  | one => exact ⟨1, by intro G H _ _ f h a; rw [map_one, map_one, h.unit]⟩
  | of i => exact ⟨FreeGroup.of i, by intros; simp⟩
  | inv_of i ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t⁻¹, by intro G H _ _ f h a; rw [map_inv, map_inv, h.rev, ht G H f h]⟩
  | mul x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨mix k s t, fun G H _ _ f h a => ?_⟩
    have he : lift a (mix k s t) = mix k (lift a s) (lift a t) := by
      simp only [mix, map_mul, map_inv, map_pow]
    rw [he, h.prod, hs G H f h, ht G H f h, map_mul]

def residual (r : ℕ) (G : Type*) [Group G] : Subgroup G where
  carrier := {x | x ∈ center G ∧ x ^ r = 1}
  one_mem' := ⟨(center G).one_mem, one_pow _⟩
  inv_mem' := by
    rintro x ⟨hx, hr⟩
    exact ⟨(center G).inv_mem hx, by rw [inv_pow, hr, inv_one]⟩
  mul_mem' := by
    rintro x y ⟨hx, hr⟩ ⟨hy, hs⟩
    have h : Commute x y := mem_center_iff.mp hy x
    exact ⟨(center G).mul_mem hx hy, by rw [h.mul_pow, hr, hs, one_mul]⟩

theorem residual_pow (x : residual r G) : x ^ r = 1 := Subtype.ext x.property.2

structure Powered (k r : ℕ) (G : Type*) [Group G] : Prop where
  central : ∀ x : G, x ^ k ∈ center G
  bounded : ∀ x : G, x ^ (k * r) = 1

def powerPart (h : Powered k r G) (x : G) : residual r G :=
  ⟨x ^ k, h.central _, by rw [← pow_mul, h.bounded]⟩

theorem mix_power (h : Powered k r G) (hk : k ≡ 1 [MOD r]) (x y : G) :
    mix k x y ^ k = x ^ k * y ^ k := by
  have fix (a : G) : (a ^ k) ^ k = a ^ k := by
    rw [pow_eq_pow_of_modEq hk (show (a ^ k) ^ r = 1 by rw [← pow_mul, h.bounded]), pow_one]
  have h₁ : Commute (x * y) ((x * y) ^ k) := (Commute.refl _).pow_right _
  have h₂ : Commute (x ^ k) (y ^ k) := mem_center_iff.mp (h.central _) _
  have h₃ : Commute (x * y * ((x * y) ^ k)⁻¹) (x ^ k * y ^ k) :=
    mem_center_iff.mp ((center G).mul_mem (h.central _) (h.central _)) _
  rw [mix, h₃.mul_pow, h₂.mul_pow, h₁.inv_right.mul_pow, inv_pow, fix, fix, fix,
    mul_inv_cancel, one_mul]

theorem power_respects (h : Powered k r G) (hk : k ≡ 1 [MOD r]) :
    Respects k (powerPart h) where
  unit := Subtype.ext (one_pow _)
  rev _ := Subtype.ext (inv_pow _ _)
  prod x y := Subtype.ext (mix_power h hk x y)

-- We will need separation on the central part as well, including any
-- central elements of order dividing k. Hence use the quotient by the
-- r-torsion of the center, not by the whole center.
instance : (residual r G).Normal where
  conj_mem x hx g := by
    rw [mem_center_iff.mp hx.1 g, mul_inv_cancel_right]; exact hx

theorem residual_quot_pow (h : Powered k r G) (x : G ⧸ residual r G) : x ^ k = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (powerPart h y).property

theorem residual_respects (h : Powered k r G) : Respects k (QuotientGroup.mk' (residual r G)) where
  unit := map_one _
  rev := map_inv _
  prod x y := by simp only [mix, map_mul, map_inv, map_pow, residual_quot_pow h, inv_one, mul_one]

theorem coordinates (h : Powered k r G) (hk : k ≡ 1 [MOD r]) {x y : G}
    (hq : QuotientGroup.mk' (residual r G) x = QuotientGroup.mk' (residual r G) y)
    (hp : powerPart h x = powerPart h y) : x = y := by
  have hz : x⁻¹ * y ∈ residual r G := QuotientGroup.eq.mp hq
  have hc : Commute x (x⁻¹ * y) := mem_center_iff.mp hz.1 _
  have he := hc.mul_pow k
  have hy : (x⁻¹ * y) ^ k = x⁻¹ * y := by rw [pow_eq_pow_of_modEq hk hz.2, pow_one]
  have hx : x ^ k = y ^ k := congrArg Subtype.val hp
  rw [mul_inv_cancel_left, hy, hx] at he
  exact inv_mul_eq_one.mp (mul_left_cancel ((mul_one (y ^ k)).trans he)).symm

end Kourovka961

-- Kourovka961
namespace Kourovka961

-- A word w stands for the law w = 1, with variables indexed by ℕ.
def isLaw.{u} (w : FreeGroup ℕ) (G : Type u) [Group G] : Prop :=
  ∀ a : ℕ → G, FreeGroup.lift a w = 1

def models.{u} (L : Set (FreeGroup ℕ)) (G : Type u) [Group G] : Prop :=
  ∀ w ∈ L, isLaw w G

-- Identify each equational class with its full set of laws.
abbrev Variety.{u} :=
  {L : Set (FreeGroup ℕ) //
    ∀ w : FreeGroup ℕ, w ∈ L ↔ ∀ (G : Type u) [Group G], models L G → isLaw w G}

-- The s auxiliary symbols all have arity k.
def symbols (k s : ℕ) : FirstOrder.Language where
  Functions n := {_i : Fin s // k = n}
  Relations _ := Empty

abbrev AuxTerm (k s : ℕ) := (symbols k s).Term (Fin k)

-- A finite conjunction of term equations in k = j + 1 variables.
abbrev StrongCondition :=
  Σ j : ℕ, Σ s : ℕ, List (AuxTerm (j + 1) s × AuxTerm (j + 1) s)

def translate {k s : ℕ} (w : Fin s → FreeGroup (Fin k)) :
    AuxTerm k s → FreeGroup ℕ
  | .var x => FreeGroup.of x.val
  | .func ⟨f, h⟩ args =>
      FreeGroup.lift (fun i => translate w (args (Fin.cast h i))) (w f)

-- One tuple of parameter-free group words works for all equations in all models.
def malcevTheory.{u} (V : Variety.{u}) : Set StrongCondition :=
  {c | ∃ w : Fin c.2.1 → FreeGroup (Fin (c.1 + 1)),
    ∀ e ∈ c.2.2, translate w e.1 * (translate w e.2)⁻¹ ∈ V.val}

abbrev Layer.{u} (T : Set StrongCondition) :=
  {V : Variety.{u} // malcevTheory V = T}

def largeTheories.{u} (d : ℕ) : Set (Set StrongCondition) :=
  {T | Cardinal.mk {V : Variety.{u} //
    malcevTheory V = T ∧ FreeGroup.of (0 : ℕ) ^ d ∈ V.val} = Cardinal.mk (Set ℕ)}

-- Ol'shanskii's groups S_i, as in the proof of Lemma 1: finite groups in one
-- locally finite variety W such that, for all i and n, S_i is not in the
-- variety generated by the other groups among the first n.
def olshanskiiInput.{u} : Prop :=
  ∃ (W : Variety.{u}) (S : ℕ → GrpCat.{u}),
    (∀ (G : Type u) [Group G], models W.val G → Group.FG G → Finite G) ∧
    (∀ i : ℕ, Finite (S i) ∧ models W.val (S i)) ∧
    (∀ i n : ℕ, i < n → ¬ models {w | ∀ j < n, j ≠ i → isLaw w (S j)} (S i))

abbrev Burnside (m n : ℕ) :=
  FreeGroup (Fin m) ⧸
    Subgroup.normalClosure (Set.range fun x : FreeGroup (Fin m) => x ^ n)

-- The m-generated central extensions of Adian and Atabekyan.
def adianAtabekyanInput.{u} : Prop :=
  ∀ (m n : ℕ), 1 < m → Odd n → 665 ≤ n →
    ∀ (D : Type u) [CommGroup D], Countable D →
      ∃ (H : GrpCat.{u}) (a : Fin m → H) (ι : D →* H) (q : H →* Burnside m n),
        Subgroup.closure (Set.range a) = ⊤ ∧
        Function.Injective ι ∧ ι.range ≤ Subgroup.center H ∧
        Function.Surjective q ∧ q.ker = ι.range

section
open FreeGroup (lift of)
open Subgroup
universe u

section
variable {k s : ℕ} {G H : Type u} [Group G] [Group H]

def ev (w : Fin s → FreeGroup (Fin k)) (a : ℕ → G) (t : AuxTerm k s) :=
  lift a (translate w t)

@[simp] theorem ev_var (w : Fin s → FreeGroup (Fin k)) (a : ℕ → G) (i : Fin k) :
    ev w a (.var i) = a i.val := by simp [ev, translate]

theorem ev_func (w : Fin s → FreeGroup (Fin k)) (a : ℕ → G) (f : Fin s)
    (t : Fin k → AuxTerm k s) :
    ev w a (.func ⟨f, rfl⟩ t) = lift (fun i => ev w a (t i)) (w f) := by
  simp [ev, translate, eval_subst]

theorem remix_ev {m : ℕ} (w z : Fin s → FreeGroup (Fin k))
    (hz : ∀ i (G H : Type u) [Group G] [Group H] (f : G → H), Respects m f →
      ∀ b : Fin k → G, f (lift b (z i)) = lift (fun j => f (b j)) (w i))
    (f : G → H) (hf : Respects m f) (a : ℕ → G) (t : AuxTerm k s) :
    f (ev z a t) = ev w (fun i => f (a i)) t := by
  induction t with
  | var i => simp
  | @func l g args ih =>
    obtain ⟨g, e⟩ := g
    change k = l at e
    subst l
    rw [ev_func, ev_func, hz g G H f hf]
    simp only [ih]

theorem eq_of_mem {V : Variety.{u}} (hm : models V.val G) (w : Fin s → FreeGroup (Fin k))
    (a : ℕ → G) (t u : AuxTerm k s)
    (h : translate w t * (translate w u)⁻¹ ∈ V.val) : ev w a t = ev w a u := by
  have e := hm _ h a
  rwa [map_mul, map_inv, mul_inv_eq_one] at e

theorem mem_of_eq (V : Variety.{u}) (w : Fin s → FreeGroup (Fin k)) (t u : AuxTerm k s)
    (h : ∀ (G : Type u) [Group G], models V.val G → ∀ a : ℕ → G, ev w a t = ev w a u) :
    translate w t * (translate w u)⁻¹ ∈ V.val := by
  apply (V.property _).mpr
  intro G _ hm a
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact h G hm a

end


-- Encoding finite group equations as a single strong condition.
section
variable {l : ℕ} {G H : Type u} [Group G] [Group H]

abbrev Expr (l : ℕ) := AuxTerm (l + 3) 3
abbrev Ops (l : ℕ) := Fin 3 → FreeGroup (Fin (l + 3))

def pairTerm (x y : Expr l) : Expr l :=
  .func ⟨0, rfl⟩ (fun i : Fin (l + 3) => if i = 0 then x else y)

def revTerm (x : Expr l) : Expr l := .func ⟨1, rfl⟩ (fun _ : Fin (l + 3) => x)
def nilTerm (x : Expr l) : Expr l := .func ⟨2, rfl⟩ (fun _ : Fin (l + 3) => x)

def binWord (w : Ops l) : Bin :=
  lift (fun i : Fin (l + 3) => of (decide (i = 0))) (w 0)

def unary (w : Ops l) (i : Fin 3) (x : G) := lift (fun _ => x) (w i)

@[simp] theorem unary_one (w : Ops l) (i : Fin 3) : unary w i (1 : G) = 1 := eval_one _

@[simp] theorem ev_pair (w : Ops l) (a : ℕ → G) (x y : Expr l) :
    ev w a (pairTerm x y) = op (binWord w) (ev w a x) (ev w a y) := by
  rw [pairTerm, ev_func, op, binWord, eval_subst]
  simp [apply_ite (ev w a)]

@[simp] theorem ev_rev (w : Ops l) (a : ℕ → G) (x : Expr l) :
    ev w a (revTerm x) = unary w 1 (ev w a x) := ev_func w a 1 _

@[simp] theorem ev_nil (w : Ops l) (a : ℕ → G) (x : Expr l) :
    ev w a (nilTerm x) = unary w 2 (ev w a x) := ev_func w a 2 _

def idx (l i : ℕ) : Fin (l + 3) := if h : i < l + 3 then ⟨i, h⟩ else 0

structure Interprets (w : Ops l) (f : G → H) : Prop where
  zero : ∀ x, f (unary w 2 x) = 1
  rev : ∀ x, f (unary w 1 x) = (f x)⁻¹
  mul : ∀ x y, f (op (binWord w) x y) = f x * f y

theorem code_exists (l : ℕ) (v : FreeGroup ℕ) : ∃ t : Expr l,
    ∀ (G H : Type u) [Group G] [Group H] (w : Ops l) (f : G → H), Interprets w f →
      ∀ a : ℕ → G, f (ev w a t) = lift (fun i => f (a (idx l i).val)) v := by
  induction v with
  | one =>
    exact ⟨nilTerm (.var 0), by intro G H _ _ w f h a; rw [ev_nil, h.zero, map_one]⟩
  | of i => exact ⟨.var (idx l i), by intros; simp⟩
  | inv_of _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨revTerm t, by intro G H _ _ w f h a; rw [ev_rev, h.rev, ht G H w f h, map_inv]⟩
  | mul _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨u, hu⟩ := hy
    exact ⟨pairTerm t u, by intro G H _ _ w f h a
                            rw [ev_pair, h.mul, ht G H w f h, hu G H w f h, map_mul]⟩

def equations (t : Expr l) : List (Expr l × Expr l) :=
  let x : Expr l := .var 0
  let y : Expr l := .var 1
  let z : Expr l := .var 2
  let e := nilTerm x
  [(e, nilTerm y), (pairTerm e x, x), (pairTerm x e, x),
    (pairTerm (pairTerm x y) z, pairTerm x (pairTerm y z)),
    (pairTerm (revTerm x) x, e), (t, e)]

def actual (l : ℕ) : Ops l := ![of 0 * of 1, (of 0)⁻¹, 1]

theorem actual_mul (x y : G) : op (binWord (actual l)) x y = x * y := by
  change lift _ (lift _ (of (0 : Fin (l + 3)) * of 1)) = _
  simp

theorem actual_inv (x : G) : unary (actual l) 1 x = x⁻¹ := by
  change lift (fun _ => x) ((of (0 : Fin (l + 3)))⁻¹) = _
  simp

theorem actual_one (x : G) : unary (actual l) 2 x = 1 := map_one _

theorem actual_eqns {v : FreeGroup ℕ} (t : Expr l)
    (ht : ∀ a : ℕ → G, ev (actual l) a t = lift (fun i => a (idx l i).val) v)
    (h : isLaw v G) (a : ℕ → G) (e : Expr l × Expr l) (he : e ∈ equations t) :
    ev (actual l) a e.1 = ev (actual l) a e.2 := by
  simp only [equations, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [actual_mul, actual_one, actual_inv, mul_assoc, ht, h _]

def assigns (x y z : G) : ℕ → G
  | 0 => x
  | 1 => y
  | _ => z

theorem read_eqns (t : Expr l) (w : Ops l)
    (h : ∀ a : ℕ → G, ∀ e ∈ equations t, ev w a e.1 = ev w a e.2) :
    ∃ _h : Valid (binWord w) G, Interprets w (tw (binWord w) : G → Twist (binWord w) G) ∧
      ∀ a : ℕ → G, ev w a t = 1 := by
  simp only [equations, List.forall_mem_cons, ev_nil, ev_pair,
    ev_rev, ev_var] at h
  have he (x : G) : unary w 2 x = 1 := (show unary w 2 x = unary w 2 (1 : G) from
    (h (assigns x 1 1)).1).trans (unary_one _ _)
  simp only [he] at h
  have hv : Valid (binWord w) G :=
    ⟨fun x => (h (assigns x 1 1)).2.1, fun x => (h (assigns x 1 1)).2.2.1,
      fun x y z => (h (assigns x y z)).2.2.2.1⟩
  refine ⟨hv, ⟨fun x => by rw [he, tw_one], ?_, fun _ _ => rfl⟩, fun a => (h a).2.2.2.2.2.1⟩
  intro x
  apply eq_inv_of_mul_eq_one_left
  exact congrArg (tw (binWord w)) (show op (binWord w) (unary w 1 x) x = 1 from
    (h (assigns x 1 1)).2.2.2.2.1)

end

-- Any particular law transfers to a uniform word group structure.
theorem transfer {V W : Variety.{u}} (h : malcevTheory V ⊆ malcevTheory W)
    {v : FreeGroup ℕ} (hv : v ∈ V.val) :
    ∃ w : Bin, ∀ (G : Type u) [Group G], models W.val G →
      ∃ _h : Valid w G, isLaw v (Twist w G) := by
  obtain ⟨l, hl⟩ := cut_exists.{u} v
  obtain ⟨t, ht⟩ := code_exists.{u} l v
  let c : StrongCondition := ⟨l + 2, 3, equations t⟩
  have hc : c ∈ malcevTheory V := by
    refine ⟨actual l, fun e he => mem_of_eq V (actual l) e.1 e.2 ?_⟩
    intro G _ hm a
    have hi : Interprets (actual l) (id : G → G) := ⟨actual_one, actual_inv, actual_mul⟩
    exact actual_eqns t (ht G G _ id hi) (hm v hv) a e he
  obtain ⟨w, hw⟩ := h hc
  refine ⟨binWord (l := l) w, fun G _ hm => ?_⟩
  obtain ⟨hh, hi, he⟩ := read_eqns (G := G) t w (fun a e h' =>
    eq_of_mem (V := W) hm w a e.1 e.2 (hw e h'))
  refine ⟨hh, fun a => ?_⟩
  have e := ht G _ w _ hi (fun i => (a i).val)
  rw [he, tw_one] at e
  refine Eq.trans (hl _ a _ ?_) e.symm
  intro i hi'
  simp only [idx, dite_eq_left (show i < l + 3 by omega)]
  rfl

-- Semantic generation and two elementary closure properties.
abbrev Family := ∀ (G : Type u) [Group G], Prop

def laws (C : Family.{u}) : Set (FreeGroup ℕ) :=
  {v | ∀ (G : Type u) [Group G], C G → isLaw v G}

theorem models_laws {C : Family.{u}} {G : Type u} [Group G] (h : C G) :
    models (laws C) G := fun _ hv => hv _ h

def genVar (C : Family.{u}) : Variety.{u} :=
  ⟨laws C, fun v => ⟨fun hv _ _ h => h v hv, fun hv G _ h => hv G (models_laws h)⟩⟩

theorem law_image {G H : Type*} [Group G] [Group H] {v : FreeGroup ℕ} (h : isLaw v G)
    (f : G →* H) (hf : Function.Surjective f) : isLaw v H := by
  intro a
  choose b hb using fun i => hf (a i)
  have e := eval_map f b v
  rw [h, map_one] at e
  simpa only [hb] using e.symm

theorem law_pred {G H : Type*} [Group G] [Group H] {v : FreeGroup ℕ} (h : isLaw v H)
    (f : G →* H) (hf : Function.Injective f) : isLaw v G := by
  intro a
  apply hf
  rw [eval_map, h, map_one]

theorem exp2_comm {G : Type*} [Group G] (h : ∀ x : G, x ^ 2 = 1) (x y : G) : Commute x y := by
  have he (z : G) : z⁻¹ = z := (eq_inv_of_mul_eq_one_left (by rw [← sq, h])).symm
  show x * y = y * x
  rw [← he (x * y), mul_inv_rev, he, he]

theorem singleton_layer :
    ∃ V : Variety.{u},
      (∀ (G : Type u) [Group G], models V.val G ↔ ∀ x : G, x ^ 2 = 1) ∧
      (∃ G : GrpCat.{u}, Nontrivial G ∧ models V.val G) ∧
      ∀ W : Variety.{u}, malcevTheory W = malcevTheory V → W = V := by
  let C : Family.{u} := fun G _ => ∀ x : G, x ^ 2 = 1
  let V := genVar C
  have he : of (0 : ℕ) ^ 2 ∈ V.val := by
    intro G _ h a; rw [map_pow, h]
  have hc (G : Type u) [Group G] : models V.val G ↔ ∀ x : G, x ^ 2 = 1 := by
    refine ⟨fun h x => ?_, fun h => models_laws (C := C) h⟩
    simpa using h _ he (fun _ => x)
  refine ⟨V, hc, ⟨GrpCat.of (Cyc.{u} 2), ?_, (hc _).mpr cyc_exp⟩, fun W hw => ?_⟩
  · change Nontrivial (Cyc.{u} 2)
    infer_instance
  apply Subtype.ext
  apply Set.Subset.antisymm
  · intro v hv G _ h
    obtain ⟨w, ht⟩ := transfer hw.le hv
    obtain ⟨h₁, h₂⟩ := ht G ((hc G).mpr h)
    let f : Twist w G →* G :=
      { toFun := Twist.val, map_one' := rfl,
        map_mul' := fun x y => op_comm w (exp2_comm h x.val y.val) }
    exact law_image h₂ f (fun x => ⟨tw w x, rfl⟩)
  · intro v hv
    apply (W.property _).mpr
    intro G _ h
    obtain ⟨w, ht⟩ := transfer hw.ge he
    obtain ⟨h₁, h₂⟩ := ht G h
    apply hv G
    intro x
    have e := h₂ (fun _ => tw w x)
    rw [map_pow, FreeGroup.lift_apply_of, ← tw_pow, tw_eq_one] at e
    exact e

-- Use one cyclic subgroup of a product, with a coordinate for each
-- element of each T_i, to extract a single exponent.
theorem bounded_product (U : Variety.{u}) (T : ℕ → GrpCat.{u})
    (hf : ∀ (G : Type u) [Group G], models U.val G → Group.FG G → Finite G)
    (ht : ∀ i, models U.val (T i)) : ∃ d : ℕ, 0 < d ∧ ∀ i (x : T i), x ^ d = 1 := by
  let A := ∀ i : ℕ, T i → T i
  let z : A := fun _ x => x
  have ha : models U.val A := by
    intro v hv a
    funext i x
    let e : A →* T i := { toFun := fun b => b i x, map_one' := rfl, map_mul' := fun _ _ => rfl }
    change e (lift a v) = 1
    rw [eval_map, ht i v hv]
  let Z := closure ({z} : Set A)
  have hz : models U.val Z := fun v hv => law_pred (ha v hv) Z.subtype Subtype.val_injective
  have fg : Group.FG Z := (Group.fg_iff_subgroup_fg Z).mpr
    ((Z.fg_iff).mpr ⟨{z}, rfl, Set.finite_singleton _⟩)
  have : Finite Z := hf _ hz fg
  refine ⟨Nat.card Z, Nat.card_pos, fun i x => ?_⟩
  let y : Z := ⟨z, subset_closure (Set.mem_singleton z)⟩
  exact congrArg (fun y : Z => y.val i x) (pow_card_eq_one' (x := y))

structure Independent (d : ℕ) (F : ℕ → GrpCat.{u}) (v : ℕ → FreeGroup ℕ) : Prop where
  fin : ∀ i, Finite (F i)
  exp : ∀ i (x : F i), x ^ d = 1
  law : ∀ i j, j ≠ i → isLaw (v i) (F j)
  fails : ∀ i, ¬isLaw (v i) (F i)

-- From finitely many of the other groups to all of them at once. The
-- words in the elements of S_i take only finitely many values on all the
-- S_j together, because W is locally finite.
theorem separate_one (W : Variety.{u}) (S : ℕ → GrpCat.{u})
    (hf : ∀ (G : Type u) [Group G], models W.val G → Group.FG G → Finite G)
    (hS : ∀ j, models W.val (S j)) (i : ℕ) (hi : Finite (S i))
    (hn : ∀ n, i < n → ¬ models {w | ∀ j < n, j ≠ i → isLaw w (S j)} (S i)) :
    ∃ v : FreeGroup ℕ, (∀ j, j ≠ i → isLaw v (S j)) ∧ ¬ isLaw v (S i) := by
  classical
  by_contra! h
  let P := ∀ j : ℕ, (S i → S j) → S j
  let g : S i → P := fun x _ b => b x
  let ev (j : ℕ) (b : S i → S j) : P →* S j :=
    { toFun := fun f => f j b, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hev (w : FreeGroup (S i)) (j : ℕ) (b : S i → S j) : lift g w j b = lift b w :=
    eval_map (ev j b) g w
  have hP : models W.val P := by
    intro v hv a
    funext j b
    change ev j b (lift a v) = 1
    rw [eval_map, hS j v hv]
  let R := (lift g).range
  have fg : Group.FG R := Group.fg_of_surjective (lift g).rangeRestrict_surjective
  have : Finite R :=
    hf R (fun v hv => law_pred (hP v hv) R.subtype Subtype.val_injective) fg
  have hb (r : R) : ∃ k : ℕ, (∀ j, j ≠ i → r.val j = 1) ∨ (k ≠ i ∧ r.val k ≠ 1) := by
    by_cases hr : ∀ j, j ≠ i → r.val j = 1
    · exact ⟨0, Or.inl hr⟩
    · push Not at hr
      obtain ⟨k, hk, hr⟩ := hr
      exact ⟨k, Or.inr ⟨hk, hr⟩⟩
  choose k hk using hb
  obtain ⟨M, hM⟩ := (Set.finite_range k).bddAbove
  refine hn (max M i + 1) (by omega) fun u hu c => ?_
  let w : FreeGroup (S i) := lift (fun n => of (c n)) u
  have hw (j : ℕ) (b : S i → S j) : lift b w = lift (fun n => b (c n)) u := by
    simp only [w, eval_subst, FreeGroup.lift_apply_of]
  have all : ∀ j, j ≠ i → ∀ b : S i → S j, lift b w = 1 := by
    let r : R := ⟨lift g w, w, rfl⟩
    rcases hk r with hr | ⟨hki, hr⟩
    · intro j hj b
      rw [← hev]
      exact congrFun (hr j hj) b
    · have hlt : k r < max M i + 1 := by
        have := hM (Set.mem_range_self r)
        omega
      exact absurd (funext fun b => (hev w _ b).trans ((hw _ b).trans (hu _ hlt hki _))) hr
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (S i)
  have hv := h (lift (fun x => of (e x)) w) (fun j hj a => by
    rw [eval_subst]
    exact all j hj _) (Function.extend e id fun _ => 1)
  simp only [eval_subst, FreeGroup.lift_apply_of, he.extend_apply] at hv
  rw [hw] at hv
  exact hv

theorem independent_exists (h : olshanskiiInput.{u}) :
    ∃ (d : ℕ) (F : ℕ → GrpCat.{u}) (v : ℕ → FreeGroup ℕ), 0 < d ∧ Independent d F v := by
  obtain ⟨W, S, hf, hS, hn⟩ := h
  obtain ⟨m, hm, he⟩ := bounded_product W S hf fun i => (hS i).2
  choose v hv using fun i =>
    separate_one W S hf (fun j => (hS j).2) i (hS i).1 (hn i)
  exact ⟨m, S, v, hm, fun i => (hS i).1, he, fun i => (hv i).1, fun i => (hv i).2⟩

theorem burn_power {n : ℕ} (x : Burnside 2 n) : x ^ n = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_range_self y))

structure Engine {d : ℕ} (P : Periods d) (H : Type u) [Group H] : Prop where
  central : ∀ x : H, x ^ P.n ∈ center H
  bound : ∀ x : H, x ^ (P.n * P.r) = 1
  bad : ∃ a b : H, delta P.k a b ≠ 1

theorem engine_exists {d : ℕ} (P : Periods d) (h : adianAtabekyanInput.{u}) :
    ∃ H : GrpCat.{u}, Engine P H := by
  have : NeZero P.r := ⟨P.rp.ne_zero⟩
  obtain ⟨H, a, j, q, ha, hj, hc, _, hq⟩ :=
    h 2 P.n (by decide) P.no P.nl (Many.{u} P.r) (by
      change Countable (ULift.{u} (ℕ →₀ ZMod P.r))
      infer_instance)
  have he (x : H) : x ^ P.n ∈ j.range := by rw [← hq, MonoidHom.mem_ker, map_pow, burn_power]
  refine ⟨H, fun x => hc (he x), ?_, defect P.rp P.mod_r a ha j hj ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp (he x)
    rw [pow_mul, ← hy, ← map_pow, many_exp, map_one]
  · intro x
    obtain ⟨m, hm⟩ := P.nk
    rw [hm, pow_mul]
    exact pow_mem (he x) _

-- Odd indices control group laws visible in the theory, even indices
-- control power defects. Use the full class satisfying these bounds as
-- generators: the two coordinate groups then need no further identification.
section
variable {d : ℕ}

def tag (P : Periods d) (v : ℕ → FreeGroup ℕ) (i : ℕ) :=
  v (2 * i + 1) ^ (P.q * P.n * P.r)

def mark (P : Periods d) (v : ℕ → FreeGroup ℕ) (i : ℕ) :=
  test P.k P.n (lift (fun j => of (j + 2)) (v (2 * i))) (of 0) (of 1)

theorem mark_iff (P : Periods d) (v : ℕ → FreeGroup ℕ) (i : ℕ) (G : Type u) [Group G] :
    isLaw (mark P v i) G ↔
      ∀ (a : ℕ → G) (z y : G), test P.k P.n (lift a (v (2 * i))) z y = 1 := by
  have eval (a : ℕ → G) : lift a (mark P v i) =
      test P.k P.n (lift (fun j => a (j + 2)) (v (2 * i))) (a 0) (a 1) := by
    simp [mark, map_test, eval_subst]
  constructor
  · intro h a z y
    let b : ℕ → G := fun | 0 => z | 1 => y | j + 2 => a j
    have e := h b
    rw [eval] at e
    exact e
  · intro h a; rw [eval, h]

structure Block (P : Periods d) (v : ℕ → FreeGroup ℕ) (I J : Set ℕ) (G : Type u) [Group G]
    : Prop extends Powered P.k P.r G where
  odd : ∀ i ∉ I, isLaw (tag P v i) G
  even : ∀ i ∉ J, isLaw (mark P v i) G

def grid (P : Periods d) (v : ℕ → FreeGroup ℕ) (I J : Set ℕ) : Variety.{u} :=
  genVar (Block P v I J)

variable {P : Periods d} {v : ℕ → FreeGroup ℕ} {I J : Set ℕ} {G : Type u} [Group G]

theorem small_block (hk : ∀ x : G, x ^ P.k = 1) (ho : ∀ i ∉ I, isLaw (tag P v i) G) :
    Block P v I J G where
  central x := by rw [hk]; exact one_mem _
  bounded x := pow_of_multiple (hk x) (dvd_mul_right _ _)
  odd := ho
  even i _ := by
    apply (mark_iff P v i G).mpr
    intro a z y
    rw [test, delta_eq, hk, hk, hk, one_mul]

theorem res_block (_h : Block P v I J G) : Block P v I ∅ (residual P.r G) := by
  have hc (x y : residual P.r G) : Commute x y := Subtype.ext (mem_center_iff.mp y.property.1 _)
  have he (x : residual P.r G) : x ^ P.k = x := by
    rw [pow_eq_pow_of_modEq P.mod_r (residual_pow x), pow_one]
  constructor
  · constructor
    · intro x; exact mem_center_iff.mpr fun y => (hc y _).eq
    · intro x; exact pow_of_multiple (residual_pow x) (dvd_mul_left _ _)
  · intro i _ a
    rw [tag, map_pow]
    exact pow_of_multiple (residual_pow _) (dvd_mul_left _ _)
  · intro i _
    apply (mark_iff P v i _).mpr
    intro a z y; rw [test, delta_eq, he, he, he]

theorem quot_block (h : Block P v I J G) : Block P v I ∅ (G ⧸ residual P.r G) :=
  small_block (residual_quot_pow h.toPowered) fun i hi =>
    law_image (h.odd i hi) _ (QuotientGroup.mk'_surjective _)

theorem block_eqn {l s : ℕ} (h : Block P v I J G) (w z : Fin s → FreeGroup (Fin l))
    (hz : ∀ i (G H : Type u) [Group G] [Group H] (f : G → H), Respects P.k f →
      ∀ b : Fin l → G, f (lift b (z i)) = lift (fun j => f (b j)) (w i))
    (t u : AuxTerm l s) (hw : translate w t * (translate w u)⁻¹ ∈ (grid.{u} P v I ∅).val)
    (a : ℕ → G) : ev z a t = ev z a u := by
  have aux (H : Type u) [Group H] (hh : Block P v I ∅ H) (f : G → H) (hf : Respects P.k f) :
      f (ev z a t) = f (ev z a u) := by
    rw [remix_ev w z hz f hf, remix_ev w z hz f hf]
    exact eq_of_mem (V := grid P v I ∅) (models_laws hh) w _ t u hw
  exact coordinates h.toPowered P.mod_r
    (aux _ (quot_block h) _ (residual_respects h.toPowered))
    (aux _ (res_block h) _ (power_respects h.toPowered P.mod_r))

theorem same_row (P : Periods d) (v : ℕ → FreeGroup ℕ) (I J : Set ℕ) :
    malcevTheory (grid.{u} P v I J) = malcevTheory (grid.{u} P v I ∅) := by
  apply Set.Subset.antisymm
  · rintro c ⟨w, hw⟩
    refine ⟨w, fun e he G _ h => ?_⟩
    exact hw e he G ⟨h.toPowered, h.odd, fun i _ => h.even i (by simp)⟩
  · rintro c ⟨w, hw⟩
    choose z hz using fun i => remix_exists.{u} P.k (w i)
    refine ⟨z, fun e he G _ h a => ?_⟩
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact block_eqn h w z hz e.1 e.2 (hw e he) a

theorem grid_bound (P : Periods d) (v : ℕ → FreeGroup ℕ) (I J : Set ℕ) :
    of (0 : ℕ) ^ (P.k * P.r) ∈ (grid.{u} P v I J).val := by
  intro G _ h a; rw [map_pow, h.bounded]

end

section
variable {d : ℕ} {P : Periods d} {F : ℕ → GrpCat.{u}} {v : ℕ → FreeGroup ℕ}
  {I J : Set ℕ} {i : ℕ}

theorem crown_block {H : Type u} [Group H] (he : Engine P H) (h : Independent d F v)
    (hi : i ∈ J) [Fintype (F (2 * i))] : Block P v I J (Crown H (F (2 * i))) where
  central := crown_pow he.central (h.exp _) P.dn
  bounded := crown_exp he.bound (h.exp _) P.dn
  odd j _ := by
    intro a
    rw [tag, map_pow]
    exact pow_of_multiple (crown_law he.central he.bound
      (h.law (2 * j + 1) (2 * i) (by omega)) a).2 P.nr
  even j hj := by
    have hn : i ≠ j := fun e => hj (e ▸ hi)
    apply (mark_iff P v j _).mpr
    intro a z y
    exact test_center (crown_law he.central he.bound (h.law (2 * j) (2 * i) (by omega)) a).1 z y

theorem marks_exact {H : Type u} [Group H] (he : Engine P H) (h : Independent d F v)
    (I J : Set ℕ) (i : ℕ) : mark P v i ∈ (grid.{u} P v I J).val ↔ i ∉ J := by
  classical
  refine ⟨fun hw hi => ?_, fun hn G _ hb => hb.even i hn⟩
  have : Finite (F (2 * i)) := h.fin _
  let _ := Fintype.ofFinite (F (2 * i))
  have hb := crown_block (I := I) he h hi
  obtain ⟨x, y, hxy⟩ := he.bad
  have hn := h.fails (2 * i)
  unfold isLaw at hn
  push Not at hn
  obtain ⟨c, hc⟩ := hn
  have ht : lift c (v (2 * i)) ^ P.n ≠ 1 := fun e => hc (kill P.nd e (h.exp _ _))
  obtain ⟨a, z, b, htest⟩ := crown_failure hxy ht
  exact htest ((mark_iff P v i _).mp (hw _ hb) a z b)

theorem column_inj {H : Type u} [Group H] (he : Engine P H) (h : Independent d F v)
    (I : Set ℕ) : Function.Injective (grid.{u} P v I) := by
  intro J J' eq
  ext i
  apply not_iff_not.mp
  rw [← marks_exact he h I, ← marks_exact he h I J', eq]

variable (P)

theorem plain_block {G : Type u} [Group G] (hg : ∀ x : G, x ^ (P.q * P.n) = 1) :
    Block P v I J G := by
  apply small_block (fun x => pow_of_multiple (hg x) (dvd_trans (dvd_mul_left _ _) P.bound))
  intro j _ a
  rw [tag, map_pow]
  exact pow_of_multiple (hg _) (dvd_mul_right _ _)

theorem top_block (h : Independent d F v) (hi : i ∈ I) : Block P v I J (F (2 * i + 1)) := by
  apply small_block (fun x => pow_of_multiple (h.exp _ x) (dvd_trans (dvd_mul_right _ _) P.dn))
  intro j hj a
  have hn : i ≠ j := fun e => hj (e ▸ hi)
  rw [tag, map_pow, h.law _ _ (by omega), one_pow]

theorem wreath_block {G : Type u} [Group G] (hg : ∀ x : G, x ^ (P.q * P.n) = 1)
    (h : Independent d F v) (hi : i ∈ I) : Block P v I J (G ≀ᵣ (F (2 * i + 1))) := by
  apply small_block (fun x => pow_of_multiple (wr_pow hg (h.exp _) x) P.bound)
  intro j hj a
  have hn : i ≠ j := fun e => hj (e ▸ hi)
  rw [tag, map_pow, pow_mul]
  have h1 : (lift a (v (2 * j + 1))).right = 1 := by
    change RegularWreathProduct.rightHom _ = (1 : F (2 * i + 1))
    rw [eval_map, h.law _ _ (by omega)]
  rw [base_pow h1 hg, one_pow]

-- The two auxiliary primes ensure that changing the multiplication
-- cannot erase an odd-index obstruction.
theorem odd_obstruction {A B : Type u} [CommGroup A] [CommGroup B]
    [Fintype B] (ca : Nat.card A = P.n) (cb : Nat.card B = P.q)
    {a : A} {b : B} (ha : a ≠ 1) (hb : b ≠ 1)
    (h : Independent d F v) (hi : i ∈ I) (w : Bin)
    (hw : ∀ (G : Type u) [Group G], models (grid.{u} P v I ∅).val G →
      ∃ _h : Valid w G, isLaw (tag P v i) (Twist w G)) : False := by
  classical
  have heA : ∀ x : A, x ^ P.n = 1 := fun x => by rw [← ca]; exact pow_card_eq_one'
  have heB : ∀ x : B, x ^ P.q = 1 := fun x => by rw [← cb]; exact pow_card_eq_one'
  have hA : ∀ x : A, x ^ (P.q * P.n) = 1 := fun x => pow_of_multiple (heA x) (dvd_mul_left _ _)
  have hB : ∀ x : B, x ^ (P.q * P.n) = 1 := fun x => pow_of_multiple (heB x) (dvd_mul_right _ _)
  have ok (G : Type u) [Group G] (hg : Block P v I ∅ G) : Valid w G :=
    (hw G (models_laws hg)).choose
  let T := F (2 * i + 1)
  have : Finite T := h.fin _
  let _ := Fintype.ofFinite T
  have va := ok _ (plain_block P hA)
  have vb := ok _ (plain_block P hB)
  have vk := ok _ (plain_block P (wr_pow heA heB))
  have va' := ok _ (wreath_block P hA h hi)
  have vb' := ok _ (wreath_block P hB h hi)
  have vk' := ok _ (wreath_block P (wr_pow heA heB) h hi)
  obtain ⟨vt, hl⟩ := hw _ (models_laws (top_block P h hi))
  obtain ⟨f, hf⟩ := recover w (ca.symm ▸ P.np) (by rw [ca, cb]; exact P.nq)
    (h.exp (2 * i + 1)) (by rw [ca]; exact P.nd) ha hb
  apply h.fails (2 * i + 1)
  intro c
  have hx := law_image hl f hf c
  rw [tag, map_pow] at hx
  exact kill P.separate hx (h.exp _ _)

theorem row_inj (h : Independent d F v) :
    Function.Injective (fun I => malcevTheory (grid.{u} P v I ∅)) := by
  have sep (I J : Set ℕ) (eq : malcevTheory (grid.{u} P v I ∅) = malcevTheory (grid.{u} P v J ∅)) :
      I ⊆ J := by
    intro i hi
    by_contra hn
    have hh : tag P v i ∈ (grid.{u} P v J ∅).val := fun _ _ hg => hg.odd i hn
    obtain ⟨w, hw⟩ := transfer eq.ge hh
    have : NeZero P.q := ⟨P.qp.ne_zero⟩
    have : Fact (1 < P.q) := ⟨P.qp.one_lt⟩
    have : Fact (1 < P.n) := ⟨P.np.one_lt⟩
    obtain ⟨a, ha⟩ := exists_ne (1 : Cyc.{u} P.n)
    obtain ⟨b, hb⟩ := exists_ne (1 : Cyc.{u} P.q)
    exact odd_obstruction P (cyc_card _) (cyc_card _) ha hb h hi w hw
  exact fun I J eq => Set.Subset.antisymm (sep I J eq) (sep J I eq.symm)
end

-- Upper bounds use countability only for ordinary laws, not the more
-- complicated type of auxiliary equations.
theorem varieties_le : Cardinal.mk Variety.{u} ≤ Cardinal.mk (Set ℕ) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (FreeGroup ℕ)
  exact (Cardinal.mk_subtype_le _).trans (Cardinal.mk_le_of_injective (Set.image_injective.mpr hf))

theorem layer_le (T : Set StrongCondition) :
    Cardinal.mk (Layer.{u} T) ≤ Cardinal.mk (Set ℕ) :=
  (Cardinal.mk_subtype_le _).trans varieties_le

theorem large_realized (m : ℕ) : largeTheories.{u} m ⊆ Set.range malcevTheory.{u} := by
  intro T h
  have hn : Cardinal.mk {V : Variety.{u} // malcevTheory V = T ∧ of (0 : ℕ) ^ m ∈ V.val} ≠ 0 :=
    ne_of_eq_of_ne h (Cardinal.mk_ne_zero_iff.mpr inferInstance)
  obtain ⟨V, he, _⟩ := Cardinal.mk_ne_zero_iff.mp hn
  exact ⟨V, he⟩

section
variable {d : ℕ} {P : Periods d} {F : ℕ → GrpCat.{u}} {v : ℕ → FreeGroup ℕ}
  {H : Type u} [Group H] (he : Engine P H) (h : Independent d F v)
include he h

theorem big_row (I : Set ℕ) :
    malcevTheory (grid.{u} P v I ∅) ∈ largeTheories.{u} (P.k * P.r) := by
  let T := malcevTheory (grid.{u} P v I ∅)
  let f : Set ℕ → {V : Variety.{u} // malcevTheory V = T ∧ of (0 : ℕ) ^ (P.k * P.r) ∈ V.val} :=
    fun J => ⟨grid P v I J, same_row P v I J, grid_bound P v I J⟩
  have hf : Function.Injective f := fun _ _ eq => column_inj he h I (congrArg Subtype.val eq)
  exact le_antisymm ((Cardinal.mk_subtype_le _).trans varieties_le) (Cardinal.mk_le_of_injective hf)

theorem full_layer (I : Set ℕ) :
    Cardinal.mk (Layer.{u} (malcevTheory (grid.{u} P v I ∅))) = Cardinal.mk (Set ℕ) := by
  let f : Set ℕ → Layer.{u} (malcevTheory (grid.{u} P v I ∅)) :=
    fun J => ⟨grid P v I J, same_row P v I J⟩
  have hf : Function.Injective f := fun _ _ eq => column_inj he h I (congrArg Subtype.val eq)
  exact le_antisymm (layer_le _) (Cardinal.mk_le_of_injective hf)

theorem many_rows : Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥(largeTheories.{u} (P.k * P.r)) := by
  let f : Set ℕ → ↥(largeTheories.{u} (P.k * P.r)) :=
    fun I => ⟨_, big_row he h I⟩
  have hf : Function.Injective f := fun _ _ eq => row_inj P h (congrArg Subtype.val eq)
  exact Cardinal.mk_le_of_injective hf
end

end

theorem group_variety_layers.{u}
    (hOlshanskii : olshanskiiInput.{u})
    (hAdianAtabekyan : adianAtabekyanInput.{u}) :
    Cardinal.mk ↥(Set.range malcevTheory.{u}) = Cardinal.mk (Set ℕ) ∧
    IsGreatest
      (Set.range fun V : Variety.{u} => Cardinal.mk (Layer.{u} (malcevTheory V)))
      (Cardinal.mk (Set ℕ)) ∧
    (∃ d : ℕ, 0 < d ∧ Cardinal.mk ↥(largeTheories.{u} d) = Cardinal.mk (Set ℕ)) ∧
    (∃ V : Variety.{u},
      (∀ (G : Type u) [Group G], models V.val G ↔ ∀ x : G, x ^ 2 = 1) ∧
      (∃ G : GrpCat.{u}, Nontrivial G ∧ models V.val G) ∧
      ∀ W : Variety.{u}, malcevTheory W = malcevTheory V → W = V) := by
  obtain ⟨d, F, v, hd, h⟩ := independent_exists hOlshanskii
  obtain ⟨P⟩ := periods_exist hd
  obtain ⟨H, he⟩ := engine_exists P hAdianAtabekyan
  have upper : Cardinal.mk ↥(Set.range malcevTheory.{u}) ≤ Cardinal.mk (Set ℕ) :=
    Cardinal.mk_range_le.trans varieties_le
  have middle := Cardinal.mk_le_mk_of_subset (large_realized.{u} (P.k * P.r))
  have lower := many_rows he h
  refine ⟨le_antisymm upper (lower.trans middle), ⟨?_, ?_⟩,
    ⟨P.k * P.r, Nat.mul_pos P.pos P.rp.pos, le_antisymm (middle.trans upper) lower⟩,
    singleton_layer⟩
  · exact ⟨grid P v ∅ ∅, full_layer he h ∅⟩
  · rintro _ ⟨V, rfl⟩
    exact layer_le _

end Kourovka961
