module
public import Kourovka.Orbit
public import Kourovka.Exchange

@[expose] public section
namespace K559.Atlas
universe v
open Equiv Frame
variable {H K X : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}
variable {F : Frame A B g K} {p q n : ℕ} {I : Type}
variable (C : Atlas F p q X I (n+1))

abbrev G := C.h g⁻¹
def b (x : X) := look (C.L x) F.t⁻¹

def left (r : Bool) : Perm X := if r then C.t else C.G * C.t⁻¹
def right (r : Bool) : Perm X := if r then C.s * C.G else C.s⁻¹

theorem clearA (x : X) : F.Clear (size n+40) (C.L x) :=
  (C.clear x).cut (by unfold size; omega)

theorem clearB (x : X) : F.Clear (size n+39) (C.b x) := (C.clearA x).shift .i

theorem revT (x : X) : F.Same (size n+39) (C.L (C.t.symm x)) (look (C.L x) F.t⁻¹) := by
  have h := ((C.atT (C.t.symm x)).cut (by unfold size; omega : size n+40 ≤ size (n+1))).shift .i
  simpa using h.symm

theorem revS (x : X) : F.Same (size n+38) (C.L (C.s.symm x)) (look (C.L x) (F.t⁻¹*F.f g)) := by
  have h := (((C.atS (C.s.symm x)).cut
    (by unfold size; omega : size n+40 ≤ size (n+1))).shift .i).shift (.h g)
  simpa [Frame.s,mul_assoc] using h.symm

theorem go (x : X) : F.Same (size n+40) (C.L (C.G x)) (look (C.L x) (F.f g)) := by
  simpa only [map_inv,inv_inv] using (C.ah g⁻¹ x).cut
    (by unfold size; omega : size n+40 ≤ size (n+1))

def offset (F : Frame A B g K) (r : Bool) := if r then 1 else F.t⁻¹*F.f g*F.t⁻¹

theorem off_mem (F : Frame A B g K) (r) : offset F r ∈ F.W := by
  cases r
  · simpa [offset,mul_assoc] using F.W.inv_mem F.wT
  · exact F.W.one_mem

theorem shiftL (r : Bool) (x : X) : F.Block (size n+6) (C.b (C.left r x))
    (look (C.L x) (offset F r)) := by
  apply Same.block
  cases r
  · have h := ((C.go (C.t.symm x)).cut (by omega : size n+8 ≤ size n+40)).trans
      (((C.revT x).shift (.h g)).cut (by omega))
    simpa [left,b,offset] using h.shift .i
  · have h := (C.atT x).cut (by unfold size; omega : size n+8 ≤ size (n+1))
    simpa [left,b,offset] using h.shift .i

theorem shiftR (r : Bool) (x : X) : F.Block (size n+6) (C.b (C.right r x))
    (look (C.L x) (offset F r)) := by
  apply Same.block
  cases r
  · simpa [right,b,offset] using ((C.revS x).cut (by omega : size n+8 ≤ size n+38)).shift .i
  · have h := ((C.atS (C.G x)).cut (by unfold size; omega : size n+8 ≤ size (n+1))).trans
      (show F.Same (size n+8) (look (C.L (C.G x)) F.s) _ from by
        rw [Frame.s, ← look_look]
        exact (((C.go x).shift (.h g⁻¹)).shift .t).cut (by omega))
    simpa [right,b,offset] using h.shift .i

theorem highT (x) : F.Near (size n+10) (C.L (C.t x)) (look (C.L x) F.t) :=
  ((C.atT x).cut (by unfold size; omega : size n+11 ≤ size (n+1))).block.near

theorem highG (x) : F.Near (size n+10) (C.b (C.G x)) (look (C.L x) F.t) := by
  refine ⟨_,off_mem F false,?_⟩
  simpa [offset,b, mul_assoc] using (((C.go x).shift .i).cut (by omega : size n+11 ≤ size n+39)).block

theorem highRev (x) : F.Near (size n+10) (C.L (C.t.symm x)) (C.b x) :=
  ((C.revT x).cut (by omega : size n+11 ≤ size n+39)).block.near

theorem lowT (x) : F.Near (size n+10) (C.b (C.t x)) (C.L x) := by
  simpa [b] using (((C.atT x).cut (by unfold size; omega : size n+12 ≤ size (n+1))).shift .i).block.near

section Build
variable (D : Subgroup H) (u : X → K → I)
variable (hu : ∀ x, F.Clear 10 (u x))
variable (hd : ∀ d ∈ D, ∃ w ∈ F.W, (w = 1 → d = 1) ∧
    ∀ x, F.Block (size n+6) (u (C.h d x)) (look (u x) w))
include hd hu

theorem make_blocks : ∃ Z : Blocks X, Z.D = D.map C.h ∧
    (∀ x y, Z.rel x y ↔ F.Block (size n+6) (u x) (u y)) ∧
    (∀ d ∈ Z.D, ∀ x, F.Near (size n+6) (u (d x)) (u x)) ∧
    (∀ d ∈ Z.D, ∀ x, Z.rel (d x) x → d x = x) := by
  have sync : ∀ d ∈ D.map C.h, ∀ x y,
      F.Block (size n+6) (u (d x)) (u (d y)) ↔ F.Block (size n+6) (u x) (u y) := by
    rintro _ ⟨d,h,rfl⟩ x y
    obtain ⟨w,hw,_,he⟩ := hd d h
    constructor
    · intro e
      simpa using (((he x).symm.trans (e.trans (he y))).move (F.W.inv_mem hw))
    · exact fun e => (he x).trans ((e.move hw).trans (he y).symm)
  refine ⟨⟨fun x y => F.Block (size n+6) (u x) (u y),
    ⟨fun _ => Block.refl _ _ _,fun h => h.symm,fun h e => h.trans e⟩,_,sync⟩,rfl,fun _ _ => .rfl,?_,?_⟩
  · rintro _ ⟨d,h,rfl⟩ x
    obtain ⟨w,hw,_,he⟩ := hd d h
    exact ⟨w,hw,he x⟩
  · rintro _ ⟨d,h,rfl⟩ x e
    obtain ⟨w,hw,he,hs⟩ := hd d h
    have hh := (hs x).symm.trans e
    have heq : w = 1 := hu x (grow (by decide : 1 ≤ 10) (Small.w w hw).inB) (center _ _)
      (by simpa [look] using hh.same.at_one)
    rw [he heq,map_one]; rfl
end Build

structure Sites (C : Atlas F p q X I (n+1)) where
  U : Blocks X
  V : Blocks X
  du : U.D = A.map C.h
  dv : V.D = B.map C.h
  ru : ∀ x y, U.rel x y ↔ F.Block (size n+6) (C.L x) (C.L y)
  rv : ∀ x y, V.rel x y ↔ F.Block (size n+6) (C.b x) (C.b y)
  nu : ∀ d ∈ U.D, ∀ x, F.Near (size n+6) (C.L (d x)) (C.L x)
  nv : ∀ d ∈ V.D, ∀ x, F.Near (size n+6) (C.b (d x)) (C.b x)
  fu : ∀ d ∈ U.D, ∀ x, U.rel (d x) x → d x = x
  fv : ∀ d ∈ V.D, ∀ x, V.rel (d x) x → d x = x

theorem sites : Nonempty C.Sites := by
  have ha (d) (hd : d ∈ A) : ∃ w ∈ F.W, (w = 1 → d = 1) ∧
      ∀ x, F.Block (size n+6) (C.L (C.h d x)) (look (C.L x) w) :=
    ⟨_,F.wA d⁻¹ (A.inv_mem hd),fun h => inv_eq_one.mp (F.inj (h.trans (map_one _).symm)),
      fun x => ((C.ah d x).cut (by unfold size; omega : size n+7 ≤ size (n+1))).block⟩
  have hb (d) (hd : d ∈ B) : ∃ w ∈ F.W, (w = 1 → d = 1) ∧
      ∀ x, F.Block (size n+6) (C.b (C.h d x)) (look (C.b x) w) := by
    refine ⟨_, F.wB d⁻¹ (B.inv_mem hd), ?_, ?_⟩
    · intro he
      have e := mul_inv_eq_one.mp he
      exact inv_eq_one.mp (F.inj ((mul_left_cancel (e.trans (mul_one _).symm)).trans (map_one _).symm))
    intro x
    simpa [b,mul_assoc] using (((C.ah d x).cut
      (by unfold size; omega : size n+8 ≤ size (n+1))).shift .i).block
  obtain ⟨U,du,ru,nu,fu⟩ := C.make_blocks A C.L
    (fun x => (C.clearA x).cut (by omega)) ha
  obtain ⟨V,dv,rv,nv,fv⟩ := C.make_blocks B C.b
    (fun x => (C.clearB x).cut (by omega)) hb
  exact ⟨U,V,du,dv,ru,rv,nu,nv,fu,fv⟩

namespace Sites
variable {C} (Z : C.Sites)

def pair : Blocks.Pairing Z.U Z.V where
  L := C.left
  R := C.right
  parallel := by
    intro r x y
    rw [Z.rv,Z.ru]
    constructor
    · intro h
      have e := (C.shiftL r x).symm.trans (h.trans (C.shiftR r y))
      simpa using e.move (F.W.inv_mem (off_mem F r))
    · intro h
      exact (C.shiftL r x).trans ((h.move (off_mem F r)).trans (C.shiftR r y).symm)
end Sites
end K559.Atlas
