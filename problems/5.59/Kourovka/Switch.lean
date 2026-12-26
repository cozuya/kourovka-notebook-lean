module
public import Kourovka.Parallel

@[expose] public section
namespace K559.Atlas.Sites
universe v
open Equiv Frame Blocks Pairing
variable {H K X : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}
variable {F : Frame A B g K} {p q n d : ℕ} {I : Type} {C : Atlas F p q X I (n+1)}
variable (Z : C.Sites) (π : F.Priority I d)

abbrev E := Fiber Z.U Z.V

theorem rc (x) (r) : F.Near (size n+6) (C.b (C.right r x)) (C.L x) :=
  ⟨_,off_mem F r,C.shiftR r x⟩

theorem rc' (x) (r) : F.Near (size n+6) (C.L ((C.right r).symm x)) (C.b x) := by
  simpa using (rc (C := C) ((C.right r).symm x) r).symm

def piece (P : K → I) (hc : F.Clear 10 P) : Swap Z.pair where
  a := {
    hit := fun r x => Hit π n P r (C.L x)
    sat := fun _ _ _ e h => h.change ((Z.ru _ _).mp e)
    sep := by
      rintro r s x _ hx hy u hu rfl
      obtain ⟨he,hb⟩ := hx.unique hy hc (Z.nu u hu x).symm
      exact ⟨he,(Z.fu u hu x ((Z.ru _ _).mpr hb.symm)).symm⟩ }
  b := {
    hit := fun r y => Hit π n P r (C.L ((C.right r).symm y))
    sat := by
      intro r y z h hh
      apply hh.change
      apply (Z.ru _ _).mp
      apply (Z.pair.right r _ _).mp
      simpa [pair] using h
    sep := by
      rintro r s y _ hy hz u hu rfl
      have near := (rc' (C := C) y r).trans ((Z.nv u hu y).symm.trans (rc' (u y) s).symm)
      obtain ⟨rfl,hb⟩ := hy.unique hz hc near
      have hh := (Z.pair.right r _ _).mpr ((Z.ru _ _).mpr hb.symm)
      exact ⟨rfl,(Z.fv u hu y (by simpa [pair] using hh)).symm⟩ }
  corr := by intro r x; simp [pair]

open Classical in
noncomputable def turn (P : K → I) : Perm Z.E :=
  if hc : F.Clear 10 P then
    let W := Z.piece π P hc
    ⟨W.shift,W.shift,W.invol,W.invol⟩
  else 1

variable {P Q : K → I}
theorem turn_apply (hc : F.Clear 10 P) (e : Z.E) :
    Z.turn π P e = (Z.piece π P hc).shift e := by simp [turn,hc]; rfl

theorem twice (P : K → I) (e : Z.E) : Z.turn π P (Z.turn π P e) = e := by
  by_cases h : F.Clear 10 P
  · rw [Z.turn_apply π h,Z.turn_apply π h]; exact (Z.piece π P h).invol _
  · simp [turn,h]

theorem equal (hp : F.Clear 10 P) (hq : F.Clear 10 Q) (h : F.Near (size n+10) P Q) :
    Z.turn π P = Z.turn π Q := by
  have e : (fun r x => Hit π n P r (C.L x)) = (fun r x => Hit π n Q r (C.L x)) := by
    funext r x
    exact propext ⟨fun a => a.replace h,fun a => a.replace h.symm⟩
  have e' : (fun r x => Hit π n P r (C.L ((C.right r).symm x))) =
      (fun r x => Hit π n Q r (C.L ((C.right r).symm x))) := by
    funext r x; exact congrFun (congrFun e r) _
  have eq : Z.piece π P hp = Z.piece π Q hq := by
    unfold piece
    congr 1 <;> congr 1
  apply Equiv.ext
  intro x
  rw [Z.turn_apply π hp,Z.turn_apply π hq,eq]

theorem idle (h : π.rank P ≤ n) (e : Z.E) : Z.turn π P e = e := by
  by_cases hp : F.Clear 10 P
  · rw [Z.turn_apply π hp]
    apply Prod.ext <;> apply Changes.ext <;> intro x
    · apply Swap.offA
      rintro ⟨r,y,hy,_⟩
      exact (not_lt_of_ge h) hy.2.1
    · apply Swap.offB
      rintro ⟨r,y,hy,_⟩
      exact (not_lt_of_ge h) hy.2.1
  · simp [turn,hp]

theorem commute (L : K → I) (hc : F.Clear 11 L) (e : Z.E) :
    Z.turn π L (Z.turn π (look L F.t) e) = Z.turn π (look L F.t) (Z.turn π L e) := by
  have h := hc.cut (by decide : 10 ≤ 11)
  have h' := hc.shift .t
  rw [Z.turn_apply π h,Z.turn_apply π h',Z.turn_apply π h',Z.turn_apply π h]
  apply Swap.commute
  constructor
  · rintro _ ⟨r,x,hx,u,hu,rfl⟩ ⟨s,y,hy,v,hv,he⟩
    have hn := Z.nu v hv y
    rw [he] at hn
    exact Hit.disjoint hx hy h ((Z.nu u hu x).symm.trans hn)
  · rintro _ ⟨r,x,hx,u,hu,rfl⟩ ⟨s,y,hy,v,hv,he⟩
    have hn := Z.nv v hv y
    rw [he] at hn
    exact Hit.disjoint hx hy h ((rc' (C := C) x r).trans
      ((Z.nv u hu x).symm.trans (hn.trans (rc' y s).symm)))

/-- Identity used when exactly one wall of a square is being attached. -/
theorem rule (r : Bool) (x : X) (lo : π.rank (C.L x) = n)
    (hi : n < π.rank (look (C.L x) (step F.t r))) (e : Z.E) :
    C.left r (e.1.f x) = (Z.turn π (look (C.L x) (step F.t r)) e).2.f (C.right r x) := by
  have hc := ((C.clearA x).cut (by omega : 11 ≤ size n+40)).shift (Small.step F r)
  rw [Z.turn_apply π hc]
  apply ((Z.piece π _ hc).back e r x _).symm
  exact ⟨lo,hi,1,F.W.one_mem,by simpa using Block.refl F (size n+6) (C.L x)⟩
end K559.Atlas.Sites
