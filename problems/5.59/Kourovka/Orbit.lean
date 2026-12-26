module
public import Kourovka.Board

@[expose] public section
namespace K559.Frame
universe v
variable {H K : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}
variable {F : Frame A B g K} {n m : ℕ} {I : Type} {L M N : K → I}

def Block (F : Frame A B g K) (n : ℕ) (L M : K → I) : Prop :=
  ∀ w ∈ F.W, F.Same n (look L w) (look M w)

def Near (F : Frame A B g K) (n : ℕ) (L M : K → I) : Prop :=
  ∃ w ∈ F.W, F.Block n L (look M w)

theorem Same.block (h : F.Same (n+1) L M) : F.Block n L M := fun _ hw => h.shift (.w _ hw)

theorem Block.same (h : F.Block n L M) : F.Same n L M := by simpa using h 1 F.W.one_mem

theorem Block.refl (F : Frame A B g K) (n) (L : K → I) : F.Block n L L := fun _ _ => .refl ..
theorem Block.symm (h : F.Block n L M) : F.Block n M L := fun _ hw => (h _ hw).symm
theorem Block.trans (h : F.Block n L M) (e : F.Block n M N) : F.Block n L N :=
  fun _ hw => (h _ hw).trans (e _ hw)
theorem Block.move (h : F.Block n L M) {w} (hw : w ∈ F.W) :
    F.Block n (look L w) (look M w) := fun u hu => by
  rw [look_look,look_look]; exact h _ (F.W.mul_mem hw hu)

theorem Block.near (h : F.Block n L M) : F.Near n L M := ⟨1,F.W.one_mem,by simpa⟩

theorem Near.refl (F : Frame A B g K) (n) (L : K → I) : F.Near n L L := (Block.refl F n L).near

theorem Near.symm (h : F.Near n L M) : F.Near n M L := by
  obtain ⟨w,hw,h⟩ := h
  exact ⟨_,F.W.inv_mem hw,by simpa using h.symm.move (F.W.inv_mem hw)⟩

theorem Near.trans (h : F.Near n L M) (e : F.Near n M N) : F.Near n L N := by
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨u,hu,e⟩ := e
  exact ⟨_,F.W.mul_mem hu hw,h.trans (by simpa using e.move hw)⟩

theorem Near.cut (h : F.Near n L M) (le : m ≤ n) : F.Near m L M := by
  obtain ⟨w,hw,h⟩ := h
  exact ⟨_,hw,fun _ hu => (h _ hu).cut le⟩

theorem Near.rank {d} (h : F.Near n L M) (p : F.Priority I d) (hn : 17 ≤ n) :
    p.rank L = p.rank M := by
  obtain ⟨w,hw,h⟩ := h
  exact (p.localRank (h.same.cut hn)).trans (p.fixed M w hw)

theorem Same.near {w} (h : F.Same (n+1) L (look M w)) (hw : w ∈ F.W) : F.Near n L M :=
  ⟨_,hw,h.block⟩

theorem sep (F : Frame A B g K) (r s : Bool) {v w u} (hv : v ∈ F.W) (hw : w ∈ F.W)
    (hu : u ∈ F.W) (he : v * (step F.t r)⁻¹ = w * (step F.t s)⁻¹ * u) :
    r = s ∧ v = w := by
  have hwv := F.W.mul_mem (F.W.inv_mem hw) hv
  have h : (w⁻¹ * v) * (step F.t r)⁻¹ = (step F.t s)⁻¹ * u := by
    rw [mul_assoc,he, ← mul_assoc,inv_mul_cancel_left]
  cases r <;> cases s <;> simp only [step, Bool.false_eq_true,ite_false,ite_true,inv_inv] at h
  · have hm := F.apart _ _ hwv hu h
    rw [hm,mul_one] at h
    exact ⟨rfl, inv_mul_eq_one.mp (mul_right_cancel (h.trans (one_mul _).symm)) |>.symm⟩
  · exact False.elim (F.direct _ _ hwv hu (by rw [mul_assoc,h,mul_inv_cancel_left]))
  · exact False.elim (F.direct _ _ hu hwv (by rw [← h,inv_mul_cancel_right]))
  · have hh : u * F.t = F.t * (w⁻¹*v) := by
      rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc,← h,inv_mul_cancel_right]
    have hm := F.apart _ _ hu hwv hh
    exact ⟨rfl,(inv_mul_eq_one.mp hm).symm⟩

variable {d : ℕ} (p : F.Priority I d) (n)

/-- A lower-priority block visible from a second wall. -/
def Hit (p : F.Priority I d) (n : ℕ) (P : K → I) (r : Bool) (L : K → I) :=
  p.rank L = n ∧ n < p.rank P ∧
    ∃ w ∈ F.W, F.Block (size n + 6) L (look P (w * (step F.t r)⁻¹))

variable {p n} {P Q : K → I} {r s : Bool}

theorem Hit.change (h : Hit p n P r L) (e : F.Block (size n+6) L M) : Hit p n P r M := by
  obtain ⟨hr,hp,w,hw,hh⟩ := h
  exact ⟨(e.near.rank p (by unfold size; omega)).symm.trans hr,hp,w,hw,e.symm.trans hh⟩

theorem Hit.replace (h : Hit p n P r L) (e : F.Near (size n+10) P Q) : Hit p n Q r L := by
  obtain ⟨hr,hp,w,hw,hh⟩ := h
  refine ⟨hr,hp.trans_eq (e.rank p (by unfold size; omega)),?_⟩
  obtain ⟨z,hz,he⟩ := e
  refine ⟨z*w,F.W.mul_mem hz hw,hh.trans ?_⟩
  have b := ((he _ hw).shift (Small.step F r).inv).cut (show size n+7 ≤ size n+9 by omega)
  simpa [mul_assoc] using b.block

theorem Hit.unique (h : Hit p n P r L) (e : Hit p n P s M)
    (hc : F.Clear 10 P) (he : F.Near (size n+6) L M) :
    r = s ∧ F.Block (size n+6) L M := by
  obtain ⟨_,_,u,hu,ha⟩ := h
  obtain ⟨_,_,v,hv,hb⟩ := e
  obtain ⟨w,hw,h⟩ := he
  have hs := (ha.symm.trans (h.trans (hb.move hw))).same
  rw [look_look] at hs
  have eq := hs.ident hc
    (grow (by decide : 2 ≤ 10) ((Small.w u hu).push (Small.step F r).inv.inB))
    (by rw [mul_assoc]; exact grow (by decide : 3 ≤ 10) ((Small.w v hv).push
      ((Small.step F s).inv.push (Small.w _ hw).inB)))
  obtain ⟨rfl,rfl⟩ := F.sep _ _ hu hv hw eq
  exact ⟨rfl,ha.trans hb.symm⟩

theorem Hit.disjoint (h : Hit p n P r L) (e : Hit p n (look P F.t) s M)
    (hc : F.Clear 10 P) (he : F.Near (size n+6) L M) : False := by
  obtain ⟨_,_,u,hu,ha⟩ := h
  obtain ⟨_,_,v,hv,hb⟩ := e
  obtain ⟨w,hw,h⟩ := he
  have hs := (ha.symm.trans (h.trans (hb.move hw))).same
  rw [look_look,look_look] at hs
  have eq := hs.ident hc
    (grow (by decide : 2 ≤ 10) ((Small.w u hu).push (Small.step F r).inv.inB))
    (by simp only [mul_assoc]; exact grow (by decide : 4 ≤ 10) (Small.t.push
      ((Small.w v hv).push ((Small.step F s).inv.push (Small.w _ hw).inB))))
  have a := congrArg F.sign eq
  have one : ∀ x y : Multiplicative (ZMod 2), x ≠ 1 → y ≠ 1 → x = y := by decide
  have b := one _ _ (signedStep F r) F.st
  have c := one _ _ (signedStep F s) F.st
  simp [b,c,F.sw _ hu,F.sw _ hv,F.sw _ hw] at a
  exact F.st a

/-- There is at most one lower block of a given priority incident to a wall. -/
theorem Hit.only (h : Hit p n P r L) (e : Hit p n P s M) (hc : F.Clear 20 P) :
    r = s ∧ F.Block (size n+6) L M := by
  apply h.unique e (hc.cut (by decide))
  obtain ⟨hr,_,u,hu,ha⟩ := h
  obtain ⟨hs,_,v,hv,hb⟩ := e
  let a := u * (step F.t r)⁻¹
  let b := v * (step F.t s)⁻¹
  have eq : p.rank (look P a) = p.rank (look P b) :=
    (ha.near.rank p (by unfold size; omega)).symm.trans ((hr.trans hs.symm).trans
      (hb.near.rank p (by unfold size; omega)))
  have hm : a⁻¹ * b ∈ F.W := by
    by_contra hn
    have aa : a ∈ F.ball 2 := (Small.w _ hu).push (Small.step F r).inv.inB
    have ia : a⁻¹ ∈ F.ball 2 := by
      rw [show a⁻¹ = step F.t r * u⁻¹ by simp [a]]
      exact (Small.step F r).push (Small.w _ hu).inv.inB
    have bb : b ∈ F.ball 2 := (Small.w _ hv).push (Small.step F s).inv.inB
    have hclear := (hc.cut (by decide : 17+2 ≤ 20)).many (n := 17) aa
    exact p.far _ hclear _ (Frame.append (m := 2) (n := 2) ia bb) hn (by simpa using eq)
  exact ha.near.trans (Near.trans (show F.Near (size n+6) (look P a) (look P b) from
    Near.symm ⟨_,hm,by simpa using Block.refl F (size n+6) (look P b)⟩) hb.near.symm)

end K559.Frame
