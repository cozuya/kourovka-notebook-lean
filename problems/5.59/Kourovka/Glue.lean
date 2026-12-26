module
public import Kourovka.Rewire

/-
One descending step. There are two block systems on X, for the A and B ports.
The extra coordinate e consists of permutations preserving those blocks and
commuting with the respective side actions. At a port of priority n we use this
choice, and at higher ports we transport it by turn. The new T is conjugated by
the inverse of rewA and the new S by rewB. For a square with lower priority n,
read it from its lower A port: the two possible directions are from_first and
from_second. The local rule in Switch, plus uniqueness of the adjacent priority-n
block, gives equality of both output coordinates. If both priorities are higher,
the old equality and commutation of the two transports suffice (preserve).
-/

@[expose] public section
namespace K559.Atlas
universe v
open Equiv Frame Blocks
variable {H K X : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}
variable {F : Frame A B g K} {p q n d : ℕ} {I : Type}

def Done (C : Atlas F p q X I n) (π : F.Priority I d) : Prop :=
  ∀ x, n ≤ π.rank (C.L x) → n ≤ π.rank (look (C.L x) F.t) → C.t x = C.s (C.h g⁻¹ x)

namespace Sites
variable {C : Atlas F p q X I (n+1)} (Z : C.Sites) (π : F.Priority I d)

/-- An update for a higher wall alongside a block being paired is determined
by this block alone. The distance-two colouring rules out a second block. -/
theorem determined {P Q L : K → I} {r} (hp : F.Clear 20 P) (hq : F.Clear 20 Q)
    (a : Hit π n P r L) (b : Hit π n Q r L) : Z.turn π P = Z.turn π Q := by
  have h (s : Bool) (M : K → I) : Hit π n P s M = Hit π n Q s M := by
    apply propext
    constructor
    · intro e
      obtain ⟨rfl,he⟩ := a.only e hp
      exact b.change he
    · intro e
      obtain ⟨rfl,he⟩ := b.only e hq
      exact a.change he
  have e : (fun r x => Hit π n P r (C.L x)) = (fun r x => Hit π n Q r (C.L x)) :=
    funext fun _ => funext fun _ => h ..
  have e' : (fun r x => Hit π n P r (C.L ((C.right r).symm x))) =
      (fun r x => Hit π n Q r (C.L ((C.right r).symm x))) :=
    funext fun _ => funext fun _ => h ..
  have eq : Z.piece π P (hp.cut (by decide)) = Z.piece π Q (hq.cut (by decide)) := by
    unfold piece
    congr 1 <;> congr 1
  apply Equiv.ext
  intro x
  rw [Z.turn_apply π (hp.cut (by decide)),Z.turn_apply π (hq.cut (by decide)),eq]

theorem across {x y} (r : Bool) (h : F.Block (size n+6) (C.L x) (C.L y))
    (lo : π.rank (C.L x) = n) (hi : n < π.rank (look (C.L x) (step F.t r))) :
    n < π.rank (look (C.L y) (step F.t r)) ∧
    Z.turn π (look (C.L y) (step F.t r)) = Z.turn π (look (C.L x) (step F.t r)) := by
  have high := hi.trans_eq (π.localRank ((h.same.shift (Small.step F r)).cut (by unfold size; omega)))
  refine ⟨high, Z.determined π (((C.clearA y).cut (by omega : 21 ≤ size n+40)).shift (Small.step F r))
    (((C.clearA x).cut (by omega : 21 ≤ size n+40)).shift (Small.step F r)) (r := r) (L := C.L x) ?_ ?_⟩
  · exact ⟨lo,high,1,F.W.one_mem,by simpa⟩
  · exact ⟨lo,hi,1,F.W.one_mem,by simpa using Block.refl F (size n+6) (C.L x)⟩

noncomputable def nextBoard : Atlas F p q (X × Z.E) I n where
  h := up.comp C.h
  P := C.P.map ((carry (Z.rewA π).symm).comp up)
  Q := C.Q.map ((carry (Z.rewB π)).comp up)
  hp := C.hp.map _
  hq := C.hq.map _
  ha u hu := Subgroup.mem_map.mpr ⟨_,C.ha u hu,Z.U_map π u hu⟩
  hb u hu := Subgroup.mem_map.mpr ⟨_,C.hb u hu,Z.V_map π u hu⟩
  t := carry (Z.rewA π).symm (up C.t)
  s := carry (Z.rewB π) (up C.s)
  ht := Subgroup.mem_map.mpr ⟨_,C.ht,rfl⟩
  hs := Subgroup.mem_map.mpr ⟨_,C.hs,rfl⟩
  L z := C.L z.1
  clear z := (C.clear _).cut (by unfold size; omega)
  ah a z := (C.ah a z.1).cut (by unfold size; omega)
  atT z := by
    let y := up (Y := Z.E) C.t (Z.rewA π z)
    have e := Z.U_close π ((Z.rewA π).symm y)
    rw [apply_symm_apply] at e
    apply (e.symm.cut (by omega : size n ≤ size n+5)).trans
    apply ((C.atT (Z.rewA π z).1).cut (by unfold size; omega : size n ≤ size (n+1))).trans
    exact ((Z.U_close π z).shift .t).cut (by omega)
  atS z := by
    let y := (Z.rewB π).symm z
    have e := Z.V_close π ((Z.rewB π).symm z)
    rw [apply_symm_apply] at e
    apply ((Z.V_close π (up C.s y)).cut (by omega : size n ≤ size n+5)).trans
    apply ((C.atS y.1).cut (by unfold size; omega : size n ≤ size (n+1))).trans
    simpa [Frame.s] using (((e.symm.shift (.h g⁻¹)).shift .t).cut (by omega : size n ≤ size n+3))

theorem nextT (z : X × Z.E) : (Z.nextBoard π).t z =
    (Z.rewA π).symm (up C.t (Z.rewA π z)) := rfl

theorem nextS (z : X × Z.E) : (Z.nextBoard π).s z =
    Z.rewB π (up C.s ((Z.rewB π).symm z)) := rfl

theorem upP {Y : Type v} (f : Perm X) (x : X) (y : Y) : up f (x,y) = (f x,y) := rfl

theorem from_first (x : X) (e : Z.E) (lo : π.rank (C.L x) = n)
    (hi : n < π.rank (look (C.L x) F.t)) :
    (Z.nextBoard π).t (x,e) = (Z.nextBoard π).s (C.G x,e) := by
  obtain ⟨high,eq⟩ := Z.across π true ((Z.ru _ _).mp (e.1.stays x)) lo hi
  have h1 : n < π.rank (C.L (C.t (e.1.f x))) := high.trans_eq
    ((C.highT _).rank π (by unfold size; omega)).symm
  have h2 : n < π.rank (C.b (C.G x)) := hi.trans_eq
    ((C.highG _).rank π (by unfold size; omega)).symm
  have h3 : π.rank (C.b (C.s (C.G x))) = n :=
    ((rc (C := C) x true).rank π (by unfold size; omega)).trans lo
  have eq1 := Z.equal π ((C.clearA _).cut (by omega))
    (((C.clearA _).shift .t).cut (by omega)) (C.highT (e.1.f x))
  have eq2 := Z.equal π ((C.clearB _).cut (by omega))
    (((C.clearA _).shift .t).cut (by omega)) (C.highG x)
  change Z.turn π (look (C.L (e.1.f x)) F.t) = Z.turn π (look (C.L x) F.t) at eq
  rw [nextT,nextS,Z.Ulow π lo,upP,Z.Uhigh' π h1,Z.Vhigh' π h2,upP,Z.Vlow π h3,eq1,eq2,eq]
  exact Prod.ext (Z.rule π true x lo hi e) rfl

theorem from_second (x : X) (e : Z.E) (lo : π.rank (C.L x) = n)
    (hi : n < π.rank (look (C.L x) F.t⁻¹)) :
    up C.G ((Z.nextBoard π).t.symm (x,e)) = (Z.nextBoard π).s.symm (x,e) := by
  obtain ⟨high,eq⟩ := Z.across π false ((Z.ru _ _).mp (e.1.stays x)) lo hi
  have h1 : n < π.rank (C.L (C.t.symm (e.1.f x))) := high.trans_eq
    ((C.highRev _).rank π (by unfold size; omega)).symm
  have h3 : π.rank (C.b (C.s.symm x)) = n :=
    ((rc (C := C) x false).rank π (by unfold size; omega)).trans lo
  have eq1 := Z.equal π ((C.clearA _).cut (by omega))
    ((C.clearB _).cut (by omega)) (C.highRev (e.1.f x))
  change Z.turn π (C.b (e.1.f x)) = Z.turn π (C.b x) at eq
  change up C.G ((Z.rewA π).symm (up C.t.symm (Z.rewA π (x,e)))) =
    Z.rewB π (up C.s.symm ((Z.rewB π).symm (x,e)))
  rw [Z.Ulow π lo,upP C.t.symm,Z.Uhigh' π h1,upP,Z.Vhigh' π (show n < π.rank (C.b x) from hi),
    upP,Z.Vlow π h3,eq1,eq]
  exact Prod.ext (Z.rule π false x lo hi e) rfl

theorem preserve (x : X) (e : Z.E) (h1 : n < π.rank (C.L x))
    (h2 : n < π.rank (look (C.L x) F.t)) (h : C.t x = C.s (C.G x)) :
    (Z.nextBoard π).t (x,e) = (Z.nextBoard π).s (C.G x,e) := by
  have ht := h2.trans_eq ((C.highT x).rank π (by unfold size; omega)).symm
  have hg := h2.trans_eq ((C.highG x).rank π (by unfold size; omega)).symm
  have h3 := h1.trans_eq ((C.lowT x).rank π (by unfold size; omega)).symm
  have et := Z.equal π ((C.clearA _).cut (by omega))
    (((C.clearA _).shift .t).cut (by omega)) (C.highT x)
  have eg := Z.equal π ((C.clearB _).cut (by omega))
    (((C.clearA _).shift .t).cut (by omega)) (C.highG x)
  have el := Z.equal π ((C.clearB _).cut (by omega)) ((C.clearA _).cut (by omega)) (C.lowT x)
  rw [nextT,nextS,Z.Uhigh π h1,upP,Z.Uhigh' π ht,Z.Vhigh' π hg,upP,← h,Z.Vhigh π h3,et,eg,el]
  exact Prod.ext rfl (Z.commute π _ ((C.clearA x).cut (by omega)) e).symm

theorem progress (hc : C.Done π) : (Z.nextBoard π).Done π := by
  rintro ⟨x,e⟩ h₁ h₂
  change n ≤ π.rank (C.L x) at h₁
  change n ≤ π.rank (look (C.L x) F.t) at h₂
  have hn := π.edge (C.L x) ((C.clearA x).cut (by omega)) true
  change π.rank (C.L x) ≠ π.rank (look (C.L x) F.t) at hn
  rcases h₁.eq_or_lt with h₁|h₁
  · exact Z.from_first π x e h₁.symm (by omega)
  rcases h₂.eq_or_lt with h₂|h₂
  · let N := Z.nextBoard π
    let z := N.t (x,e)
    have hl : π.rank (C.L z.1) = n :=
      (π.localRank ((N.atT (x,e)).cut (by unfold size; omega))).trans h₂.symm
    have a : F.Same 17 (look (C.L z.1) F.t⁻¹) (C.L x) := by
      have ht : F.Same 18 (C.L z.1) (look (C.L x) F.t) :=
        (N.atT (x,e)).cut (by unfold size; omega)
      simpa using ht.shift .i
    have he := Z.from_second π z.1 z.2 hl (h₁.trans_eq (π.localRank a).symm)
    change up C.G (N.t.symm (N.t (x,e))) = N.s.symm (N.t (x,e)) at he
    rw [symm_apply_apply] at he
    exact (N.s.eq_symm_apply.mp he).symm
  · exact Z.preserve π x e h₁ h₂ (hc x h₁ h₂)
end Sites

/-- Attach all priorities, maintaining the square identities already established. -/
theorem finish (π : F.Priority I d) [Finite X] [Nonempty X] (C : Atlas F p q X I n)
    (h : C.Done π) : ∃ (Y : Type v) (_ : Finite Y) (D : Board F p q Y),
      Function.Injective D.h ∧ D.t = D.s * D.h g⁻¹ := by
  induction n generalizing X with
  | zero =>
    refine ⟨X,inferInstance,C.toBoard,?_,Equiv.ext fun x => h x (Nat.zero_le _) (Nat.zero_le _)⟩
    intro a b hab
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have he : C.h a x = C.h b x := DFunLike.congr_fun hab x
    have e := (C.ah a x).symm.trans (by rw [he]; exact C.ah b x)
    exact inv_injective (F.inj (e.ident (C.clear x) (grow (by decide : 1 ≤ size 0) (Small.h _).inB)
      (grow (by decide : 1 ≤ size 0) (Small.h _).inB)))
  | succ n ih =>
    obtain ⟨Z⟩ := C.sites
    exact ih (Z.nextBoard π) (Z.progress π h)
end K559.Atlas
