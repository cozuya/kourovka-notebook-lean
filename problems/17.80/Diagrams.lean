module
public import Contours

@[expose] public section

/-! Construction of a minimal diagram, with only the algebraic planarity
condition. The three operations corresponding to the normal closure are:
paste with disjoint serial numbers for a product, wrap a contour in fresh
edges for conjugation, and choose either direction of a single relator.
Afterwards fold consecutive inverse letters to obtain the prescribed word. -/
namespace Contour
variable {A : Type} {t p : FieldOn A} {u v w : Face A} {L M : Sheet A}
  {E F : Multiset (Edge A)}

theorem both_sum_zero (E : Multiset (Edge A)) (t : FieldOn A) :
    ((both E).map (inc t)).sum = 0 := by
  induction E using Multiset.induction_on with
  | empty => simp [both]
  | cons e E ih =>
    rw [both_cons, Multiset.map_add, Multiset.sum_add, ih]
    simp [pair_eq e true, inc]

theorem darts_sum_zero (ht : ∀ w ∈ L, delta t w = 0) :
    ((darts L).map (inc t)).sum = 0 := by
  induction L using Multiset.induction_on with
  | empty => simp [darts]
  | cons w L ih =>
    obtain ⟨a, b⟩ := Multiset.forall_mem_cons.mp ht
    rw [darts_cons, Multiset.map_add, Multiset.sum_add, ih b, add_zero, Multiset.map_coe,
      Multiset.sum_coe]; exact a

theorem boundary_zero (he : darts (w ::ₘ L) = both E) (ht : ∀ z ∈ L, delta t z = 0) :
    delta t w = 0 := by
  have h := both_sum_zero E t
  rw [← he, darts_cons, Multiset.map_add, Multiset.sum_add, darts_sum_zero ht, add_zero,
    Multiset.map_coe, Multiset.sum_coe] at h
  exact h

/- Each of the two distinguished periods vanishes separately, since
all other periods vanish and each edge occurs in both directions. Shift
the second height assignment so the two loops have the same base height. -/
theorem Picture.paste (hu : Picture (u ::ₘ L)) (hv : Picture (v ::ₘ M))
    (dis : Disjoint (darts (u ::ₘ L)) (darts (v ::ₘ M))) :
    Picture ((u ++ v) ::ₘ (L + M)) := by
  classical
  obtain ⟨⟨E, hE, e⟩, h⟩ := hu
  obtain ⟨⟨F, hF, f⟩, k⟩ := hv
  have hd : Disjoint E F := by
    rw [e, f] at dis
    exact Multiset.disjoint_left.mpr fun {i} hi hj => Multiset.disjoint_left.mp dis
      (mem_both.mpr hi : (i, true) ∈ both E) (mem_both.mpr hj)
  refine ⟨⟨E + F, Multiset.nodup_add.mpr ⟨hE, hF, hd⟩, ?_⟩, ?_⟩
  · rw [both_add, ← e, ← f, darts_cons, darts_cons, darts_cons, darts_add, ← Multiset.coe_add]
    ac_rfl
  intro t ht
  have hl : ∀ w ∈ L, delta t w = 0 := fun w hw => ht w
    (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inl hw)))
  have hm : ∀ w ∈ M, delta t w = 0 := fun w hw => ht w
    (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inr hw)))
  obtain ⟨p, hp⟩ := h t (Multiset.forall_mem_cons.mpr ⟨boundary_zero e hl, hl⟩)
  obtain ⟨q, hq⟩ := k t (Multiset.forall_mem_cons.mpr ⟨boundary_zero f hm, hm⟩)
  obtain ⟨x, hx⟩ := hp u (Multiset.mem_cons_self _ _)
  obtain ⟨y, hy⟩ := hq v (Multiset.mem_cons_self _ _)
  let c := x - y
  let r : FieldOn A := fun i => if i ∈ E then p i else q i + c
  have hr : ∀ w ∈ u ::ₘ L, ∀ a ∈ w, t a.1 = t a.1 ∧ p a.1 = r a.1 := by
    intro w hw a ha; simp [r, edge_mem e hw ha]
  have hs : ∀ w ∈ v ::ₘ M, ∀ a ∈ w, t a.1 = t a.1 ∧ q a.1 + c = r a.1 := by
    intro w hw a ha
    have hi := Multiset.disjoint_left.mp hd.symm (edge_mem f hw ha)
    simp [r, hi]
  refine ⟨r, Multiset.forall_mem_cons.mpr ⟨?_, ?_⟩⟩
  · have hy' := (hy.shift c).change (hs v (Multiset.mem_cons_self _ _))
    rw [show y + c = x by unfold c; ring] at hy'
    exact ⟨x, route_append.mpr ⟨x, hx.change (hr u (Multiset.mem_cons_self _ _)), hy'⟩⟩
  · intro z hz
    rcases Multiset.mem_add.mp hz with a|a
    · exact (hp z (Multiset.mem_cons_of_mem a)).change (hr z (Multiset.mem_cons_of_mem a))
    · exact ((hq z (Multiset.mem_cons_of_mem a)).shift c).change (hs z (Multiset.mem_cons_of_mem a))

theorem Picture.spur (h : Picture (w ::ₘ L)) (a : A) (b : Bool) :
    ∃ i : Edge A, i.1 = a ∧ Picture (((i, b) :: w ++ [(i, !b)]) ::ₘ L) := by
  classical
  obtain ⟨⟨E, hE, e⟩, hp⟩ := h
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (E.map Prod.snd).toFinset
  let i : Edge A := (a, n)
  have hi : i ∉ E := fun h => hn (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i, h, rfl⟩))
  refine ⟨i, rfl, ⟨i ::ₘ E, Multiset.nodup_cons.mpr ⟨hi, hE⟩, ?_⟩, ?_⟩
  · rw [both_cons, ← e, pair_eq i b, darts_cons, darts_cons, ← Multiset.coe_add]
    simp only [of_cons, Multiset.cons_add, Multiset.add_cons, Multiset.coe_nil, zero_add, add_zero]
    rw [Multiset.cons_swap]
  intro t ht
  rw [Multiset.forall_mem_cons] at ht
  obtain ⟨p, hp⟩ := hp t (Multiset.forall_mem_cons.mpr ⟨boundary_zero e ht.2, ht.2⟩)
  obtain ⟨⟨x, hx⟩, hL⟩ := Multiset.forall_mem_cons.mp hp
  let r := Function.update p i (x - if (!b) then 0 else t i)
  have hr : ∀ z ∈ w ::ₘ L, ∀ d ∈ z, t d.1 = t d.1 ∧ p d.1 = r d.1 := by
    intro z hz d hd
    have hn : d.1 ≠ i := fun h => hi (h ▸ edge_mem e hz hd)
    simp [r, hn]
  refine ⟨r, Multiset.forall_mem_cons.mpr ⟨?_, fun z hz => (hL z hz).change
    (hr z (Multiset.mem_cons_of_mem hz))⟩⟩
  have hs : start t r (i, !b) = x := by simp [start, r]
  refine ⟨start t r (i, b), ?_⟩
  rw [List.cons_append, Route, show revD (i, b) = (i, !b) from rfl, hs]
  exact ⟨rfl, route_append.mpr ⟨x, hx.change (hr w (Multiset.mem_cons_self _ _)), by
    simp [Route, hs, revD]⟩⟩

/-! A realization remembers the boundary and the multiset of the other
words, without committing to particular serial numbers for their edges. -/
def Realized (W : Multiset (Word A)) : Prop := ∃ L : Sheet A, L.map plain = W ∧ Picture L
variable {W U : Multiset (Word A)} {a b : Word A}

theorem Realized.unpack (h : Realized (a ::ₘ W)) :
    ∃ w L, plain w = a ∧ Multiset.map plain L = W ∧ Picture (w ::ₘ L) := by
  classical
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨w, hw, ha, hW⟩ := (Multiset.map_eq_cons ..).mpr hL
  exact ⟨w, L.erase w, ha, hW, by rw [Multiset.cons_erase hw]; exact h⟩

theorem empty_realized : Realized (([] : Word A) ::ₘ 0) := by
  refine ⟨([] : Face A) ::ₘ 0, by simp [plain], ⟨0, by simp, by simp [darts, both]⟩, ?_⟩
  intro t _
  exact ⟨0, Multiset.forall_mem_cons.mpr ⟨⟨0, rfl⟩, by simp⟩⟩

theorem Realized.drop_nil (h : Realized (([] : Word A) ::ₘ W)) : Realized W := by
  obtain ⟨w, L, hw, rfl, ⟨E, nd, e⟩, hp⟩ := h.unpack
  have : w = [] := by simpa [plain] using hw
  subst w
  refine ⟨L, rfl, ⟨E, nd, by simpa using e⟩, ?_⟩
  intro t ht
  obtain ⟨p, hp⟩ := hp t (Multiset.forall_mem_cons.mpr ⟨by simp [delta], ht⟩)
  exact ⟨p, (Multiset.forall_mem_cons.mp hp).2⟩

theorem map_plain (hg : Edge A → Edge A) (h : ∀ i, (hg i).1 = i.1) (L : Sheet A) :
    (renameS hg L).map plain = L.map plain := by
  simp [renameS, Multiset.map_map, plain_rename h]

theorem Realized.paste (ha : Realized (a ::ₘ W)) (hb : Realized (b ::ₘ U)) :
    Realized ((a ++ b) ::ₘ (W + U)) := by
  obtain ⟨u, L, rfl, rfl, h⟩ := ha.unpack
  obtain ⟨v, M, rfl, rfl, k⟩ := hb.unpack
  let f : Edge A → Edge A := fun e => (e.1, 2 * e.2)
  let g : Edge A → Edge A := fun e => (e.1, 2 * e.2 + 1)
  have hf : Function.Injective f := by rintro ⟨a, i⟩ ⟨b, j⟩; simp [f]
  have hg : Function.Injective g := by rintro ⟨a, i⟩ ⟨b, j⟩; simp [g]
  have h1 := h.rename hf
  have h2 := k.rename hg
  have dis : Disjoint (darts (renameS f (u ::ₘ L))) (darts (renameS g (v ::ₘ M))) := by
    rw [darts_rename, darts_rename]
    refine Multiset.disjoint_left.mpr fun {x} hx hy => ?_
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp hy
    have := congrArg (fun d : Dart A => d.1.2) hz
    simp only [renameD, f, g] at this; omega
  rw [rename_cons] at h1 h2
  rw [rename_cons, rename_cons] at dis
  refine ⟨_, ?_, h1.paste h2 dis⟩
  rw [Multiset.map_cons, Multiset.map_add, plain_append, map_plain f (fun _ => rfl),
    map_plain g (fun _ => rfl), plain_rename (g := f) (fun _ => rfl),
    plain_rename (g := g) (fun _ => rfl)]

theorem Realized.split (h : Realized ((a ++ b) ::ₘ W)) : Realized (a ::ₘ b ::ₘ W) := by
  obtain ⟨w, L, hw, rfl, hp⟩ := h.unpack
  obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hw
  exact ⟨_, by rw [Multiset.map_cons, Multiset.map_cons]; rfl, hp.split⟩

theorem Realized.wrap (h : Realized (a ::ₘ W)) (b : Word A) :
    Realized ((b ++ a ++ FreeGroup.invRev b) ::ₘ W) := by
  induction b with
  | nil => simpa [FreeGroup.invRev_empty] using h
  | cons d b ih =>
    obtain ⟨w, L, hw, rfl, hp⟩ := ih.unpack
    obtain ⟨i, hi, hk⟩ := hp.spur d.1 d.2
    refine ⟨_, ?_, hk⟩
    rw [Multiset.map_cons, plain_append, plain_cons, hw, hi, FreeGroup.invRev_cons,
      List.cons_append, List.cons_append, List.cons_append, List.append_assoc, List.append_assoc, List.append_assoc]
    change _ = (d :: (b ++ (a ++ (FreeGroup.invRev b ++ [(d.1, !d.2)])))) ::ₘ _
    simp only [plain_cons, hi]; rfl

end Contour

namespace Contour
open FreeGroup
variable {A : Type} {a b : Word A} {W : Multiset (Word A)}

theorem Realized.rot (h : Realized ((a ++ b) ::ₘ W)) : Realized ((b ++ a) ::ₘ W) := by
  obtain ⟨w, L, hw, rfl, hp⟩ := h.unpack
  obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hw
  exact ⟨_, by rw [Multiset.map_cons, plain_append]; rfl, hp.rot⟩

theorem Realized.fold {i : A} {s : Bool}
    (h : Realized (((i, s) :: (i, !s) :: a) ::ₘ W)) : Realized (a ::ₘ W) := by
  obtain ⟨w, L, hw, rfl, hp⟩ := h.unpack
  obtain ⟨⟨e, b⟩, v, rfl, h1, hv⟩ := List.map_eq_cons_iff.mp hw
  obtain ⟨⟨f, c⟩, u, rfl, h2, rfl⟩ := List.map_eq_cons_iff.mp hv
  obtain ⟨he, hb⟩ := Prod.mk.inj h1
  obtain ⟨hf, hc⟩ := Prod.mk.inj h2
  change b = s at hb; subst b
  change c = !s at hc; subst c
  obtain ⟨g, hg, hpic⟩ := hp.fold (he.trans hf.symm)
  exact ⟨_, by rw [map_plain g hg, Multiset.map_cons]; rfl, hpic⟩

theorem Realized.reduce (h : Realized (a ::ₘ W)) (r : Red a b) : Realized (b ::ₘ W) := by
  induction r with
  | refl => exact h
  | tail _ step ih =>
    cases step with
    | @not l k i s =>
      have h1 : Realized (((i, s) :: (i, !s) :: (k ++ l)) ::ₘ W) := ih.rot
      exact h1.fold.rot

theorem Realized.reduce_to (h : Realized (a ::ₘ W)) (e : mk a = mk b) (r : IsReduced b) :
    Realized (b ::ₘ W) := by
  obtain ⟨c, h1, h2⟩ := Red.exact.mp e
  rw [r.red_iff_eq.mp h2] at h1
  exact h.reduce h1

/- Joining faces whose tails are inverse gives a freely trivial
contour. Fold it to the empty word, then discard it. -/
theorem Picture.cancel {L : Sheet A} {i : Edge A} {s : Bool} {u v : Face A}
    (h : Picture (((i, s) :: u) ::ₘ ((i, !s) :: v) ::ₘ L))
    (e : plain v = invRev (plain u)) : Realized (L.map plain) := by
  have hw : Realized ((plain u ++ plain v) ::ₘ L.map plain) :=
    ⟨_, by rw [Multiset.map_cons, plain_append], h.join⟩
  exact (hw.reduce_to (b := []) (by rw [e, ← mul_mk, ← inv_mk, mul_inv_cancel, one_eq_mk])
    IsReduced.nil).drop_nil

/-! Realize products of conjugates, then reduce the distinguished contour
using Church-Rosser in the free group. -/
def Fills (P : Word A → Prop) (x : FreeGroup A) : Prop :=
  ∃ w W, mk w = x ∧ Realized (w ::ₘ W) ∧ ∀ z ∈ W, P z

variable {P : Word A → Prop} {x y : FreeGroup A}

theorem Fills.mul (hx : Fills P x) (hy : Fills P y) : Fills P (x * y) := by
  obtain ⟨u, L, rfl, h, hL⟩ := hx
  obtain ⟨v, M, rfl, k, hM⟩ := hy
  exact ⟨_, _, (mul_mk).symm, h.paste k, fun w hw =>
    (Multiset.mem_add.mp hw).elim (hL w) (hM w)⟩

theorem Fills.one : Fills P 1 := ⟨[], 0, rfl, empty_realized, by simp⟩

theorem Fills.conj (hx : Fills P x) (c : FreeGroup A) : Fills P (c * x * c⁻¹) := by
  obtain ⟨w, W, rfl, h, hW⟩ := hx
  obtain ⟨b⟩ := c
  exact ⟨_, _, rfl, h.wrap b, hW⟩

theorem Fills.single (h : P (invRev a)) : Fills P (mk a) := by
  have ha := (empty_realized (A := A)).wrap a
  rw [List.append_nil] at ha
  exact ⟨a, _, rfl, ha.split, Multiset.forall_mem_cons.mpr ⟨h, by simp⟩⟩

theorem fills_closure {R : Set (FreeGroup A)}
    (hr : ∀ g ∈ R, ∃ w, mk w = g ∧ P w ∧ P (invRev w))
    (hx : x ∈ Subgroup.normalClosure R) : Fills P x := by
  have aux : Fills P x ∧ Fills P x⁻¹ := by
    refine Subgroup.closure_induction (k := Group.conjugatesOfSet R)
      (p := fun g _ => Fills P g ∧ Fills P g⁻¹) ?_ ?_ ?_ ?_ hx
    · intro g hg
      obtain ⟨y, hy, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hg
      obtain ⟨c, rfl⟩ := isConj_iff.mp hc
      obtain ⟨w, rfl, h1, h2⟩ := hr y hy
      refine ⟨(Fills.single h2).conj c, ?_⟩
      rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc, inv_mk]
      exact (Fills.single (by rw [invRev_invRev]; exact h1)).conj c
    · rw [inv_one]; exact ⟨Fills.one, Fills.one⟩
    · intro a b _ _ ha hb
      rw [mul_inv_rev]; exact ⟨ha.1.mul hb.1, hb.2.mul ha.2⟩
    · intro a _ ha; rw [inv_inv]; exact ha.symm
  exact aux.1

def Minimal (P : Word A → Prop) (a : Word A) (L : Sheet A) : Prop :=
  ∀ W : Multiset (Word A), Realized (a ::ₘ W) → (∀ w ∈ W, P w) → L.card ≤ W.card

theorem diagram {R : Set (FreeGroup A)}
    (hr : ∀ g ∈ R, ∃ w, mk w = g ∧ P w ∧ P (invRev w))
    (hx : mk a ∈ Subgroup.normalClosure R) (ha : IsReduced a) :
    ∃ w L, plain w = a ∧ Picture (w ::ₘ L) ∧ (∀ z ∈ L, P (plain z)) ∧ Minimal P a L := by
  classical
  let B := fun n : ℕ => ∃ W : Multiset (Word A),
    W.card = n ∧ Realized (a ::ₘ W) ∧ ∀ z ∈ W, P z
  have h : ∃ n, B n := by
    obtain ⟨w, W, e, h, hP⟩ := fills_closure hr hx
    exact ⟨_, W, rfl, h.reduce_to e ha, hP⟩
  obtain ⟨W, hW, hw, hP⟩ := Nat.find_spec h
  obtain ⟨w, L, ha, rfl, hL⟩ := hw.unpack
  refine ⟨w, L, ha, hL, fun z hz => hP _ (Multiset.mem_map.mpr ⟨_, hz, rfl⟩), ?_⟩
  intro U hu hp
  rw [Multiset.card_map] at hW
  rw [hW]; exact Nat.find_min' h ⟨U, rfl, hu, hp⟩

end Contour
