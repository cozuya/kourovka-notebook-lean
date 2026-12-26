module
public import Diagrams

@[expose] public section

namespace Contour
open Classical
variable {A : Type}

/-! Two corners count as one vertex if all compatible height functions
agree there. This suffices both for the dimension bound and for moving
along a link. -/
abbrev Heights (L : Sheet A) :=
  {h : FieldOn A × FieldOn A // ∀ z ∈ L, Loop h.1 h.2 z}
abbrev Point (L : Sheet A) := Heights L → ℚ

def point (L : Sheet A) (d : Dart A) : Point L := fun h => start h.val.1 h.val.2 d

noncomputable def vertices (L : Sheet A) : Finset (Point L) :=
  ((darts L).map (point L)).toFinset

theorem point_mem {L : Sheet A} {d : Dart A} (hd : d ∈ darts L) : point L d ∈ vertices L :=
  Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨d, hd, rfl⟩)

/- The maps are the face periods of edge increments, and the edge
differences of vertex heights. Only the interior faces need to be
included among the periods, by `boundary_zero`. -/
noncomputable def expandEdge (E : Finset (Edge A)) (t : E → ℚ) : FieldOn A :=
  fun i => if h : i ∈ E then t ⟨i, h⟩ else 0

noncomputable def periods (E : Finset (Edge A)) (F : Finset (Face A)) :
    (E → ℚ) →ₗ[ℚ] (F → ℚ) where
  toFun t z := delta (expandEdge E t) z.val
  map_add' t s := by
    ext ⟨z, hz⟩
    change delta _ z = delta _ z + delta _ z
    clear hz
    induction z with
    | nil => simp [delta]
    | cons a z ih =>
      simp only [delta_cons, ih]
      have ha : inc (expandEdge E (t + s)) a = inc (expandEdge E t) a + inc (expandEdge E s) a := by
        simp only [inc, expandEdge]; split_ifs <;> simp; ring
      rw [ha]; ring
  map_smul' c t := by
    ext ⟨z, hz⟩
    change delta _ z = c * delta _ z
    clear hz
    induction z with
    | nil => simp [delta]
    | cons a z ih =>
      simp only [delta_cons, ih]
      have ha : inc (expandEdge E (c • t)) a = c * inc (expandEdge E t) a := by
        simp only [inc, expandEdge]; split_ifs <;> simp
      rw [ha]; ring

noncomputable def diff (L : Sheet A) (E : Finset (Edge A)) (he : darts L = both E.val) :
    (vertices L → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun f i :=
    f ⟨point L (i.val, false), point_mem (by rw [he, mem_both]; exact i.property)⟩ -
    f ⟨point L (i.val, true), point_mem (by rw [he, mem_both]; exact i.property)⟩
  map_add' f g := by ext; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

theorem ker_le {L : Sheet A} {w : Face A} {E : Finset (Edge A)}
    (hp : Planar (w ::ₘ L)) (he : darts (w ::ₘ L) = both E.val) :
    (periods E L.toFinset).ker ≤ (diff _ E he).range := by
  intro t ht
  have h0 : ∀ z ∈ L, delta (expandEdge E t) z = 0 := by
    intro z hz
    exact congrFun (LinearMap.mem_ker.mp ht) ⟨z, Multiset.mem_toFinset.mpr hz⟩
  obtain ⟨p, hp⟩ := hp _ (Multiset.forall_mem_cons.mpr ⟨boundary_zero he h0, h0⟩)
  let h : Heights (w ::ₘ L) := ⟨(expandEdge E t, p), hp⟩
  refine ⟨fun a => a.val h, ?_⟩
  ext i
  change start (expandEdge E t) p (i.val, false) - start (expandEdge E t) p (i.val, true) = t i
  simp [start, expandEdge, i.property]

/- E - F ≤ dim ker periods ≤ rank diff ≤ V - 1. The last inequality
uses the nonzero all-ones function on vertices. -/
theorem euler_bound {L : Sheet A} {w : Face A} {E : Multiset (Edge A)}
    (hp : Planar (w ::ₘ L)) (he : darts (w ::ₘ L) = both E) (nd : E.Nodup) (hw : w ≠ []) :
    E.card < (vertices (w ::ₘ L)).card + L.card := by
  let S := w ::ₘ L
  let T : Finset (Edge A) := ⟨E, nd⟩
  let f := diff S T he
  let g := periods T L.toFinset
  have hn : f.ker ≠ ⊥ := by
    have h1 : (1 : vertices S → ℚ) ∈ f.ker := by
      rw [LinearMap.mem_ker]; ext; simp [f, diff]
    intro h
    rw [h, Submodule.mem_bot] at h1
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw
    have hd : a ∈ darts S := mem_darts.mpr ⟨w, Multiset.mem_cons_self _ _, ha⟩
    exact one_ne_zero (α := ℚ) (congrFun h1 ⟨_, point_mem hd⟩)
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := g.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_mono (show g.ker ≤ f.range from ker_le hp he)
  have h4 := g.range.finrank_le
  have h5 := mt Submodule.finrank_eq_zero.mp hn
  simp only [Module.finrank_pi, Fintype.card_coe] at h1 h2 h4
  have h6 := Multiset.toFinset_card_le L
  change T.card < (vertices S).card + L.card
  omega

end Contour

namespace Contour
open Classical
variable {A B X Y : Type}

/-! A turn compares the labels just after the sides of a contour to the
labels just before them. We use this both for vertices and for states. -/
def Turn (f g : A → X) : List A → Prop
  | [] => True
  | d :: w => (d :: w).map f = w.map g ++ [g d]

theorem Turn.map {f g : B → X} {h : A → B} {l : List A}
    (ht : Turn f g (l.map h)) : Turn (f ∘ h) (g ∘ h) l := by
  cases l with
  | nil => trivial
  | cons => simpa [Turn, Function.comp_def] using ht

theorem map_pair_aux {f g : A → X} {p q : A → Y} {l w : List A} {a : X} {b : Y}
    (h1 : l.map f = w.map g ++ [a]) (h2 : l.map p = w.map q ++ [b]) (F : X → Y → ℤ) :
    l.map (fun d => F (f d) (p d)) = w.map (fun d => F (g d) (q d)) ++ [F a b] := by
  induction w generalizing l with
  | nil =>
    cases l with
    | nil => simp at h1
    | cons d l => simp at h1 h2; simp [h1.1, h1.2, h2.1]
  | cons d w ih =>
    cases l with
    | nil => simp at h1
    | cons c l =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h1 h2
      simp only [List.map_cons, List.cons_append, h1.1, h2.1, ih h1.2 h2.2]

theorem Turn.sum {f g : A → X} {p q : A → Y} {l : List A}
    (h1 : Turn f g l) (h2 : Turn p q l) (F : X → Y → ℤ) :
    (l.map (fun d => F (f d) (p d))).sum = (l.map (fun d => F (g d) (q d))).sum := by
  cases l with
  | nil => rfl
  | cons d w =>
    rw [Turn] at h1 h2
    rw [map_pair_aux h1 h2 F]; simp [add_comm]

variable {L : Sheet A} {w : Face A} {E : Multiset (Edge A)}

theorem point_turn_aux {d : Dart A} {a : Point L}
    (h : ∀ h : Heights L, ∃ x, Route h.val.1 h.val.2 (d :: w) x (a h)) :
    (d :: w).map (point L ∘ revD) = w.map (point L) ++ [a] := by
  induction w generalizing d with
  | nil =>
    have he : point L (revD d) = a := by
      funext z; obtain ⟨_, _, hy⟩ := h z; exact hy
    simp [he]
  | cons e w ih =>
    have he : point L (revD d) = point L e := by
      funext z; obtain ⟨_, _, hy, _⟩ := h z; exact hy
    have hk : ∀ h : Heights L, ∃ x, Route h.val.1 h.val.2 (e :: w) x (a h) := by
      intro z; obtain ⟨_, _, hy⟩ := h z; exact ⟨_, hy⟩
    rw [List.map_cons, ih hk, List.map_cons, List.cons_append, Function.comp_apply, he]

theorem point_turn (h : w ∈ L) : Turn (point L ∘ revD) (point L) w := by
  cases w with
  | nil => trivial
  | cons d w =>
    rw [Turn]
    apply point_turn_aux
    intro z; obtain ⟨x, rfl, hx⟩ := z.property _ h
    exact ⟨_, rfl, hx⟩

theorem sum_faces (f g : Dart A → ℤ)
    (h : ∀ w ∈ L, (w.map f).sum = (w.map g).sum) :
    ((darts L).map f).sum = ((darts L).map g).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [darts]
  | cons w L ih =>
    obtain ⟨a, b⟩ := Multiset.forall_mem_cons.mp h
    simp only [darts_cons, Multiset.map_add, Multiset.sum_add, ih b,
      Multiset.map_coe, Multiset.sum_coe, a]

theorem rev_both (E : Multiset (Edge A)) : (both E).map revD = both E := by
  induction E using Multiset.induction_on with
  | empty => simp [both]
  | cons i E ih =>
    rw [both_cons, Multiset.map_add, ih, pair_eq i true, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_zero, Multiset.cons_swap (i, true)]; rfl

/- At a dart d, cross the edge and take the next side of the opposite
face. This leaves the vertex unchanged. The sum of any function of
vertex and state is unchanged as well: reverse all darts, then use the
cyclic shift on each contour. -/
theorem conserve (he : darts L = both E) {f g : Dart A → B}
    (ht : ∀ w ∈ L, Turn f g w) (P : Point L → B → ℤ) :
    ((darts L).map (fun d => P (point L d) (f (revD d)))).sum =
    ((darts L).map (fun d => P (point L d) (g d))).sum := by
  have h := sum_faces _ _ (fun w hw => (point_turn (L := L) hw).sum (ht w hw) P)
  rw [← h]
  have hr : (darts L).map revD = darts L := he.symm ▸ rev_both E
  conv => lhs; rw [← hr, Multiset.map_map]
  simp

theorem edge_bound (E : Multiset (Edge A)) (c : Dart A → ℤ)
    (h : ∀ d ∈ both E, c d + c (revD d) ≤ 10) :
    ((both E).map c).sum ≤ 10 * E.card := by
  induction E using Multiset.induction_on with
  | empty => simp [both]
  | cons i E ih =>
    have ha := h (i, true) (by simp [pair])
    have hb := ih fun d hd => h d (by rw [both_cons]; exact Multiset.mem_add.mpr (.inr hd))
    rw [both_cons, Multiset.map_add, Multiset.sum_add, pair_eq i true]
    change c (i, true) + c (i, false) ≤ 10 at ha
    simp; omega

theorem face_bound (c : Dart A → ℤ) (L : Sheet A) (h : ∀ w ∈ L, 10 ≤ (w.map c).sum) :
    10 * (L.card : ℤ) ≤ ((darts L).map c).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [darts]
  | cons w L ih =>
    obtain ⟨h1, h2⟩ := Multiset.forall_mem_cons.mp h
    specialize ih h2
    rw [darts_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe,
      Multiset.card_cons]; push_cast; omega

theorem choose_reps (L : Sheet A) [Nonempty B] (g : Dart A → B) :
    ∃ r : Point L → B, ∀ z ∈ vertices L, ∃ d ∈ darts L, point L d = z ∧ g d = r z := by
  have h : ∀ z : Point L, ∃ b, z ∈ vertices L → ∃ d ∈ darts L, point L d = z ∧ g d = b := by
    intro z
    by_cases hz : z ∈ vertices L
    · obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
      exact ⟨g d, fun _ => ⟨_, hd, rfl, rfl⟩⟩
    · exact ⟨Classical.arbitrary B, fun h => (hz h).elim⟩
  choose r hr using h
  exact ⟨r, hr⟩

theorem rep_bound {r : Point L → B} {g : Dart A → B} {j : B → ℕ}
    (hd : (darts L).Nodup)
    (hr : ∀ z ∈ vertices L, ∃ d ∈ darts L, point L d = z ∧ g d = r z) :
    10 * ((vertices L).card : ℤ) ≤
      ((darts L).map (fun d => if j (g d) = j (r (point L d)) then (10 : ℤ) else 0)).sum := by
  let D : Finset (Dart A) := ⟨darts L, hd⟩
  let p := fun d => j (g d) = j (r (point L d))
  have hs : vertices L ⊆ (D.filter p).image (point L) := by
    intro z hz
    obtain ⟨d, hd', rfl, hg⟩ := hr z hz
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hd', congrArg j hg⟩, rfl⟩
  have hcard := (Finset.card_le_card hs).trans Finset.card_image_le
  change _ ≤ ∑ d ∈ D, if p d then (10 : ℤ) else 0
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard) (by norm_num)

/-! Every directed side pays a fee for its own face and a charge for its
initial vertex. An arbitrary representative state at each vertex collects
the full return bonus. This also works with repeated boundary vertices.
The sums of fees and charges are at least 10F and 10V respectively,
while together they are at most 10E. -/
theorem impossible [Nonempty B] (hp : Picture (w ::ₘ L)) (hw : w ≠ [])
    (g : Dart A → B) (f : B → B) (j : B → ℕ) (P : B → B → ℤ)
    (c fee : Dart A → ℤ)
    (ht : ∀ z ∈ w ::ₘ L, Turn (f ∘ g) g z)
    (hface : ∀ z ∈ L, 10 ≤ (z.map fee).sum) (hout : 0 ≤ (w.map fee).sum)
    (he : ∀ d ∈ darts (w ::ₘ L), (c d + fee d) + (c (revD d) + fee (revD d)) ≤ 10)
    (hc : ∀ d ∈ darts (w ::ₘ L), ∀ b : B, P b (f (g (revD d))) +
      (if j (g d) = j b then 10 else 0) ≤ P b (g d) + c d) : False := by
  let S := w ::ₘ L
  obtain ⟨⟨E, nd, hd⟩, hp⟩ := hp
  have eu := euler_bound hp hd nd hw
  obtain ⟨r, hr⟩ := choose_reps S g
  have nd' : (darts S).Nodup := by rw [show darts S = _ from hd]; exact both_nodup nd
  have h1 := rep_bound (j := j) nd' hr
  have h2 := conserve hd ht (fun z => P (r z))
  have h3 := Multiset.sum_map_le_sum_map (s := darts S) _ _ (fun d h => hc d h (r (point S d)))
  rw [Multiset.sum_map_add, Multiset.sum_map_add] at h3
  have h4 := edge_bound E (fun d => c d + fee d) (by rw [← hd]; exact he)
  rw [← hd, Multiset.sum_map_add] at h4
  have h5 : 10 * (L.card : ℤ) ≤ ((darts S).map fee).sum := by
    rw [show S = w ::ₘ L from rfl, darts_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.map_coe, Multiset.sum_coe]
    exact le_add_of_nonneg_of_le hout (face_bound fee L hface)
  change E.card < (vertices S).card + L.card at eu
  change ((darts S).map (fun d => P (r (point S d)) (f (g (revD d))))).sum =
    ((darts S).map (fun d => P (r (point S d)) (g d))).sum at h2
  rw [h2] at h3
  change ((darts S).map c).sum + ((darts S).map fee).sum ≤ _ at h4
  omega

end Contour
