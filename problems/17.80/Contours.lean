module
public import Mathlib

@[expose] public section

/-! Combinatorial diagrams. Each edge has a generator and a serial number.
Each contour is a list of darts (signed edges), and each dart occurs
exactly once in the entire sheet, including the exterior contour.

Instead of constructing an embedding in a sphere, we preserve one
algebraic consequence of planarity: exactness of closed rational edge
increments. This condition works even when removing faces disconnects
the diagram. It gives the dimension bound in `Curvature`. -/
namespace Contour
variable {A : Type}

abbrev Word (A : Type) := List (A × Bool)
abbrev Edge (A : Type) := A × ℕ
abbrev Dart (A : Type) := Edge A × Bool
abbrev Face (A : Type) := List (Dart A)
abbrev Sheet (A : Type) := Multiset (Face A)
abbrev FieldOn (A : Type) := Edge A → ℚ

def revD (a : Dart A) : Dart A := (a.1, !a.2)
def plain (w : Face A) : Word A := w.map fun a => (a.1.1, a.2)
def darts (L : Sheet A) : Multiset (Dart A) := L.bind fun w => ↑w
def pair (i : Edge A) : Multiset (Dart A) := {(i, true), (i, false)}
def both (E : Multiset (Edge A)) : Multiset (Dart A) := E.bind pair

@[simp] theorem plain_cons (i : Edge A) (b : Bool) (w : Face A) :
    plain ((i, b) :: w) = (i.1, b) :: plain w := rfl
@[simp] theorem plain_append (u v : Face A) : plain (u ++ v) = plain u ++ plain v := by
  simp [plain]
@[simp] theorem darts_cons (w : Face A) (L : Sheet A) :
    darts (w ::ₘ L) = ↑w + darts L := Multiset.cons_bind ..
@[simp] theorem darts_add (L M : Sheet A) : darts (L + M) = darts L + darts M := by
  simp [darts]
@[simp] theorem both_cons (e : Edge A) (E : Multiset (Edge A)) :
    both (e ::ₘ E) = pair e + both E := Multiset.cons_bind ..
@[simp] theorem both_add (E F : Multiset (Edge A)) : both (E + F) = both E + both F := by
  simp [both]
theorem pair_eq (i : Edge A) (b : Bool) : pair i = (i, b) ::ₘ (i, !b) ::ₘ 0 := by
  cases b
  · exact Multiset.cons_swap (i, true) (i, false) 0
  · rfl
@[simp] theorem mem_darts {a : Dart A} {L : Sheet A} : a ∈ darts L ↔ ∃ w ∈ L, a ∈ w := by
  simp [darts]
@[simp] theorem mem_both {a : Dart A} {E : Multiset (Edge A)} : a ∈ both E ↔ a.1 ∈ E := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [both, pair]

theorem both_nodup {E : Multiset (Edge A)} (h : E.Nodup) : (both E).Nodup := by
  induction E using Multiset.induction_on with
  | empty => simp [both]
  | cons e E ih =>
    obtain ⟨h1, h2⟩ := Multiset.nodup_cons.mp h
    simp [pair_eq e true, Multiset.nodup_cons, h1, ih h2]

/- An edge e goes from p e to p e + t e in its positive direction.
A route requires the assigned heights to agree where darts meet. -/
def inc (t : FieldOn A) (a : Dart A) : ℚ := if a.2 then t a.1 else - t a.1
def start (t p : FieldOn A) (a : Dart A) : ℚ := p a.1 + if a.2 then 0 else t a.1
def delta (t : FieldOn A) (w : Face A) : ℚ := (w.map (inc t)).sum

def Route (t p : FieldOn A) : Face A → ℚ → ℚ → Prop
  | [], x, y => x = y
  | a :: w, x, y => x = start t p a ∧ Route t p w (start t p (revD a)) y

def Loop (t p : FieldOn A) (w : Face A) : Prop := ∃ x, Route t p w x x

def Planar (L : Sheet A) : Prop := ∀ t : FieldOn A, (∀ w ∈ L, delta t w = 0) →
    ∃ p : FieldOn A, ∀ w ∈ L, Loop t p w

def Picture (L : Sheet A) : Prop :=
  (∃ E : Multiset (Edge A), E.Nodup ∧ darts L = both E) ∧ Planar L

variable {t p : FieldOn A} {u v w : Face A} {L : Sheet A} {x y : ℚ}

@[simp] theorem inc_rev (t : FieldOn A) (a : Dart A) : inc t (revD a) = -inc t a := by
  rcases a with ⟨i, b⟩; cases b <;> simp [inc, revD]
@[simp] theorem rev_rev (a : Dart A) : revD (revD a) = a := by simp [revD]
@[simp] theorem delta_cons (t : FieldOn A) (a : Dart A) (w : Face A) :
    delta t (a :: w) = inc t a + delta t w := by simp [delta]
@[simp] theorem delta_append (t : FieldOn A) (u v : Face A) :
    delta t (u ++ v) = delta t u + delta t v := by simp [delta]

theorem route_append : Route t p (u ++ v) x y ↔ ∃ z, Route t p u x z ∧ Route t p v z y := by
  induction u generalizing x with
  | nil => simp [Route]
  | cons a u ih =>
    simp only [List.cons_append, Route, ih]
    exact ⟨fun ⟨a, z, b, c⟩ => ⟨z, ⟨a, b⟩, c⟩, fun ⟨z, ⟨a, b⟩, c⟩ => ⟨a, z, b, c⟩⟩

theorem loop_rotate : Loop t p (u ++ v) ↔ Loop t p (v ++ u) := by
  simp only [Loop, route_append]
  exact ⟨fun ⟨a, b, h, k⟩ => ⟨b, a, k, h⟩, fun ⟨a, b, h, k⟩ => ⟨b, a, k, h⟩⟩

theorem Route.total (h : Route t p w x y) : y = x + delta t w := by
  induction w generalizing x with
  | nil => simp [Route] at h; simp [h, delta]
  | cons a w ih =>
    obtain ⟨rfl, h⟩ := h
    rw [ih h, delta_cons]
    rcases a with ⟨e, b⟩; cases b <;> simp [inc, start, revD]; ring

theorem Route.shift (h : Route t p w x y) (c : ℚ) :
    Route t (fun e => p e + c) w (x+c) (y+c) := by
  induction w generalizing x with
  | nil => exact congrArg (· + c) (show x = y from h)
  | cons a w ih =>
    obtain ⟨rfl, h⟩ := h
    have hs (d : Dart A) : start t (fun e => p e + c) d = start t p d + c := by
      simp [start, add_right_comm]
    rw [Route, hs, hs]; exact ⟨rfl, ih h⟩

theorem Loop.shift (h : Loop t p w) (c : ℚ) : Loop t (fun e => p e + c) w := by
  obtain ⟨a, h⟩ := h; exact ⟨_, h.shift c⟩

theorem Route.change {t' p' : FieldOn A} (h : Route t p w x y)
    (he : ∀ a ∈ w, t a.1 = t' a.1 ∧ p a.1 = p' a.1) : Route t' p' w x y := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := he a List.mem_cons_self
    rw [Route]
    have hh := ih h (fun d hd => he d (List.mem_cons_of_mem _ hd))
    simp only [start, revD, h1, h2, true_and] at hh ⊢
    exact hh

theorem Loop.change {t' p' : FieldOn A} (h : Loop t p w)
    (he : ∀ a ∈ w, t a.1 = t' a.1 ∧ p a.1 = p' a.1) : Loop t' p' w := by
  obtain ⟨a, h⟩ := h; exact ⟨a, h.change he⟩

theorem delta_change {t' : FieldOn A} (he : ∀ a ∈ w, t a.1 = t' a.1) :
    delta t w = delta t' w := by
  unfold delta
  congr 1
  exact List.map_congr_left fun a h => by simp [inc, he a h]

theorem Picture.rot (h : Picture ((u ++ v) ::ₘ L)) : Picture ((v ++ u) ::ₘ L) := by
  obtain ⟨⟨E, nd, hE⟩, hp⟩ := h
  refine ⟨⟨E, nd, ?_⟩, ?_⟩
  · rw [← hE, darts_cons, darts_cons, ← Multiset.coe_add, ← Multiset.coe_add]; congr 1; exact add_comm ..
  · intro t ht
    simp only [Multiset.forall_mem_cons, delta_append] at ht
    obtain ⟨p, hp⟩ := hp t (Multiset.forall_mem_cons.mpr ⟨by rw [delta_append, add_comm, ht.1], ht.2⟩)
    rw [Multiset.forall_mem_cons] at hp
    exact ⟨p, Multiset.forall_mem_cons.mpr ⟨loop_rotate.mp hp.1, hp.2⟩⟩

/- Cutting a face into two only adds a period condition. With this
condition the intermediate height on the original loop equals the first. -/
theorem Picture.split (h : Picture ((u ++ v) ::ₘ L)) : Picture (u ::ₘ v ::ₘ L) := by
  obtain ⟨⟨E, nd, hE⟩, hp⟩ := h
  refine ⟨⟨E, nd, ?_⟩, ?_⟩
  · rw [← hE, darts_cons, darts_cons, darts_cons, ← Multiset.coe_add, add_assoc]
  · intro t ht
    simp only [Multiset.forall_mem_cons] at ht
    obtain ⟨p, hp⟩ := hp t (Multiset.forall_mem_cons.mpr
      ⟨by rw [delta_append, ht.1, ht.2.1, add_zero], ht.2.2⟩)
    obtain ⟨⟨a, ha⟩, hb⟩ := Multiset.forall_mem_cons.mp hp
    obtain ⟨b, hab, hba⟩ := route_append.mp ha
    have := hab.total; rw [ht.1, add_zero] at this; subst b
    exact ⟨p, Multiset.forall_mem_cons.mpr ⟨⟨a, hab⟩, Multiset.forall_mem_cons.mpr ⟨⟨a, hba⟩, hb⟩⟩⟩

end Contour

namespace Contour
variable {A : Type}

/- Fresh names let us paste independent pictures. The non-injective
renaming needed for a fold is treated separately below. -/
def renameD (g : Edge A → Edge A) (d : Dart A) : Dart A := (g d.1, d.2)
def renameF (g : Edge A → Edge A) (w : Face A) : Face A := w.map (renameD g)
def renameS (g : Edge A → Edge A) (L : Sheet A) : Sheet A := L.map (renameF g)

variable {g : Edge A → Edge A} {t p : FieldOn A} {u v w : Face A} {L : Sheet A} {x y : ℚ}
  {E : Multiset (Edge A)}

theorem plain_rename (hg : ∀ i, (g i).1 = i.1) (w : Face A) : plain (renameF g w) = plain w := by
  simp [plain, renameF, Function.comp_def, renameD, hg]
@[simp] theorem rename_cons (g : Edge A → Edge A) (w : Face A) (L : Sheet A) :
    renameS g (w ::ₘ L) = renameF g w ::ₘ renameS g L := Multiset.map_cons ..

theorem darts_rename (g : Edge A → Edge A) (L : Sheet A) :
    darts (renameS g L) = (darts L).map (renameD g) := by
  simp [darts, renameS, Multiset.bind_map, Multiset.map_bind, renameF]

theorem both_rename (g : Edge A → Edge A) (E : Multiset (Edge A)) :
    (both E).map (renameD g) = both (E.map g) := by
  simp [both, Multiset.map_bind, Multiset.bind_map, pair, renameD]

theorem delta_rename (g : Edge A → Edge A) (t : FieldOn A) (w : Face A) :
    delta t (renameF g w) = delta (t ∘ g) w := by
  unfold delta renameF; rw [List.map_map]; rfl

theorem route_rename : Route t p (renameF g w) x y ↔ Route (t ∘ g) (p ∘ g) w x y := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change Route t p (renameD g a :: renameF g w) x y ↔ _
    rw [Route, ih, Route]; rfl

theorem loop_rename : Loop t p (renameF g w) ↔ Loop (t ∘ g) (p ∘ g) w := by
  simp only [Loop, route_rename]

theorem Picture.rename (h : Picture L) (hg : Function.Injective g) : Picture (renameS g L) := by
  obtain ⟨⟨E, hn, hE⟩, hp⟩ := h
  refine ⟨⟨E.map g, (Multiset.nodup_map_iff_of_injective hg).mpr hn, ?_⟩, ?_⟩
  · rw [darts_rename, hE, both_rename]
  · intro t ht
    obtain ⟨p, hp⟩ := hp (t ∘ g) (fun w hw => by
      rw [← delta_rename]; exact ht _ (Multiset.mem_map.mpr ⟨_, hw, rfl⟩))
    classical
    let q : FieldOn A := Function.extend g p 0
    have hq : q ∘ g = p := funext fun i => hg.extend_apply p 0 i
    refine ⟨q, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hv
    rw [loop_rename, hq]; exact hp w hw

theorem edge_mem (h : darts L = both E) {w : Face A} (hw : w ∈ L) {a : Dart A} (ha : a ∈ w) :
    a.1 ∈ E := mem_both.mp (h ▸ mem_darts.mpr ⟨w, hw, ha⟩ : a ∈ both E)

theorem of_cons (a : Dart A) (w : Face A) : (↑(a :: w) : Multiset (Dart A)) = a ::ₘ ↑w := rfl

/-! Deleting two successive inverse letters. The two edges become one;
compatibility at the common corner is what makes the potential descend. -/
theorem Picture.fold {e f : Edge A} {b : Bool} (hef : e.1 = f.1)
    (h : Picture (((e, b) :: (f, !b) :: w) ::ₘ L)) :
    ∃ g : Edge A → Edge A, (∀ i, (g i).1 = i.1) ∧ Picture (renameS g (w ::ₘ L)) := by
  classical
  obtain ⟨⟨E, hn, hE⟩, hp⟩ := h
  have hf : f ∈ E := edge_mem hE (Multiset.mem_cons_self _ _) (a := (f, !b)) (by simp)
  obtain ⟨F, rfl⟩ := Multiset.exists_cons_of_mem hf
  obtain ⟨hfF, hF⟩ := Multiset.nodup_cons.mp hn
  let r : Edge A → Edge A := fun i => if i = f then e else i
  have re : r e = e := by simp [r]
  have rf : r f = e := by simp [r]
  refine ⟨r, fun i => ?_, ⟨F, hF, ?_⟩, ?_⟩
  · dsimp [r]; split <;> grind
  · have hmap : F.map r = F := by
      nth_rw 2 [← Multiset.map_id F]
      exact Multiset.map_congr rfl fun i hi => ite_eq_right (by rintro rfl; contradiction)
    have h1 := congrArg (Multiset.map (renameD r)) hE
    rw [both_rename, Multiset.map_cons, hmap, rf, both_cons, pair_eq e b] at h1
    simp only [darts_cons, of_cons, Multiset.cons_add, Multiset.map_cons,
      Multiset.zero_add, Multiset.map_add] at h1
    have a1 : renameD r (e, b) = (e, b) := by simp [renameD, re]
    have a2 : renameD r (f, !b) = (e, !b) := by simp [renameD, rf]
    rw [a1, a2, Multiset.cons_inj_right, Multiset.cons_inj_right] at h1
    rw [darts_rename, darts_cons, Multiset.map_add]; exact h1
  · intro t ht
    have ht' : ∀ z ∈ w ::ₘ L, delta (t ∘ r) z = 0 := fun z hz => by
      rw [← delta_rename]; exact ht _ (Multiset.mem_map.mpr ⟨_, hz, rfl⟩)
    obtain ⟨hw, hL⟩ := Multiset.forall_mem_cons.mp ht'
    have hd : delta (t ∘ r) ((e, b) :: (f, !b) :: w) = 0 := by
      cases b <;> simp [hw, inc, re, rf]
    obtain ⟨p, hp⟩ := hp _ (Multiset.forall_mem_cons.mpr ⟨hd, hL⟩)
    obtain ⟨⟨x, rfl, h1, h2⟩, h3⟩ := Multiset.forall_mem_cons.mp hp
    have heq : p e = p f := by
      cases b <;> simpa [start, revD, re, rf] using h1
    have heq' : p ∘ r = p := by
      funext i; simp only [Function.comp_apply, r]; split <;> grind
    have hw' : Loop (t ∘ r) p w := by
      have hu : start (t ∘ r) p (revD (f, !b)) = start (t ∘ r) p (e, b) := by
        simp [start, revD, heq, rf, re]
      rw [hu] at h2; exact ⟨_, h2⟩
    refine ⟨p, fun z hz => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    rw [loop_rename, heq']
    exact (Multiset.forall_mem_cons.mpr ⟨hw', h3⟩) a ha

/-! Joining two faces through a paired edge. The deleted increment is
uniquely reconstructed from the sum on either face. -/
theorem Picture.join {e : Edge A} {b : Bool}
    (h : Picture (((e, b) :: u) ::ₘ ((e, !b) :: v) ::ₘ L)) : Picture ((u ++ v) ::ₘ L) := by
  classical
  obtain ⟨⟨E, hn, hE⟩, hp⟩ := h
  have he : e ∈ E := edge_mem hE (Multiset.mem_cons_self _ _) (a := (e, b)) (by simp)
  obtain ⟨F, rfl⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨heF, hF⟩ := Multiset.nodup_cons.mp hn
  have hd : darts ((u ++ v) ::ₘ L) = both F := by
    rw [both_cons, pair_eq e b, Multiset.cons_swap (e, b)] at hE
    simp only [darts_cons, of_cons, Multiset.cons_add, Multiset.add_cons,
      Multiset.zero_add, Multiset.cons_inj_right] at hE
    rw [darts_cons, ← Multiset.coe_add, add_assoc]; exact hE
  refine ⟨⟨F, hF, hd⟩, ?_⟩
  intro t ht
  rw [Multiset.forall_mem_cons, delta_append] at ht
  let s := Function.update t e (if b then -delta t u else delta t u)
  have hs : ∀ z ∈ (u ++ v) ::ₘ L, delta s z = delta t z := by
    intro z hz
    apply delta_change
    intro a ha
    exact Function.update_of_ne (fun (h : a.1 = e) => heF (h ▸ edge_mem hd hz ha)) _ _
  obtain ⟨huv, hL⟩ := Multiset.forall_mem_cons.mp hs
  have hu : delta s u = delta t u := by
    apply delta_change; intro a ha
    have h' := edge_mem hd (Multiset.mem_cons_self _ _) (List.mem_append_left v ha)
    exact Function.update_of_ne (fun (h : a.1 = e) => heF (h ▸ h')) _ _
  rw [delta_append, delta_append, hu, add_right_inj] at huv
  have hb : inc s (e, b) = - delta t u := by cases b <;> simp [s, inc]
  have ha : inc s (e, !b) = -inc s (e, b) := inc_rev s (e, b)
  obtain ⟨p, hp⟩ := hp s (by
    simp only [Multiset.forall_mem_cons, delta_cons, ha, hb, hu, huv]
    exact ⟨neg_add_cancel _, by rw [neg_neg]; exact ht.1, fun z hz => (hL z hz).trans (ht.2 z hz)⟩)
  simp only [Multiset.forall_mem_cons] at hp
  obtain ⟨x, rfl, hx⟩ := hp.1
  obtain ⟨y, rfl, hy⟩ := hp.2.1
  have huv' : Loop s p (u ++ v) := by
    have hr : revD (e, !b) = (e, b) := by simp [revD]
    rw [hr] at hy
    exact ⟨_, route_append.mpr ⟨_, hx, hy⟩⟩
  refine ⟨p, fun z hz => ?_⟩
  apply ((Multiset.forall_mem_cons.mpr ⟨huv', hp.2.2⟩) z hz).change
  exact fun a ha => ⟨Function.update_of_ne (fun (h : a.1 = e) => heF (h ▸ edge_mem hd hz ha)) _ _, rfl⟩

end Contour
