module
public import Curvature

@[expose] public section

namespace Contour
variable {A R B : Type}

/-! Color the individual occurrences, using that no oriented dart is
used more than once. -/
theorem paint_list [Nonempty B] {l : List A} {m : List B} (nd : l.Nodup)
    (h : m.length = l.length) : ∃ g : A → B, l.map g = m := by
  classical
  induction l generalizing m with
  | nil => simp at h; exact ⟨fun _ => Classical.arbitrary B, h.symm⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp nd
    cases m with
    | nil => simp at h
    | cons b m =>
      obtain ⟨g, rfl⟩ := ih hl (by simpa using h : m.length = l.length)
      refine ⟨Function.update g a b, ?_⟩
      simp only [List.map_cons, Function.update_self, List.cons.injEq, true_and, List.map_inj_left]
      exact fun x hx => Function.update_of_ne (by rintro rfl; contradiction) _ _

theorem paint_more [Nonempty B] {w : Face A} {L : Sheet A} {m : List B}
    (nd : (darts (w ::ₘ L)).Nodup) (h : m.length = w.length) (g : Dart A → B) :
    ∃ f : Dart A → B, w.map f = m ∧ ∀ z ∈ L, z.map f = z.map g := by
  classical
  rw [darts_cons, Multiset.nodup_add] at nd
  obtain ⟨t, ht⟩ := paint_list nd.1 h
  let f := fun d => if d ∈ w then t d else g d
  refine ⟨f, ?_, ?_⟩
  · rw [← ht]; exact List.map_inj_left.mpr fun d hd => by simp [f, hd]
  · intro z hz; apply List.map_inj_left.mpr
    intro d hd
    have hd' : d ∉ w := fun h => Multiset.disjoint_left.mp nd.2.2 h (mem_darts.mpr ⟨_, hz, hd⟩)
    simp [f, hd']

theorem paint [Nonempty B] {L : Sheet A} (P : Face A → List B → Prop)
    (nd : (darts L).Nodup) (h : ∀ w ∈ L, ∃ m, m.length = w.length ∧ P w m) :
    ∃ f : Dart A → B, ∀ w ∈ L, P w (w.map f) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary B, by simp⟩
  | cons w L ih =>
    obtain ⟨⟨m, hm, hp⟩, hL⟩ := Multiset.forall_mem_cons.mp h
    have hn := nd; rw [darts_cons, Multiset.nodup_add] at hn
    obtain ⟨g, hg⟩ := ih hn.2.1 hL
    obtain ⟨f, hf, hf'⟩ := paint_more nd hm g
    exact ⟨f, Multiset.forall_mem_cons.mpr ⟨by rw [hf]; exact hp,
      fun z hz => by rw [hf' z hz]; exact hg z hz⟩⟩

/-! R indexes pentagons, the Boolean selects the reading direction.
The unmarked value denotes a side of the exterior face. -/
abbrev Mark (R : Type) := Option (R × Bool × Fin 5)

def tour (r : R) (b : Bool) : List (Mark R) :=
  if b then [some (r, true, 0), some (r, true, 1), some (r, true, 2), some (r, true, 3), some (r, true, 4)]
  else [some (r, false, 4), some (r, false, 3), some (r, false, 2), some (r, false, 1), some (r, false, 0)]

def follow : Mark R → Mark R
  | none => none
  | some (r, b, j) => some (r, b, if b then j + 1 else j + 4)

def nextFour (m : Mark R) : List (Mark R) :=
  [follow m, follow (follow m), follow (follow (follow m)), follow (follow (follow (follow m)))]

def due : Mark R → ℤ
  | none => 0
  | some _ => 2

theorem tour_turn (r : R) (b : Bool) : Turn follow id (tour r b) := by cases b <;> rfl
theorem tour_fee (r : R) (b : Bool) : ((tour r b).map due).sum = 10 := by cases b <;> rfl
theorem rim_turn (k : ℕ) : Turn follow id (List.replicate k (none : Mark R)) := by
  cases k with
  | zero => trivial
  | succ k =>
    rw [List.replicate_succ, Turn, List.map_cons, List.map_replicate, List.map_id, id_eq,
      ← List.replicate_succ', List.replicate_succ]; rfl

theorem tour_mem {m : Mark R} {r : R} {b : Bool} (h : m ∈ tour r b) :
    ∃ j, m = some (r, b, j) := by
  cases b <;> simp [tour] at h <;> rcases h with h|h|h|h|h <;> exact ⟨_, h⟩

theorem split_five {u v : List B} {a b c d e f : B} (h : u ++ a :: v = [b, c, d, e, f]) :
    (a = b ∧ v ++ u = [c, d, e, f]) ∨ (a = c ∧ v ++ u = [d, e, f, b]) ∨
    (a = d ∧ v ++ u = [e, f, b, c]) ∨ (a = e ∧ v ++ u = [f, b, c, d]) ∨
    (a = f ∧ v ++ u = [b, c, d, e]) := by
  rcases u with _|⟨x, _|⟨y, _|⟨z, _|⟨t, _|⟨s, w⟩⟩⟩⟩⟩ <;> simp at h <;> simp [h]

theorem four_of_tour {m : Mark R} {u v : List (Mark R)} {r : R} {b : Bool}
    (h : u ++ m :: v = tour r b) : v ++ u = nextFour m := by
  cases b <;> simp [tour] at h <;>
    rcases split_five h with ⟨rfl, e⟩|⟨rfl, e⟩|⟨rfl, e⟩|⟨rfl, e⟩|⟨rfl, e⟩ <;> exact e

structure Outline (R A : Type) where
  letter : R → Fin 5 → A × Bool
  rim : A

namespace Outline
variable (C : Outline R A)

def label : Mark R → A × Bool
  | none => (C.rim, false)
  | some (r, b, j) => ((C.letter r j).1, if b then (C.letter r j).2 else !(C.letter r j).2)

def allowed (w : Word A) : Prop := ∃ r b, (tour r b).map C.label = w

def border (k : ℕ) : Word A := List.replicate k (C.rim, false)

theorem tour_inverse (r : R) : (tour r false).map C.label =
    FreeGroup.invRev ((tour r true).map C.label) := rfl

theorem four_inverse (r : R) (b : Bool) (j : Fin 5) :
    (nextFour (some (r, !b, j))).map C.label =
      FreeGroup.invRev ((nextFour (some (r, b, j))).map C.label) := by
  cases b
  · rw [← FreeGroup.invRev_invRev (L₁ := (nextFour (some (r, !false, j))).map C.label)]
    congr 1
    fin_cases j <;> rfl
  · fin_cases j <;> rfl

variable {C} {L : Sheet A} {w : Face A} {k : ℕ}

theorem markings (hw : plain w = C.border k) (hp : Picture (w ::ₘ L))
    (hL : ∀ z ∈ L, C.allowed (plain z)) :
    ∃ f : Dart A → Mark R, w.map f = List.replicate k none ∧
      (∀ z ∈ L, ∃ r b, z.map f = tour r b) ∧ ∀ d ∈ darts (w ::ₘ L), C.label (f d) = (d.1.1, d.2) := by
  obtain ⟨E, hnd, he⟩ := hp.1
  have hn : (darts (w ::ₘ L)).Nodup := he.symm ▸ both_nodup hnd
  have hL' := hn; rw [darts_cons, Multiset.nodup_add] at hL'
  let P := fun (z : Face A) (m : List (Mark R)) =>
    (∃ r b, m = tour r b) ∧ m.map C.label = plain z
  obtain ⟨g, hg⟩ := paint P hL'.2.1 (by
    intro z hz; obtain ⟨r, b, h⟩ := hL z hz
    exact ⟨_, by simpa [plain] using congrArg List.length h, ⟨r, b, rfl⟩, h⟩)
  have hk : (List.replicate k (none : Mark R)).length = w.length := by
    simpa [plain, border] using congrArg List.length hw.symm
  obtain ⟨f, hf, hj⟩ := paint_more hn hk g
  refine ⟨f, hf, fun z hz => by rw [hj z hz]; exact (hg z hz).1, ?_⟩
  intro d hd
  obtain ⟨z, hz, hd'⟩ := mem_darts.mp hd
  have eq : (z.map f).map C.label = plain z := by
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · rw [hf, List.map_replicate, hw]; rfl
    · rw [hj z hz]; exact (hg z hz).2
  rw [List.map_map] at eq
  exact List.map_inj_left.mp eq _ hd'

end Outline
end Contour

namespace Contour
variable {A R : Type} {L : Sheet A} {w : Face A}

theorem Picture.cut {u v s t : Face A} {d : Dart A}
    (h : Picture ((u ++ d :: v) ::ₘ (s ++ revD d :: t) ::ₘ L))
    (e : plain (t ++ s) = FreeGroup.invRev (plain (v ++ u))) : Realized (L.map plain) := by
  have h1 := h.rot
  rw [Multiset.cons_swap] at h1
  have h2 := h1.rot
  rw [Multiset.cons_swap, List.cons_append, List.cons_append] at h2
  obtain ⟨i, b⟩ := d
  exact Picture.cancel h2 e

theorem four_plain {f : Dart A → Mark R} {C : Outline R A}
    {d : Dart A} {u v : Face A} {r : R} {b : Bool}
    (h : (u ++ d :: v).map f = tour r b)
    (hl : ∀ a ∈ u ++ d :: v, C.label (f a) = (a.1.1, a.2)) :
    plain (v ++ u) = (nextFour (f d)).map C.label := by
  rw [List.map_append, List.map_cons] at h
  rw [← four_of_tour h, ← List.map_append, List.map_map]
  apply List.map_inj_left.mpr
  intro a ha; symm; apply hl
  rw [List.mem_append, List.mem_cons]
  rcases List.mem_append.mp ha with h|h
  · exact .inr (.inr h)
  · exact .inl h

namespace Outline
variable {C : Outline R A} {k : ℕ} {f : Dart A → Mark R}

def Match (C : Outline R A) (a b : Mark R) : Prop :=
  C.label b = ((C.label a).1, !(C.label a).2) ∧
  ∀ r s j, a = some (r, s, j) → b = some (r, !s, j) → False

/- Opposite readings of the very same position of a relator belong
to distinct faces. Rotating each to start at this edge leaves inverse
four-letter tails. Cutting them out contradicts minimality. -/
theorem no_pair (hw : plain w = C.border k) (hp : Picture (w ::ₘ L))
    (hl : ∀ z ∈ L, C.allowed (plain z)) (hm : Minimal C.allowed (C.border k) L)
    (hf : w.map f = List.replicate k none) (ht : ∀ z ∈ L, ∃ r b, z.map f = tour r b)
    (hg : ∀ d ∈ darts (w ::ₘ L), C.label (f d) = (d.1.1, d.2))
    (d : Dart A) (hd : d ∈ darts (w ::ₘ L)) : C.Match (f d) (f (revD d)) := by
  obtain ⟨E, _, he⟩ := hp.1
  have hr : revD d ∈ darts (w ::ₘ L) := by rw [he, mem_both] at hd ⊢; exact hd
  refine ⟨by rw [hg d hd, hg _ hr]; rfl, ?_⟩
  intro r s j eq1 eq2
  have locate : ∀ (a : Dart A) (b : Bool), a ∈ darts (w ::ₘ L) → f a = some (r, b, j) →
      ∃ z ∈ L, a ∈ z := by
    intro a b ha hb
    obtain ⟨z, hz, had⟩ := mem_darts.mp ha
    rcases Multiset.mem_cons.mp hz with rfl|h
    · have h := List.mem_map_of_mem (f := f) had
      rw [hf, hb] at h; simp at h
    · exact ⟨z, h, had⟩
  obtain ⟨z, hz, h1⟩ := locate d s hd eq1
  obtain ⟨y, hy, h2⟩ := locate _ _ hr eq2
  obtain ⟨r1, b1, hz'⟩ := ht z hz
  obtain ⟨r2, b2, hy'⟩ := ht y hy
  have hne : z ≠ y := by
    rintro rfl
    have a := List.mem_map_of_mem (f := f) h1
    have b := List.mem_map_of_mem (f := f) h2
    rw [hz', eq1] at a; rw [hz', eq2] at b
    obtain ⟨i, h⟩ := tour_mem a
    obtain ⟨i', h'⟩ := tour_mem b
    simp at h h'; grind
  have hlab (u : Face A) (hu : u ∈ L) (a : Dart A) (ha : a ∈ u) :
      C.label (f a) = (a.1.1, a.2) := hg a (mem_darts.mpr ⟨u, Multiset.mem_cons_of_mem hu, ha⟩)
  have lz := hlab z hz
  have ly := hlab y hy
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hz
  have hyM : y ∈ M := (Multiset.mem_cons.mp hy).resolve_left (Ne.symm hne)
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hyM
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp h1
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp h2
  rw [Multiset.cons_swap, Multiset.cons_swap w] at hp
  have hc : Realized ((w ::ₘ N).map plain) := by
    apply Picture.cut hp
    rw [four_plain hy' ly, four_plain hz' lz, eq1, eq2, C.four_inverse]
  rw [Multiset.map_cons, hw] at hc
  have hn := hm _ hc (by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp ha
    exact hl q (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq)))
  simp only [Multiset.card_cons, Multiset.card_map] at hn
  omega

/-! Local certificate theorem for presentations by pentagons.
The distinguished contour reads a negative power of the rim letter,
so the incident interior faces read the positive letter. Each interior
side pays two units to its face. For an edge on the rim, this leaves
eight units to share between endpoints, rather than six. -/
theorem criterion (C : Outline R A) (j : Mark R → ℕ) (pot cost : Mark R → Mark R → ℤ)
    (he : ∀ a b, C.Match a b → (cost a b + due a) + (cost b a + due b) ≤ 10)
    (hv : ∀ a b, C.Match a b → ∀ u, pot u (follow b) +
      (if j a = j u then 10 else 0) ≤ pot u a + cost a b)
    {rels : Set (FreeGroup A)} (hr : ∀ x ∈ rels, ∃ r, FreeGroup.mk ((tour r true).map C.label) = x)
    (k : ℕ) (hk : 0 < k) : FreeGroup.mk (C.border k) ∉ Subgroup.normalClosure rels := by
  intro h
  have hr' : ∀ x ∈ rels, ∃ a, FreeGroup.mk a = x ∧ C.allowed a ∧ C.allowed (FreeGroup.invRev a) := by
    intro x hx; obtain ⟨r, hr⟩ := hr x hx
    exact ⟨_, hr, ⟨r, true, rfl⟩, ⟨r, false, C.tour_inverse r⟩⟩
  have hb : FreeGroup.IsReduced (C.border k) := by
    unfold border
    suffices ∀ n, FreeGroup.IsReduced (List.replicate n (C.rim, false)) from this k
    intro n; induction n with
    | zero => exact FreeGroup.IsReduced.nil
    | succ n ih =>
      cases n with
      | zero => exact FreeGroup.IsReduced.singleton
      | succ n =>
        rw [List.replicate_succ, List.replicate_succ, FreeGroup.isReduced_cons_cons]
        exact ⟨fun _ => rfl, ih⟩
  obtain ⟨w, L, hw, hp, hl, hm⟩ := diagram hr' h hb
  obtain ⟨f, hf, ht, hg⟩ := markings hw hp hl
  have matchD := no_pair hw hp hl hm hf ht hg
  have hw' : w ≠ [] := by
    intro eq; rw [eq] at hw
    have := congrArg List.length hw; simp [plain, border] at this; omega
  apply impossible hp hw' f follow j pot (fun d => cost (f d) (f (revD d))) (due ∘ f)
  · intro z hz
    have h : Turn follow id (z.map f) := by
      rcases Multiset.mem_cons.mp hz with rfl|hz
      · rw [hf]; exact rim_turn k
      · obtain ⟨r, b, h⟩ := ht _ hz; rw [h]; exact tour_turn r b
    exact h.map
  · intro z hz
    obtain ⟨r, b, h⟩ := ht _ hz
    rw [← List.map_map, h, tour_fee]
  · rw [← List.map_map, hf, List.map_replicate]; simp [due]
  · intro d hd
    dsimp only [Function.comp_apply]; rw [rev_rev]; exact he _ _ (matchD d hd)
  · exact fun d hd => hv _ _ (matchD d hd)

end Outline
end Contour
