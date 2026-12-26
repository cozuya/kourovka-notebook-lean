module
public import Mathlib

@[expose] public section

namespace Encoding102

universe u

/-- A fixed countable system of anchors. Every increasing pair is an arc;
there are reverse arcs between neighbors and within the initial triangle. -/
def spine (i j : ℕ) : Prop := i ≠ j ∧ (i ≤ j + 1 ∨ i ≤ 2)

theorem triangle {a b c : ℕ} (hab : spine a b) (hac : spine a c) (hbc : spine b c)
    (hba : spine b a) (hca : spine c a) (hcb : spine c b) : a ≤ 2 := by
  unfold spine at *
  omega

theorem fixed (f : ℕ → ℕ) (hf : ∀ i j, spine i j → spine (f i) (f j)) :
    ∀ i, f (i + 2) = i + 2 := by
  have h01 := hf 0 1 (by unfold spine; omega)
  have h02 := hf 0 2 (by unfold spine; omega)
  have h10 := hf 1 0 (by unfold spine; omega)
  have h12 := hf 1 2 (by unfold spine; omega)
  have h20 := hf 2 0 (by unfold spine; omega)
  have h21 := hf 2 1 (by unfold spine; omega)
  have h0 := triangle h01 h02 h12 h10 h20 h21
  have h1 := triangle h10 h12 h02 h01 h21 h20
  have h2 := triangle h20 h21 h01 h02 h12 h10
  have h3 : f 3 = 3 := by
    have a := h01.1
    have b := h02.1
    have c := h12.1
    have d := (hf 0 3 (by unfold spine; omega)).1
    have e := (hf 1 3 (by unfold spine; omega)).1
    have g := hf 3 2 (by unfold spine; omega)
    unfold spine at g
    omega
  have h : f 2 = 2 := by
    have g := (hf 3 2 (by unfold spine; omega)).2
    omega
  intro i
  induction i using Nat.twoStepInduction with
  | zero => exact h
  | one => exact h3
  | more i hi hj =>
    change f (i + 3) = i + 3 at hj
    change f (i + 4) = i + 4
    have a := hf (i + 2) (i + 4) (by unfold spine; omega)
    have b := hf (i + 3) (i + 4) (by unfold spine; omega)
    have c := hf (i + 4) (i + 3) (by unfold spine; omega)
    unfold spine at a b c
    omega

variable {D E : Type u} {R : D → D → Prop} {S : E → E → Prop} {p : D → ℕ} {q : E → ℕ}

def arcs (R : D → D → Prop) (p : D → ℕ) : ℕ ⊕ D → ℕ ⊕ D → Prop
  | .inl i, .inl j => spine i j
  | .inl i, .inr _ => i = 4
  | .inr d, .inl i => i = 3 ∨ i = p d + 5
  | .inr d, .inr e => R d e

theorem anchor {a b : ℕ ⊕ E} (hs : ∀ x y, S x y → S y x → False)
    (h : arcs S q a b) (k : arcs S q b a) : ∃ i, a = Sum.inl i := by
  cases a with
  | inl i => exact ⟨_, rfl⟩
  | inr x =>
    cases b with
    | inl i =>
      simp only [arcs] at h k
      omega
    | inr y => exact (hs x y h k).elim

theorem anchors_fixed (hs : ∀ x y, S x y → S y x → False)
    (F : RelHom (arcs R p) (arcs S q)) : ∀ i, F (.inl (i+2)) = .inl (i+2) := by
  have ha (i : ℕ) : ∃ j, F (.inl i) = .inl j := by
    have h : arcs R p (.inl i) (.inl (i+1)) := by simp only [arcs, spine]; omega
    have k : arcs R p (.inl (i+1)) (.inl i) := by simp only [arcs, spine]; omega
    exact anchor hs (F.map_rel h) (F.map_rel k)
  choose f hf using ha
  have hm (i j : ℕ) (h : spine i j) : spine (f i) (f j) := by
    have a := F.map_rel (show arcs R p (.inl i) (.inl j) from h)
    rw [hf, hf] at a
    exact a
  intro i
  rw [hf, fixed f hm]

theorem read_colors (hs : ∀ x y, S x y → S y x → False)
    (F : RelHom (arcs R p) (arcs S q)) :
    ∃ f : D → E, (∀ x, q (f x) = p x) ∧ ∀ x y, R x y → S (f x) (f y) := by
  have ha := anchors_fixed hs F
  have hd (x : D) : ∃ y, F (.inr x) = .inr y ∧ q y = p x := by
    have h := F.map_rel (show arcs R p (.inl 4) (.inr x) from rfl)
    have k := F.map_rel (show arcs R p (.inr x) (.inl 3) from Or.inl rfl)
    have l := F.map_rel (show arcs R p (.inr x) (.inl (p x + 5)) from Or.inr rfl)
    rw [ha 2] at h
    rw [ha 1] at k
    rw [ha (p x + 3)] at l
    cases he : F (.inr x) with
    | inl n =>
      rw [he] at h k
      simp only [arcs, spine] at h k
      omega
    | inr y =>
      rw [he] at l
      refine ⟨y, rfl, ?_⟩
      simp only [arcs] at l
      omega
  choose f hf hc using hd
  refine ⟨f, hc, fun x y h => ?_⟩
  have k := F.map_rel (show arcs R p (.inr x) (.inr y) from h)
  rw [hf, hf] at k
  exact k

theorem write_colors (f : D → E) (hc : ∀ x, q (f x) = p x)
    (hm : ∀ x y, R x y → S (f x) (f y)) : Nonempty (RelHom (arcs R p) (arcs S q)) := by
  refine ⟨⟨Sum.map id f, ?_⟩⟩
  rintro (i|x) (j|y) h
  · exact h
  · exact h
  · simpa only [Sum.map_inr, Sum.map_inl, id_eq, arcs, hc] using h
  · exact hm _ _ h

variable {L : Type} {G H : Type u} {A : L → (ℕ → G) → Prop} {B : L → (ℕ → H) → Prop}

/-- A colored incidence diagram of all true tuples. A slot only needs to
remember the position and entry; it can be shared by many rows. -/
inductive Node (A : L → (ℕ → G) → Prop) where
  | val (x : G)
  | row (l : L) (c : ℕ → G) (h : A l c)
  | slot (n : ℕ) (x : G)

def color : Node A → Option (L ⊕ ℕ)
  | .val _ => none
  | .row l _ _ => some (.inl l)
  | .slot n _ => some (.inr n)

def link : Node A → Node A → Prop
  | .row _ c _, .slot n x => c n = x
  | .slot _ x, .val y => x = y
  | _, _ => False

theorem asymmetric (a b : Node A) (h : link a b) (k : link b a) : False := by
  cases a <;> cases b <;> simp only [link] at h k

theorem read_rows (f : Node A → Node B) (hc : ∀ z, color (f z) = color z)
    (hm : ∀ a b, link a b → link (f a) (f b)) :
    ∃ g : G → H, ∀ l c, A l c → B l (g ∘ c) := by
  have hv (x : G) : ∃ y, f (.val x) = .val y := by
    have h := hc (.val x)
    cases e : f (.val x) <;> simp [e, color] at h ⊢
  choose g hg using hv
  have hs (n : ℕ) (x : G) : f (.slot n x) = .slot n (g x) := by
    have h := hc (.slot n x)
    have k := hm (.slot n x) (.val x) rfl
    rw [hg] at k
    cases e : f (.slot n x) <;> simp [e, color, link] at h k ⊢
    exact ⟨h, k⟩
  refine ⟨g, fun l c h => ?_⟩
  have hr := hc (.row l c h)
  cases e : f (.row l c h) with
  | val y => simp [e, color] at hr
  | slot n y => simp [e, color] at hr
  | row m d hd =>
    have he : m = l := by simpa [e, color] using hr
    have eq : d = g ∘ c := by
      funext i
      have k := hm (.row l c h) (.slot i (c i)) rfl
      rw [e, hs] at k
      exact k
    rw [← he, ← eq]
    exact hd

def send (g : G → H) (h : ∀ l c, A l c → B l (g ∘ c)) : Node A → Node B
  | .val x => .val (g x)
  | .row l c k => .row l (g ∘ c) (h l c k)
  | .slot n x => .slot n (g x)

/-- An encoding by a single binary relation, preserving and reflecting
existence of maps. -/
def graph (e : Option (L ⊕ ℕ) → ℕ) (A : L → (ℕ → G) → Prop) :=
  arcs (D := Node A) link (e ∘ color)

theorem graph_iff {e : Option (L ⊕ ℕ) → ℕ} (he : Function.Injective e) :
    Nonempty (RelHom (graph e A) (graph e B)) ↔ ∃ g : G → H, ∀ l c, A l c → B l (g ∘ c) := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨f, hc, hm⟩ := read_colors asymmetric F
    exact read_rows f (fun z => he (hc z)) hm
  · rintro ⟨g, h⟩
    apply write_colors (send g h)
    · intro z
      cases z <;> rfl
    · intro a b k
      cases a <;> cases b <;> simp only [link, send, Function.comp_apply] at k ⊢ <;>
        exact congrArg g k

end Encoding102
