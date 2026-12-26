module
public import Mathlib

@[expose] public section
namespace Kourovka1256

variable {α β : Type} [Primcodable α] [Primcodable β]
open Primrec

/-- Recognition by increasing primitive recursive stages. -/
def Semi (p : α → Prop) : Prop :=
  ∃ R : ℕ → α → Prop, PrimrecRel R ∧ (∀ a b, a ≤ b → ∀ x, R a x → R b x) ∧
    ∀ x, p x ↔ ∃ t, R t x

namespace Semi
variable {p q : α → Prop}

theorem of_eq (h : Semi p) (he : ∀ x, p x ↔ q x) : Semi q :=
  (funext fun x => propext (he x)) ▸ h

theorem of_pred (h : PrimrecPred p) : Semi p := by
  refine ⟨fun _ => p,PrimrecPred.comp h snd,fun _ _ _ _ h' => h',?_⟩
  simp

theorem both (h : Semi p) (h' : Semi q) : Semi (fun x => p x ∧ q x) := by
  obtain ⟨R,hR,m,e⟩ := h
  obtain ⟨S,hS,m',e'⟩ := h'
  refine ⟨fun t x => R t x ∧ S t x, PrimrecPred.and hR hS,
    fun i j hij x hx => ⟨m i j hij x hx.1,m' i j hij x hx.2⟩, ?_⟩
  intro x
  dsimp only
  rw [e,e']
  constructor
  · rintro ⟨⟨t,ht⟩,u,hu⟩
    exact ⟨max t u,m _ _ (le_max_left _ _) _ ht,m' _ _ (le_max_right _ _) _ hu⟩
  · rintro ⟨t,h1,h2⟩; exact ⟨⟨t,h1⟩,t,h2⟩

theorem comp {f : β → α} (h : Semi p) (hf : Primrec f) : Semi (fun x => p (f x)) := by
  obtain ⟨R,hR,m,e⟩ := h
  exact ⟨fun t x => R t (f x), hR.comp fst (hf.comp snd),
    fun i j hij _ => m _ _ hij _,fun _ => e _⟩

theorem choice [Inhabited β] {r : α → β → Prop} (h : Semi fun u : α × β => r u.1 u.2) :
    Semi fun x => ∃ y, r x y := by
  obtain ⟨R,hR,m,e⟩ := h
  let d (i : ℕ) := (Encodable.decode (α := β) i).getD default
  have hd : Primrec d := option_getD_default.comp Primrec.decode
  let B (i : ℕ) (v : ℕ × α) := R v.1 (v.2,d i)
  have hB : PrimrecRel B := hR.comp (fst.comp snd) ((snd.comp snd).pair (hd.comp fst))
  refine ⟨fun t x => ∃ i < t, R t (x,d i),?_,?_,?_⟩
  · exact (hB.exists_mem_list.comp (list_range.comp fst) Primrec.id).of_eq (by simp [B])
  · rintro a b hab x ⟨i,hi,hx⟩
    exact ⟨i,hi.trans_le hab,m a b hab _ hx⟩
  · intro x
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨t,ht⟩ := (e (x,y)).mp hy
      refine ⟨t + Encodable.encode y + 1, Encodable.encode y, by omega, ?_⟩
      rw [show d (Encodable.encode y) = y by simp [d]]
      exact m t _ (by omega) _ ht
    · rintro ⟨t,i,_,hi⟩; exact ⟨d i,(e (x,d i)).mpr ⟨t,hi⟩⟩

omit [Primcodable β] in
theorem uniform {r : ℕ → β → Prop} (m : ∀ a b, a ≤ b → ∀ x, r a x → r b x)
    (L : List β) (h : ∀ y ∈ L, ∃ t, r t y) : ∃ t, ∀ y ∈ L, r t y := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons y ys ih =>
    obtain ⟨⟨t,ht⟩,h'⟩ := List.forall_mem_cons.mp h
    obtain ⟨u,hu⟩ := ih h'
    exact ⟨max t u,List.forall_mem_cons.mpr ⟨m _ _ (le_max_left _ _) _ ht,
      fun z hz => m _ _ (le_max_right _ _) _ (hu z hz)⟩⟩

theorem all {r : α → β → Prop} {L : α → List β} (hl : Primrec L)
    (h : Semi fun u : α × β => r u.1 u.2) : Semi fun x => ∀ y ∈ L x, r x y := by
  obtain ⟨R,hR,m,e⟩ := h
  let B (y : β) (v : ℕ × α) := R v.1 (v.2,y)
  have hB : PrimrecRel B := hR.comp (fst.comp snd) ((snd.comp snd).pair fst)
  refine ⟨fun t x => ∀ y ∈ L x, R t (x,y),hB.forall_mem_list.comp (hl.comp snd) Primrec.id,
    fun a b hab x h y hy => m a b hab _ (h _ hy),?_⟩
  intro x
  exact ⟨fun h => uniform (r := fun t y => R t (x,y)) (fun a b hab _ => m a b hab _)
      _ (fun y hy => (e (x,y)).mp (h y hy)),
    fun ⟨t,ht⟩ y hy => (e (x,y)).mpr ⟨t,ht _ hy⟩⟩

end Semi
end Kourovka1256
