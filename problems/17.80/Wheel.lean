module
public import Criterion
public import LinkCheck

@[expose] public section

namespace Wheel
open Contour PentagonLink

/-! The two families are indexed by false and true. The ambient
alphabet allows arbitrary natural indices, but each family uses only
the initial segment of its specified length. All estimates below are
uniform over the two lengths. -/
structure Sizes where
  len : Bool → ℕ
  lower : ∀ f, 3 ≤ len f

abbrev Letter := Bool × ℕ
abbrev Rule (N : Sizes) := {a : Letter // a.2 < N.len a.1}
abbrev Token (N : Sizes) := Mark (Rule N)

def roll (N : Sizes) (a : Letter) : Letter :=
  (a.1, if a.2 + 1 = N.len a.1 then 0 else a.2 + 1)

def gen {N : Sizes} (r : Rule N) (j : Fin 5) : Letter :=
  if j.val = 1 ∨ j.val = 3 then (!r.val.1, 0)
  else if j.val = 4 then roll N r.val else r.val

def frame (N : Sizes) : Outline (Rule N) Letter where
  letter r j := (gen r j, sigma j.val)
  rim := (false, 1)

/-! The four classes of an index. -/
def kind (N : Sizes) (a : Letter) : ℕ :=
  if a.2 = 0 then 0 else if a.2 = 1 then 1 else if a.2+1 = N.len a.1 then 3 else 2

def code (N : Sizes) (a : Letter) : ℕ := 4 * a.1.toNat + kind N a

variable {N : Sizes}

def slot (r : Rule N) (j : Fin 5) : ℕ := 5 * code N r.val + j.val

def tag : Token N → ℕ
  | none => 40
  | some (r, _, j) => slot r j

def sign (a : Token N) : Bool := ((frame N).label a).2
def symbol (a : Token N) : Letter := ((frame N).label a).1
def state (a : Token N) : ℕ := addr (tag a) (sign a)

theorem sign_some (r : Rule N) (b : Bool) (j : Fin 5) :
    sign (some (r, b, j)) = if b then sigma j.val else !(sigma j.val) := rfl

theorem kind_lt (N : Sizes) (a : Letter) : kind N a < 4 := by
  unfold kind; split_ifs <;> decide

theorem code_lt (N : Sizes) (a : Letter) : code N a < 8 := by
  have := kind_lt N a
  unfold code; cases a.1 <;> simp <;> omega

theorem code_family (N : Sizes) (a : Letter) : code N a / 4 = a.1.toNat := by
  have := kind_lt N a; unfold code; omega

theorem code_kind (N : Sizes) (a : Letter) : code N a % 4 = kind N a := by
  have := kind_lt N a; unfold code; omega

theorem slot_lt (r : Rule N) (j : Fin 5) : slot r j < 40 := by
  have := code_lt N r.val; unfold slot; omega

theorem slot_code (r : Rule N) (j : Fin 5) : slot r j / 5 = code N r.val := by
  unfold slot; omega

theorem slot_pos (r : Rule N) (j : Fin 5) : slot r j % 5 = j.val := by
  unfold slot; omega

theorem slot_family (r : Rule N) (j : Fin 5) : slot r j / 20 = r.val.1.toNat := by
  have := code_family N r.val; unfold slot; omega

theorem slot_mod (r : Rule N) (j : Fin 5) : slot r j % 20 = 5 * kind N r.val + j.val := by
  have := code_kind N r.val; unfold slot; omega

theorem tag_lt (a : Token N) : tag a < 41 := by
  rcases a with _|⟨r, b, j⟩
  · exact Nat.lt_succ_self 40
  · exact (slot_lt r j).trans (Nat.lt_succ_self 40)

theorem state_lt (a : Token N) : state a < 81 := by
  rcases a with _|⟨r, b, j⟩
  · exact Nat.lt_succ_self 80
  · have := slot_lt r j
    unfold state addr; rw [tag]; cases sign (some (r, b, j)) <;> simp <;> omega

theorem tag_usable (a : Token N) : usable (tag a) (sign a) = true := by
  rcases a with _|⟨r, b, j⟩
  · rfl
  · simp [usable, tag, (slot_lt r j).ne]

theorem fee (a : Token N) : due a = (tax (tag a) : ℤ) := by
  rcases a with _|⟨r, b, j⟩
  · rfl
  · simp [due, tax, tag, (slot_lt r j).ne]

theorem state_follow (a : Token N) : state (follow a) = after (tag a) (sign a) := by
  rcases a with _|⟨r, b, j⟩
  · rfl
  · rw [tag, after, beq_eq_false_iff_ne.mpr (slot_lt r j).ne, ite_eq_right (by decide : ¬ false = true),
      slot_code, slot_pos, Nat.mul_comm (code N r.val) 5, sign_some]
    cases b <;> fin_cases j <;> rfl

theorem roll_kind (r : Rule N) :
    (kind N r.val = 0 ∧ kind N (roll N r.val) = 1) ∨
    ((kind N r.val = 1 ∨ kind N r.val = 2) ∧
      (kind N (roll N r.val) = 2 ∨ kind N (roll N r.val) = 3)) ∨
    (kind N r.val = 3 ∧ kind N (roll N r.val) = 0) := by
  have hl := N.lower r.val.1
  have hv := r.property
  simp only [kind, roll]; split_ifs <;> first | contradiction | omega

theorem gen_cover (r : Rule N) (j : Fin 5) : cover (code N (gen r j)) (slot r j) = true := by
  rw [cover]; simp only [beq_eq_false_iff_ne.mpr (slot_lt r j).ne, slot_code, slot_pos, slot_family,
    code_kind, code_family]
  by_cases h : j.val = 1 ∨ j.val = 3
  · rcases h with h|h <;> cases hf : r.val.1 <;> simp [gen, h, hf, code, kind]
  · push Not at h
    by_cases h4 : j.val = 4
    · have hr := roll_kind r
      simp [gen, h4, show (roll N r.val).1 = r.val.1 from rfl]; rw [or_assoc]; exact hr
    · have h02 : j.val = 0 ∨ j.val = 2 := by omega
      rcases h02 with h|h <;> simp [gen, h]

theorem tag_cover (a : Token N) : cover (code N (symbol a)) (tag a) = true := by
  rcases a with _|⟨r, b, j⟩
  · rfl
  · exact gen_cover r j

end Wheel

namespace Wheel
open Contour PentagonLink
variable {N : Sizes} {a b : Token N} {r q : Rule N} {j i : Fin 5} {s t : Bool}

theorem roll_inj (h : roll N r.val = roll N q.val) : r = q := by
  obtain ⟨⟨f, x⟩, hx⟩ := r
  obtain ⟨⟨g, y⟩, hy⟩ := q
  simp only [roll, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  change x < N.len f at hx
  change y < N.len f at hy
  have : x = y := by split_ifs at h <;> omega
  subst y; rfl

theorem same_class (hf : r.val.1 = q.val.1) (hc : kind N r.val = kind N q.val) (hn : r ≠ q) :
    kind N r.val = 2 := by
  have hne : r.val.2 ≠ q.val.2 := fun h => hn (Subtype.ext (Prod.ext hf h))
  simp only [kind, hf] at hc ⊢
  split_ifs at * <;> omega

theorem sign_eq (h : (frame N).Match a b) : sign b = !(sign a) := congrArg Prod.snd h.1

theorem symbol_eq (h : (frame N).Match a b) : symbol b = symbol a := by
  have e := congrArg Prod.fst h.1
  exact e

theorem not_same (h : (frame N).Match (some (r, s, j)) (some (q, t, j))) : r ≠ q := by
  rintro rfl
  have he := sign_eq h
  rw [sign_some, sign_some] at he
  have ht : t = !s := by cases t <;> cases s <;> simp at he ⊢
  exact h.2 r s j rfl (by rw [ht])

theorem pos4 (h : (frame N).Match (some (r, s, j)) (some (q, t, i))) :
    ¬ (j.val = 4 ∧ i.val = 4) := by
  rintro ⟨hj, hi⟩
  have ej : j = 4 := Fin.ext hj
  have ei : i = 4 := Fin.ext hi
  subst j; subst i
  exact not_same h (roll_inj (symbol_eq h).symm)

/- Once exact cancellations have been ruled out, coincidences of
tags must come from two different relators of the middle class. -/
theorem repeat_tag (h : (frame N).Match (some (r, s, j)) (some (q, t, i)))
    (e : slot r j = slot q i) : slot r j % 20 = 11 ∨ slot r j % 20 = 13 := by
  have h1 : j = i := Fin.ext (by rw [← slot_pos r, ← slot_pos q, e])
  subst i
  have h2 : r.val.1.toNat = q.val.1.toNat := by rw [← slot_family r j, ← slot_family q j, e]
  have hf : r.val.1 = q.val.1 := by
    cases hr : r.val.1 <;> cases hq : q.val.1 <;> simp [hr, hq] at h2 ⊢
  have hc : kind N r.val = kind N q.val := by
    rw [← code_kind, ← code_kind, ← slot_code r j, ← slot_code q j, e]
  have h3 := same_class hf hc (not_same h)
  have h4 : j.val ≠ 4 := fun hj => pos4 h ⟨hj, hj⟩
  have h5 : j.val = 1 ∨ j.val = 3 := by
    by_contra hn
    have he : gen r j = gen q j := (symbol_eq h).symm
    rw [gen, gen, ite_eq_right hn, ite_eq_right hn, ite_eq_right h4, ite_eq_right h4] at he
    exact not_same h (Subtype.ext he)
  rw [slot_mod, h3]; omega

theorem tag_apart (h : (frame N).Match a b) : apart (tag a) (tag b) = true := by
  rcases a with _|⟨r, s, j⟩ <;> rcases b with _|⟨q, t, i⟩
  · have h' : false = true := sign_eq h; contradiction
  · simp [tag, apart, Ne.symm (slot_lt q i).ne]
  · simp [tag, apart, (slot_lt r j).ne]
  · have hp := pos4 h
    have he := repeat_tag h
    simp [tag, apart, slot_pos]; tauto

/-! Applying the finite certificate to exact occurrences. -/
def potential (a b : Token N) : ℤ := value (state a) (state b)

def charge (a b : Token N) : ℤ := (share (tag a) (tag b) (sign a) : ℤ) - 10

theorem local_bounds (h : (frame N).Match a b) :
    ((charge a b + due a) + (charge b a + due b) ≤ 10) ∧
    ∀ u : Token N, potential u (follow b) + (if state a = state u then 10 else 0) ≤
      potential u a + charge a b := by
  have hsy := symbol_eq h
  have hsg := sign_eq h
  have hc := tag_cover b; rw [hsy] at hc
  have ht := tag_usable b; rw [hsg] at ht
  obtain ⟨h1, h2⟩ := verified (code_lt N (symbol a)) (tag_lt a) (tag_lt b)
    (tag_cover a) hc (tag_apart h) (tag_usable a) ht
  constructor
  · rw [charge, charge, fee, fee, hsg]; omega
  · intro u
    specialize h2 _ (state_lt u)
    rw [potential, potential, state_follow, hsg, charge]
    change value (state u) (after (tag b) (!sign a)) +
      (if state a = state u then 10 else 0) + 10 ≤
      value (state u) (state a) + share (tag a) (tag b) (sign a) at h2
    split_ifs at * <;> omega

theorem nontrivial (N : Sizes) {rels : Set (FreeGroup Letter)}
    (hr : ∀ x ∈ rels, ∃ r, FreeGroup.mk ((tour r true).map (frame N).label) = x)
    (k : ℕ) (hk : 0 < k) :
    FreeGroup.mk ((frame N).border k) ∉ Subgroup.normalClosure rels :=
  (frame N).criterion state potential charge (fun _ _ h => (local_bounds h).1)
    (fun _ _ h => (local_bounds h).2) hr k hk

end Wheel
