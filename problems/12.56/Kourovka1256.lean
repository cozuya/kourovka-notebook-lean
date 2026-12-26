module
public import Mathlib
public import Rates
public import Encode
public import PowerLower

@[expose] public section

namespace Kourovka1256

abbrev Word (r : ℕ) := List (Fin r × Bool)

/-- The rank counts even generators absent from all the relators. -/
abbrev Presentation (n : ℕ) :=
  {p : (Σ r : ℕ, Finset (Word r)) //
    p.1 + (∑ w ∈ p.2, w.length) ≤ n ∧
    ∀ w ∈ p.2, FreeGroup.IsCyclicallyReduced w}

abbrev GroupOf {n : ℕ} (p : Presentation n) :=
  PresentedGroup (FreeGroup.mk '' (p.val.2 : Set (Word p.val.1)))

def groupIso (n : ℕ) : Setoid (Presentation n) where
  r p q := Nonempty (GroupOf p ≃* GroupOf q)
  iseqv := by
    constructor
    · intro p
      exact ⟨MulEquiv.refl (GroupOf p)⟩
    · rintro p q ⟨e⟩
      exact ⟨e.symm⟩
    · rintro p q s ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

noncomputable def F (n : ℕ) : ℕ := Nat.card (Quotient (groupIso n))

noncomputable def leading (x : ℝ) : ℝ :=
  x * Real.log x - x * Real.log (Real.log x)

noncomputable def scale (x : ℝ) : ℝ :=
  x * Real.log (Real.log x) / Real.log x

noncomputable def H (x w : ℝ) : ℝ :=
  x * (w + 1 / w - (3 / 2 : ℝ))

noncomputable def phi (n r : ℕ) : ℝ :=
  Real.log ((2 * (r : ℝ)) ^ (n - r) / ((2 : ℝ) ^ r * (Nat.factorial r : ℝ)))

/-- Turing reduction: on input x try longer initial tables of g until an answer
is returned. An oracle machine can be simulated for the table length in steps,
returning none on timeout or on a query outside the table. -/
def TuringLE (f g : ℕ → ℕ) : Prop :=
  ∃ run : ℕ × List ℕ → Option ℕ, Computable run ∧
    ∀ x : ℕ, (∃ k : ℕ, run (x, (List.range k).map g) = some (f x)) ∧
      ∀ k y : ℕ, run (x, (List.range k).map g) = some y → y = f x

open Classical in
/-- Characteristic function of halting on encoded program-input pairs. -/
noncomputable def halting (m : ℕ) : ℕ :=
  if ∃ (c : Nat.Partrec.Code) (x : ℕ),
    Encodable.encode (c, x) = m ∧ (Nat.Partrec.Code.eval c x).Dom then 1 else 0

/-- Choose one representative per class. After deleting empty words and
sorting by length, record the total rank, the number of used generators,
the length partition and the concatenation. The signed permutations of
the used generators give distinct records, and records from distinct
classes cannot coincide. `Rank.count` carries out this count, including
the zero-rank case, while `Rates` converts it to logarithmic bounds. -/
theorem count_classes (n : ℕ) : Finite (Quotient (groupIso n)) ∧
    0 < F n ∧ Rates.Majorizes n (Real.log (F n)) := by
  let V (x : Quotient (groupIso n)) := GroupOf x.out
  have diff : ∀ x y, Nonempty (V x ≃* V y) → x = y := by
    intro x y he
    exact x.out_eq.symm.trans ((Quotient.sound he).trans y.out_eq)
  have possible (x : Quotient (groupIso n)) :
      ∃ r s l : ℕ, s ≤ r ∧ r+l ≤ n ∧ Rank.Shows (V x) r s l := by
    obtain ⟨s,hs,h⟩ := Rank.shows_of_set x.out.val.2
    exact ⟨_,s,_,hs,x.out.property.1,h⟩
  obtain ⟨hfin,hub⟩ := Rank.count V diff possible
  let p : Presentation n := ⟨⟨0,∅⟩,by simp⟩
  have : Nonempty (Quotient (groupIso n)) := ⟨Quotient.mk _ p⟩
  have hpos : 0 < F n := Nat.card_pos
  refine ⟨hfin,hpos,?_⟩
  intro A B hB hp hmax
  exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos : 0 < (F n:ℝ))).mpr
    (hub A B hB hp hmax)

theorem all_upper (n : ℕ) (hn : 3 ≤ n) : Real.log (F n) ≤ leading n + 2 * (n:ℝ) :=
  Rates.small_upper (count_classes n).2.2 hn

theorem sharp_upper (n : ℕ) (hn : Real.exp 201 ≤ (n:ℝ)) :
    Real.log (F n) ≤ leading n - (n:ℝ) + 2 * scale n :=
  Rates.large_upper (count_classes n).2.2 hn

theorem power_upper (n : ℕ) (hn : Real.exp 201 ≤ (n:ℝ)) :
    ∃ w : ℝ, 1 < w ∧ w + Real.log w = Real.log n + 1/2 ∧
      (∀ v : ℝ, 1 < v → v + Real.log v = Real.log n + 1/2 → v = w) ∧
      w * Real.exp w = n * Real.sqrt (Real.exp 1) ∧
      ∃ M, IsGreatest (phi n '' Set.Icc 1 n) M ∧ Real.log (F n) ≤ M + 4 * Real.sqrt n ∧
        M ≤ H n w :=
  Rates.tight_upper (count_classes n).2.2 hn

/-- `batch` lists raw presentations. Normalization and the universal property
of `PresentedGroup` identify its isomorphism classes with the required ones.
The score counts the last appearance of each class in the list. -/
theorem score_F (n : ℕ) : Raw.score Raw.Iso (Raw.batch n) = F n := by
  have : Finite (Quotient (groupIso n)) := (count_classes n).1
  have hc (p : Raw.P) : ∃ v : Presentation n, p ∈ Raw.batch n → Nonempty (Raw.G p ≃* GroupOf v) := by
    by_cases hp : p ∈ Raw.batch n
    · obtain ⟨r,S,hc,hr,h⟩ := Raw.batch_sound hp
      exact ⟨⟨⟨r,S⟩,hc,hr⟩,fun _ => h⟩
    · exact ⟨⟨⟨0,∅⟩,by simp⟩, fun h => (hp h).elim⟩
  choose v hv using hc
  let f (p : Raw.P) := Quotient.mk (groupIso n) (v p)
  refine Raw.score_exact f _ ?_ ?_
  · intro x
    obtain ⟨p,hp,⟨e⟩⟩ := Raw.batch_full x.out.val.2 x.out.property.1
    obtain ⟨d⟩ := hv p hp
    have h : f p = Quotient.mk _ x.out := Quotient.sound ⟨d.symm.trans e⟩
    exact ⟨p,hp,h.trans x.out_eq⟩
  · intro p hp q hq
    obtain ⟨a⟩ := hv p hp
    obtain ⟨b⟩ := hv q hq
    constructor
    · rintro ⟨e⟩; exact Quotient.sound ⟨(a.symm.trans e).trans b⟩
    · intro h
      have hi : Nonempty (GroupOf (v p) ≃* GroupOf (v q)) := Quotient.exact h
      obtain ⟨e⟩ := hi
      exact ⟨(a.trans e).trans b.symm⟩

theorem halt_spec : Oracle.IsHalt halting := by
  intro c n
  have hi : (∃ (d : Nat.Partrec.Code) (x : ℕ), Encodable.encode (d,x) = Encodable.encode (c,n) ∧
      (d.eval x).Dom) ↔ (c.eval n).Dom := by
    constructor
    · rintro ⟨d,x,he,hd⟩
      cases Encodable.encode_injective he
      exact hd
    · exact fun h => ⟨_,_,rfl,h⟩
  unfold halting
  split
  next h => simp [hi.mp h]
  next h => exact iff_of_true rfl (mt hi.mpr h)

theorem from_above : (∃ a : ℕ × ℕ → ℕ, Computable a ∧
    ∀ n : ℕ, Antitone (fun t : ℕ => a (t,n)) ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀, a (t,n) = F n) ∧
    TuringLE F halting := by
  obtain ⟨a,ha,h⟩ := Raw.upper_computable score_F
  exact ⟨⟨a,ha.to_comp,h⟩,Oracle.upper halt_spec ha h⟩

theorem hard_of_questions (h : Raw.Questions halting) : ¬Computable F ∧ TuringLE halting F := by
  have hr := Raw.compare score_F h
  exact ⟨Oracle.hard halt_spec hr,hr⟩

/-- Register computations are encoded by identifications of arithmetic
progressions. The corresponding group relations force a word to be trivial
on termination; a permutation model witnesses failure otherwise. The center
of an auxiliary group then distinguishes the two outcomes up to isomorphism.
`Raw.compare` appends the queried pair as the last two entries. Once the
score reaches the oracle count, that final comparison must be correct. -/
theorem hardness : ¬ Computable F ∧ TuringLE halting F := by
  apply hard_of_questions
  apply Raw.questions
  · intro x; unfold halting; split <;> simp
  · intro x
    unfold halting Machine.hit
    split <;> simp_all

/-- Mark a word by adjoining an involution commuting with it, using nine
units of extra budget. `Mark.recover` turns an isomorphism into an equality
of powers under a free group automorphism. `Tree.rigid` bounds the remaining
ambiguity by signed relabeling, rotation and inversion: for words with the
required turn counts, pulling back the branches of the Cayley tree forces
them to match the branches at a single vertex up to finite sets.

`Tally.lower_goods` counts these words by reordering the letter positions
and bounding the number of bad cuts. Equal generator multiplicities suffice
for the first two estimates. The power saving uses an interval of allowed
multiplicities and repairs the outliers at bounded cost. -/
theorem lower_classes (n : ℕ) : Tally.Lower n (F n) := by
  have : Finite (Quotient (groupIso n)) := (count_classes n).1
  intro r l d D hw hc
  have realize (f : Tally.Signed r l) :
      ∃ p : Presentation n, Nonempty (Mark.M (Tree.spelled f) ≃* GroupOf p) := by
    obtain ⟨s,S,hs,hr,hi⟩ := Mark.realizes_mark (List.ofFn f)
    rw [List.length_ofFn] at hs
    exact ⟨⟨⟨s,S⟩,hs.trans hc,hr⟩,hi⟩
  choose p hp using realize
  let a (f : Tally.Signed r l) := Quotient.mk (groupIso n) (p f)
  have ha (f g) (he : a f = a g) : Nonempty (Mark.M (Tree.spelled f) ≃* Mark.M (Tree.spelled g)) := by
    have h : Nonempty (GroupOf (p f) ≃* GroupOf (p g)) := Quotient.exact he
    obtain ⟨u⟩ := hp f
    obtain ⟨v⟩ := hp g
    obtain ⟨e⟩ := h
    exact ⟨(u.trans e).trans v.symm⟩
  exact (Tally.lower_goods hw).trans (mul_le_mul_of_nonneg_left (Tally.class_count hw a ha) (by positivity))

theorem growth_and_computability :
    (∀ n : ℕ, Finite (Quotient (groupIso n)) ∧ 0 < F n) ∧
    (∀ n : ℕ, 3 ≤ n → Real.log (F n) ≤ leading n + 2 * (n : ℝ)) ∧
    (∀ n : ℕ, Real.exp 10 ≤ (n : ℝ) →
      leading n - 6 * (n : ℝ) ≤ Real.log (F n)) ∧
    (∀ n : ℕ, Real.exp 201 ≤ (n : ℝ) →
      leading n - (n : ℝ) + (1 / 2 : ℝ) * scale n ≤ Real.log (F n) ∧
      Real.log (F n) ≤ leading n - (n : ℝ) + 2 * scale n) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => Real.log (F n) - (leading n - (n : ℝ)))
      (fun n : ℕ => scale n) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (F n : ℝ) ^ (1 / (n : ℝ)))
      (fun n : ℕ => (n : ℝ) / (Real.exp 1 * Real.log n)) ∧
    (∀ n : ℕ, Real.exp 2000 ≤ (n : ℝ) →
      (∃ w : ℝ, 1 < w ∧ w + Real.log w = Real.log n + (1 / 2 : ℝ) ∧
        (∀ v : ℝ, 1 < v → v + Real.log v = Real.log n + (1 / 2 : ℝ) → v = w) ∧
        w * Real.exp w = (n : ℝ) * Real.sqrt (Real.exp 1) ∧
        H n w - (n : ℝ) ^ (79 / 80 : ℝ) ≤ Real.log (F n) ∧
        Real.log (F n) ≤ H n w + 4 * Real.sqrt n) ∧
      (∃ M : ℝ, IsGreatest (phi n '' Set.Icc 1 n) M ∧
        |Real.log (F n) - M| ≤ (n : ℝ) ^ (79 / 80 : ℝ))) ∧
    (¬ Computable F) ∧
    (∃ a : ℕ × ℕ → ℕ, Computable a ∧
      ∀ n : ℕ, Antitone (fun t : ℕ => a (t, n)) ∧
        ∃ t₀ : ℕ, ∀ t ≥ t₀, a (t, n) = F n) ∧
    TuringLE F halting ∧ TuringLE halting F := by
  have estimates (n : ℕ) (hn : Real.exp 201 ≤ (n:ℝ)) :=
    And.intro ((lower_classes n).sharp hn) (sharp_upper n hn)
  obtain ⟨ho,he⟩ := Rates.consequences (f := F) (fun n => (count_classes n).2.1) estimates
  exact ⟨fun n => ⟨(count_classes n).1,(count_classes n).2.1⟩,
    all_upper, fun n => (lower_classes n).rough, estimates, ho, he,
    fun n hn => Rates.refined (count_classes n).2.2 hn (fun _ hw h => (lower_classes n).power hn hw h),
    hardness.1,from_above.1,from_above.2,hardness.2⟩

end Kourovka1256
