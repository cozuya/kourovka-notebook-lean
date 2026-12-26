module
public import Moves

@[expose] public section

namespace Kourovka1759

namespace Cell

def bitL := col 2 ⟨0, by decide, by decide⟩
def bitR := col 2 ⟨1, by decide, by decide⟩

theorem bits (i : Digit 2) : col 2 i = bitL ∨ col 2 i = bitR := by
  have hh : 0 ≤ i.val ∧ i.val < 2 := i.property
  rcases show i.val = 0 ∨ i.val = 1 by omega with h | h
  · exact Or.inl (same h rfl)
  · exact Or.inr (same h rfl)

theorem bits_sep : Disjoint bitL.pts bitR.pts := by
  apply Set.disjoint_left.mpr
  intro z hl hr
  have hh := eq_meet (A := bitL) (B := bitR) rfl hl hr
  have : (0 : ℤ) = 1 := congrArg Cell.r hh
  contradiction

theorem bits_cover (z : ℤ) : z ∈ bitL.pts ∨ z ∈ bitR.pts := by
  obtain ⟨i, hi⟩ := col_cover (show (0 : ℤ) < 2 by decide) z
  rcases bits i with he | he
  · exact Or.inl (he ▸ hi)
  · exact Or.inr (he ▸ hi)

theorem halves {A : Cell} {z : ℤ} (h : z ∈ A.pts) :
    z ∈ (A.nest bitL).pts ∨ z ∈ (A.nest bitR).pts := by
  obtain ⟨k, rfl⟩ := h
  exact (bits_cover k).imp (nest_mem A) (nest_mem A)

def Dyadic (A : Cell) : Prop := ∃ n : ℕ, A.m = 2 ^ n

theorem Dyadic.nest {A B : Cell} (ha : Dyadic A) (hb : Dyadic B) : Dyadic (A.nest B) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨a + b, ?_⟩
  change A.m * B.m = _
  rw [ha, hb, pow_add]

theorem dyadic_two (i : Digit 2) : Dyadic (col 2 i) := ⟨1, (pow_one _).symm⟩

theorem dyadicL : Dyadic bitL := dyadic_two _
theorem dyadicR : Dyadic bitR := dyadic_two _

end Cell

open Cell

structure Binary {I : Type} (P : I → Cell) : Prop where
  part : Frame P
  pw : ∀ i, Dyadic (P i)

namespace Binary

variable {I : Type} {P Q : I → Cell}

/-- A binary comb on any finite nonempty set of labels. -/
theorem build_aux (n : ℕ) : ∀ (J : Type) [Fintype J] [Nonempty J], Fintype.card J ≤ n →
    ∃ R : J → Cell, Binary R := by
  classical
  induction n with
  | zero =>
    intro J _ _ hj
    exact (not_lt_of_ge hj Fintype.card_pos).elim
  | succ n ih =>
    intro J _ _ hj
    obtain ⟨i⟩ := ‹Nonempty J›
    rcases subsingleton_or_nontrivial J with h | h
    · exact ⟨fun _ => whole, ⟨fun z => ⟨i, mem_whole z⟩,
        fun {_ _ _} _ _ => Subsingleton.elim _ _⟩, fun _ => ⟨0, (pow_zero _).symm⟩⟩
    obtain ⟨j, hj'⟩ := exists_ne i
    let K := {k : J // k ≠ i}
    have hK : Fintype.card K < Fintype.card J :=
      Fintype.card_subtype_lt (p := fun k => k ≠ i) (x := i) (not_not.mpr rfl)
    have : Nonempty K := ⟨⟨j, hj'⟩⟩
    obtain ⟨R, hr⟩ := ih K (by omega)
    let S := fun k : J => if e : k = i then bitL else bitR.nest (R ⟨k, e⟩)
    have si : S i = bitL := by simp [S]
    have sk (k : J) (e : k ≠ i) : S k = bitR.nest (R ⟨k, e⟩) := by simp [S, e]
    refine ⟨S, ⟨?_, ?_⟩, ?_⟩
    · intro z
      rcases bits_cover z with hl | ⟨l, rfl⟩
      · exact ⟨i, si.symm ▸ hl⟩
      obtain ⟨⟨k, hk⟩, hm⟩ := hr.part.cover l
      exact ⟨k, by rw [sk k hk]; exact nest_mem _ hm⟩
    · intro x y z hx hy
      by_cases ex : x = i
      · rw [ex, si] at hx
        by_cases ey : y = i
        · exact ex.trans ey.symm
        rw [sk y ey] at hy
        exact (Set.disjoint_left.mp bits_sep hx (bitR.nest_sub _ hy)).elim
      rw [sk x ex] at hx
      by_cases ey : y = i
      · rw [ey, si] at hy
        exact (Set.disjoint_left.mp bits_sep hy (bitR.nest_sub _ hx)).elim
      rw [sk y ey] at hy
      obtain ⟨k, hk, rfl⟩ := mem_nest hx
      obtain ⟨l, hl, he⟩ := mem_nest hy
      obtain rfl := bitR.inj he
      exact congrArg Subtype.val (hr.part.uniq hk hl)
    · intro k
      by_cases e : k = i
      · rw [e, si]; exact dyadicL
      rw [sk k e]
      exact dyadicR.nest (hr.pw _)

theorem build (I : Type) [Fintype I] [Nonempty I] : ∃ P : I → Cell, Binary P :=
  build_aux _ I le_rfl

/-- A deepest leaf forces both children of its parent to be in the partition. -/
theorem siblings [Fintype I] [Nontrivial I] (hp : Binary P) :
    ∃ (i j : I) (X : Cell), i ≠ j ∧ X.Dyadic ∧ P i = X.nest bitL ∧ P j = X.nest bitR := by
  choose n hn using hp.pw
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  cases he : n a with
  | zero =>
    have hw := eq_whole (A := P a) (by rw [hn, he, pow_zero])
    obtain ⟨b, hb⟩ := exists_ne a
    have hz : (P b).r ∈ (P a).pts := by rw [hw]; exact mem_whole _
    exact (hb (hp.part.uniq (P b).rep_mem hz)).elim
  | succ k =>
    have ha : (P a).m = 2 ^ k * 2 := by rw [hn, he, pow_succ]
    obtain ⟨x, y, hy⟩ := factor (show (0 : ℤ) < 2 ^ k by positivity) ha
    let X := col (2 ^ k) x
    have hx : X.m = 2 ^ k := rfl
    have hsub : (P a).pts ⊆ X.pts := by rw [hy]; exact nest_sub _ _
    have children (B : Cell) (hb : B.m = 2) : ∃ b, P b = X.nest B := by
      obtain ⟨b, hm⟩ := hp.part.cover (X.nest B).r
      have hle := hmax b (Finset.mem_univ _)
      have hgt : k < n b := by
        by_contra! hle'
        have hd : (P b).m ∣ X.m := by rw [hn, hx]; exact pow_dvd_pow _ hle'
        have hs := sub_of_meet hd hm (X.nest_sub B (X.nest B).rep_mem)
        have hab := hp.part.uniq (P a).rep_mem (hs (hsub (P a).rep_mem))
        rw [← hab, he] at hle'
        omega
      refine ⟨b, eq_meet ?_ hm (X.nest B).rep_mem⟩
      change (P b).m = X.m * B.m
      rw [hn, show n b = k + 1 by omega, pow_succ, hx, hb]
    obtain ⟨i, hi⟩ := children bitL rfl
    obtain ⟨j, hj⟩ := children bitR rfl
    refine ⟨i, j, X, ?_, ⟨k, hx⟩, hi, hj⟩
    intro hij
    have hm : (P i).r ∈ (X.nest bitL).pts := hi ▸ (P i).rep_mem
    have hn' : (P i).r ∈ (X.nest bitR).pts := by rw [hij, hj]; exact rep_mem _
    exact Set.disjoint_left.mp (X.nest_sep bits_sep) hm hn'

/-- Collapse a pair of siblings, keeping the first label for the parent. -/
theorem merge (hp : Binary P) {i j : I} (hij : i ≠ j) {X : Cell} (hx : X.Dyadic)
    (hi : P i = X.nest bitL) (hj : P j = X.nest bitR) :
    ∃ R : {k : I // k ≠ j} → Cell, Binary R ∧ R ⟨i, hij⟩ = X ∧
      ∀ k, k.val ≠ i → R k = P k.val := by
  classical
  let R := fun k : {k : I // k ≠ j} => if k.val = i then X else P k.val
  have ri : R ⟨i, hij⟩ = X := by simp [R]
  have rk (k : {k : I // k ≠ j}) (h : k.val ≠ i) : R k = P k.val := by simp [R, h]
  have uniqX {z : ℤ} {k : I} (hz : z ∈ X.pts) (hk : z ∈ (P k).pts) (hne : k ≠ j) : k = i := by
    rcases halves hz with h | h
    · rw [← hi] at h; exact hp.part.uniq hk h
    · rw [← hj] at h; exact (hne (hp.part.uniq hk h)).elim
  refine ⟨R, ⟨⟨?_, ?_⟩, ?_⟩, ri, rk⟩
  · intro z
    obtain ⟨k, hk⟩ := hp.part.cover z
    by_cases ei : k = i
    · rw [ei, hi] at hk
      exact ⟨⟨i, hij⟩, by rw [ri]; exact X.nest_sub _ hk⟩
    by_cases ej : k = j
    · rw [ej, hj] at hk
      exact ⟨⟨i, hij⟩, by rw [ri]; exact X.nest_sub _ hk⟩
    exact ⟨⟨k, ej⟩, by rw [rk _ ei]; exact hk⟩
  · intro x y z h1 h2
    apply Subtype.ext
    by_cases ex : x.val = i
    · rw [show x = ⟨i, hij⟩ from Subtype.ext ex, ri] at h1
      by_cases ey : y.val = i
      · exact ex.trans ey.symm
      rw [rk _ ey] at h2
      exact ex.trans (uniqX h1 h2 y.property).symm
    rw [rk _ ex] at h1
    by_cases ey : y.val = i
    · rw [show y = ⟨i, hij⟩ from Subtype.ext ey, ri] at h2
      exact (uniqX h2 h1 x.property).trans ey.symm
    rw [rk _ ey] at h2
    exact hp.part.uniq h1 h2
  · intro k
    by_cases e : k.val = i
    · rw [show k = ⟨i, hij⟩ from Subtype.ext e, ri]; exact hx
    rw [rk _ e]
    exact hp.pw _

/-- Interchange two of the labels by a generating move (or the identity). -/
theorem swap_rows [DecidableEq I] (hp : Binary P) (i j : I) :
    ∃ t ∈ T, ∀ k, Row t (P k) (P (Equiv.swap i j k)) := by
  by_cases he : i = j
  · subst j
    exact ⟨1, T.one_mem, by intro k; simpa using Row.one (P k)⟩
  obtain ⟨t, ht⟩ := switch_exists (hp.part.sep he)
  refine ⟨t, ht.mem, ?_⟩
  intro k
  by_cases hi : k = i
  · rw [hi, Equiv.swap_apply_left]; exact ht.fwd
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right]; exact ht.rev
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  intro l
  exact ht.fixed _ (Set.disjoint_left.mp (hp.part.sep hi) ((P k).run_mem l))
    (Set.disjoint_left.mp (hp.part.sep hj) ((P k).run_mem l))

/-- Align the two distinguished labels of the target with those of the source. -/
theorem align (hq : Binary Q) {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ (R : I → Cell) (t : Equiv.Perm ℤ), Binary R ∧ t ∈ T ∧
      (∀ a, Row t (Q a) (R a)) ∧ R i = Q k ∧ R j = Q l := by
  classical
  let a := Equiv.swap i k
  have hai : a i = k := Equiv.swap_apply_left _ _
  have hal : a (a l) = l := Equiv.swap_apply_self _ _ _
  have hne : i ≠ a l := fun he => hkl (hai.symm.trans ((congrArg a he).trans hal))
  let b := Equiv.swap j (a l)
  have hbi : b i = i := Equiv.swap_apply_of_ne_of_ne hij hne
  have hbj : b j = a l := Equiv.swap_apply_left _ _
  obtain ⟨u, hu, h1⟩ := hq.swap_rows i k
  have ha : Binary (fun x => Q (a x)) := ⟨hq.part.image h1, fun x => hq.pw _⟩
  obtain ⟨v, hv, h2⟩ := ha.swap_rows j (a l)
  have hb : Binary (fun x => Q (a (b x))) := ⟨ha.part.image h2, fun x => hq.pw _⟩
  refine ⟨_, v * u, hb, T.mul_mem hv hu, fun x => (h2 x).mul (h1 x), ?_, ?_⟩
  · rw [hbi, hai]
  · rw [hbj, hal]

theorem single [Subsingleton I] (hp : Binary P) (i : I) : P i = whole := by
  apply whole_of_all
  intro z
  obtain ⟨j, hj⟩ := hp.part.cover z
  rw [Subsingleton.elim i j]
  exact hj

/-- Simultaneously collapse siblings on each side, then lift the matching back. -/
theorem match_aux (n : ℕ) : ∀ (J : Type) [Fintype J] (R S : J → Cell),
    Binary R → Binary S → Fintype.card J ≤ n → ∃ t ∈ T, ∀ i, Row t (R i) (S i) := by
  classical
  induction n with
  | zero =>
    intro J _ R S hr _ hc
    obtain ⟨i, _⟩ := hr.part.cover 0
    exact (not_lt_of_ge hc (Fintype.card_pos_iff.mpr ⟨i⟩)).elim
  | succ n ih =>
    intro J _ R S hr hs hc
    rcases subsingleton_or_nontrivial J with h | h
    · refine ⟨1, T.one_mem, fun i => ?_⟩
      rw [hr.single i, hs.single i]
      exact Row.one _
    obtain ⟨i, j, X, hij, hx, hi, hj⟩ := hr.siblings
    obtain ⟨k, l, Y, hkl, hy, hk, hl⟩ := hs.siblings
    obtain ⟨U, u, hu, hmem, hrow, hui, huj⟩ := hs.align hij hkl
    have h1 := hui.trans hk
    have h2 := huj.trans hl
    obtain ⟨R', hr', hri, hrk⟩ := hr.merge hij hx hi hj
    obtain ⟨U', hu', hui', huk⟩ := hu.merge hij hy h1 h2
    have hlt : Fintype.card {a : J // a ≠ j} < Fintype.card J :=
      Fintype.card_subtype_lt (x := j) (not_not.mpr rfl)
    obtain ⟨t, ht, hmatch⟩ := ih _ R' U' hr' hu' (by omega)
    have hxy : Row t X Y := by rw [← hri, ← hui']; exact hmatch _
    refine ⟨u⁻¹ * t, T.mul_mem (T.inv_mem hmem) ht, fun a => (hrow a).inv.mul ?_⟩
    by_cases ei : a = i
    · rw [ei, hi, h1]; exact hxy.nest _
    by_cases ej : a = j
    · rw [ej, hj, h2]; exact hxy.nest _
    have h3 := hmatch ⟨a, ej⟩
    rw [hrk _ ei, huk _ ei] at h3
    exact h3

theorem matching [Fintype I] (hp : Binary P) (hq : Binary Q) :
    ∃ t ∈ T, ∀ i, Row t (P i) (Q i) := match_aux _ I P Q hp hq le_rfl

end Binary

/-- If two permutations turn the same partition into binary partitions, they
    differ on the left by a product of class transpositions. -/
theorem binary_difference {I : Type} [Fintype I] {P : I → Cell} (hp : Frame P)
    {f g : Equiv.Perm ℤ}
    (hf : ∀ i, ∃ X, X.Dyadic ∧ Row f (P i) X)
    (hg : ∀ i, ∃ Y, Y.Dyadic ∧ Row g (P i) Y) :
    ∃ t ∈ T, g = t * f := by
  choose X hx hr using hf
  choose Y hy hs using hg
  have bx : Binary X := ⟨hp.image hr, hx⟩
  have by' : Binary Y := ⟨hp.image hs, hy⟩
  obtain ⟨t, ht, hrow⟩ := bx.matching by'
  exact ⟨t, ht, hp.ext_perm (fun i k => (hs i k).trans (((hrow i).mul (hr i) k).symm))⟩

end Kourovka1759
