module
public import BinaryRows

@[expose] public section

namespace Kourovka1759
open Cell

/-- Changing the uniform partition of size d into a dyadic partition. -/
def TurnsBinary (f : Equiv.Perm ℤ) (d : ℤ) : Prop :=
  ∀ i : Digit d, ∃ Y, Y.Dyadic ∧ Row f (col d i) Y

noncomputable def both (f : Equiv.Perm ℤ) := place bitL f * place bitR f

theorem both_run (f : Equiv.Perm ℤ) (i : Digit 2) (k : ℤ) :
    both f ((col 2 i).run k) = (col 2 i).run (f k) := by
  rw [both, Equiv.Perm.mul_apply]
  rcases bits i with hi | hi
  · rw [hi, place_fix bitR f (Set.disjoint_left.mp bits_sep (bitL.run_mem k)), place_run]
  · rw [hi, place_run, place_fix bitL f (Set.disjoint_left.mp bits_sep.symm (bitR.run_mem _))]

/-- Two factorizations of each class of modulus 2d. In one, parity is the
    first digit; in the other it is the last digit. -/
theorem TurnsBinary.halve {f : Equiv.Perm ℤ} {d : ℤ} (hf : TurnsBinary f d) (hd : 0 < d) :
    ∃ v ∈ T, f = v * both f := by
  have h2 : (0 : ℤ) < 2 := by decide
  have hboth : TurnsBinary (both f) (2 * d) := by
    intro k
    obtain ⟨i, j, he⟩ := factor (X := col (2 * d) k) (e := d) h2 rfl
    obtain ⟨Y, hy, hr⟩ := hf j
    rw [he]
    refine ⟨(col 2 i).nest Y, (dyadic_two i).nest hy, ?_⟩
    intro l
    rw [nest_run, nest_run, both_run, hr]
  have href : TurnsBinary f (2 * d) := by
    intro k
    obtain ⟨j, i, he⟩ := factor (X := col (2 * d) k) hd (mul_comm 2 d)
    obtain ⟨Y, hy, hr⟩ := hf j
    rw [he]
    exact ⟨_, hy.nest (dyadic_two i), hr.nest _⟩
  exact binary_difference (uniform (mul_pos h2 hd)) hboth href

/-- Move a class onto one of its subclasses using a disjoint spare class. -/
theorem move_inside {C D : Cell} (h : Disjoint C.pts D.pts) (A : Cell) :
    ∃ t ∈ T, Row t C (C.nest A) := by
  obtain ⟨s, hs⟩ := switch_exists h
  obtain ⟨t, ht⟩ := switch_exists (h.symm.mono_right (C.nest_sub A))
  exact ⟨t * s, T.mul_mem ht.mem hs.mem, ht.fwd.mul hs.fwd⟩

/-- Explicit cancellation in the halving identity. Only one conjugation by
    the unknown permutation is required. -/
theorem cancel_halves {F a b c : Equiv.Perm ℤ} (hF : Regular F)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (he : F = a * ((b * F * b⁻¹) * (c * F * c⁻¹))) : F ∈ T := by
  have h : F = b⁻¹ * a⁻¹ * (F * c * F⁻¹) * c⁻¹ * b := by
    calc
      F = b⁻¹ * a⁻¹ * (a * ((b * F * b⁻¹) * (c * F * c⁻¹)) * c * F⁻¹) * c⁻¹ * b := by group
      _ = _ := by rw [← he]
  rw [h]
  exact T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.inv_mem hb) (T.inv_mem ha))
    (conj_mem hF hc)) (T.inv_mem hc)) hb

theorem local_halving {f v : Equiv.Perm ℤ} (hf : Regular f) (hv : v ∈ T)
    (he : f = v * both f) {C D : Cell} (h : Disjoint C.pts D.pts) : place C f ∈ T := by
  obtain ⟨b, hb, h0⟩ := move_inside h bitL
  obtain ⟨c, hc, h1⟩ := move_inside h bitR
  apply cancel_halves (place_regular C hf) (place_mem C hv) hb hc
  calc
    place C f = place C (v * both f) := congrArg (place C) he
    _ = _ := by rw [both, map_mul, map_mul, place_nest, place_nest, conj_place h0, conj_place h1]

theorem TurnsBinary.mem {f : Equiv.Perm ℤ} {d : ℤ} (hf : TurnsBinary f d) (hd : 0 < d) : f ∈ T := by
  have hr : Regular f := by
    refine ⟨d, hd, fun i => ?_⟩
    obtain ⟨Y, _, h⟩ := hf i
    exact ⟨Y, h⟩
  obtain ⟨v, hv, he⟩ := hf.halve hd
  have hl := local_halving hr hv he bits_sep
  have hh := local_halving hr hv he bits_sep.symm
  rw [he]
  exact T.mul_mem hv (T.mul_mem hl hh)

theorem uniform_to_binary {d : ℤ} (hd : 0 < d) : ∃ f ∈ T, TurnsBinary f d := by
  have : Nonempty (Digit d) := ⟨⟨0, le_rfl, hd⟩⟩
  obtain ⟨P, hp⟩ := Binary.build (Digit d)
  obtain ⟨f, hf⟩ := (uniform hd).table hp.part
  have hb : TurnsBinary f d := fun i => ⟨P i, hp.pw i, hf i⟩
  exact ⟨f, hb.mem hd, hb⟩

/-- Regroup the uniform d-fold refinement of an arbitrary partition: a top
    digit c modulo d, then a digit modulo the modulus of the cell containing c.
    Convert each of the two stages to binary using moves in T. -/
theorem binary_refine {I : Type} {P : I → Cell} (hp : Frame P)
    {d : ℤ} (hd : 0 < d) (hm : ∀ i, (P i).m ∣ d) :
    ∃ u ∈ T, ∀ (i : I) (j : Digit d), ∃ X, X.Dyadic ∧ Row u ((P i).nest (col d j)) X := by
  choose p hcover using fun c : Digit d => hp.cover (col d c).r
  choose f hf hbin using fun c => uniform_to_binary (P (p c)).pos
  obtain ⟨u, hu, hrow, _⟩ := patch T (fun c => (col d c).pts)
    (fun h h' => col_unique h h') (fun c => place (col d c) (f c))
    (fun c => place_mem _ (hf c)) (fun _ _ h => place_fix _ _ h)
  obtain ⟨v, hv, htop⟩ := uniform_to_binary hd
  refine ⟨v * u, T.mul_mem hv hu, ?_⟩
  intro i j
  let X := (P i).nest (col d j)
  obtain ⟨c, l, hcl⟩ := factor (X := X) hd (mul_comm (P i).m d)
  have hpc : p c = i := by
    have hs : (col d c).pts ⊆ (P (p c)).pts :=
      sub_of_meet (hm _) (hcover c) (col d c).rep_mem
    have hz : X.r ∈ (col d c).pts := by
      rw [hcl]
      exact (col d c).nest_sub _ (rep_mem _)
    exact hp.uniq (hs hz) ((P i).nest_sub _ X.rep_mem)
  subst i
  obtain ⟨A, ha, hA⟩ := hbin c l
  obtain ⟨B, hb, hB⟩ := htop c
  refine ⟨B.nest A, hb.nest ha, ?_⟩
  change Row (v * u) X _
  rw [hcl]
  apply (hB.nest A).mul
  intro k
  rw [hrow c _ ((col d c).nest_sub _ (run_mem _ k))]
  exact hA.place _ k

/-- Use a common refinement on both sides of the table. -/
theorem Regular.mem {g : Equiv.Perm ℤ} (hg : Regular g) : g ∈ T := by
  obtain ⟨e, he, h⟩ := hg
  choose P hp using h
  obtain ⟨m, hm, hdiv⟩ := multiple P
  have hd := mul_pos hm he
  obtain ⟨u, hu, hur⟩ := binary_refine (uniform he) hd (fun _ => dvd_mul_left _ _)
  obtain ⟨w, hw, hwr⟩ := binary_refine ((uniform he).image hp) hd
    (fun i => dvd_mul_of_dvd_left (hdiv i) _)
  have hg' : ∀ p : Digit e × Digit (m * e), ∃ Y, Y.Dyadic ∧
      Row (w * g) ((col e p.1).nest (col (m * e) p.2)) Y := by
    rintro ⟨i, j⟩
    obtain ⟨Y, hy, hr⟩ := hwr i j
    exact ⟨Y, hy, hr.mul ((hp i).nest _)⟩
  obtain ⟨t, ht, hmul⟩ := binary_difference ((uniform he).nested (uniform hd))
    (f := u) (g := w * g) (fun p => hur p.1 p.2) hg'
  rw [← inv_mul_cancel_left w g, hmul]
  exact T.mul_mem (T.inv_mem hw) (T.mul_mem ht hu)

end Kourovka1759
