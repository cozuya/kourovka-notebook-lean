module
public import Rows

@[expose] public section

namespace Kourovka1759
open Cell

/-- The generating moves, expressed in terms of rows. -/
structure Switch (t : Equiv.Perm ℤ) (A B : Cell) : Prop where
  sep : Disjoint A.pts B.pts
  fwd : Row t A B
  rev : Row t B A
  fixed : ∀ z, z ∉ A.pts → z ∉ B.pts → t z = z

def T : Subgroup (Equiv.Perm ℤ) := Subgroup.closure {t | ∃ A B, Switch t A B}

variable {A B C D : Cell} {g t : Equiv.Perm ℤ}

theorem Switch.mem (ht : Switch t A B) : t ∈ T :=
  Subgroup.subset_closure (show t ∈ {s | ∃ X Y, Switch s X Y} from ⟨A, B, ht⟩)

theorem switch_exists (hd : Disjoint A.pts B.pts) : ∃ t, Switch t A B := by
  classical
  let f := fun z : ℤ => if ha : z ∈ A.pts then B.run (Classical.choose ha)
    else if hb : z ∈ B.pts then A.run (Classical.choose hb) else z
  have left : ∀ k, f (A.run k) = B.run k := by
    intro k
    dsimp only [f]
    rw [dite_eq_left (A.run_mem k), A.inj (Classical.choose_spec (A.run_mem k))]
  have right : ∀ k, f (B.run k) = A.run k := by
    intro k
    dsimp only [f]
    rw [dite_eq_right (Set.disjoint_left.mp hd.symm (B.run_mem k)), dite_eq_left (B.run_mem k),
        B.inj (Classical.choose_spec (B.run_mem k))]
  have fix : ∀ z, z ∉ A.pts → z ∉ B.pts → f z = z := by
    intro z ha hb
    simp [f, ha, hb]
  have hh : Function.Involutive f := by
    intro z
    by_cases ha : z ∈ A.pts
    · obtain ⟨k, rfl⟩ := ha
      rw [left, right]
    by_cases hb : z ∈ B.pts
    · obtain ⟨k, rfl⟩ := hb
      rw [right, left]
    rw [fix z ha hb, fix z ha hb]
  exact ⟨hh.toPerm f, hd, left, right, fix⟩

theorem Switch.regular (ht : Switch t A B) : Regular t := by
  refine ⟨A.m * B.m, mul_pos A.pos B.pos, fun i => ?_⟩
  let X := col (A.m * B.m) i
  change ∃ Y, Row t X Y
  by_cases ha : Disjoint X.pts A.pts
  · by_cases hb : Disjoint X.pts B.pts
    · exact ⟨X, fun k => ht.fixed _ (Set.disjoint_left.mp ha (X.run_mem k))
        (Set.disjoint_left.mp hb (X.run_mem k))⟩
    obtain ⟨z, hx, hz⟩ := Set.not_disjoint_iff.mp hb
    obtain ⟨j, he⟩ := refine_of_meet (show X.m = B.m * A.m from mul_comm A.m B.m) hz hx
    rw [he]
    exact ⟨_, ht.rev.nest _⟩
  obtain ⟨z, hx, hz⟩ := Set.not_disjoint_iff.mp ha
  obtain ⟨j, he⟩ := refine_of_meet (show X.m = A.m * B.m from rfl) hz hx
  rw [he]
  exact ⟨_, ht.fwd.nest _⟩

theorem regular_of_mem (ht : t ∈ T) : Regular t := by
  refine Subgroup.closure_induction (p := fun f _ => Regular f) ?_ Regular.one
    (fun _ _ _ _ => Regular.mul) (fun _ _ => Regular.inv) ht
  rintro f ⟨X, Y, hf⟩
  exact hf.regular

/-- Localization, using the coordinate as an embedding. -/
noncomputable def place (C : Cell) : Equiv.Perm ℤ →* Equiv.Perm ℤ :=
  Equiv.Perm.viaEmbeddingHom ⟨C.run, C.inj⟩

theorem place_run (C : Cell) (g : Equiv.Perm ℤ) (k : ℤ) :
    place C g (C.run k) = C.run (g k) :=
  Equiv.Perm.viaEmbedding_apply g ⟨C.run, C.inj⟩ k

theorem place_fix (C : Cell) (g : Equiv.Perm ℤ) {z : ℤ} (h : z ∉ C.pts) :
    place C g z = z := Equiv.Perm.viaEmbedding_apply_of_notMem g ⟨C.run, C.inj⟩ z h

theorem Row.place (h : Row g A B) (C : Cell) : Row (Kourovka1759.place C g) (C.nest A) (C.nest B) := by
  intro k
  rw [nest_run, nest_run, place_run, h]

theorem Switch.place (ht : Switch t A B) (C : Cell) :
    Switch (Kourovka1759.place C t) (C.nest A) (C.nest B) := by
  refine ⟨C.nest_sep ht.sep, ht.fwd.place C, ht.rev.place C, ?_⟩
  intro z ha hb
  by_cases hc : z ∈ C.pts
  · obtain ⟨k, rfl⟩ := hc
    rw [place_run, ht.fixed _ (fun h => ha (C.nest_mem h)) (fun h => hb (C.nest_mem h))]
  exact place_fix _ _ hc

theorem place_mem (C : Cell) (ht : t ∈ T) : place C t ∈ T := by
  have hh : T ≤ T.comap (place C) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro f ⟨X, Y, hf⟩
    exact (hf.place C).mem
  exact hh ht

theorem place_regular (C : Cell) (hg : Regular g) : Regular (place C g) := by
  obtain ⟨d, hd, hg⟩ := hg
  refine ⟨C.m * d, mul_pos C.pos hd, fun i => ?_⟩
  let X := col (C.m * d) i
  change ∃ Y, Row (place C g) X Y
  by_cases hx : Disjoint X.pts C.pts
  · exact ⟨X, fun k => place_fix _ _ (Set.disjoint_left.mp hx (X.run_mem k))⟩
  obtain ⟨z, hx, hz⟩ := Set.not_disjoint_iff.mp hx
  obtain ⟨j, he⟩ := refine_of_meet (show X.m = C.m * d from rfl) hz hx
  obtain ⟨Y, hy⟩ := hg j
  rw [he]
  exact ⟨_, hy.place C⟩

theorem place_nest (C A : Cell) (g : Equiv.Perm ℤ) :
    place C (place A g) = place (C.nest A) g := by
  apply Equiv.Perm.ext
  intro z
  by_cases ha : z ∈ (C.nest A).pts
  · obtain ⟨k, rfl⟩ := ha
    rw [place_run (C.nest A), nest_run, nest_run, place_run, place_run]
  rw [place_fix _ _ ha]
  by_cases hc : z ∈ C.pts
  · obtain ⟨k, rfl⟩ := hc
    rw [place_run, place_fix _ _ (show k ∉ A.pts from fun h => ha (C.nest_mem h))]
  exact place_fix _ _ hc

theorem Row.outside (h : Row g A B) {z : ℤ} (hz : z ∉ B.pts) : g⁻¹ z ∉ A.pts := by
  intro ha
  apply hz
  have hh := h.maps ha
  rwa [show g (g⁻¹ z) = z from g.apply_symm_apply _] at hh

theorem conj_place (h : Row t C D) (g : Equiv.Perm ℤ) :
    t * place C g * t⁻¹ = place D g := by
  apply Equiv.Perm.ext
  intro z
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hd : z ∈ D.pts
  · obtain ⟨k, rfl⟩ := hd
    rw [h.inv k, place_run, h, place_run]
  rw [place_fix _ _ (h.outside hd), place_fix _ _ hd]
  exact t.apply_symm_apply _

theorem Switch.conj (ht : Switch t A B) (ha : Row g A C) (hb : Row g B D) :
    Switch (g * t * g⁻¹) C D := by
  refine ⟨ha.sep hb ht.sep, (hb.mul ht.fwd).mul ha.inv, (ha.mul ht.rev).mul hb.inv, ?_⟩
  intro z hc hd
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht.fixed _ (ha.outside hc) (hb.outside hd)]
  exact g.apply_symm_apply _

/-- Combine moves with pairwise disjoint regions of action. -/
theorem patch {I : Type} [Fintype I] (H : Subgroup (Equiv.Perm ℤ)) (S : I → Set ℤ)
    (hs : ∀ {i j z}, z ∈ S i → z ∈ S j → i = j) (f : I → Equiv.Perm ℤ)
    (hm : ∀ i, f i ∈ H) (hf : ∀ i z, z ∉ S i → f i z = z) :
    ∃ u ∈ H, (∀ i z, z ∈ S i → u z = f i z) ∧
      ∀ z, (∀ i, z ∉ S i) → u z = z := by
  classical
  have step (s : Finset I) : ∃ u ∈ H, (∀ i ∈ s, ∀ z, z ∈ S i → u z = f i z) ∧
      ∀ z, (∀ i ∈ s, z ∉ S i) → u z = z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, H.one_mem, by simp, fun _ _ => rfl⟩
    | @insert a s ha ih =>
      obtain ⟨u, hu, h1, h2⟩ := ih
      refine ⟨u * f a, H.mul_mem hu (hm a), ?_, ?_⟩
      · intro i hi z hz
        rw [Equiv.Perm.mul_apply]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · have hmem : f i z ∈ S i := by
            by_contra hn
            have he := (f i).injective (hf i _ hn)
            exact hn (he.symm ▸ hz)
          apply h2
          intro j hj hjz
          exact ha (hs hjz hmem ▸ hj)
        · have hn : z ∉ S a := fun h => ha (hs hz h ▸ hi)
          rw [hf _ _ hn, h1 _ hi _ hz]
      · intro z hz
        rw [Equiv.Perm.mul_apply, hf _ _ (hz a (Finset.mem_insert_self _ _))]
        exact h2 _ fun i hi => hz i (Finset.mem_insert_of_mem hi)
  obtain ⟨u, hu, h1, h2⟩ := step Finset.univ
  exact ⟨u, hu, fun i => h1 i (Finset.mem_univ _), fun z hz => h2 z fun i _ => hz i⟩

/-- Splitting both sides of a switch by the same uniform partition. -/
theorem Switch.split_mem (ht : Switch t A B) (H : Subgroup (Equiv.Perm ℤ))
    {d : ℤ} (hd : 0 < d) (hh : ∀ (i : Digit d) u,
      Switch u (A.nest (col d i)) (B.nest (col d i)) → u ∈ H) : t ∈ H := by
  let X := fun i => A.nest (col d i)
  let Y := fun i => B.nest (col d i)
  let S := fun i => (X i).pts ∪ (Y i).pts
  have sepXY (i j : Digit d) : Disjoint (X i).pts (Y j).pts :=
    ht.sep.mono (A.nest_sub _) (B.nest_sub _)
  have hs : ∀ {i j z}, z ∈ S i → z ∈ S j → i = j := by
    rintro i j z (hi | hi) (hj | hj)
    · by_contra hn
      exact Set.disjoint_left.mp (A.nest_sep ((uniform hd).sep hn)) hi hj
    · exact (Set.disjoint_left.mp (sepXY i j) hi hj).elim
    · exact (Set.disjoint_left.mp (sepXY j i) hj hi).elim
    · by_contra hn
      exact Set.disjoint_left.mp (B.nest_sep ((uniform hd).sep hn)) hi hj
  choose f hf using fun i => switch_exists (sepXY i i)
  obtain ⟨u, hu, h1, h2⟩ := patch H S hs f (fun i => hh i _ (hf i))
    (fun i z hz => (hf i).fixed z (fun hx => hz (Or.inl hx)) (fun hy => hz (Or.inr hy)))
  have he : u = t := by
    apply Equiv.Perm.ext
    intro z
    by_cases ha : z ∈ A.pts
    · obtain ⟨k, rfl⟩ := ha
      obtain ⟨i, l, rfl⟩ := col_cover hd k
      rw [← nest_run]
      exact (h1 i _ (Or.inl ((X i).run_mem l))).trans
        (((hf i).fwd l).trans ((ht.fwd.nest (col d i) l).symm))
    by_cases hb : z ∈ B.pts
    · obtain ⟨k, rfl⟩ := hb
      obtain ⟨i, l, rfl⟩ := col_cover hd k
      rw [← nest_run]
      exact (h1 i _ (Or.inr ((Y i).run_mem l))).trans
        (((hf i).rev l).trans ((ht.rev.nest (col d i) l).symm))
    rw [ht.fixed z ha hb]
    apply h2
    rintro i (hx | hy)
    · exact ha (A.nest_sub _ hx)
    · exact hb (B.nest_sub _ hy)
  exact he ▸ hu

/-- The conjugation direction of normality needed for halving. -/
theorem conj_mem (hg : Regular g) (ht : t ∈ T) : g * t * g⁻¹ ∈ T := by
  let H := T.comap (MulAut.conj g).toMonoidHom
  have hle : T ≤ H := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro u ⟨X, Y, hu⟩
    obtain ⟨d, hd, hg⟩ := hg
    apply hu.split_mem H hd
    intro i v hv
    obtain ⟨_, hx⟩ := Regular.finer hd hg (X := X.nest (col d i)) (dvd_mul_left _ _)
    obtain ⟨_, hy⟩ := Regular.finer hd hg (X := Y.nest (col d i)) (dvd_mul_left _ _)
    exact (hv.conj hx hy).mem
  exact hle ht

end Kourovka1759
