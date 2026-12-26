module
public import Kourovka.Switch

@[expose] public section
namespace K559.Atlas.Sites
universe v
open Equiv Frame Blocks
variable {H K X : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}
variable {F : Frame A B g K} {p q n d : ℕ} {I : Type} {C : Atlas F p q X I (n+1)}
variable (Z : C.Sites) (π : F.Priority I d)

/-- At a port of the current priority, use the chosen identification of its block.
At a higher priority port just transport the choice data. -/
noncomputable def rewA : Perm (X × Z.E) where
  toFun z := if π.rank (C.L z.1) = n then (z.2.1.f z.1,z.2) else (z.1,Z.turn π (C.L z.1) z.2)
  invFun z := if π.rank (C.L z.1) = n then (z.2.1.f.symm z.1,z.2) else (z.1,Z.turn π (C.L z.1) z.2)
  left_inv := by
    rintro ⟨x,e⟩
    by_cases h : π.rank (C.L x) = n
    · have a := ((Z.ru _ _).mp (e.1.stays x)).near.rank π (by unfold size; omega)
      simp [h,a.symm]
    · simp [h,Z.twice]
  right_inv := by
    rintro ⟨x,e⟩
    by_cases h : π.rank (C.L x) = n
    · have a := ((Z.ru _ _).mp (e.1.back x)).near.rank π (by unfold size; omega)
      simp [h,a.symm]
    · simp [h,Z.twice]

noncomputable def rewB : Perm (X × Z.E) where
  toFun z := if π.rank (C.b z.1) = n then (z.2.2.f z.1,z.2) else (z.1,Z.turn π (C.b z.1) z.2)
  invFun z := if π.rank (C.b z.1) = n then (z.2.2.f.symm z.1,z.2) else (z.1,Z.turn π (C.b z.1) z.2)
  left_inv := by
    rintro ⟨x,e⟩
    by_cases h : π.rank (C.b x) = n
    · have a := ((Z.rv _ _).mp (e.2.stays x)).near.rank π (by unfold size; omega)
      simp [h,a.symm]
    · simp [h,Z.twice]
  right_inv := by
    rintro ⟨x,e⟩
    by_cases h : π.rank (C.b x) = n
    · have a := ((Z.rv _ _).mp (e.2.back x)).near.rank π (by unfold size; omega)
      simp [h,a.symm]
    · simp [h,Z.twice]

theorem Ulow {x} (h : π.rank (C.L x) = n) (e : Z.E) :
    Z.rewA π (x,e) = (e.1.f x,e) := by simp [rewA,h]
theorem Vlow {x} (h : π.rank (C.b x) = n) (e : Z.E) :
    Z.rewB π (x,e) = (e.2.f x,e) := by simp [rewB,h]
theorem Uhigh {x} (h : n < π.rank (C.L x)) (e : Z.E) :
    Z.rewA π (x,e) = (x,Z.turn π (C.L x) e) := by simp [rewA,h.ne']
theorem Uhigh' {x} (h : n < π.rank (C.L x)) (e : Z.E) :
    (Z.rewA π).symm (x,e) = (x,Z.turn π (C.L x) e) := by simp [rewA,h.ne']
theorem Vhigh {x} (h : n < π.rank (C.b x)) (e : Z.E) :
    Z.rewB π (x,e) = (x,Z.turn π (C.b x) e) := by simp [rewB,h.ne']
theorem Vhigh' {x} (h : n < π.rank (C.b x)) (e : Z.E) :
    (Z.rewB π).symm (x,e) = (x,Z.turn π (C.b x) e) := by simp [rewB,h.ne']

theorem U_close (z : X × Z.E) : F.Same (size n+5) (C.L (Z.rewA π z).1) (C.L z.1) := by
  obtain ⟨x,e⟩ := z
  by_cases h : π.rank (C.L x) = n
  · rw [Z.Ulow π h]; exact ((Z.ru _ _).mp (e.1.stays x)).same.symm.cut (by unfold size; omega)
  · simp [rewA,h]; exact .refl ..

theorem V_close (z : X × Z.E) : F.Same (size n+5) (C.L (Z.rewB π z).1) (C.L z.1) := by
  obtain ⟨x,e⟩ := z
  by_cases h : π.rank (C.b x) = n
  · rw [Z.Vlow π h]
    simpa [b] using ((Z.rv _ _).mp (e.2.stays x)).same.symm.shift .t
  · simp [rewB,h]; exact .refl ..

theorem U_map (u : H) (hu : u ∈ A) :
    carry (Z.rewA π).symm (up (C.h u)) = up (C.h u) := by
  apply Equiv.ext
  rintro ⟨x,e⟩
  change (Z.rewA π).symm (up (C.h u) (Z.rewA π (x,e))) = (C.h u x,e)
  apply (Z.rewA π).symm_apply_eq.mpr
  have h : F.Near (size n+10) (C.L (C.h u x)) (C.L x) :=
    Same.near ((C.ah _ _).cut (by unfold size; omega)) (F.wA _ (A.inv_mem hu))
  have he := Z.equal π ((C.clearA _).cut (by unfold size; omega)) ((C.clearA _).cut (by unfold size; omega)) h
  have hr := h.rank π (by unfold size; omega)
  have hm : C.h u ∈ Z.U.D := by rw [Z.du]; exact Subgroup.mem_map.mpr ⟨_,hu,rfl⟩
  simp only [rewA,coe_fn_mk,hr,he]
  split
  · exact Prod.ext (e.1.moves _ hm x).symm rfl
  · rfl

theorem V_map (u : H) (hu : u ∈ B) :
    carry (Z.rewB π) (up (C.h u)) = up (C.h u) := by
  apply Equiv.ext
  intro z
  obtain ⟨⟨x,e⟩,rfl⟩ := (Z.rewB π).surjective z
  change Z.rewB π (up (C.h u) ((Z.rewB π).symm (Z.rewB π (x,e)))) = _
  rw [symm_apply_apply]
  have h : F.Near (size n+10) (C.b (C.h u x)) (C.b x) := by
    refine ⟨_,F.wB _ (B.inv_mem hu),?_⟩
    simpa [b,mul_assoc] using (((C.ah u x).cut
      (by unfold size; omega : size n+12 ≤ size (n+1))).shift .i).block
  have he := Z.equal π ((C.clearB _).cut (by unfold size; omega)) ((C.clearB _).cut (by unfold size; omega)) h
  have hr := h.rank π (by unfold size; omega)
  have hm : C.h u ∈ Z.V.D := by rw [Z.dv]; exact Subgroup.mem_map.mpr ⟨_,hu,rfl⟩
  change Z.rewB π (C.h u x,e) = up (C.h u) (Z.rewB π (x,e))
  simp only [rewB,coe_fn_mk,hr,he]
  split
  · exact Prod.ext (e.2.moves _ hm x) rfl
  · rfl

end K559.Atlas.Sites
