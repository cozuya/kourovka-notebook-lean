module
public import Raw

@[expose] public section
namespace Kourovka1256.Raw

variable {r : ℕ}
abbrev FinW (r : ℕ) := List (Fin r × Bool)
abbrev FR (L : List (FinW r)) := FreeGroup.mk '' {w | w ∈ L}
abbrev FG (L : List (FinW r)) := PresentedGroup (FR L)

def wide (w : FinW r) : W := w.map fun x => (x.1.val,x.2)

def rawCode (L : List (FinW r)) : P := (r,L.map wide)

def narrow (L : List (FinW r)) (i : ℕ) : FG L :=
  if hi : i < r then PresentedGroup.of ⟨i,hi⟩ else 1

theorem narrow_lift (L : List (FinW r)) (w : FinW r) :
    FreeGroup.lift (narrow L) (FreeGroup.mk (wide w)) =
      PresentedGroup.mk (FR L) (FreeGroup.mk w) := by
  have h : (FreeGroup.lift (narrow L)).comp (FreeGroup.map (Fin.val : Fin r → ℕ)) =
      PresentedGroup.mk (FR L) := by
    apply FreeGroup.ext_hom
    intro x
    simp only [MonoidHom.comp_apply, FreeGroup.map.of,FreeGroup.lift_apply_of,
      narrow,dite_eq_left x.isLt]
    rfl
  rw [← h, MonoidHom.comp_apply, FreeGroup.map.mk]; rfl

theorem raw_iso (L : List (FinW r)) : Nonempty (G (rawCode L) ≃* FG L) := by
  let p := rawCode L
  have h : ∀ x ∈ rels p, FreeGroup.lift (narrow L) x = 1 := by
    rintro _ ⟨w,hw,rfl⟩
    rcases (rel_iff _ _).mp hw with hw | ⟨i,hi,rfl⟩
    · obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
      rw [narrow_lift]
      exact PresentedGroup.one_of_mem ⟨w,hm,rfl⟩
    · change FreeGroup.lift (narrow L) (FreeGroup.of i) = 1
      rw [FreeGroup.lift_apply_of]
      change r ≤ i at hi
      simp [narrow,not_lt.mpr hi]
  let f := PresentedGroup.toGroup h
  have h' : (FR L).MapsTo (FreeGroup.map (Fin.val : Fin r → ℕ)) (rels p) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨wide w,.inl (List.mem_map.mpr ⟨_,hw,rfl⟩),rfl⟩
  let g : FG L →* G p := PresentedGroup.map _ h'
  have hf (i : ℕ) : f (gen p i) = narrow L i := PresentedGroup.toGroup.of h
  have hg (x : Fin r) : g (PresentedGroup.of x) = gen p x.val := rfl
  refine ⟨MonoidHom.toMulEquiv f g (PresentedGroup.ext ?_) (PresentedGroup.ext ?_)⟩
  · intro i
    change g (f (gen p i)) = gen p i
    by_cases hi : i < r
    · rw [hf,narrow,dite_eq_left hi,hg]
    · rw [gen_out (p := p) (le_of_not_gt hi), map_one,map_one]
  · intro x
    change f (g (PresentedGroup.of x)) = PresentedGroup.of x
    rw [hg,hf,narrow,dite_eq_left x.isLt]

open FreeGroup in
def clean (w : FinW r) : FinW r := reduceCyclically (reduce w)

open FreeGroup in
theorem clean_spec (w : FinW r) : IsCyclicallyReduced (clean w) ∧
    (clean w).length ≤ w.length ∧ IsConj (mk (clean w)) (mk w) := by
  refine ⟨reduceCyclically.isCyclicallyReduced (IsReduced.of_reduce_eq reduce.idem),?_,?_⟩
  · have he := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically (reduce w))
    simp only [List.length_append] at he
    have hh := (reduce.red (L := w)).length_le
    unfold clean
    omega
  · apply isConj_iff.mpr
    refine ⟨mk (reduceCyclically.conjugator (reduce w)),?_⟩
    rw [inv_mk,mul_mk,mul_mk,clean,reduceCyclically.conj_conjugator_reduceCyclically,reduce.self]

theorem clean_iso (L : List (FinW r)) : Nonempty (FG L ≃* FG (L.map clean)) := by
  have h : Subgroup.normalClosure (FR L) = Subgroup.normalClosure (FR (L.map clean)) := by
    apply le_antisymm <;> apply Subgroup.normalClosure_le_normal
    · rintro _ ⟨w,hw,rfl⟩
      exact Subgroup.conjugatesOfSet_subset_normalClosure <| Group.mem_conjugatesOfSet_iff.mpr
        ⟨_,⟨clean w,List.mem_map.mpr ⟨w,hw,rfl⟩,rfl⟩,(clean_spec w).2.2⟩
    · rintro _ ⟨v,hv,rfl⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact Subgroup.conjugatesOfSet_subset_normalClosure <| Group.mem_conjugatesOfSet_iff.mpr
        ⟨_,⟨w,hw,rfl⟩,(clean_spec w).2.2.symm⟩
  exact ⟨QuotientGroup.congr _ _ (MulEquiv.refl _) (by simpa using h)⟩

theorem cost_finset (L : List (FinW r)) :
    ∑ w ∈ L.toFinset, w.length ≤ (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : u ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem h]; omega
    · rw [Finset.sum_insert (by assumption)]; omega

theorem as_finset (L : List (FinW r)) :
    Nonempty (FG L ≃* PresentedGroup (FreeGroup.mk '' (L.toFinset : Set (FinW r)))) := by
  have h : (L.toFinset : Set (FinW r)) = {w | w ∈ L} := by ext; simp
  rw [h]; exact ⟨MulEquiv.refl _⟩

theorem realizes (L : List (FinW r)) :
    ∃ S : Finset (FinW r), (∑ w ∈ S, w.length) ≤ (L.map List.length).sum ∧
      (∀ w ∈ S, FreeGroup.IsCyclicallyReduced w) ∧
      Nonempty (G (rawCode L) ≃* PresentedGroup (FreeGroup.mk '' (S : Set (FinW r)))) := by
  refine ⟨(L.map clean).toFinset, (cost_finset _).trans ?_,?_,?_⟩
  · rw [List.map_map]
    exact List.sum_le_sum fun w _ => (clean_spec w).2.1
  · intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (clean_spec w).1
  · obtain ⟨a⟩ := raw_iso L
    obtain ⟨b⟩ := clean_iso L
    obtain ⟨c⟩ := as_finset (L.map clean)
    exact ⟨(a.trans b).trans c⟩

end Kourovka1256.Raw
