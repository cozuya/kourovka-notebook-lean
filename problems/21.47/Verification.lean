module

public import Kourovka2147

/-!
# Kourovka Notebook 21.47

The groups G and H are existential witnesses. G has a finite presentation,
H has at least two elements, and there is a group isomorphism G ≃* G × H.
-/

@[expose] public section

theorem kourovka_21_47_restatement :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Group.IsFinitelyPresented G ∧ Nontrivial H ∧ Nonempty (G ≃* G × H) :=
  Kourovka2147.answer

end
