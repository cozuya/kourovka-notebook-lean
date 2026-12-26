module
public import Mathlib.Data.Fintype.Order
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section

namespace K559

universe u v

/-- Data at the end of a finite round. -/
structure Stage (p q : ℕ) where
  G : Type v
  [grp : Group G]
  [fin : Finite G]
  A : Subgroup G
  B : Subgroup G
  ha : IsPGroup p A
  hb : IsPGroup q B

variable {p q : ℕ}
instance (X : Stage.{v} p q) : Group X.G := X.grp
instance (X : Stage.{v} p q) : Finite X.G := X.fin

namespace Stage

variable (X Y : Stage.{v} p q)

def covered (g : X.G) : Prop := ∃ a ∈ X.A, ∃ b ∈ X.B, a * b = g

structure Arrow where
  f : X.G →* Y.G
  hf : Function.Injective f
  left : ∀ x ∈ X.A, f x ∈ Y.A
  right : ∀ x ∈ X.B, f x ∈ Y.B

variable {X Y} {Z : Stage.{v} p q}

def Arrow.thenDo (e : Arrow X Y) (d : Arrow Y Z) : Arrow X Z :=
  ⟨d.f.comp e.f, d.hf.comp e.hf, fun x h => d.left _ (e.left x h),
    fun x h => d.right _ (e.right x h)⟩

theorem Arrow.keep (e : Arrow X Y) {x : X.G} (h : X.covered x) : Y.covered (e.f x) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨_, e.left a ha, _, e.right b hb, (map_mul _ _ _).symm⟩

/-- The single-element extension property. -/
def Extension (p q : ℕ) : Prop := ∀ (S : Stage.{v} p q) (g : S.G),
  ∃ (T : Stage.{v} p q) (e : Arrow S T), T.covered (e.f g)

theorem process (h : Extension.{v} p q) (X : Stage.{v} p q) (s : Set X.G) (hs : s.Finite) :
    ∃ (Y : Stage.{v} p q) (e : Arrow X Y), ∀ g ∈ s, Y.covered (e.f g) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨X, ⟨MonoidHom.id _, Function.injective_id, fun _ h => h, fun _ h => h⟩,
      fun g hg => False.elim hg⟩
  | @insert x s _ _ ih =>
    obtain ⟨Y, e, he⟩ := ih
    obtain ⟨Z, d, hd⟩ := h Y (e.f x)
    refine ⟨Z, e.thenDo d, ?_⟩
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact hd
    · exact d.keep (he _ hg)

section Sequence

variable (S : ℕ → Stage.{v} p q) (e : ∀ i, Arrow (S i) (S (i+1)))

def along (i j : ℕ) (h : i ≤ j) : (S i).G →* (S j).G :=
  Nat.leRecOn (C := fun k => (S i).G →* (S k).G) h
    (fun {k} f => (e k).f.comp f) (MonoidHom.id _)

theorem along_refl (i : ℕ) : along S e i i le_rfl = MonoidHom.id _ := Nat.leRecOn_self _

theorem along_next (i j : ℕ) (h : i ≤ j) :
    along S e i (j+1) (Nat.le_succ_of_le h) = (e j).f.comp (along S e i j h) :=
  Nat.leRecOn_succ h _

theorem along_inj (i j : ℕ) (h : i ≤ j) : Function.Injective (along S e i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [along_refl]; exact Function.injective_id
  | succ j h ih => rw [along_next _ _ _ _ h]; exact (e j).hf.comp ih

instance : DirectedSystem (fun i => (S i).G) (fun i j h => along S e i j h) where
  map_self := by intro i x; rw [along_refl]; rfl
  map_map := by
    intro k j i h t x
    induction k, t using Nat.le_induction with
    | base => rw [along_refl]; rfl
    | succ k t ih =>
      rw [along_next _ _ _ _ t, along_next _ _ _ _ (h.trans t),
        MonoidHom.comp_apply, MonoidHom.comp_apply, ih]

abbrev UnionGroup := DirectLimit (fun i => (S i).G) (along S e)

def incl (i : ℕ) : (S i).G →* UnionGroup S e where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def (f := along S e) (G := fun j => (S j).G) i x y).symm

theorem incl_injective (i : ℕ) : Function.Injective (incl S e i) := by
  intro x y h
  change (⟦⟨i, x⟩⟧ : UnionGroup S e) = ⟦⟨i, y⟩⟧ at h
  obtain ⟨j, t, _, hxy⟩ := Quotient.exact h
  exact along_inj S e i j t hxy

theorem incl_next (i : ℕ) (x : (S i).G) : incl S e (i+1) ((e i).f x) = incl S e i x := by
  have h : (e i).f x = along S e i (i+1) (Nat.le_succ i) x := by
    rw [along_next _ _ _ _ le_rfl, along_refl]; rfl
  rw [h]
  exact DirectLimit.mk_apply (f := along S e) i (i+1) x (Nat.le_succ i)

theorem family_mono (D : ∀ i, Subgroup (S i).G)
    (h : ∀ i x, x ∈ D i → (e i).f x ∈ D (i+1)) :
    Monotone (fun i => (D i).map (incl S e i)) := by
  apply monotone_nat_of_le_succ
  intro i g hg
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
  exact Subgroup.mem_map.mpr ⟨_, h i x hx, incl_next S e i x⟩

theorem family_prime (D : ∀ i, Subgroup (S i).G) (r : ℕ)
    (h : ∀ i x, x ∈ D i → (e i).f x ∈ D (i+1)) (hD : ∀ i, IsPGroup r (D i)) :
    IsPGroup r (⨆ i, (D i).map (incl S e i) : Subgroup (UnionGroup S e)) := by
  rintro ⟨g, hg⟩
  obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed (family_mono S e D h).directed_le).mp hg
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hi
  obtain ⟨k, hk⟩ := hD i ⟨x, hx⟩
  refine ⟨k, Subtype.ext ?_⟩
  change incl S e i x ^ r ^ k = 1
  have hpow : x ^ r ^ k = 1 := congrArg Subtype.val hk
  rw [← map_pow, hpow, map_one]

theorem locally_finite (s : Set (UnionGroup S e)) (hs : s.Finite) :
    ∃ K : Subgroup (UnionGroup S e), Finite K ∧ s ⊆ (K : Set (UnionGroup S e)) := by
  have all : ∀ x : UnionGroup S e, ∃ i, x ∈ (incl S e i).range := by
    intro x
    obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
    exact ⟨i, MonoidHom.mem_range.mpr ⟨y, rfl⟩⟩
  choose n hn using all
  obtain ⟨m, hm⟩ := (hs.image n).exists_le
  refine ⟨(incl S e m).range, ?_, ?_⟩
  · exact (Set.finite_range (incl S e m)).to_subtype
  · intro x hx
    have h := hm _ (Set.mem_image_of_mem n hx)
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp (hn x)
    exact MonoidHom.mem_range.mpr ⟨along S e (n x) m h y, (DirectLimit.mk_apply (F := fun i => (S i).G) (f := along S e) (n x) m y h).trans hy⟩

theorem factors (h : ∀ i g, (S (i+1)).covered ((e i).f g)) :
    ∃ A B : Subgroup (UnionGroup S e), IsPGroup p A ∧ IsPGroup q B ∧
      ∀ g, ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  refine ⟨_, _, family_prime S e (fun i => (S i).A) p (fun i => (e i).left) (fun i => (S i).ha),
    family_prime S e (fun i => (S i).B) q (fun i => (e i).right) (fun i => (S i).hb), ?_⟩
  intro g
  obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk _ g
  obtain ⟨a, ha, b, hb, hab⟩ := h i x
  refine ⟨incl S e (i+1) a, ?_, incl S e (i+1) b, ?_, ?_⟩
  · exact (le_iSup (fun j => (S j).A.map (incl S e j)) (i+1) :
      (S (i+1)).A.map (incl S e (i+1)) ≤ _) (Subgroup.mem_map.mpr ⟨_, ha, rfl⟩)
  · exact (le_iSup (fun j => (S j).B.map (incl S e j)) (i+1) :
      (S (i+1)).B.map (incl S e (i+1)) ≤ _) (Subgroup.mem_map.mpr ⟨_, hb, rfl⟩)
  · rw [← map_mul, hab, incl_next]; rfl

noncomputable abbrev limGroup : Group (UnionGroup S e) := inferInstance

theorem limCountable : Countable (UnionGroup S e) := by
  unfold UnionGroup DirectLimit
  infer_instance
end Sequence

theorem of_extension (h : Extension.{v} p q) (H₀ : Type u) [Group H₀] [Finite H₀] :
    ∃ (G : Type v) (_ : Group G),
      Countable G ∧
      (∀ s : Set G, s.Finite → ∃ K : Subgroup G, Finite K ∧ s ⊆ (K : Set G)) ∧
      (∃ f : H₀ →* G, Function.Injective f) ∧
      ∃ A B : Subgroup G, IsPGroup p A ∧ IsPGroup q B ∧
        ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  let := Fintype.ofFinite H₀
  obtain ⟨V, finV, ⟨d⟩⟩ : ∃ V : Type v, Finite V ∧ Nonempty (V ≃ H₀) :=
    ⟨ULift.{v} (Fin (Fintype.card H₀)), inferInstance,
      ⟨Equiv.ulift.trans (Fintype.equivFin H₀).symm⟩⟩
  let : Group V := d.group
  let X : Stage.{v} p q := ⟨V, ⊥, ⊥, IsPGroup.of_bot, IsPGroup.of_bot⟩
  choose next f hf using fun Y : Stage.{v} p q => process h Y Set.univ Set.finite_univ
  let S : ℕ → Stage.{v} p q := Nat.rec (motive := fun _ => Stage.{v} p q) X (fun _ Y => next Y)
  let e : ∀ i, Arrow (S i) (S (i+1)) := fun i => f (S i)
  refine ⟨UnionGroup S e, limGroup S e, limCountable S e, locally_finite S e,
    ⟨(incl S e 0).comp d.mulEquiv.symm.toMonoidHom,
      (incl_injective S e 0).comp d.mulEquiv.symm.injective⟩,
    factors S e (fun i g => hf (S i) g (Set.mem_univ _))⟩

end Stage
end K559
