module
public import Simulate
public import Compare

@[expose] public section
namespace Kourovka1256.Raw
open Primrec Classical

variable {A B : Type}

abbrev Text (A : Type) := List (A × Bool)

def transcribe (f : A → B) (w : Text A) : Text B := w.map fun x => (f x.1,x.2)

theorem trans_comp {C : Type} (f : A → B) (g : B → C) (w : Text A) :
    transcribe g (transcribe f w) = transcribe (g ∘ f) w := by simp [transcribe,Function.comp_def]

def Written (w : ℕ → FreeGroup A) := ∃ u : ℕ → Text A, (∀ x, FreeGroup.mk (u x) = w x) ∧
    ∀ f : A → ℕ, Primrec (fun x => transcribe f (u x))

theorem write_value (a : FreeGroup A) : Written (fun _ => a) :=
  ⟨fun _ => a.toWord,fun _ => FreeGroup.mk_toWord,fun _ => const _⟩

theorem Written.mul {w v : ℕ → FreeGroup A} (hw : Written w) (hv : Written v) :
    Written (fun n => w n * v n) := by
  obtain ⟨u,h,hu⟩ := hw
  obtain ⟨z,h',hz⟩ := hv
  refine ⟨fun n => u n ++ z n,fun n => ?_,fun f => ?_⟩
  · rw [← FreeGroup.mul_mk,h,h']
  · exact (list_append.comp (hu f) (hz f)).of_eq (fun _ => by simp [transcribe])

theorem Written.inv {w : ℕ → FreeGroup A} (hw : Written w) : Written (fun n => (w n)⁻¹) := by
  obtain ⟨u,h,hu⟩ := hw
  refine ⟨fun n => FreeGroup.invRev (u n),fun n => ?_,fun f => ?_⟩
  · rw [← FreeGroup.inv_mk,h]
  · exact (pr_inv.comp (hu f)).of_eq (fun _ => by simp [FreeGroup.invRev,transcribe,Function.comp_def])

theorem Written.map {w : ℕ → FreeGroup A} (hw : Written w) (f : A → B) :
    Written (fun n => FreeGroup.map f (w n)) := by
  obtain ⟨u,h,hu⟩ := hw
  refine ⟨fun n => transcribe f (u n),fun n => ?_,fun g => ?_⟩
  · dsimp only; rw [← h,FreeGroup.map.mk]; rfl
  · simp_rw [trans_comp]; exact hu _

theorem write_power (a : A) (p : ℕ) : Written (fun n => (FreeGroup.of a) ^ (p^n)) := by
  have hp : Primrec (fun n : ℕ => p^n) := by
    refine (nat_rec' (h := fun (_ : ℕ) (z : ℕ × ℕ) => z.2*p) Primrec.id (const 1)
      (Primrec₂.mk <| nat_mul.comp (snd.comp snd) (const _))).of_eq ?_
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,← ih]; rfl
  refine ⟨fun n => List.replicate (p^n) (a,true), fun n => ?_,fun f => ?_⟩
  · dsimp only; rw [← FreeGroup.toWord_of_pow,FreeGroup.mk_toWord]
  · have h : Primrec (fun n => List.replicate n (f a,true)) := by
      refine (nat_rec' (h := fun (_ : ℕ) (z : ℕ × W) => (f a,true)::z.2) Primrec.id (const [])
        (Primrec₂.mk <| list_cons.comp (const _) (snd.comp snd))).of_eq ?_
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,← ih]; rfl
    exact (h.comp hp).of_eq (fun n => by simp [transcribe])

def Coded (R : ℕ → Set (FreeGroup A)) :=
  ∃ L : ℕ → List (Text A), (∀ x, FreeGroup.mk '' {w | w ∈ L x} = R x) ∧
    ∀ f : A → ℕ, Primrec (fun x => (L x).map (transcribe f))

theorem code_fixed {R : Set (FreeGroup A)} (h : R.Finite) : Coded (fun _ => R) := by
  refine ⟨fun _ => h.toFinset.toList.map FreeGroup.toWord,fun _ => ?_,fun _ => const _⟩
  ext x
  simp [FreeGroup.mk_toWord]

theorem Coded.insert {R : ℕ → Set (FreeGroup A)} {w : ℕ → FreeGroup A}
    (h : Coded R) (hw : Written w) : Coded (fun n => insert (w n) (R n)) := by
  obtain ⟨L,hL,hl⟩ := h
  obtain ⟨u,he,hu⟩ := hw
  refine ⟨fun n => u n :: L n,fun n => ?_,fun f => list_cons.comp (hu f) (hl f)⟩
  dsimp only
  rw [show {v | v ∈ u n :: L n} = Insert.insert (u n) {v | v ∈ L n} by ext; simp,
    Set.image_insert_eq,hL,he]

theorem Coded.addLaws [Finite A] {R : Set (FreeGroup A)} {w : ℕ → FreeGroup A}
    (hr : R.Finite) (hw : Written w) : Coded (fun n => Center.addLaws R (w n)) := by
  let law (j : A) (n : ℕ) := w n * FreeGroup.of j * (FreeGroup.of j * w n)⁻¹
  have h (s : Finset A) : Coded (fun n => R ∪ (fun j => law j n) '' (s : Set A)) := by
    induction s using Finset.induction_on with
    | empty => simpa using code_fixed hr
    | @insert i s _ ih =>
      have h' : Written (law i) :=
        (hw.mul (write_value _)).mul (((write_value _).mul hw).inv)
      simpa only [Finset.coe_insert,Set.image_insert_eq,Set.union_insert] using ih.insert h'
  let _ := Fintype.ofFinite A
  simpa [Center.addLaws,law] using h Finset.univ

theorem Coded.to_raw [Fintype A] {R : ℕ → Set (FreeGroup A)} (hr : Coded R) :
    ∃ p : ℕ → P, Primrec p ∧ ∀ x,
      (∀ w ∈ (p x).2, ∀ z ∈ w, z.1 < (p x).1) ∧ Nonempty (G (p x) ≃* PresentedGroup (R x)) := by
  obtain ⟨L,hL,hl⟩ := hr
  let e := Fintype.equivFin A
  let U (x : ℕ) := (L x).map (transcribe e)
  refine ⟨fun x => rawCode (U x),?_,?_⟩
  · apply (Primrec.pair (const (Fintype.card A)) (hl (Fin.val ∘ e))).of_eq
    intro n
    simp [rawCode,U,wide,transcribe,Function.comp_def]
  · intro x
    constructor
    · intro w hw z hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨⟨i,b⟩,_,rfl⟩ := List.mem_map.mp hz
      exact i.isLt
    · have h : FreeGroup.freeGroupCongr e '' R x = FR (U x) := by
        rw [← hL, Set.image_image]
        ext y
        simp [FR,U,FreeGroup.freeGroupCongr_apply,FreeGroup.map.mk,transcribe]
      have he := PresentedGroup.equivPresentedGroup (R x) e
      rw [h] at he
      obtain ⟨a⟩ := raw_iso (U x)
      exact ⟨a.trans he.symm⟩

theorem coded_questions [Finite A] {g : ℕ → ℕ} (hg : ∀ x, g x ∈ ({0,1} : Set ℕ))
    {R S : ℕ → Set (FreeGroup A)} (hr : Coded R) (hs : Coded S)
    (h : ∀ x, g x = 1 ↔ Nonempty (PresentedGroup (R x) ≃* PresentedGroup (S x))) : Questions g := by
  let _ := Fintype.ofFinite A
  obtain ⟨p,hp,hp'⟩ := hr.to_raw
  obtain ⟨q,hq,hq'⟩ := hs.to_raw
  let b (x : ℕ) := cost (p x) + cost (q x) + (p x).2.length + (q x).2.length
  have hb : Primrec b := nat_add.comp (nat_add.comp (nat_add.comp
    (pr_cost.comp hp) (pr_cost.comp hq)) (list_length.comp (snd.comp hp)))
      (list_length.comp (snd.comp hq))
  refine ⟨b,p,q,hb,hp,hq,fun x => ?_⟩
  obtain ⟨h1,⟨e⟩⟩ := hp' x
  obtain ⟨h2,⟨e'⟩⟩ := hq' x
  refine ⟨(mem_batch _ _).mpr ⟨by unfold b; omega,by unfold b; omega,h1⟩,
    (mem_batch _ _).mpr ⟨by unfold b; omega,by unfold b; omega,h2⟩,hg x, (h x).trans ?_⟩
  constructor
  · rintro ⟨f⟩; exact ⟨(e.trans f).trans e'.symm⟩
  · rintro ⟨f⟩; exact ⟨(e.symm.trans f).trans e'⟩

open Machine

theorem questions {g : ℕ → ℕ} (hg : ∀ x, g x ∈ ({0,1} : Set ℕ))
    (he : ∀ x, g x = 1 ↔ hit x) : Questions g := by
  obtain ⟨a,ha⟩ := universal
  let w (x : ℕ) := query (a := a) FreeGroup.of (prime 0 ^ x)
  have hw : Written w := by
    have hpow := write_power (shiftKey a) (prime 0)
    have hpt := (hpow.mul (write_value (FreeGroup.of (site a [a])))).mul hpow.inv
    have htest := write_value (FreeGroup.of (testKey a))
    exact (htest.mul hpt).mul ((hpt.mul htest).inv)
  have hr : (Center.copies (system a)).Finite := by
    have hi : Center.copies (system a) = ⋃ i : Fin 3, Center.place i '' (system a) := by
      ext; simp [Center.copies]
    rw [hi]
    exact Set.finite_iUnion fun _ => (system_finite a).image _
  exact coded_questions hg (code_fixed hr) (Coded.addLaws hr (hw.map (Prod.mk (0:Fin 3))))
    (fun x => ((he x).trans (ha x).symm).trans (intrinsic a x).symm)

end Kourovka1256.Raw
