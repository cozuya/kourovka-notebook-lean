module
public import Walk
public import Transfer

/-
This substitutes a character extension argument for a homology injection.
Seed labels come from closing paths using a chosen section of pr. Keep them
on old edges over just one U-coordinate. On each link the loop character is
trivial, so these restricted labels come from a potential. Give each new
edge the potential difference between its ends. This closes every remaining
square, as there are no squares between new letters. The resulting characters
separate the translates required by transfer.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped Classical commutatorElement

structure Old where
  read : A → Q → Bit
  mul : ∀ x ∈ B, ∀ y ∈ B, ∀ q, read (x*y) q = read x q * read y (q * pr x)
  inv : ∀ x ∈ B, ∀ q, read x⁻¹ q = (read x (q * (pr x)⁻¹))⁻¹
  unit : ∀ q, read 1 q = 1

lemma potential (L : Old) (D : Subgroup A) (hle : D ≤ B)
    (h : ∀ x ∈ D, pr x = 1 → ∀ q, L.read x q = 1) :
    ∃ v : Q → Bit, ∀ q x, x ∈ D → v (q * pr x) = v q * L.read x q := by
  let P := D.map pr
  let o (q : Q) := (↑q : Q ⧸ P).out
  have ho (q : Q) : (↑(o q) : Q ⧸ P) = ↑q := Quotient.out_eq _
  have hs (q : Q) : ∃ x ∈ D, o q * pr x = q := by
    obtain ⟨x,hx,e⟩ := (show (o q)⁻¹*q ∈ P from QuotientGroup.eq.mp (ho q))
    exact ⟨x,hx,by rw [e,mul_inv_cancel_left]⟩
  choose b hb he using hs
  refine ⟨fun q => L.read (b q) (o q),?_⟩
  intro q x hx
  have hr : o (q * pr x) = o q := by
    have eq : (↑q : Q ⧸ P) = ↑(q*pr x) := QuotientGroup.eq.mpr (by
      rw [inv_mul_cancel_left]; exact ⟨x,hx,rfl⟩)
    exact congrArg Quotient.out eq.symm
  have hm := he (q*pr x)
  dsimp only
  rw [hr] at hm ⊢
  have hi : pr (b q*x) = pr (b (q*pr x)) := by
    apply mul_left_cancel (a := o q)
    rw [map_mul,← mul_assoc,he,hm]
  have hw := h (b q*x*(b (q*pr x))⁻¹) (D.mul_mem (D.mul_mem (hb q) hx) (D.inv_mem (hb _)))
    (by rw [map_mul,map_inv,hi,mul_inv_cancel]) (o q)
  rw [L.mul _ (hle (D.mul_mem (hb q) hx)) _ (hle (D.inv_mem (hb _))),L.inv _ (hle (hb _)),hi,
      mul_inv_cancel_right,mul_inv_eq_one,L.mul _ (hle (hb q)) _ (hle hx),he] at hw
  exact hw.symm

lemma idx_adj {i j : Fin 19} (hi : 16 ≤ i) (h : graph.Adj i j) : j < 16 := by
  simp only [graph,SimpleGraph.fromRel_adj] at h
  omega

lemma extend (L : Old)
    (h : ∀ t, 16 ≤ t → ∀ x ∈ C t, pr x = 1 → ∀ q, L.read x q = 1) :
    ∃ L' : Labels pr Bit, ∀ x ∈ B, ∀ q, L'.read x q = L.read x q := by
  have ex (t : Idx) : ∃ v : Q → Bit, 16 ≤ t → ∀ q x, x ∈ C t →
      v (q*pr x) = v q * L.read x q := by
    by_cases ht : 16 ≤ t
    · obtain ⟨v,hv⟩ := potential L _ (CB ht) (h t ht)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨1,fun ht' => (ht ht').elim⟩
  choose v hv using ex
  let w (i : Idx) (q : Q) := if i < 16 then L.read (a i) q
    else (v i q)⁻¹ * v i (q*pr (a i))
  have hb (i : Idx) (hi : i < 16) (q) : w i q = L.read (a i) q := by simp [w,hi]
  have ht (i j : Idx) (hi : 16 ≤ i) (hj : j < 16) (hij : graph.Adj i j) (q) :
      w i q * w j (q*pr (a i)) = w j q * w i (q*pr (a j)) := by
    have he := ((edge hij).map pr).eq
    simp only [hb j hj,w,not_lt.mpr hi, ↓reduceIte]
    rw [mul_assoc q (pr (a j)),← he, ← mul_assoc q,
      hv i hi _ _ (inC hij),hv i hi _ _ (inC hij)]
    simp [mul_inv_rev,mul_assoc]
  have hw (i j) (hij : graph.Adj i j) (q) :
      w i q * w j (q*pr (a i)) = w j q * w i (q*pr (a j)) := by
    rcases lt_or_ge i 16 with hi|hi
    · rcases lt_or_ge j 16 with hj|hj
      · rw [hb i hi,hb j hj,hb j hj,hb i hi, ← L.mul _ (inB hi) _ (inB hj),
          ← L.mul _ (inB hj) _ (inB hi),(edge hij).eq]
      · exact (ht j i hj hi hij.symm q).symm
    · exact ht i j hi (idx_adj hi hij) hij q
  obtain ⟨L',he⟩ := Labels.build pr w hw
  refine ⟨L',?_⟩
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact fun q => (he i q).trans (hb i hi q)
  | one => simp [L.unit]
  | mul _ _ hx hy hi hj => intro q; rw [L.mul _ hx _ hy,L'.mul,hi,hj]
  | inv _ hx hi => intro q; rw [L.inv _ hx,L'.inv,hi]

lemma seed (f : N →* Bit) : ∃ L : Labels pr Bit, ∀ q x (hx : x ∈ N),
    L.read x q = f ⟨MulAut.conj (rep q) x, cn hx _⟩ := by
  let u (x : A) (q : Q) : N := ⟨rep q*x*(rep (q*pr x))⁻¹,pr_one.mp (by simp)⟩
  have hm (x y : A) (q) : u (x*y) q = u x q * u y (q*pr x) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul]
    simp [u,mul_assoc]
  refine ⟨⟨fun x q => f (u x q),fun x y q => by rw [hm,map_mul]⟩,?_⟩
  intro q x hx
  apply congrArg f
  apply Subtype.ext
  simp [u,pr_one.mpr hx,MulAut.conj_apply]

/-- Localize a character to just one copy of the old group, by adjusting
    the three new edge labels using potentials along their links. -/
lemma localize (f : N →* Bit)
    (hf : ∀ t, 16 ≤ t → ∀ x ∈ C t, ∀ hx : x ∈ N, ∀ b : A,
      f ⟨MulAut.conj b x,cn hx b⟩ = 1)
    (x : A) (hx : x ∈ N) (hb : x ∈ B) (hd : (f ⟨x,hx⟩).toAdd = 1)
    (i : U) : ∃ g : N →* Bit, ∀ j : U,
      (g ⟨MulAut.conj (rep j.val) x, cn hx _⟩).toAdd = if i = j then 1 else 0 := by
  let w (q : Q) := q * (ret q)⁻¹
  have we (q : Q) {y : A} (hy : y ∈ B) : w (q*pr y) = w q := by
    simp [w,ret_b hy,mul_assoc]
  obtain ⟨L,hL⟩ := seed f
  let L₀ : Old :=
    ⟨fun y q => if w q = i.val then L.read y (ret q) else 1, by
      intro y hy z _ q
      rw [we q hy,map_mul,ret_b hy,L.mul]
      split <;> simp, by
      intro y hy q
      rw [← map_inv,we q (B.inv_mem hy),map_mul,map_inv,map_inv,ret_b hy,L.inv]
      split <;> simp,by simp⟩
  have hs (t) (ht : 16 ≤ t) (y) (hy : y ∈ C t) (h : pr y = 1) (q) : L₀.read y q = 1 := by
    have hm := pr_one.mp h
    simp only [L₀,hL _ _ hm,hf t ht y hy hm,ite_self]
  obtain ⟨L',he⟩ := extend L₀ hs
  obtain ⟨g,hg⟩ := L'.loopHom (E := N) pr_ker.ge 1
  have h1 : rep 1 ∈ N := pr_one.mp (pr_rep 1)
  have eq : f ⟨MulAut.conj (rep 1) x, cn hx _⟩ = f ⟨x,hx⟩ := by
    change f (⟨rep 1,h1⟩ * (⟨x,hx⟩ : N) * (⟨rep 1,h1⟩ : N)⁻¹) = _
    rw [map_mul,map_mul,map_inv,mul_comm (f ⟨rep 1,h1⟩),mul_inv_cancel_right]
  refine ⟨g,?_⟩
  intro j
  rw [hg]
  change (L'.read (MulAut.conj _ x) _).toAdd = _
  rw [L'.conj (pr_one.mpr hx),pr_rep,one_mul,he _ hb]
  have hj : ret j.val = 1 := j.property
  have hw : w j.val = i.val ↔ i = j := by simp [w,hj,eq_comm]
  rw [MulAut.conj_apply, mul_comm (L'.read _ _),mul_inv_cancel_right]
  simp only [L₀,hw,hj,hL _ _ hx,eq]
  split <;> first | exact hd | rfl
