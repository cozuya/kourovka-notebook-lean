module
public import Normal
public import Four2
public import Four3
@[expose] public section
noncomputable section
namespace KV
open Module Submodule LinearMap
open LinearMap (det)
open scoped Pointwise Classical
universe u v
variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
variable {A T : End F V} {p : ℕ} {a b : F}

namespace Box

theorem duo_mat (F : Type u) [Field F] (a b : ℕ) :
    mat F (duo a b) = duoM (a : F) (b : F) := by
  simp [mat,duo,duoM]

theorem line_mat (F : Type u) [Field F] [CharP F p] (hp : 2 ≤ p) (a : ℕ) :
    mat F (line p a) = lineM (a : F) (-1) (2 * (a : F)) := by
  simp [mat,line,lineM,val_mod F p,neg_one F p (by omega)]

theorem cube_mat (F : Type u) [Field F] [CharP F p] (hp : 2 ≤ p) (a b : ℕ) :
    mat F (cube p a b) = cubeM (a : F) (a : F) (-(a : F) * (b : F)) (b : F) := by
  simp [mat,cube,cubeM,val_mod F p,neg_one F p (by omega)]

theorem quart_mat (F : Type u) [Field F] [CharP F p] (hp : 2 ≤ p) (b c d : ℕ) :
    mat F (quart p b c d) = quartM (-1) (b : F) (c : F) (d : F) := by
  simp [mat,quart,quartM,neg_one F p (by omega)]

theorem encode_ne [CharP F p] (hp : 2 ≤ p) (hs : ¬Large F) (ha : a ≠ 0) :
    ∃ i : Fin (p-1), ((i.val+1 : ℕ) : F) = a := by
  by_cases h : a = 1
  · exact ⟨⟨0,by omega⟩,by simp [h]⟩
  have hneg : a = -1 := by_contradiction fun h' => hs ⟨a,ha,h,h'⟩
  exact ⟨⟨p-2,by omega⟩,by change ((p-2+1 : ℕ) : F) = a
                           rw [show p-2+1 = p-1 by omega,neg_one F p (by omega),hneg]⟩

theorem encode [CharP F p] (hp : 2 ≤ p) (hs : ¬Large F) (a : F) :
    ∃ i : Fin p, (i.val : F) = a := by
  by_cases h : a = 0
  · exact ⟨⟨0,by omega⟩,by simp [h]⟩
  obtain ⟨i,hi⟩ := encode_ne hp hs h
  exact ⟨⟨i.val+1,by omega⟩,hi⟩

theorem represent [CharP F p] (hp : 2 ≤ p) (hs : ¬Large F) (ha : a ≠ 0)
    (h : Realize A (duoM a b)) : ∃ (i : Fin (p-1)) (j : Fin p),
      Realize A (mat F (duo (i.val+1) j.val)) := by
  obtain ⟨i,hi⟩ := encode_ne hp hs ha
  obtain ⟨j,hj⟩ := encode hp hs b
  exact ⟨i,j,by rw [duo_mat,hi,hj]; exact h⟩

theorem Check.real [CharP F p] {B : Box} (h : Check p B) (hp : 2 ≤ p) (hs : ¬Large F)
    (ht : Normal T) : ∃ C : Box, Realize T (mat F C) ∧ Good p B C := by
  rcases ht with ⟨a,b,ha,ht⟩|⟨a,ha,ht⟩|⟨a,d,ha,ht⟩|⟨b,c,d,ht⟩
  · obtain ⟨i,j,he⟩ := represent hp hs ha ht
    exact ⟨_,he,h.two i j⟩
  · obtain ⟨i,hi⟩ := encode_ne hp hs ha
    exact ⟨_,by rw [line_mat F hp,hi]; exact ht,h.one i⟩
  · obtain ⟨i,hi⟩ := encode_ne hp hs ha
    obtain ⟨j,hj⟩ := encode hp hs d
    exact ⟨_,by rw [cube_mat F hp,hi,hj]; exact ht,h.three i j⟩
  obtain ⟨j,hj⟩ := encode hp hs b
  obtain ⟨k,hk⟩ := encode hp hs c
  obtain ⟨l,hl⟩ := encode hp hs d
  exact ⟨_,by rw [quart_mat F hp,hj,hk,hl]; exact ht,h.four j k l⟩

end Box

variable [FiniteDimensional F V]

theorem table_cover [CharP F p] (hp : 2 ≤ p) (hs : ¬Large F) (hw : Box.Table p)
    (hn : finrank F V = 4) (hi : Function.Injective A) (hq : Quad A) : Covers A 4 := by
  obtain ⟨a,b,ha,h⟩ := hq.real hn
  obtain ⟨i,j,he⟩ := Box.represent hp hs ha h
  intro T ht hit hd
  rw [h.det_eq,duo_det,small_sq hs ha,one_pow] at hd
  obtain ⟨C,hC,hg⟩ := (hw i j).real hp hs (normal_small hn ht hit hs hd)
  exact he.strong hC (hg.strong F (by omega) hs (he.inj hi))

theorem quad_all (hn : finrank F V = 4) (hi : Function.Injective A) (hq : Quad A) : Covers A 4 := by
  by_cases hs : Large F
  · exact quad_large hs hn hi hq
  by_cases h : (1:F) = -1
  · have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      push_cast
      linear_combination h)
    exact table_cover (by decide) hs Box.table2 hn hi hq
  have h0 : (2:F) ≠ 0 := by intro e; apply h; linear_combination e
  have h1 : (2:F) ≠ 1 := by intro e; apply (one_ne_zero (α := F)); linear_combination e
  have h2 : (2:F) = -1 := by_contradiction fun h' => hs ⟨2,h0,h1,h'⟩
  have : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by
    push_cast
    linear_combination h2)
  exact table_cover (by decide) hs Box.table3 hn hi hq
