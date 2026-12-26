module
public import Kourovka.Local

/-
Using the raw label as a priority would make the required chart radius depend on
the palette size, which itself grows exponentially with the radius. Instead we
compress twice. From a colour written in m bits record, for each neighbour, one
position and bit witnessing inequality. The new palette size is polynomial in m
for fixed degree. Taking a minimum over W makes the rule independent of the
choice of representative. We use all shifts of length at most four to distinguish
neighbours of a common wall as well as the two walls at a crossing.
-/

@[expose] public section
namespace K559.Frame
universe v
variable {H K : Type v} [Group H] [Group K] {A B : Subgroup H} {g : H}
variable {I : Type} {F : Frame A B g K}

structure Paint (F : Frame A B g K) (I : Type) (n c : ℕ) where
  val : (K → I) → Fin c
  stable : ∀ L w, w ∈ F.W → val (look L w) = val L
  reads : ∀ {L M}, F.Same n L M → val L = val M
  adj : ∀ L, F.Clear n L → ∀ k ∈ F.ball 4, k ∉ F.W → val L ≠ val (look L k)

variable {n c m : ℕ}
theorem paint [Finite F.W] (v : (K → I) → Fin c)
    (hv : ∀ {L M}, F.Same n L M → v L = v M)
    (adj : ∀ L, F.Clear (n+1) L → ∀ k ∈ F.ball 4, k ∉ F.W → ∀ w u : F.W,
      v (look L w.val) ≠ v (look (look L k) u.val)) :
    Nonempty (Paint F I (n+1) c) := by
  classical
  let := Fintype.ofFinite F.W
  choose a ha ha' using fun L => Finset.exists_min_image (Finset.univ : Finset F.W)
    (fun w => v (look L w.val)) Finset.univ_nonempty
  refine ⟨⟨fun L => v (look L (a L).val), ?_, ?_, ?_⟩⟩
  · intro L w hw
    let d : F.W := ⟨w,hw⟩
    apply le_antisymm
    · apply le_trans (ha' _ (d⁻¹ * a L) (Finset.mem_univ _))
      simp [d]
    · rw [look_look]
      exact ha' L (d * a (look L w)) (Finset.mem_univ _)
  · intro L M h
    apply le_antisymm
    · exact (ha' L (a M) (Finset.mem_univ _)).trans_eq (hv (h.shift (.w _ (a M).property)))
    · exact (ha' M (a L) (Finset.mem_univ _)).trans_eq (hv (h.symm.shift (.w _ (a L).property)))
  · intro L h k hk hn
    exact adj L h k hk hn _ _

theorem signedStep (F : Frame A B g K) (r) : F.sign (step F.t r) ≠ 1 := by
  cases r <;> simp [step,F.st]

theorem first [Finite F.W] (c : ℕ) : Nonempty (Paint F (Fin c) 5 c) := by
  apply paint (fun L => L 1) (fun h => h.at_one)
  intro L h k hk hn w u he
  have e := h (grow (by decide : 1 ≤ 5) (Small.w _ w.property).inB)
    (append (m := 1) (n := 4) hk (Small.w _ u.property).inB) (by simpa [look] using he)
  exact hn (by simpa [e] using F.W.mul_mem w.property (F.W.inv_mem u.property))

theorem Priority.edge {d} (π : Priority F I d) (L) (hc : F.Clear 17 L) (r) :
    π.rank L ≠ π.rank (look L (step F.t r)) :=
  π.far L hc _ (grow (by decide : 1 ≤ 4) (Small.step F r).inB)
    (fun hm => signedStep F r (F.sw _ hm))

/-- Each vertex records a bit distinguishing it from each of its neighbours. -/
theorem shrink [Finite H] [Finite F.W] (p : Paint F I n c) (hm : 0 < m) (le : c ≤ 2^m) :
    Nonempty (Paint F I (n+6) ((m*2)^Nat.card (F.W × F.ball 4))) := by
  classical
  let := Fintype.ofFinite F.W
  let := (F.ball_finite 4).fintype
  obtain ⟨e⟩ : Nonempty (Fin c ↪ (Fin m → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using le)
  obtain ⟨out⟩ : Nonempty ((F.W × F.ball 4 → Fin m × Bool) ↪
      Fin ((m*2)^Nat.card (F.W × F.ball 4))) :=
    Function.Embedding.nonempty_of_card_le (by simp [Nat.card_eq_fintype_card])
  have bit (a b : Fin c) : ∃ j : Fin m, a ≠ b → e a j ≠ e b j := by
    by_cases h : a = b
    · exact ⟨⟨0,hm⟩,fun h' => False.elim (h' h)⟩
    · exact (Function.ne_iff.mp (e.injective.ne h)).imp fun _ hi _ => hi
  choose idx hi using bit
  let z (L : K → I) (r : F.W × F.ball 4) :=
    idx (p.val L) (p.val (look (look L r.1.val) r.2.val))
  let V (L : K → I) := out (fun r => (z L r, e (p.val L) (z L r)))
  apply paint (n := n+5) V
  · intro L M h
    have a := p.reads (h.cut (by omega))
    have b : z L = z M := by
      funext r
      unfold z
      rw [a,p.reads ((h.shift (.w _ r.1.property)).many r.2.property)]
    unfold V
    rw [a,b]
  · intro L h k hk hn w u he
    have a := congrFun (out.injective he) (w⁻¹,⟨k,hk⟩)
    have b := (Prod.mk.inj a).2
    rw [← (Prod.mk.inj a).1] at b
    simp only [z,p.stable _ _ w.property, p.stable _ _ u.property] at b
    simp only [look_look,Subgroup.coe_inv,mul_inv_cancel,one_mul] at b
    have hh := p.adj L (h.cut (by omega)) k hk hn
    exact hi _ _ hh b

/-- Parameters for two rounds of colour reduction. -/
theorem params (s d : ℕ) : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m*2)^d ≤ 2^n ∧
    s ^ (2 * size ((n*2)^d)) < 2^m := by
  obtain ⟨u,hu,hs,hd⟩ : ∃ u, 20 ≤ u ∧ s ≤ u ∧ d ≤ u := ⟨s+d+20,by omega,by omega,by omega⟩
  have he : u^2 ≤ 2^u := by
    suffices ∀ k : ℕ, 4 ≤ k → k^2 ≤ 2^k from this _ (by omega)
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ 2]; nlinarith
  let n := 2^(2*u)
  let m := 2^(6*u^2)
  refine ⟨m,n,by unfold m; positivity,by unfold n; positivity,?_,?_⟩
  · unfold m
    rw [← pow_succ, ← pow_mul]
    refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
    calc
      _ ≤ (6*u^2+1)*u := Nat.mul_le_mul_left _ hd
      _ ≤ (u^2)^2 := by
        have hpow : u ≤ u^3 := Nat.le_self_pow (by decide) u
        nlinarith only [Nat.mul_le_mul_right (u^3) hu,hpow]
      _ ≤ n := by unfold n; rw [mul_comm 2,pow_mul]; exact Nat.pow_le_pow_left he _
  · have hn : (n*2)^d ≤ 2^(3*u^2) := by
      unfold n
      rw [← pow_succ, ← pow_mul]
      refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
      nlinarith [Nat.mul_le_mul_left (2*u+1) hd]
    have hu2 := (Nat.lt_two_pow_self (n := u)).le
    refine lt_of_le_of_lt (Nat.pow_le_pow_left (hs.trans hu2) _) ?_
    rw [← pow_mul]
    refine Nat.pow_lt_pow_right (by decide : 1 < 2) ?_
    let b := 2^(3*u^2)
    have h1 : 200*u < b := by
      have hp : u*200 < 2^u * 2^8 := Nat.mul_lt_mul_of_le_of_lt hu2 (by decide) (by omega)
      rw [← pow_add] at hp
      rw [mul_comm]
      exact hp.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have hb : 0 < b := by unfold b; positivity
    have h2 : 2 * size ((n*2)^d) ≤ 200*b := by unfold size; change _ ≤ b at hn; omega
    calc
      _ ≤ u * (200*b) := Nat.mul_le_mul_left _ h2
      _ = 200*u*b := by ring
      _ < b*b := Nat.mul_lt_mul_of_pos_right h1 hb
      _ = m := by unfold b m; rw [← pow_add]; ring_nf
end K559.Frame
