module
public import Words

/-
Same-switch commutators die in H by the Z link. Each selected marker thus
kills the corresponding E entry against the whole opposite side (hit).
The switch rectangle forces the missing zero-bit entry as well (vanish).
Aligning two such rectangles gives rowEq, the multiplicative form of the
integral matrix relations. The last three pair equations yield doubling.
-/

@[expose] public section
noncomputable section
namespace K20
open scoped commutatorElement

lemma sameZ {x y : A} (hx : x ∈ ⁅C 18,C 18⁆) (hy : y ∈ ⁅C 18,C 18⁆) (g : A) :
    Commute (red (MulAut.conj g x)) (red (MulAut.conj g y)) := by
  have hc := (commCrit red).mp (kills (t := 18) (by decide)) x hx y hy
  simp only [MulAut.conj_apply,map_mul,map_inv]
  exact hc.map (MulAut.conj (red g))

lemma paneS (b i j p) : red (pane b i j p) ∈ side b :=
  memSide (cn' (coreC b) (shiftC b b i j p))

lemma hit (b : Bool) (j : Four) (p : Fin 3) {y : H} (hy : y ∈ side (!b)) :
    E L (red (pane b (row b j) j p.succ)) y = 1 := by
  let u : Tag := (b,j,p)
  have hl : red (markW u) ∈ L := List.mem_map.mpr ⟨_,List.mem_map.mpr
    ⟨u,by simp [tags],rfl⟩,rfl⟩
  have hc : Commute (red (markW u)) (red (pane b (row b j) j p.succ)) :=
    sameZ (auxZ (!b)) (coreZ b) _
  exact dann LP (dcom (sideP b (paneS _ _ _ _)) (sideP _ hy)) hl
    (cconj hc (sideComm (memSide (markC u)) hy))

lemma rect (b : Bool) {s r : A} (hs : s ∈ C (t b)) (hr : r ∈ C (t b))
    (e : Commute s (a (x1 b))) (d : Commute r (a (x2 b))) (c : Commute s r) :
    red (MulAut.conj (s*r) (core b)) * red (core b) =
      red (MulAut.conj s (core b)) * red (MulAut.conj r (core b)) := by
  have hh := rectangle (D := D b) (dc b)
    (Subgroup.mem_map.mpr ⟨_,inC (near b).2.1,rfl⟩)
    (Subgroup.mem_map.mpr ⟨_,inC (near b).1,rfl⟩)
    (Subgroup.mem_map.mpr ⟨_,hs,rfl⟩) (Subgroup.mem_map.mpr ⟨_,hr,rfl⟩)
    (e.map red) (d.map red) (c.map red)
  unfold core
  rw [MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply]
  simp only [map_mul,map_inv,map_commutatorElement]
  exact hh

lemma paneRect (b : Bool) (i j : Four) :
    red (pane b i j 3) * W b i j = red (pane b i j 1) * red (pane b i j 2) := by
  have h := rect b (s := a (s1 b)) (r := a (s2 b)) (cD (by cases b <;> decide))
    (cD (by cases b <;> decide)) (edge (by cases b <;> simp [graph,s1,x1]))
    (edge (by cases b <;> simp [graph,s2,x2])) (dcm (by cases b <;> decide) (by cases b <;> decide))
  have k := congrArg (MulAut.conj (red (base i j))) h
  change red (MulAut.conj (base i j * (a (s1 b)*a (s2 b))) (core b)) *
    red (MulAut.conj (base i j) (core b)) = red (MulAut.conj (base i j * a (s1 b)) (core b)) *
    red (MulAut.conj (base i j * a (s2 b)) (core b))
  simp only [map_mul,MulAut.mul_apply] at k ⊢
  simpa only [MulAut.conj_apply,map_mul,map_inv] using k

lemma vanish (b : Bool) (j : Four) {y : H} (hy : y ∈ side (!b)) :
    E L (W b (row b j) j) y = 1 :=
  eforce LP (wp _ _ _) (sideP b (paneS _ _ _ _)) (sideP b (paneS _ _ _ _))
    (sideP b (paneS _ _ _ _)) (sideP _ hy) (paneRect _ _ _)
    (hit _ _ 0 hy) (hit _ _ 1 hy) (hit _ _ 2 hy)

lemma baseRect (b : Bool) (i j : Four) : W b i j * W b 0 0 = W b 0 j * W b i 0 := by
  have h := rect b (s := sw 0 1 j) (r := sw 2 3 i)
    (sw_mem (cD (by decide)) (cD (by decide)) j) (sw_mem (cD (by decide)) (cD (by decide)) i)
    (sw_comm (edge (by cases b <;> simp [graph,x1])) (edge (by cases b <;> simp [graph,x1])) j)
    (sw_comm (edge (by cases b <;> simp [graph,x2])) (edge (by cases b <;> simp [graph,x2])) i)
    (sw_comm (sw_comm (dcm (by decide) (by decide)) (dcm (by decide) (by decide)) i).symm
      (sw_comm (dcm (by decide) (by decide)) (dcm (by decide) (by decide)) i).symm j)
  unfold W mainW base
  rw [show sw 0 1 0 = 1 from rfl,show sw 2 3 0 = 1 from rfl,one_mul,one_mul,mul_one,
    map_one,MulAut.one_apply]
  exact h

lemma align (b : Bool) (i j : Four) :
    W b (row b j) 0 * W b i j = W b i 0 * W b (row b j) j := by
  apply mul_right_cancel (b := W b 0 0)
  rw [mul_assoc,mul_assoc,baseRect,baseRect,(sideComm (ws b (row b j) 0) (ws b 0 j)).left_comm,
    (sideComm (ws b i 0) (ws b 0 j)).left_comm,(sideComm (ws b i 0) (ws b (row b j) 0)).eq]

def mat (i j : Four) := E L (W false i 0) (W true j 0)

lemma rowEq (i j : Four) : mat i i * mat j (cyc j) = mat i (cyc j) * mat j i := by
  have hv (k r s : Four) : E L (W false r s) (W true (cyc k) k) = 1 :=
    esym (wp _ _ _) (wp _ _ _) (vanish true k (ws false r s))
  have h : E L (W false i j) (W true i j) = 1 := by
    unfold E W mainW
    rw [(sameZ (coreZ false) (coreZ true) (base i j)).commutator_eq]
    have ho : ∀ w : List H, dif w 1 = 1 := by intro w; induction w <;> simp_all only [dif,commutatorElement_one_right]
    exact ho _
  have e := esquare LP (wp false j 0) (wp false i j) (wp true (cyc j) 0) (wp true i j) h
  have a : W false j 0 * W false i j = W false i 0 * W false j j := align false i j
  have b : W true (cyc j) 0 * W true i j = W true i 0 * W true (cyc j) j := align true i j
  rw [a,b,eleft LP (wp false i 0) (wp false j j) (P.mul_mem (wp true i 0) (wp true (cyc j) j))
    (vanish false j ((side true).mul_mem (ws _ _ _) (ws _ _ _))),
    eright LP (wp false i 0) (wp true i 0) (wp true (cyc j) j) (hv _ _ _),
    eleft LP (wp false i 0) (wp false j j) (wp true (cyc j) 0) (vanish false j (ws _ _ _)),
    eright LP (wp false j 0) (wp true i 0) (wp true (cyc j) j) (hv _ _ _)] at e
  exact e

lemma pairs (i j : Four) : mat i (cyc j) * mat j i = 1 := by
  have x (k : Four) : mat 0 k = 1 := vanish false 0 (ws true k 0)
  have y (k : Four) : mat k 0 = 1 := esym (wp true 0 0) (wp false k 0) (vanish true 0 (ws false k 0))
  have d := rowEq i 0
  have h := rowEq 0 j
  rw [show cyc 0 = 0 by rfl,x,y,x,mul_one,one_mul] at d
  rw [x,x,y,one_mul,one_mul] at h
  rw [← rowEq,d,h,one_mul]

lemma doubled : red zeta * red zeta = 1 := by
  have u : mat 3 2 * mat 1 3 = 1 := pairs 3 1
  have v : mat 1 3 * mat 2 1 = 1 := pairs 1 2
  have w : mat 2 1 * mat 3 2 = 1 := pairs 2 3
  have h : mat 3 2 = mat 1 3 := by
    rw [mul_eq_one_iff_eq_inv.mp u,mul_eq_one_iff_inv_eq.mp v]
    exact (mul_eq_one_iff_eq_inv.mp w).trans ((congrArg Inv.inv (mul_eq_one_iff_eq_inv.mp u)).trans (inv_inv _))
  rw [h] at u
  unfold zeta
  rw [map_dif,map_commutatorElement]
  exact u
