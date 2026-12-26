module
public import Mathlib

@[expose] public section
namespace Kourovka1256.Machine
open Function

abbrev Mem := ℕ → ℕ

inductive Prog
  | skip
  | inc (i : ℕ)
  | seq (u v : Prog)
  | loop (i : ℕ) (body : Prog)

open Prog

def incAt (s : Mem) (i : ℕ) : Mem := update s i (s i+1)
def decAt (s : Mem) (i : ℕ) : Mem := update s i (s i-1)

/-- A completed run of a register program, with guard-and-decrement loops. -/
inductive Exec : Prog → Mem → Mem → Prop
  | skip (s) : Exec .skip s s
  | inc (s i) : Exec (.inc i) s (incAt s i)
  | pair {s t u a b} : Exec a s t → Exec b t u → Exec (.seq a b) s u
  | done {s i a} : s i = 0 → Exec (.loop i a) s s
  | step {s t u i a} : 0 < s i → Exec a (decAt s i) t → Exec (.loop i a) t u → Exec (.loop i a) s u

/-- A loop invariant indexed by the number of iterations already performed. -/
theorem repeat_exec {i n : ℕ} {s : Mem} {a : Prog} (I : ℕ → Mem → Prop)
    (start : I 0 s) (budget : ∀ j x, I j x → x i = n-j)
    (step : ∀ j x, j < n → I j x → ∃ y, Exec a (decAt x i) y ∧ I (j+1) y) :
    ∃ y, Exec (.loop i a) s y ∧ I n y := by
  suffices aux : ∀ d j x, j+d=n → I j x → ∃ y, Exec (.loop i a) x y ∧ I n y from
    aux n 0 s (by omega) start
  intro d
  induction d with
  | zero =>
    intro j x h hx
    rw [Nat.add_zero] at h
    subst j
    exact ⟨x,.done (by rw [budget n x hx,Nat.sub_self]),hx⟩
  | succ d ih =>
    intro j x h hx
    obtain ⟨z,hz,hz'⟩ := step j x (by omega) hx
    obtain ⟨y,hy,hy'⟩ := ih (j+1) z (by omega) hz'
    exact ⟨y,.step (by rw [budget _ _ hx]; omega) hz hy,hy'⟩

def clearAt (i : ℕ) := loop i .skip

theorem clear_exec (s : Mem) (i : ℕ) : Exec (clearAt i) s (update s i 0) := by
  obtain ⟨y,hy,hy'⟩ := repeat_exec (i := i) (n := s i) (s := s) (a := .skip)
    (fun j x => x = update s i (s i - j)) (by simp) (by rintro j _ rfl; simp)
    (by rintro j _ _ rfl; exact ⟨_,.skip _,by simp [decAt,Nat.sub_sub]⟩)
  simpa [hy',clearAt] using hy

def transfer (i j : ℕ) := loop i (inc j)

theorem transfer_exec (s : Mem) {i j : ℕ} (h : i ≠ j) :
    Exec (transfer i j) s (update (update s i 0) j (s j + s i)) := by
  let I (n : ℕ) (x : Mem) := x i = s i - n ∧ x j = s j + n ∧
    ∀ l, l ≠ i → l ≠ j → x l = s l
  have step (n : ℕ) (x : Mem) (_ : n < s i) (hx : I n x) :
      ∃ y, Exec (inc j) (decAt x i) y ∧ I (n+1) y := by
    refine ⟨_,.inc _ _,?_,?_,?_⟩
    · simp [incAt,decAt,h,hx.1,Nat.sub_sub]
    · simp [incAt,decAt,h.symm,hx.2.1,Nat.add_assoc]
    · intro l hi hj; simp [incAt,decAt,hi,hj,hx.2.2 l hi hj]
  obtain ⟨y,hy,hi,hj,he⟩ := repeat_exec (s := s) I (by simp [I]) (fun _ _ hx => hx.1) step
  have : y = update (update s i 0) j (s j + s i) := by
    funext l
    by_cases h1 : l = j
    · subst l; simp [hj]
    by_cases h2 : l = i
    · subst l; simp [h,hi]
    simp [h1,h2,he l h2 h1]
  exact this ▸ hy

def copy (i j k : ℕ) := Prog.seq (clearAt j) <| Prog.seq (clearAt k) <|
  Prog.seq (loop i (.seq (inc j) (inc k))) (transfer k i)

theorem copy_exec (s : Mem) {i j k : ℕ} (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    Exec (copy i j k) s (update (update s j (s i)) k 0) := by
  let I (n : ℕ) (x : Mem) := x i = s i - n ∧ x j = n ∧ x k = n ∧
    ∀ l, l ≠ i → l ≠ j → l ≠ k → x l = s l
  have step (n : ℕ) (x : Mem) (_ : n < s i) (hx : I n x) :
      ∃ y, Exec (.seq (inc j) (inc k)) (decAt x i) y ∧ I (n+1) y := by
    refine ⟨_,.pair (.inc _ _) (.inc _ _),?_,?_,?_,?_⟩
    · simp [incAt,decAt,h,hi,hx.1,Nat.sub_sub]
    · simp [incAt,decAt,h.symm,hj,hx.2.1]
    · simp [incAt,decAt,hi.symm,hj.symm,hx.2.2.1]
    · intro l h1 h2 h3; simp [incAt,decAt,h1,h2,h3,hx.2.2.2 l h1 h2 h3]
  obtain ⟨y,hy,hy1,hy2,hy3,he⟩ := repeat_exec (s := update (update s j 0) k 0) I
    (by simp [I,h,hi,hj]; intros; simp_all) (fun _ _ hx => hx.1) step
  have hs : update (update y k 0) i (y i + y k) = update (update s j (s i)) k 0 := by
    funext l
    by_cases h1 : l = i
    · subst l; simp [hy1,hy3,h,hi]
    by_cases h2 : l = j
    · subst l; simp [h1,hj,hy2]
    by_cases h3 : l = k
    · subst l; simp [h1]
    simp [h1,h2,h3,he l h1 h2 h3]
  exact .pair (clear_exec _ _) (.pair (clear_exec _ _) (.pair hy (hs ▸ transfer_exec y hi.symm)))

open List.Vector
variable {m n : ℕ}

def read (s : Mem) (v : Fin n → ℕ) : List.Vector ℕ n := ofFn (fun i => s (v i))

def Agrees (k : ℕ) (s t : Mem) : Prop := ∀ i < k, t i = s i

theorem read_eq {s t : Mem} {v : Fin n → ℕ} {k : ℕ} (h : ∀ i, v i < k) (he : Agrees k s t) :
    read t v = read s v := by
  apply List.Vector.ext; intro i
  rw [read,read,get_ofFn,get_ofFn,he _ (h i)]

def Makes (f : List.Vector ℕ n → ℕ) := ∀ (v : Fin n → ℕ) (k : ℕ), (∀ i, v i < k) →
  ∃ a, ∀ s, ∃ t, Exec a s t ∧ Agrees k s t ∧ t k = f (read s v)

theorem make_list (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Makes (g i))
    (v : Fin m → ℕ) (k : ℕ) (h : ∀ i, v i < k) :
    ∀ d ≤ n, ∃ a, ∀ s, ∃ t, Exec a s t ∧ Agrees k s t ∧
      ∀ i : Fin n, i.val < d → t (k+i.val) = g i (read s v) := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨.skip, fun s => ⟨s,.skip _,fun _ _ => rfl,fun _ h => by omega⟩⟩
  | succ d ih =>
    intro hd
    obtain ⟨a,ha⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := hg ⟨d,hd⟩ v (k+d) (fun i => by specialize h i; omega)
    refine ⟨.seq a b,fun s => ?_⟩
    obtain ⟨t,ht,hst,ht'⟩ := ha s
    obtain ⟨u,hu,htu,hu'⟩ := hb t
    refine ⟨u,.pair ht hu,fun i hi => (htu i (by omega)).trans (hst _ hi),?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hi|hi
    · have he : i = ⟨d,hd⟩ := Fin.ext hi
      subst i
      rw [read_eq h hst] at hu'
      exact hu'
    · exact (htu _ (by omega)).trans (ht' i hi)

theorem make_comp {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Makes f) (hg : ∀ i, Makes (g i)) : Makes (fun x => f (ofFn (fun i => g i x))) := by
  intro v k h
  obtain ⟨a,ha⟩ := make_list g hg v k h n le_rfl
  obtain ⟨b,hb⟩ := hf (fun i => k+i.val) (k+n) (by intro i; omega)
  let c := if n = 0 then Prog.skip else copy (k+n) k (k+n+1)
  have hc (s : Mem) : ∃ t, Exec c s t ∧ Agrees k s t ∧ t k = s (k+n) := by
    unfold c
    split
    · exact ⟨s,.skip _,fun _ _ => rfl,by simp_all⟩
    · exact ⟨_,copy_exec s (by omega) (by omega) (by omega),
        fun i hi => by simp [update_of_ne (show i ≠ k+n+1 by omega),update_of_ne hi.ne],
        by simp [update_of_ne (show k ≠ k+n+1 by omega)]⟩
  refine ⟨.seq a (.seq b c),fun s => ?_⟩
  obtain ⟨t,ht,hst,ht'⟩ := ha s
  obtain ⟨u,hu,htu,hu'⟩ := hb t
  obtain ⟨z,hz,huz,hz'⟩ := hc u
  refine ⟨z,.pair ht (.pair hu hz),
    fun i hi => (huz i hi).trans ((htu i (by omega)).trans (hst _ hi)),?_⟩
  rw [hz',hu']
  exact congrArg f (congrArg ofFn (funext fun i => ht' i i.isLt))

theorem read_tail (s : Mem) (v : Fin (n+1) → ℕ) :
    (read s v).tail = read s (fun i : Fin n => v i.succ) := by
  apply List.Vector.ext
  intro i
  rw [get_tail_succ,read,get_ofFn,read,get_ofFn]

theorem make_prec {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Makes f) (hg : Makes g) : Makes (fun v : List.Vector ℕ (n+1) =>
      Nat.rec (motive := fun _ => ℕ) (f v.tail) (fun j u => g (j ::ᵥ u ::ᵥ v.tail)) v.head) := by
  intro v k hv
  let w (i : Fin n) := v i.succ
  have hw : ∀ i, w i < k := fun i => hv i.succ
  have hv0 := hv 0
  let z : Fin (n+2) → ℕ := Fin.cases (k+2) (Fin.cases k w)
  have hz : ∀ i, z i < k+3 := by
    intro i
    cases i using Fin.cases with
    | zero => simp [z]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [z,Fin.cases_succ,Fin.cases_zero]; omega
      | succ i => simp only [z,Fin.cases_succ]; specialize hw i; omega
  obtain ⟨a,ha⟩ := hf w k hw
  obtain ⟨b,hb⟩ := hg z (k+3) hz
  let body := Prog.seq b (.seq (copy (k+3) k (k+4)) (inc (k+2)))
  refine ⟨.seq a (.seq (copy (v 0) (k+1) (k+2)) (loop (k+1) body)),fun s => ?_⟩
  obtain ⟨t,ht,hst,ht'⟩ := ha s
  let u := update (update t (k+1) (t (v 0))) (k+2) 0
  have hu : Exec (copy (v 0) (k+1) (k+2)) t u := copy_exec _ (by omega) (by omega) (by omega)
  let r := Nat.rec (motive := fun _ => ℕ) (f (read s w))
    (fun j l => g (j ::ᵥ l ::ᵥ read s w))
  let I (j : ℕ) (x : Mem) := Agrees k s x ∧ x k = r j ∧ x (k+1) = s (v 0) - j ∧ x (k+2) = j
  have hi : I 0 u := by
    refine ⟨fun i hil => ?_,?_,?_,?_⟩
    · simp [u,update_of_ne (by omega : i ≠ k+2),update_of_ne (by omega : i ≠ k+1),hst _ hil]
    · simpa [u,r] using ht'
    · simp [u,hst _ hv0]
    · simp [u]
  have step (j : ℕ) (x : Mem) (_ : j < s (v 0)) (hx : I j x) :
      ∃ y, Exec body (decAt x (k+1)) y ∧ I (j+1) y := by
    let d := decAt x (k+1)
    have hd (l : ℕ) (h : l ≠ k+1) : d l = x l := update_of_ne h _ _
    have he : read d z = j ::ᵥ r j ::ᵥ read s w := by
      apply List.Vector.ext
      intro i
      cases i using Fin.cases with
      | zero => simp [read,z,hd _ (by omega : k+2 ≠ k+1),hx.2.2.2]
      | succ i =>
        cases i using Fin.cases with
        | zero => simp only [get_cons_succ,get_cons_zero,read,get_ofFn,z,Fin.cases_succ,Fin.cases_zero,hd _ (by omega : k ≠ k+1),hx.2.1]
        | succ i =>
          have hw' := hw i
          simp [read,z,hd _ (by omega : w i ≠ k+1),hx.1 _ hw']
    obtain ⟨e,hee,hed,hee'⟩ := hb d
    rw [he] at hee'
    have hk : e (k+3) = r (j+1) := hee'
    refine ⟨_,.pair hee (.pair (copy_exec e (by omega) (by omega) (by omega)) (.inc _ _)),
      fun l hl => ?_,?_,?_,?_⟩
    · simp [incAt, update_of_ne (by omega : l ≠ k+2), update_of_ne (by omega : l ≠ k+4),
        update_of_ne hl.ne, hed l (by omega), hd l (by omega), hx.1 l hl]
    · simp [incAt,hk]
    · simp [incAt,hed (k+1) (by omega),d,decAt,hx.2.2.1,Nat.sub_sub]
    · simp [incAt,hed (k+2) (by omega),hd (k+2) (by omega),hx.2.2.2]
  obtain ⟨y,hy,hy'⟩ := repeat_exec I hi (fun _ _ hx => hx.2.2.1) step
  refine ⟨y,.pair ht (.pair hu hy),hy'.1,?_⟩
  dsimp only
  rw [read_tail,show (read s v).head = s (v 0) from head_ofFn _]
  exact hy'.2.1

theorem make_prim {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) : Makes f := by
  induction hf with
  | zero =>
    intro v k _
    exact ⟨_, fun s => ⟨_,clear_exec s k,fun i hi => update_of_ne hi.ne _ _,update_self ..⟩⟩
  | succ =>
    intro v k hv
    have h := hv 0
    refine ⟨.seq (copy (v 0) k (k+1)) (inc k),fun s =>
      ⟨_,.pair (copy_exec s h.ne (by omega) (by omega)) (.inc _ _),fun i hi => ?_,?_⟩⟩
    · simp [incAt,update_of_ne hi.ne,update_of_ne (by omega : i ≠ k+1)]
    · simp [incAt,read]
  | get i =>
    intro v k hv
    have h := hv i
    refine ⟨copy (v i) k (k+1),fun s =>
      ⟨_,copy_exec s h.ne (by omega) (by omega),fun l hl => ?_,?_⟩⟩
    · simp [update_of_ne hl.ne,update_of_ne (by omega : l ≠ k+1)]
    · simp [read]
  | comp g _ _ hf hg => exact make_comp g hf hg
  | prec _ _ hf hg => exact make_prec hf hg

end Kourovka1256.Machine
