module
public import Search

@[expose] public section
noncomputable section
namespace Kourovka1256.Machine
open Classical

abbrev PC := List Prog

/-- Each edge identifies two entire arithmetic progressions, with the same parameter. -/
structure Edge where
  src : PC
  dst : PC
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  apos : 0 < a
  cpos : 0 < c

def respects (B : PC → ℤ → Prop) (e : Edge) : Prop :=
  ∀ i : ℤ, B e.src (e.a * i + e.b) ↔ B e.dst (e.c * i + e.d)

def prime (i : ℕ) := Nat.nth Nat.Prime i

theorem prime_pos (i : ℕ) : 0 < prime i := (Nat.prime_nth_prime i).pos

theorem prime_inj : Function.Injective prime :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

def regs (m : ℕ) : Mem := fun i => m.factorization (prime i)

theorem init_regs (x : ℕ) : regs (prime 0 ^ x) = initMem x := by
  funext i
  unfold regs initMem
  rw [Nat.Prime.factorization_pow (show Nat.Prime (prime 0) from Nat.prime_nth_prime 0),Finsupp.single_apply]
  simp only [prime_inj.eq_iff,eq_comm]

theorem mul_regs {m : ℕ} (hm : 0 < m) (i : ℕ) : regs (prime i * m) = incAt (regs m) i := by
  funext j
  unfold regs incAt
  rw [Nat.factorization_mul (prime_pos i).ne' hm.ne', Nat.Prime.factorization (show Nat.Prime (prime i) from Nat.prime_nth_prime i),
    Finsupp.add_apply,Finsupp.single_apply]
  by_cases h : j = i <;> simp [h, prime_inj.eq_iff, eq_comm,add_comm]; omega

theorem at_prime {m : ℕ} (hm : 0 < m) (i : ℕ) : 0 < regs m i ↔ prime i ∣ m := by
  constructor
  · intro h
    by_contra he
    exact h.ne' (Nat.factorization_eq_zero_of_not_dvd he)
  · exact (Nat.prime_nth_prime i).factorization_pos_of_dvd hm.ne'

theorem div_regs {m : ℕ} (hm : 0 < m) (i : ℕ) : decAt (regs (prime i*m)) i = regs m := by
  rw [mul_regs hm]
  simp [decAt,incAt]

def endsAt : PC → Mem → Prop
  | [], _ => True
  | a::l,s => ∃ t, Exec a s t ∧ endsAt l t

theorem ends_skip (L : PC) (s : Mem) : endsAt (.skip::L) s ↔ endsAt L s := by
  rw [endsAt]
  constructor
  · rintro ⟨_,h,he⟩; cases h; exact he
  · exact fun h => ⟨_,.skip s,h⟩

theorem ends_inc (i : ℕ) (L : PC) (s : Mem) : endsAt (.inc i::L) s ↔ endsAt L (incAt s i) := by
  rw [endsAt]
  constructor
  · rintro ⟨_,h,he⟩; cases h; exact he
  · exact fun h => ⟨_,.inc _ _,h⟩

theorem ends_seq (a b : Prog) (L : PC) (s : Mem) :
    endsAt (.seq a b::L) s ↔ endsAt (a::b::L) s := by
  simp only [endsAt]
  constructor
  · rintro ⟨_,h,he⟩; cases h with | pair hx hy => exact ⟨_,hx,_,hy,he⟩
  · rintro ⟨_,hx,_,hy,he⟩; exact ⟨_,.pair hx hy,he⟩

theorem ends_loop {s : Mem} {i : ℕ} (a : Prog) (L : PC) (hs : 0 < s i) :
    endsAt (.loop i a::L) s ↔ endsAt (a::.loop i a::L) (decAt s i) := by
  simp only [endsAt]
  constructor
  · rintro ⟨_,h,he⟩
    cases h with
    | done => omega
    | step _ hx hy => exact ⟨_,hx,_,hy,he⟩
  · rintro ⟨_,hx,_,hy,he⟩; exact ⟨_,.step hs hx hy,he⟩

theorem ends_done {s : Mem} {i : ℕ} (a : Prog) (L : PC) (hs : s i = 0) :
    endsAt (.loop i a::L) s ↔ endsAt L s := by
  rw [endsAt]
  constructor
  · rintro ⟨_,h,he⟩
    cases h with
    | done => exact he
    | step => omega
  · exact fun he => ⟨_,.done hs,he⟩

def accepts (l : PC) (z : ℤ) : Prop := 0 < z → endsAt l (regs z.toNat)

def same (l k : PC) : Edge := ⟨l,k,1,0,1,0,by decide,by decide⟩
def up (i : ℕ) (l : PC) : Edge := ⟨.inc i::l,l,1,0,prime i,0,by decide,prime_pos i⟩
def down (i : ℕ) (a : Prog) (l : PC) : Edge :=
  ⟨.loop i a::l,a::.loop i a::l,prime i,0,1,0,prime_pos i,by decide⟩
def exitAt (i : ℕ) (a : Prog) (l : PC) (b : ℕ) : Edge :=
  ⟨.loop i a::l,l,prime i,b,prime i,b,prime_pos i,prime_pos i⟩

theorem scale_regs (i : ℕ) {z : ℤ} (hz : 0 < z) :
    regs ((prime i : ℤ) * z).toNat = incAt (regs z.toNat) i := by
  have he : ((prime i:ℤ)*z).toNat = prime i * z.toNat := by
    lift z to ℕ using hz.le
    rw [← Nat.cast_mul, Int.toNat_natCast,Int.toNat_natCast]
  rw [he,mul_regs (by omega)]

theorem up_valid (i : ℕ) (l : PC) : respects accepts (up i l) := by
  intro z
  have h : (0:ℤ) < prime i := by exact_mod_cast prime_pos i
  simp only [up,Nat.cast_one,Nat.cast_zero,one_mul,add_zero,accepts,mul_pos_iff_of_pos_left h]
  by_cases hz : 0 < z
  · rw [scale_regs i hz,ends_inc]
  · simp [hz]

theorem down_valid (i : ℕ) (a : Prog) (l : PC) : respects accepts (down i a l) := by
  intro z
  have h : (0:ℤ) < prime i := by exact_mod_cast prime_pos i
  simp only [down,Nat.cast_one,Nat.cast_zero,one_mul,add_zero,accepts,mul_pos_iff_of_pos_left h]
  by_cases hz : 0 < z
  · rw [scale_regs i hz,ends_loop a l (by simp [incAt])]
    simp [decAt,incAt]
  · simp [hz]

theorem exit_valid (i : ℕ) (a : Prog) (l : PC) {b : ℕ} (hb : b ∈ Finset.Ico 1 (prime i)) :
    respects accepts (exitAt i a l b) := by
  intro z
  let t := (prime i:ℤ) * z + b
  change accepts (.loop i a::l) t ↔ accepts l t
  unfold accepts
  by_cases ht : 0 < t
  · have hm : t % (prime i:ℤ) = b := by
      have hh := Finset.mem_Ico.mp hb
      unfold t
      rw [add_comm, Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity)
        (by exact_mod_cast hh.2)]
    have hn : ¬prime i ∣ t.toNat := by
      intro hd
      have h' : (prime i : ℤ) ∣ t := by
        rw [← Int.toNat_of_nonneg ht.le]; exact_mod_cast hd
      have h0 := Int.emod_eq_zero_of_dvd h'
      have hh := (Finset.mem_Ico.mp hb).1
      omega
    rw [ends_done a l (Nat.eq_zero_of_not_pos (mt ((at_prime (by omega : 0 < t.toNat) i).mp) hn))]
  · simp [ht]

noncomputable def rules : Prog → PC → Finset Edge
  | .skip,l => {same (.skip::l) l}
  | .inc i,l => {up i l}
  | .seq a b,l => insert (same (.seq a b::l) (a::b::l)) (rules a (b::l) ∪ rules b l)
  | .loop i a,l => insert (down i a l)
      ((Finset.Ico 1 (prime i)).image (exitAt i a l) ∪ rules a (.loop i a::l))

theorem rules_valid (a : Prog) (l : PC) : ∀ e ∈ rules a l, respects accepts e := by
  induction a generalizing l with
  | skip => simp [rules,same,respects,accepts,ends_skip]
  | inc i => simpa [rules] using up_valid i l
  | seq a b ih ih' =>
    intro e he
    rw [rules,Finset.mem_insert,Finset.mem_union] at he
    rcases he with rfl|h|h
    · simp [same,respects,accepts,ends_seq]
    · exact ih _ _ h
    · exact ih' _ _ h
  | loop i a ih =>
    intro e he
    rw [rules,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at he
    rcases he with rfl|⟨b,hb,rfl⟩|h
    · exact down_valid i a l
    · exact exit_valid i a l hb
    · exact ih _ _ h


theorem rules_exec {a : Prog} {s t : Mem} (he : Exec a s t)
    {B : PC → ℤ → Prop} {l : PC} (hr : ∀ e ∈ rules a l, respects B e)
    {m : ℕ} (hm : 0 < m) (hs : regs m = s) :
    ∃ n : ℕ, 0 < n ∧ regs n = t ∧ (B (a::l) m ↔ B l n) := by
  induction he generalizing m l with
  | skip =>
    refine ⟨m,hm,hs,?_⟩
    simpa [same] using hr (same (.skip::l) l) (by simp [rules]) m
  | inc s i =>
    refine ⟨prime i*m, Nat.mul_pos (prime_pos i) hm, by rw [mul_regs hm,hs],?_⟩
    simpa [up] using hr (up i l) (by simp [rules]) m
  | @pair s t u a b _ _ ih ih' =>
    obtain ⟨n,hn,ht,h1⟩ := ih (l := b::l) (fun e h => hr _ (by simp [rules,h])) hm hs
    obtain ⟨k,hk,hu,h2⟩ := ih' (l := l) (fun e h => hr _ (by simp [rules,h])) hn ht
    refine ⟨k,hk,hu,Iff.trans ?_ (h1.trans h2)⟩
    simpa [same] using hr (same (.seq a b::l) (a::b::l)) (by simp [rules]) m
  | @done s i a h0 =>
    have hnd : ¬ prime i ∣ m := fun hd => by
      have h1 := (at_prime hm i).mpr hd
      rw [hs,h0] at h1; omega
    have hb : m % prime i ∈ Finset.Ico 1 (prime i) :=
      Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hnd),
        Nat.mod_lt _ (prime_pos _)⟩
    have h := hr (exitAt i a l (m % prime i)) (by
      rw [rules]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)))
      (m / prime i : ℕ)
    have hcast : (prime i:ℤ) * ((m / prime i:ℕ):ℤ) + (↑(m % prime i:ℕ):ℤ) = m := by
      exact_mod_cast (show prime i * (m / prime i) + m % prime i = m by
        rw [add_comm,Nat.mod_add_div])
    exact ⟨m,hm,hs,by simpa only [exitAt,hcast] using h⟩
  | @step s t u i a h0 _ _ ih ih' =>
    obtain ⟨z,hz⟩ := (at_prime hm i).mp (by rw [hs]; exact h0)
    have hz' : 0 < z := Nat.pos_of_ne_zero (fun he => by simp [he] at hz; omega)
    have he : regs z = decAt s i := by rw [← hs,hz,div_regs hz']
    obtain ⟨n,hn,ht,h1⟩ := ih (l := .loop i a::l) (fun e h => hr _ (by simp [rules,h])) hz' he
    obtain ⟨k,hk,hu,h2⟩ := ih' hr hn ht
    refine ⟨k,hk,hu,Iff.trans ?_ (h1.trans h2)⟩
    rw [hz]
    simpa [down] using hr (down i a l) (by simp [rules]) z

def finish : Edge := ⟨[],[],1,0,1,1,by decide,by decide⟩
def chart (a : Prog) := insert finish (rules a [])

theorem chart_valid (a : Prog) : ∀ e ∈ chart a, respects accepts e := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl|h
  · simp [finish,respects,accepts,endsAt]
  · exact rules_valid _ _ _ h

theorem chart_forces {a : Prog} {B : PC → ℤ → Prop} (h : ∀ e ∈ chart a, respects B e)
    (h0 : B [] 0) {x : ℕ} (he : ∃ t, Exec a (initMem x) t) :
    B [a] (↑(prime 0 ^ x : ℕ)) := by
  obtain ⟨_,hr⟩ := he
  obtain ⟨n,_,_,h'⟩ := rules_exec hr (l := []) (B := B)
    (fun _ hh => h _ (Finset.mem_insert_of_mem hh)) (pow_pos (prime_pos 0) x) (init_regs x)
  apply h'.mpr
  clear h'
  suffices ∀ m : ℕ, B [] m from this n
  intro m
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have h1 := h finish (by simp [chart]) m
    simp [finish] at h1
    simpa using h1.mp ih

theorem accepts_init (a : Prog) (x : ℕ) :
    accepts [a] (↑(prime 0 ^ x : ℕ)) ↔ ∃ t, Exec a (initMem x) t := by
  have h := pow_pos (prime_pos 0) x
  have hp : (0:ℤ) < ↑(prime 0 ^ x:ℕ) := by exact_mod_cast h
  unfold accepts
  rw [Int.toNat_natCast,init_regs,imp_iff_right hp]; simp [endsAt]

end Kourovka1256.Machine
