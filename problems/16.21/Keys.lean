module
public import Boxes
@[expose] public section
namespace KV.Box

-- Last columns use the recurrence coefficients, not the polynomial coefficients.
def duo (a b : ℕ) : Box :=
  ⟨0,a,0,0, 1,b,0,0, 0,0,0,a, 0,0,1,b⟩

def line (p a : ℕ) : Box :=
  ⟨a,0,0,0, 0,a,0,0, 0,0,0,p-1, 0,0,1,(2*a)%p⟩

def cube (p a b : ℕ) : Box :=
  ⟨a,0,0,0, 0,0,0,a, 0,1,0,((p-1)*a*b)%p, 0,0,1,b⟩

def quart (p b c d : ℕ) : Box :=
  ⟨0,0,0,p-1, 1,0,0,b, 0,1,0,c, 0,0,1,d⟩

structure Check (p : ℕ) (A : Box) : Prop where
  two : ∀ (a : Fin (p-1)) (b : Fin p), Good p A (duo (a.val+1) b.val)
  one : ∀ (a : Fin (p-1)), Good p A (line p (a.val+1))
  three : ∀ (a : Fin (p-1)) (b : Fin p), Good p A (cube p (a.val+1) b.val)
  four : ∀ (b c d : Fin p), Good p A (quart p b.val c.val d.val)

def Table (p : ℕ) := ∀ (a : Fin (p-1)) (b : Fin p), Check p (duo (a.val+1) b.val)
