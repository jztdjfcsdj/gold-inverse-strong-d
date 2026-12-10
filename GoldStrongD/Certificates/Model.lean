import Mathlib

namespace GoldStrongD.Certificates

/-- Fixed-width binary polynomial addition. Pure recursive arithmetic so that
    ordinary kernel reduction can check the certificate without native_decide. -/
def xorN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (a%2+b%2)%2 + 2*xorN n (a/2) (b/2)

/-- p is the low part of the monic modulus X^n + p(X). -/
def xtime (n p a : Nat) : Nat :=
  if 2*a < 2^n then 2*a else xorN n (2*a % 2^n) p

def mulLoop (n p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | t+1, a, b => xorN n (if b%2=1 then a else 0)
      (mulLoop n p t (xtime n p a) (b/2))

def mul (n p a b : Nat) : Nat := mulLoop n p n a b

def frob (n p : Nat) : Nat → Nat → Nat
  | 0, a => a
  | i+1, a => let x := frob n p i a; mul n p x x

def gold (n p i a : Nat) : Nat := mul n p (frob n p i a) a

def dotN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => ((a%2)*(b%2)+dotN n (a/2) (b/2))%2

def xor4 (n a b c d : Nat) : Nat := xorN n (xorN n (xorN n a b) c) d

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def zeroQuad : Quad := ⟨0,0,0,0⟩

def witnessAt (rows : List Quad) (a : Nat) (e : Bool) : Quad :=
  rows.getD (2*a + (if e then 1 else 0)) zeroQuad

/-- The four y's are Gold preimages, with total 1.  Their images x are
    distinct, have total 0, and lie in the indicated coordinate hyperplane.
    The field-isomorphism bridge from this model to an arbitrary K is pending. -/
abbrev Valid (n p i a : Nat) (e : Bool) (w : Quad) : Prop :=
  let x₁ := gold n p i w.a
  let x₂ := gold n p i w.b
  let x₃ := gold n p i w.c
  let x₄ := gold n p i w.d
  let bit : Nat := if e then 1 else 0
  w.a < w.b ∧ w.b < w.c ∧ w.c < w.d ∧ w.d < 2^n ∧
  xor4 n w.a w.b w.c w.d = 1 ∧
  x₁ < 2^n ∧ x₂ < 2^n ∧ x₃ < 2^n ∧ x₄ < 2^n ∧
  x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧
  xor4 n x₁ x₂ x₃ x₄ = 0 ∧
  dotN n a x₁ = bit ∧ dotN n a x₂ = bit ∧ dotN n a x₃ = bit ∧ dotN n a x₄ = bit

end GoldStrongD.Certificates
