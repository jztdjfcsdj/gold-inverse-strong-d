import Mathlib

namespace GoldStrongD.Algebra

variable {K : Type*} [Field K]

/-- This hypothesis is exactly the characteristic-two identity, not an extra
    structural hypothesis on Gold functions. -/
theorem add_self_eq_zero (h2 : (2 : K) = 0) (x : K) : x + x = 0 := by
  calc
    x + x = 2 * x := by ring
    _ = 0 := by rw [h2, zero_mul]

theorem eq_of_add_eq_zero (h2 : (2 : K) = 0) {a b : K} (h : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [add_self_eq_zero h2 b, add_zero]
    _ = (a + b) + b := by ring
    _ = b := by rw [h, zero_add]

/-- R11 §2.1: one repeated output candidate forces zero total color. -/
theorem repeated_pair (h2 : (2 : K) = 0) {G : K → K}
    (hG : Function.Injective G) {a b c d : K} (hab : a = b)
    (hx : G a + G b + G c + G d = 0) : a + b + c + d = 0 := by
  subst b
  rw [add_self_eq_zero h2 (G a), zero_add] at hx
  have hcd : c = d := hG (eq_of_add_eq_zero h2 hx)
  subst d
  rw [add_self_eq_zero h2 a, zero_add, add_self_eq_zero h2 c]

/-- The ordinary 2-by-2 linear system underlying R11 §2.1.
    Using subtraction works over every field; in characteristic two it is addition. -/
theorem solve_system (r s A B T U : K)
    (hr : r ≠ 0) (hs : s ≠ 0) (hAB : A - B ≠ 0) :
    let y := (U - B*T)/(r*(A-B))
    let z := (A*T - U)/(s*(A-B))
    r*y + s*z = T ∧ A*r*y + B*s*z = U := by
  dsimp
  constructor <;> field_simp [hr, hs, hAB] <;> ring

theorem system_unique (r s A B T U y z y' z' : K)
    (hr : r ≠ 0) (hs : s ≠ 0) (hAB : A - B ≠ 0)
    (hT : r*y+s*z=T) (hU : A*r*y+B*s*z=U)
    (hT' : r*y'+s*z'=T) (hU' : A*r*y'+B*s*z'=U) : y=y' ∧ z=z' := by
  have hy : (r*(A-B))*(y-y')=0 := by
    linear_combination hU - hU' - B*hT + B*hT'
  have hz : (s*(A-B))*(z-z')=0 := by
    linear_combination A*hT - A*hT' - hU + hU'
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (mul_ne_zero hr hAB)),
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hs hAB))⟩

/-- Last strict positivity step of R11 §2.6, independently of the character estimate. -/
theorem positive_numerator (q m W : ℝ) (hm : 0 < m) (hW : 0 < W)
    (hq : m^3 * W ≤ q) : 0 < q - (m^3-m)*W := by
  have hp : 0 < m*W := mul_pos hm hW
  nlinarith only [hq, hp]

end GoldStrongD.Algebra
