import Mathlib

/-! Exact arithmetic for the odd-dimensional Fourier threshold.
UNVERIFIED. No floating point square roots or numerical assumptions. -/
namespace GoldStrongD.Threshold

/-- At n = 2*l+3, the Walsh bound is W = 2^(l+3).
If 3*k ≤ l, the Fourier numerator is strictly positive. -/
theorem numerator_positive (k l : ℕ) (hl : 3*k ≤ l) :
    0 < (2 : ℤ)^(2*l+3) - ((2 : ℤ)^(3*k) - 2^k)*2^(l+3) := by
  have hpN : (2 : ℕ)^(3*k) ≤ 2^l := Nat.pow_le_pow_right (by decide) hl
  have hp : (2 : ℤ)^(3*k) ≤ 2^l := by exact_mod_cast hpN
  have hm : 0 < (2 : ℤ)^k := by positivity
  have hw : 0 < (2 : ℤ)^(l+3) := by positivity
  have he : (2 : ℤ)^(2*l+3) = 2^l * 2^(l+3) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, ← sub_mul]
  exact mul_pos (by linarith) hw

/-- Every integer whose square is bounded by 8q lies in [-W,W]. -/
theorem integer_walsh_lower (l : ℕ) (S : ℤ)
    (hS : S*S ≤ 8*(2 : ℤ)^(2*l+3)) : -(2 : ℤ)^(l+3) ≤ S := by
  have hw : 0 < (2 : ℤ)^(l+3) := by positivity
  have he : (2 : ℤ)^(l+3) * 2^(l+3) = 8*(2 : ℤ)^(2*l+3) := by
    rw [← pow_add]
    rw [show l+3+(l+3) = 3+(2*l+3) by omega, pow_add]
    norm_num
  by_contra! h
  have hprod : 0 < (-(2 : ℤ)^(l+3)-S)*((2 : ℤ)^(l+3)-S) := by
    apply mul_pos <;> linarith
  nlinarith

/-- The original n ≥ 6k+3 threshold implies the half-dimension bound. -/
theorem half_dimension (n k : ℕ) (hodd : n % 2 = 1) (hn : 6*k+3 ≤ n) :
    ∃ l : ℕ, n = 2*l+3 ∧ 3*k ≤ l := by
  refine ⟨(n-3)/2, ?_, ?_⟩ <;> omega

end GoldStrongD.Threshold
