import Mathlib

/-! R11 §2.5–2.6, integer character sums. UNVERIFIED. -/
namespace GoldStrongD.Walsh
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- A real-valued sign character, with integer range. -/
def sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := rfl
@[simp] theorem sign_one : sign 1 = -1 := by decide

theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> decide

theorem sign_sq (a : ZMod 2) : sign a * sign a = 1 := by
  fin_cases a <;> decide

/-- Translation of the summation variable on a finite group. -/
theorem sum_translate (f : V → ℤ) (a : V) : (∑ x : V, f (x+a)) = ∑ x : V, f x := by
  classical
  exact Equiv.sum_comp (Equiv.addRight a) f

theorem sum_char_eq_zero (L : V →+ ZMod 2) (h : ∃ x, L x ≠ 0) :
    (∑ x : V, sign (L x)) = 0 := by
  obtain ⟨a,ha⟩ := h
  have ha1 : L a = 1 := by
    have h' : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    exact (h' (L a)).resolve_left ha
  have hs := sum_translate (fun x : V => sign (L x)) a
  simp only [map_add, sign_add, ha1, sign_one, mul_neg, mul_one, Finset.sum_neg_distrib] at hs
  linarith

/-- Polarization of an affine quadratic function as an additive character in
its second variable. No choice of basis or bilinear-form rank is required. -/
noncomputable def radical (B : V → V →+ ZMod 2) : Finset V := by
  classical
  exact Finset.univ.filter fun x => B x = 0

/-- Exact square identity. The remaining scalar sum is an integer. -/
theorem square_identity (f : V → ZMod 2) (B : V → V →+ ZMod 2)
    (hB : ∀ x t, f (t+x) = f t + f x + f 0 + B x t) :
    (∑ t : V, sign (f t)) * (∑ t : V, sign (f t)) =
      (Fintype.card V : ℤ) * ∑ x ∈ radical B, sign (f x + f 0) := by
  classical
  calc
    _ = ∑ t : V, ∑ y : V, sign (f t) * sign (f y) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mul_sum]
    _ = ∑ t : V, ∑ x : V, sign (f t) * sign (f (x+t)) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (sum_translate (fun y : V => sign (f t) * sign (f y)) t).symm
    _ = ∑ x : V, ∑ t : V, sign (f x + f 0) * sign (B x t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro t ht
      rw [add_comm x t, hB x t]
      simp only [sign_add]
      calc
        _ = (sign (f t)*sign (f t)) * (sign (f x)*sign (f 0)*sign (B x t)) := by ring
        _ = _ := by rw [sign_sq, one_mul]
    _ = ∑ x : V, sign (f x + f 0) * (∑ t : V, sign (B x t)) := by
      simp only [Finset.mul_sum]
    _ = ∑ x : V, if B x = 0 then (Fintype.card V : ℤ)*sign (f x+f 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : B x = 0
      · simp [h, mul_comm]
      · have hn : ∃ t, B x t ≠ 0 := by
          by_contra hh
          push_neg at hh
          apply h
          ext t
          exact hh t
        simp [h, sum_char_eq_zero (B x) hn]
    _ = _ := by
      simp [radical, Finset.mul_sum, Finset.sum_filter, mul_ite]

/-- An unconditional square upper bound from the exact identity. -/
theorem square_le_card_radical (f : V → ZMod 2) (B : V → V →+ ZMod 2)
    (hB : ∀ x t, f (t+x) = f t + f x + f 0 + B x t) :
    (∑ t : V, sign (f t)) * (∑ t : V, sign (f t)) ≤
      (Fintype.card V : ℤ) * (radical B).card := by
  rw [square_identity f B hB]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _x ∈ radical B, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro x hx
      unfold sign
      split <;> norm_num
    _ = _ := by simp

/-- Divisibility of an integer square by a large odd power of two forces
more divisibility of its root. Natural-number version for easy arithmetic. -/
theorem two_pow_dvd_root (m z : ℕ) (h : 2^(2*m+1) ∣ z*z) : 2^(m+1) ∣ z := by
  induction m generalizing z with
  | zero =>
    norm_num at h ⊢
    exact (Nat.Prime.dvd_mul Nat.prime_two).mp h |>.elim id id
  | succ m ih =>
    have hp : 2 ∣ 2^(2*(m+1)+1) := by
      rw [pow_succ]
      exact ⟨2^(2*(m+1)), by ring⟩
    have hz : 2 ∣ z := ((Nat.Prime.dvd_mul Nat.prime_two).mp (hp.trans h)).elim id id
    obtain ⟨w,hw⟩ := hz
    obtain ⟨c,hc⟩ := h
    have he : 2^(2*(m+1)+1) = 4*2^(2*m+1) := by
      rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, pow_add]
      ring
    rw [hw, he] at hc
    have hc' : w*w = 2^(2*m+1)*c := by
      have ht : 4*(w*w) = 4*(2^(2*m+1)*c) := by
        calc
          _ = (2*w)*(2*w) := by ring
          _ = (4*2^(2*m+1))*c := hc
          _ = _ := by ring
      omega
    obtain ⟨d,hd⟩ := ih w ⟨c,hc'⟩
    refine ⟨d, ?_⟩
    rw [hw,hd,pow_succ]
    ring

/-- Integer-square sharpening: for q=2^(2m+1), q | z² and z²≤16q
imply z²≤8q, without an even-rank theorem. -/
theorem sharpen_nat (m z : ℕ) (hdiv : 2^(2*m+1) ∣ z*z)
    (hbound : z*z ≤ 16*2^(2*m+1)) : z*z ≤ 8*2^(2*m+1) := by
  obtain ⟨a,ha⟩ := two_pow_dvd_root m z hdiv
  have hpow : 2^(m+1)*2^(m+1) = 2*2^(2*m+1) := by
    rw [← pow_add, show m+1+(m+1) = (2*m+1)+1 by omega, pow_succ]
    ring
  have hz : z*z = 2^(2*m+1)*(2*(a*a)) := by
    rw [ha]
    calc
      _ = (2^(m+1)*2^(m+1))*(a*a) := by ring
      _ = _ := by rw [hpow]; ring
  have hle : 2*(a*a) ≤ 16 := by
    rw [hz, mul_comm 16] at hbound
    exact Nat.le_of_mul_le_mul_left hbound (by positivity)
  have ha2 : a ≤ 2 := by nlinarith
  have ha4 : a*a ≤ 4 := by nlinarith
  rw [hz, mul_comm 8]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The sharpened estimate for an odd-dimensional binary additive group.
This composes the exact character identity with the arithmetic lemma. -/
theorem square_le_eight_card (f : V → ZMod 2) (B : V → V →+ ZMod 2)
    (hB : ∀ x t, f (t+x) = f t + f x + f 0 + B x t)
    (m : ℕ) (hc : Fintype.card V = 2^(2*m+1))
    (hr : (radical B).card ≤ 16) :
    (∑ t : V, sign (f t)) * (∑ t : V, sign (f t)) ≤
      8 * (Fintype.card V : ℤ) := by
  classical
  let z : ℤ := ∑ t : V, sign (f t)
  change z*z ≤ 8 * (Fintype.card V : ℤ)
  have he : z*z = (Fintype.card V : ℤ) * ∑ x ∈ radical B, sign (f x + f 0) :=
    square_identity f B hB
  have hab := congrArg Int.natAbs he
  simp [Int.natAbs_mul] at hab
  rw [hc] at hab
  have hd : 2^(2*m+1) ∣ z.natAbs*z.natAbs := ⟨_, hab⟩
  have hcast : ((z.natAbs*z.natAbs : ℕ) : ℤ) = z*z := by
    rw [← Int.natAbs_mul, Int.natAbs_of_nonneg (mul_self_nonneg z)]
  have hbound : z*z ≤ 16*(Fintype.card V : ℤ) := by
    calc
      _ ≤ (Fintype.card V : ℤ) * (radical B).card := square_le_card_radical f B hB
      _ ≤ (Fintype.card V : ℤ) * 16 := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by positivity)
      _ = _ := by ring
  rw [← hcast, hc] at hbound
  have hb : z.natAbs*z.natAbs ≤ 16*2^(2*m+1) := by exact_mod_cast hbound
  have hs := sharpen_nat m z.natAbs hd hb
  have hs' : ((z.natAbs*z.natAbs : ℕ) : ℤ) ≤ (8*2^(2*m+1) : ℕ) := by exact_mod_cast hs
  rw [hcast] at hs'
  rw [hc]
  exact_mod_cast hs'

end GoldStrongD.Walsh
