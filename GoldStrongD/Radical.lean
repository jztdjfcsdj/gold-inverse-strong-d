import GoldStrongD.SkewKernel
import GoldStrongD.Walsh
import GoldStrongD.Algebra

/-! R11 §2.5: explicit trace polarization and fourth-degree kernel bound.
UNVERIFIED: the concrete finite-field trace and Frobenius instances are pending. -/
namespace GoldStrongD.Radical
open GoldStrongD.SkewKernel
variable {K : Type*} [Field K] [Fintype K]

/-- Move a Frobenius factor from one trace argument to the other. -/
theorem trace_shift (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x) = T x) (a b : K) :
    T (a * σ b) = T (σ.symm a * b) := by
  calc
    _ = T (σ (σ.symm a * b)) := by simp
    _ = _ := hT _

def coeff (σ : K ≃+* K) (P Q x : K) : K :=
  P * σ (σ x) + σ.symm (σ.symm (P*x)) + Q * σ x + σ.symm (Q*x)

def polar (σ : K ≃+* K) (T : K →+ ZMod 2) (P Q x : K) : K →+ ZMod 2 where
  toFun t := T (coeff σ P Q x * t)
  map_zero' := by simp
  map_add' a b := by rw [mul_add, map_add]

def poly (σ : K ≃+* K) (P Q : K) : Twisted K :=
  .cons P (.cons (σ Q) (.cons 0 (.cons (σ (σ Q)) (.base (σ (σ P))))))

theorem poly_eval (σ : K ≃+* K) (P Q x : K) :
    (poly σ P Q).eval σ x = σ (σ (coeff σ P Q x)) := by
  simp only [poly, Twisted.eval, coeff, map_add, map_mul, RingEquiv.apply_symm_apply]
  ring

theorem radical_eq_roots (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hn : ∀ a : K, (∀ t : K, T (a*t) = 0) → a = 0) (P Q : K) :
    Walsh.radical (polar σ T P Q) = roots σ (poly σ P Q) := by
  classical
  ext x
  rw [mem_roots, poly_eval]
  simp only [Walsh.radical, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hz : coeff σ P Q x = 0 := hn _ (fun t => by
      have ht := congrArg (fun f : K →+ ZMod 2 => f t) h
      exact ht)
    simp [hz]
  · intro h
    have hz : coeff σ P Q x = 0 := σ.injective (σ.injective (by simpa using h))
    ext t
    change T (coeff σ P Q x * t) = 0
    simp [hz]

theorem radical_card_le (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hfix : ∀ x : K, σ x = x → x = 0 ∨ x = 1)
    (hn : ∀ a : K, (∀ t : K, T (a*t) = 0) → a = 0)
    (P Q : K) (hP : P ≠ 0) : (Walsh.radical (polar σ T P Q)).card ≤ 16 := by
  rw [radical_eq_roots σ T hn]
  have hl : (poly σ P Q).lead ≠ 0 := by
    change σ (σ P) ≠ 0
    intro h
    apply hP
    exact σ.injective (σ.injective (by simpa using h))
  have hh := card_roots_le σ hfix (poly σ P Q) hl
  exact hh

/-- The two quadratic monomials from R11, with any additive affine term. -/
def f (σ : K ≃+* K) (T : K →+ ZMod 2) (P Q : K)
    (L : K →+ ZMod 2) (c : ZMod 2) (x : K) : ZMod 2 :=
  T (P*x*σ (σ x) + Q*x*σ x) + L x + c

theorem polarization (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x) = T x) (P Q : K)
    (L : K →+ ZMod 2) (c : ZMod 2) (x t : K) :
    f σ T P Q L c (t+x) = f σ T P Q L c t + f σ T P Q L c x +
      f σ T P Q L c 0 + polar σ T P Q x t := by
  have hcross : T (P*t*σ (σ x) + P*x*σ (σ t) + Q*t*σ x + Q*x*σ t) =
      T (coeff σ P Q x * t) := by
    rw [show coeff σ P Q x * t = P*t*σ (σ x) +
        σ.symm (σ.symm (P*x))*t + Q*t*σ x + σ.symm (Q*x)*t by unfold coeff; ring]
    simp only [map_add]
    rw [trace_shift σ T hT (P*x) (σ t), trace_shift σ T hT (σ.symm (P*x)) t,
      trace_shift σ T hT (Q*x) t]
  have he : P*(t+x)*σ (σ (t+x)) + Q*(t+x)*σ (t+x) =
      (P*t*σ (σ t)+Q*t*σ t)+(P*x*σ (σ x)+Q*x*σ x)+
      (P*t*σ (σ x)+P*x*σ (σ t)+Q*t*σ x+Q*x*σ t) := by
    simp only [map_add]
    ring
  unfold f
  change _ = _ + T (coeff σ P Q x*t)
  rw [he, map_add, map_add, hcross, map_add L]
  simp only [map_zero, mul_zero, zero_add, add_zero]
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination -(c * h2)

/-- End-to-end character estimate once the trace representation is obtained. -/
theorem gold_quadratic_walsh_bound (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x) = T x)
    (hfix : ∀ x : K, σ x = x → x = 0 ∨ x = 1)
    (hn : ∀ a : K, (∀ t : K, T (a*t) = 0) → a = 0)
    (P Q : K) (hP : P ≠ 0) (L : K →+ ZMod 2) (c : ZMod 2)
    (m : ℕ) (hc : Fintype.card K = 2^(2*m+1)) :
    (∑ t : K, Walsh.sign (f σ T P Q L c t)) *
      (∑ t : K, Walsh.sign (f σ T P Q L c t)) ≤ 8 * (Fintype.card K : ℤ) := by
  exact Walsh.square_le_eight_card (f σ T P Q L c) (polar σ T P Q)
    (polarization σ T hT P Q L c) m hc (radical_card_le σ T hfix hn P Q hP)

end GoldStrongD.Radical
