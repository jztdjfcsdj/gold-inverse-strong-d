import GoldStrongD.Algebra
import GoldStrongD.Normalization

/-! R11 §2.1. Parametrization of the common derivative fibers.
This file is UNVERIFIED; the finite-field automorphism hypotheses still have
 to be instantiated for the actual Gold exponent. -/
namespace GoldStrongD.Parameterization

variable {K : Type*} [Field K]

def g (σ : K ≃+* K) (x : K) : K := x * σ x

def derivative (σ : K ≃+* K) (u y : K) : K := g σ (y+u) + g σ y

theorem derivative_expand (h2 : (2 : K) = 0) (σ : K ≃+* K) (u y : K) :
    derivative σ u y = u * σ y + σ u * y + g σ u := by
  exact GoldStrongD.derivative_identity h2 σ y u

/-- Determinant nonvanishing is a consequence of the fixed field of σ². -/
theorem determinant_ne (σ : K ≃+* K)
    (hfix : ∀ x : K, σ (σ x) = x → x = 0 ∨ x = 1)
    {r s : K} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) :
    σ (σ r)/r - σ (σ s)/s ≠ 0 := by
  intro he
  have he' := sub_eq_zero.mp he
  have hc : σ (σ r)*s = σ (σ s)*r := (div_eq_div_iff hr hs).mp he'
  have hss : σ (σ s) ≠ 0 := by
    intro h
    apply hs
    exact σ.injective (σ.injective (by simpa using h))
  have hf : σ (σ (r/s)) = r/s := by
    simp only [map_div₀]
    exact (div_eq_div_iff hss hs).mpr (by simpa [mul_comm] using hc)
  rcases hfix _ hf with h | h
  · exact hr ((div_eq_iff hs).mp h |>.trans (zero_mul s))
  · exact hrs ((div_eq_iff hs).mp h |>.trans (one_mul s))

/-- In characteristic two, the common derivative equation is the second row
of a nonsingular two-by-two system, after choosing the first row t. -/
theorem derivative_iff (h2 : (2 : K) = 0) (σ : K ≃+* K)
    (r s t y z : K) (ht : r*y+s*z=t) :
    derivative σ (σ r) y = derivative σ (σ s) z ↔
    σ (σ r)*y + σ (σ s)*z = σ t + g σ (σ r) + g σ (σ s) := by
  have ht' := congrArg σ ht
  simp only [map_add, map_mul] at ht'
  rw [derivative_expand h2, derivative_expand h2]
  constructor <;> intro h
  · linear_combination h - ht' + (σ (σ s)*z - g σ (σ r) + σ s * σ z - σ t)*h2
  · linear_combination h + ht' + (-σ (σ s)*z + g σ (σ r) - σ s * σ z + σ t)*h2

/-- Explicit affine parametrization using only a field automorphism. -/
def Y (σ : K ≃+* K) (r s t : K) : K :=
  let A := σ (σ r)/r
  let B := σ (σ s)/s
  let U := σ t + g σ (σ r) + g σ (σ s)
  (U - B*t)/(r*(A-B))

def Z (σ : K ≃+* K) (r s t : K) : K :=
  let A := σ (σ r)/r
  let B := σ (σ s)/s
  let U := σ t + g σ (σ r) + g σ (σ s)
  (A*t - U)/(s*(A-B))

theorem parameter_spec (h2 : (2 : K) = 0) (σ : K ≃+* K)
    (r s t : K) (hr : r ≠ 0) (hs : s ≠ 0)
    (hD : σ (σ r)/r - σ (σ s)/s ≠ 0) :
    r*Y σ r s t + s*Z σ r s t = t ∧
    derivative σ (σ r) (Y σ r s t) = derivative σ (σ s) (Z σ r s t) := by
  have h := Algebra.solve_system r s (σ (σ r)/r) (σ (σ s)/s) t
    (σ t + g σ (σ r) + g σ (σ s)) hr hs hD
  change r*Y σ r s t+s*Z σ r s t=t ∧
    (σ (σ r)/r)*r*Y σ r s t+(σ (σ s)/s)*s*Z σ r s t = _ at h
  refine ⟨h.1, (derivative_iff h2 σ r s t _ _ h.1).mpr ?_⟩
  simpa only [div_mul_cancel₀ _ hr, div_mul_cancel₀ _ hs] using h.2

theorem parameter_unique (h2 : (2 : K) = 0) (σ : K ≃+* K)
    (r s t y z : K) (hr : r ≠ 0) (hs : s ≠ 0)
    (hD : σ (σ r)/r - σ (σ s)/s ≠ 0)
    (ht : r*y+s*z=t) (hd : derivative σ (σ r) y = derivative σ (σ s) z) :
    y = Y σ r s t ∧ z = Z σ r s t := by
  have hp := parameter_spec h2 σ r s t hr hs hD
  apply Algebra.system_unique r s (σ (σ r)/r) (σ (σ s)/s) t
    (σ t + g σ (σ r) + g σ (σ s)) y z (Y σ r s t) (Z σ r s t) hr hs hD ht
  · simpa only [div_mul_cancel₀ _ hr, div_mul_cancel₀ _ hs] using
      (derivative_iff h2 σ r s t y z ht).mp hd
  · exact hp.1
  · simpa only [div_mul_cancel₀ _ hr, div_mul_cancel₀ _ hs] using
      (derivative_iff h2 σ r s t _ _ hp.1).mp hp.2

/-- Exact bijection, not merely a map from parameters into solutions. -/
def parameterEquiv (h2 : (2 : K) = 0) (σ : K ≃+* K)
    (r s : K) (hr : r ≠ 0) (hs : s ≠ 0)
    (hD : σ (σ r)/r - σ (σ s)/s ≠ 0) :
    K ≃ {yz : K × K // derivative σ (σ r) yz.1 = derivative σ (σ s) yz.2} where
  toFun t := ⟨(Y σ r s t, Z σ r s t), (parameter_spec h2 σ r s t hr hs hD).2⟩
  invFun yz := r*yz.val.1+s*yz.val.2
  left_inv t := (parameter_spec h2 σ r s t hr hs hD).1
  right_inv yz := by
    obtain ⟨hy,hz⟩ := parameter_unique h2 σ r s _ yz.val.1 yz.val.2 hr hs hD rfl yz.property
    apply Subtype.ext
    exact Prod.ext hy.symm hz.symm

end GoldStrongD.Parameterization
