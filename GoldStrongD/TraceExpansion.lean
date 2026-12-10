import GoldStrongD.Radical
import GoldStrongD.Parameterization

/-! R11 §2.3–2.5: expand the Gold map of an affine Frobenius expression.
The result separates the two quadratic coefficients from the additive part.
UNVERIFIED: Lean execution is pending. -/
namespace GoldStrongD.TraceExpansion
open GoldStrongD.Parameterization
variable {K : Type*} [Field K] [Fintype K]

def affine (σ : K ≃+* K) (A B C t : K) : K := A * σ t + B*t + C

def P (σ : K ≃+* K) (a A B : K) : K := a*B*σ A

def Q (σ : K ≃+* K) (a A B : K) : K :=
  σ.symm (a*A*σ A) + a*B*σ B

def remainder (σ : K ≃+* K) (a A B C t : K) : K :=
  a*(A*σ B*(σ t)^2 + A*σ C*σ t + B*σ C*t +
    C*σ A*σ (σ t) + C*σ B*σ t)

/-- All remaining variable terms are additive, including the square term. -/
def linearPart (h2 : (2 : K) = 0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (a A B C : K) : K →+ ZMod 2 where
  toFun t := T (remainder σ a A B C t)
  map_zero' := by simp [remainder]
  map_add' x y := by
    have he : remainder σ a A B C (x+y) =
        remainder σ a A B C x + remainder σ a A B C y := by
      simp only [remainder, map_add]
      linear_combination (a*A*σ B*σ x*σ y)*h2
    rw [he, map_add]

/-- The quadratic coefficient of t σ²(t) is precisely a B σ(A). -/
theorem expand (h2 : (2 : K) = 0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x) = T x) (a A B C t : K) :
    T (a*g σ (affine σ A B C t)) =
      Radical.f σ T (P σ a A B) (Q σ a A B)
        (linearPart h2 σ T a A B C) (T (a*C*σ C)) t := by
  have he : a*g σ (affine σ A B C t) =
      a*A*σ A*σ t*σ (σ t) + a*B*σ A*t*σ (σ t) +
      a*B*σ B*t*σ t + remainder σ a A B C t + a*C*σ C := by
    simp only [g, affine, remainder, map_add, map_mul]
    ring
  have hs : T (a*A*σ A*σ t*σ (σ t)) =
      T (σ.symm (a*A*σ A)*t*σ t) := by
    simpa only [map_mul, mul_assoc] using
      (Radical.trace_shift σ T hT (a*A*σ A) (t*σ t))
  rw [he]
  unfold Radical.f P Q
  change _ = T (_ + _) + T (remainder σ a A B C t) + T (a*C*σ C)
  have hq : (σ.symm (a*A*σ A) + a*B*σ B)*t*σ t =
      σ.symm (a*A*σ A)*t*σ t + a*B*σ B*t*σ t := by ring
  rw [hq]
  simp only [map_add, hs]
  abel

/-- Combining both Gold terms and any additive difference character does not
change the formula for the leading quadratic coefficient. -/
theorem expand_pair (h2 : (2 : K) = 0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x) = T x)
    (a b A B C A' B' C' : K) (L : K →+ ZMod 2) (c : ZMod 2) (t : K) :
    T (a*g σ (affine σ A B C t)) + T (b*g σ (affine σ A' B' C' t)) + L t + c =
      Radical.f σ T (P σ a A B + P σ b A' B')
        (Q σ a A B + Q σ b A' B')
        (linearPart h2 σ T a A B C + linearPart h2 σ T b A' B' C' + L)
        (T (a*C*σ C) + T (b*C'*σ C') + c) t := by
  rw [expand h2 σ T hT, expand h2 σ T hT]
  unfold Radical.f
  simp only [add_mul, map_add, AddMonoidHom.add_apply]
  abel

/-- Nondegeneracy of the trace pairing needs only T(1) = 1. -/
theorem nondegenerate_of_one (T : K →+ ZMod 2) (h1 : T 1 = 1)
    (a : K) (h : ∀ t : K, T (a*t) = 0) : a = 0 := by
  by_contra ha
  have hz := h a⁻¹
  rw [mul_inv_cancel₀ ha, h1] at hz
  exact one_ne_zero hz

/-- End-to-end mixed character bound for the explicit affine Gold terms.
The coefficient nonvanishing is the remaining good-direction obligation. -/
theorem mixed_bound (h2 : (2 : K) = 0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x) = T x) (h1 : T 1 = 1)
    (hfix : ∀ x : K, σ x = x → x = 0 ∨ x = 1)
    (a b A B C A' B' C' : K) (L : K →+ ZMod 2) (c : ZMod 2)
    (hP : P σ a A B + P σ b A' B' ≠ 0)
    (m : ℕ) (hc : Fintype.card K = 2^(2*m+1)) :
    let S := ∑ t : K, Walsh.sign (T (a*g σ (affine σ A B C t)) +
      T (b*g σ (affine σ A' B' C' t)) + L t + c)
    S*S ≤ 8*(Fintype.card K : ℤ) := by
  dsimp only
  simp_rw [expand_pair h2 σ T hT]
  exact Radical.gold_quadratic_walsh_bound σ T hT hfix (nondegenerate_of_one T h1)
    _ _ hP _ _ m hc

end GoldStrongD.TraceExpansion
