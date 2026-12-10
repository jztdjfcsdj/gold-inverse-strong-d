import GoldStrongD.Normalization
import Mathlib.FieldTheory.Finite.GaloisField

/-! Shared elementary coordinate changes; independent of the analytic chain. -/
namespace GoldStrongD.LinearTransport
variable {K : Type*} [Field K] [Algebra (ZMod 2) K]
noncomputable section

/-- Pullback by an invertible linear map preserves dimension. -/
def pullEquiv (e : K ≃ₗ[ZMod 2] K) (U : Submodule (ZMod 2) K) :
    U.comap e.toLinearMap ≃ₗ[ZMod 2] U where
  toFun x := ⟨e x,x.property⟩
  invFun x := ⟨e.symm x, by change e (e.symm x) ∈ U; simpa using x.property⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

theorem pull_coset (e : K ≃ₗ[ZMod 2] K) (U : Submodule (ZMod 2) K) (p : K) :
    coset (U.comap e.toLinearMap) (e.symm p) = {x | e x ∈ coset U p} := by
  ext x
  change e (x-e.symm p) ∈ U ↔ e x-p ∈ U
  rw [map_sub,e.apply_symm_apply]

def mulEquiv (c : K) (hc : c≠0) : K ≃ₗ[ZMod 2] K where
  toFun x := c*x
  invFun x := c⁻¹*x
  left_inv x := by
    change c⁻¹ * (c * x) = x
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  right_inv x := by
    change c * (c⁻¹ * x) = x
    rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  map_add' x y := mul_add c x y
  map_smul' a x := by simp [Algebra.smul_def]; ring

theorem field_card_small [Fintype K] (n : ℕ) (hn : Module.finrank (ZMod 2) K=n) : Fintype.card K=2^n := by
  rw [← hn]
  exact (FiniteField.pow_finrank_eq_card 2 K).symm

end
end GoldStrongD.LinearTransport
