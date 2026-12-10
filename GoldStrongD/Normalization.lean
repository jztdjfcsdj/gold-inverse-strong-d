import GoldStrongD.Targets
import GoldStrongD.Algebra

namespace GoldStrongD

variable {K : Type*} [Field K]

theorem gold_mul (i : ℕ) (c x : K) : gold i (c*x) = gold i c * gold i x := by
  simp only [gold, mul_pow]

theorem inverse_scale {i : ℕ} {J : K → K} (hJ : IsGoldInverse i J) (c x : K) :
    J (gold i c * x) = c * J x := by
  calc
    J (gold i c * x) = J (gold i (c * J x)) := by rw [gold_mul, hJ.2 x]
    _ = c * J x := hJ.1 _

/-- Restore a nonzero color from color 1. The codimension-preservation
    theorem for the pullback of a coset is a separate remaining obligation. -/
theorem scale_four {i : ℕ} {J : K → K} {A : Set K} {c : K}
    (hJ : IsGoldInverse i J) (hc : c ≠ 0)
    (h : HasFour J {x | gold i c * x ∈ A} 1) : HasFour J A c := by
  rcases h with ⟨a,b,d,e,hd,ha,hb,hdA,he,hzero,hcolor⟩
  have hs : gold i c ≠ 0 := by
    unfold gold
    exact pow_ne_zero _ hc
  have inj : Function.Injective (fun x : K => gold i c * x) := by
    intro x y hxy
    change gold i c * x = gold i c * y at hxy
    have hz : gold i c * (x-y) = 0 := by rw [mul_sub, hxy, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)
  rcases hd with ⟨hab,had,hae,hbd,hbe,hde⟩
  refine ⟨gold i c*a, gold i c*b, gold i c*d, gold i c*e,
    ⟨fun h' => hab (inj h'), fun h' => had (inj h'), fun h' => hae (inj h'),
      fun h' => hbd (inj h'), fun h' => hbe (inj h'), fun h' => hde (inj h')⟩,
    ha,hb,hdA,he,?_,?_⟩
  · calc
      _ = gold i c * (a+b+d+e) := by ring
      _ = 0 := by rw [hzero, mul_zero]
  · simp only [inverse_scale hJ]
    calc
      _ = c * (J a + J b + J d + J e) := by ring
      _ = c := by rw [hcolor, mul_one]

/-- Derivative identity before specializing σ to Frobenius. -/
theorem derivative_identity (h2 : (2 : K) = 0) (σ : K ≃+* K) (y u : K) :
    (y+u)*σ (y+u) + y*σ y = u*σ y + σ u*y + u*σ u := by
  rw [map_add]
  linear_combination (y*σ y)*h2

end GoldStrongD
