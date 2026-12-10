import GoldStrongD.Parameterization

/-! Algebraic Gold permutation and four-point extraction, R11 §2.1–2.2.
    UNVERIFIED. The fixed-field hypothesis is discharged separately for Frobenius. -/
namespace GoldStrongD.GoldMap
open GoldStrongD.Parameterization
variable {K : Type*} [Field K]

/-- No exponent-gcd calculation is needed once the fixed field of σ² is known. -/
theorem g_injective (σ : K ≃+* K)
    (hfix : ∀ x : K, σ (σ x) = x → x = 0 ∨ x = 1) :
    Function.Injective (g σ) := by
  intro x y h
  by_cases hx : x = 0
  · subst x
    have hz : y * σ y = 0 := by simpa [g] using h.symm
    rcases mul_eq_zero.mp hz with hy | hy
    · exact hy.symm
    · exact (σ.injective (show σ y = σ 0 by simpa using hy)).symm
  by_cases hy : y = 0
  · subst y
    have hz : x * σ x = 0 := by simpa [g] using h
    rcases mul_eq_zero.mp hz with hz | hz
    · exact hz
    · exact σ.injective (show σ x = σ 0 by simpa using hz)
  have hsy : σ y ≠ 0 := fun hh => hy (σ.injective (by simpa using hh))
  have hz : (x/y) * σ (x/y) = 1 := by
    rw [map_div₀, ← mul_div_mul_comm]
    change x * σ x = y * σ y at h
    rw [h, div_self (mul_ne_zero hy hsy)]
  have hz' := congrArg σ hz
  simp only [map_mul, map_one] at hz'
  have hsz : σ (x/y) ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hz
    exact zero_ne_one hz
  have hf : σ (σ (x/y)) = x/y := by
    apply mul_left_cancel₀ hsz
    calc
      σ (x/y) * σ (σ (x/y)) = 1 := hz'
      _ = σ (x/y) * (x/y) := by rw [mul_comm]; exact hz.symm
  rcases hfix _ hf with h0 | h1
  · exact False.elim (hx ((div_eq_iff hy).mp h0 |>.trans (zero_mul y)))
  · exact ((div_eq_iff hy).mp h1).trans (one_mul y)

theorem g_bijective [Finite K] (σ : K ≃+* K)
    (hfix : ∀ x : K, σ (σ x) = x → x = 0 ∨ x = 1) :
    Function.Bijective (g σ) := by
  have hi := g_injective σ hfix
  exact ⟨hi, Finite.surjective_of_injective hi⟩

/-- Formula for the image of the common derivative pair. -/
theorem sum_images_zero (h2 : (2 : K) = 0) (σ : K ≃+* K)
    (u v y z : K) (hd : derivative σ u y = derivative σ v z) :
    g σ y + g σ (y+u) + g σ z + g σ (z+v) = 0 := by
  change g σ (y+u) + g σ y = g σ (z+v) + g σ z at hd
  calc
    _ = (g σ (z+v) + g σ z) + (g σ (z+v) + g σ z) := by
      calc
        _ = (g σ (y+u) + g σ y) + (g σ (z+v) + g σ z) := by ring
        _ = _ := by rw [hd]
    _ = 0 := Algebra.add_self_eq_zero h2 _

theorem sum_preimages_one (h2 : (2 : K) = 0) (u y z : K) :
    y + (y+u) + z + (z+(u+1)) = 1 := by
  linear_combination (y+z+u)*h2

/-- Any repeated pair contradicts the nonzero preimage sum, since g is injective. -/
theorem four_distinct (h2 : (2 : K) = 0) (σ : K ≃+* K)
    (hi : Function.Injective (g σ)) (a b c d : K)
    (hs : g σ a + g σ b + g σ c + g σ d = 0)
    (hc : a+b+c+d = 1) :
    DistinctFour (g σ a) (g σ b) (g σ c) (g σ d) := by
  have aux (w x y z : K) (he : g σ w = g σ x)
      (hs' : g σ w + g σ x + g σ y + g σ z = 0)
      (hc' : w+x+y+z=1) : False := by
    have hz := Algebra.repeated_pair h2 hi (hi he) hs'
    exact zero_ne_one (hz.symm.trans hc')
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h; exact aux a b c d h hs hc
  · intro h; exact aux a c b d h (by linear_combination hs) (by linear_combination hc)
  · intro h; exact aux a d b c h (by linear_combination hs) (by linear_combination hc)
  · intro h; exact aux b c a d h (by linear_combination hs) (by linear_combination hc)
  · intro h; exact aux b d a c h (by linear_combination hs) (by linear_combination hc)
  · intro h; exact aux c d a b h (by linear_combination hs) (by linear_combination hc)

/-- Membership in an affine fiber is equivalent to two base points and the
common derivative satisfying its homogeneous equation. Works for any additive map. -/
theorem affine_constraints (h2 : (2 : K) = 0) (σ : K ≃+* K)
    {C : Type*} [AddCommGroup C] (L : K →+ C) (eps : C)
    (u v y z : K) (hd : derivative σ u y = derivative σ v z) :
    (L (g σ y) = eps ∧ L (g σ z) = eps ∧ L (derivative σ u y) = 0) ↔
    (L (g σ y) = eps ∧ L (g σ (y+u)) = eps ∧
      L (g σ z) = eps ∧ L (g σ (z+v)) = eps) := by
  have hs (a : K) : L a + L a = 0 := by
    rw [← map_add, Algebra.add_self_eq_zero h2, map_zero]
  have hy : L (derivative σ u y) = L (g σ (y+u)) + L (g σ y) := by
    unfold derivative; rw [map_add]
  have hz : L (derivative σ u y) = L (g σ (z+v)) + L (g σ z) := by
    rw [hd]; unfold derivative; rw [map_add]
  constructor
  · rintro ⟨hY,hZ,hW⟩
    have hy' : L (g σ (y+u)) = eps := by
      calc
        _ = L (g σ (y+u)) + (L (g σ y)+L (g σ y)) := by rw [hs, add_zero]
        _ = L (derivative σ u y) + L (g σ y) := by rw [hy, add_assoc]
        _ = eps := by rw [hW, zero_add, hY]
    have hz' : L (g σ (z+v)) = eps := by
      calc
        _ = L (g σ (z+v)) + (L (g σ z)+L (g σ z)) := by rw [hs, add_zero]
        _ = L (derivative σ u y) + L (g σ z) := by rw [hz, add_assoc]
        _ = eps := by rw [hW, zero_add, hZ]
    exact ⟨hY,hy',hZ,hz'⟩
  · rintro ⟨hY,hy',hZ,hz'⟩
    refine ⟨hY,hZ,?_⟩
    rw [hy, hy', ← hY]
    exact hs _

/-- The color-one extraction step of R11, with an actual inverse and no
assumption that the output points are distinct. -/
theorem extract_four (h2 : (2 : K) = 0) (σ : K ≃+* K)
    (J : K → K) (hJ : Function.LeftInverse J (g σ))
    {C : Type*} [AddCommGroup C] (L : K →+ C) (eps : C)
    (u y z : K) (hd : derivative σ u y = derivative σ (u+1) z)
    (hc : L (g σ y) = eps ∧ L (g σ z) = eps ∧ L (derivative σ u y) = 0) :
    HasFour J {x | L x = eps} 1 := by
  have hs := sum_images_zero h2 σ u (u+1) y z hd
  have hp := sum_preimages_one h2 u y z
  have hm := (affine_constraints h2 σ L eps u (u+1) y z hd).mp hc
  refine ⟨g σ y, g σ (y+u), g σ z, g σ (z+(u+1)),
    four_distinct h2 σ hJ.injective _ _ _ _ hs hp, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hs, ?_⟩
  rw [hJ _, hJ _, hJ _, hJ _]
  exact hp

end GoldStrongD.GoldMap
