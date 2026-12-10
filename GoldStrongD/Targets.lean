import Mathlib

namespace GoldStrongD

variable {K : Type*} [Field K] [Module (ZMod 2) K]

def gold (i : ℕ) (x : K) : K := x ^ (2 ^ i + 1)

def IsGoldInverse (i : ℕ) (J : K → K) : Prop :=
  Function.LeftInverse J (gold i) ∧ Function.RightInverse J (gold i)

def DistinctFour (a b c d : K) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def HasFour (J : K → K) (A : Set K) (color : K) : Prop :=
  ∃ a b c d : K, DistinctFour a b c d ∧
    a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧
    a + b + c + d = 0 ∧ J a + J b + J c + J d = color

def coset (U : Submodule (ZMod 2) K) (p : K) : Set K :=
  {x | x - p ∈ U}

/-- Nonzero-color formulation; zero is provided by a repeated pair in a nonempty coset. -/
def CodimCoverage (n k : ℕ) (J : K → K) : Prop :=
  ∀ U : Submodule (ZMod 2) K, Module.finrank (ZMod 2) U + k = n →
    ∀ p color : K, color ≠ 0 → HasFour J (coset U p) color

def StrongDProperty (n : ℕ) (J : K → K) : Prop := CodimCoverage n 1 J

noncomputable def representationCount [Fintype K] (J : K → K)
    (A : Set K) (color : K) : ℕ := by
  classical
  exact ((Finset.univ : Finset K).powerset.filter fun P =>
    P.card = 4 ∧ (∀ x ∈ P, x ∈ A) ∧
    (∑ x ∈ P, x) = 0 ∧ (∑ x ∈ P, J x) = color).card

/-- Reduced exponent in R11 §2.3. -/
def badBound (n i k : ℕ) : ℕ :=
  2 + (2^k - 1) * (2 * 2^(min i (n-i)) + 4) + (2^k - 1)^2

/-- Integer version of R11 §2.7, valid at odd n above the threshold.
    It is a statement specification, NOT a proved theorem. -/
def QuantitativeCoverage [Fintype K] (n i k : ℕ) (J : K → K) : Prop :=
  ∀ U : Submodule (ZMod 2) K, Module.finrank (ZMod 2) U + k = n →
    ∀ p color : K, color ≠ 0 →
      let q : ℤ := 2^n
      let m : ℤ := 2^k
      let W : ℤ := 2^((n+3)/2)
      24 * m^3 * (representationCount J (coset U p) color : ℤ) ≥
        (q - (badBound n i k : ℤ)) * (q - (m^3-m)*W)

end GoldStrongD
