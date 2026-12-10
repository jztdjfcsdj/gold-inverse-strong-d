import GoldStrongD.Certificates.Transport
import GoldStrongD.Quantitative

namespace GoldStrongD
variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

/-- R11 theorem A, reduced exponent representatives. UNVERIFIED. -/
theorem gold_inverse_strong (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hn5 : 5≤n) (hi : Nat.Coprime i n) (hi0 : 1 ≤ i) (hin : i<n)
    (J : K → K) (hJ : IsGoldInverse i J) : StrongDProperty n J := by
  by_cases h : 9≤n
  · exact MainHigh.gold_inverse_strong_large n i hn ho h hi hi0 hin J hJ
  · exact Certificates.Transport.small_strong n i hn (by omega) hi0 hin J hJ

/-- Exponents are periodic modulo the extension degree. -/
theorem gold_mod (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n) (hn0 : n≠0) (x : K) :
    gold i x=gold (i%n) x := by
  have hperiod : ∀ a : ℕ, x^(2^(n*a))=x := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ,pow_add,pow_mul,ih,← FieldBridge.field_card K n hn]
      exact FiniteField.pow_card x
  have he : x^(2^i)=x^(2^(i%n)) := by
    calc
      _ = x^(2^(n*(i/n)+i%n)) := by rw [Nat.div_add_mod]
      _ = _ := by rw [pow_add,pow_mul,hperiod]
  simp only [gold,pow_succ,he]

theorem inverse_mod (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n) (hn0 : n≠0)
    (J : K → K) (hJ : IsGoldInverse i J) : IsGoldInverse (i%n) J := by
  constructor
  · intro x; rw [← gold_mod n i hn hn0]; exact hJ.1 x
  · intro x; rw [← gold_mod n i hn hn0]; exact hJ.2 x

theorem gold_inverse_strong_all (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hn5 : 5≤n) (hi : Nat.Coprime i n)
    (J : K → K) (hJ : IsGoldInverse i J) : StrongDProperty n J := by
  have hn0 : n≠0 := by omega
  have hc : Nat.Coprime (i%n) n := by
    change Nat.gcd (i%n) n=1
    have h₁ : Nat.gcd (i%n) n ∣ i%n := Nat.gcd_dvd_left _ _
    have h₂ : Nat.gcd (i%n) n ∣ n := Nat.gcd_dvd_right _ _
    have h₃ : Nat.gcd (i%n) n ∣ i := by
      have hh := Nat.dvd_add (dvd_mul_of_dvd_left h₂ (i/n)) h₁
      rwa [Nat.div_add_mod] at hh
    have h := Nat.dvd_gcd h₃ h₂
    rw [show Nat.gcd i n=1 from hi] at h
    exact Nat.dvd_one.mp h
  have hp : 1 ≤ i%n := by
    by_contra! h
    have he : i%n=0 := by omega
    rw [he] at hc
    simp [Nat.Coprime] at hc
    omega
  exact gold_inverse_strong n (i%n) hn ho hn5 hc hp (Nat.mod_lt _ (by omega)) J (inverse_mod n i hn hn0 J hJ)

theorem gold_inverse_high_all (n k i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hk : 1≤k) (hl : 6*k+3≤n) (hi : Nat.Coprime i n)
    (J : K → K) (hJ : IsGoldInverse i J) : CodimCoverage n k J := by
  have hn0 : n≠0 := by omega
  have hc : Nat.Coprime (i%n) n := by
    change Nat.gcd (i%n) n=1
    have h₁ : Nat.gcd (i%n) n ∣ i%n := Nat.gcd_dvd_left _ _
    have h₂ : Nat.gcd (i%n) n ∣ n := Nat.gcd_dvd_right _ _
    have h₃ : Nat.gcd (i%n) n ∣ i := by
      have hh := Nat.dvd_add (dvd_mul_of_dvd_left h₂ (i/n)) h₁
      rwa [Nat.div_add_mod] at hh
    have h := Nat.dvd_gcd h₃ h₂
    rw [show Nat.gcd i n=1 from hi] at h
    exact Nat.dvd_one.mp h
  have hp : 1 ≤ i%n := by
    by_contra! h
    have he : i%n=0 := by omega
    rw [he] at hc
    simp [Nat.Coprime] at hc
    omega
  exact MainHigh.gold_inverse_high n k (i%n) hn ho hk hl hc hp (Nat.mod_lt _ (by omega)) J (inverse_mod n i hn hn0 J hJ)

/-- For an unrestricted exponent, the exclusion bound uses its residue modulo n. -/
theorem gold_inverse_quantitative_all (n k i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hk : 1≤k) (hl : 6*k+3≤n) (hi : Nat.Coprime i n)
    (J : K → K) (hJ : IsGoldInverse i J) : QuantitativeCoverage n (i%n) k J := by
  have hn0 : n≠0 := by omega
  have hc : Nat.Coprime (i%n) n := by
    change Nat.gcd (i%n) n=1
    have h₁ : Nat.gcd (i%n) n ∣ i%n := Nat.gcd_dvd_left _ _
    have h₂ : Nat.gcd (i%n) n ∣ n := Nat.gcd_dvd_right _ _
    have h₃ : Nat.gcd (i%n) n ∣ i := by
      have hh := Nat.dvd_add (dvd_mul_of_dvd_left h₂ (i/n)) h₁
      rwa [Nat.div_add_mod] at hh
    have h := Nat.dvd_gcd h₃ h₂
    rw [show Nat.gcd i n=1 from hi] at h
    exact Nat.dvd_one.mp h
  have hp : 1 ≤ i%n := by
    by_contra! h
    have he : i%n=0 := by omega
    rw [he] at hc
    simp [Nat.Coprime] at hc
    omega
  exact Quantitative.gold_inverse_quantitative n k (i%n) hn ho hk hl hc hp
    (Nat.mod_lt _ (by omega)) J (inverse_mod n i hn hn0 J hJ)

/-- Actual compositional inverse supplied by the proved Gold bijection. -/
noncomputable def goldInverse (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hi : Nat.Coprime i n) : K → K :=
  (Equiv.ofBijective (gold i) (FieldBridge.gold_bijective K n i hn hi ho)).symm

theorem goldInverse_spec (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hi : Nat.Coprime i n) : IsGoldInverse i (goldInverse n i hn ho hi) := by
  constructor
  · intro x; exact (Equiv.ofBijective (gold i) (FieldBridge.gold_bijective K n i hn hi ho)).symm_apply_apply x
  · intro x; exact (Equiv.ofBijective (gold i) (FieldBridge.gold_bijective K n i hn hi ho)).apply_symm_apply x

/-- All three intended conclusions about the actual inverse, with no external
inverse, good-direction, character-sum or representation-count hypotheses. -/
theorem gold_inverse_all_results (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hn5 : 5≤n) (hi : Nat.Coprime i n) :
    ∃ J : K → K, IsGoldInverse i J ∧ StrongDProperty n J ∧
      (∀ k : ℕ, 1≤k → 6*k+3≤n → CodimCoverage n k J ∧ QuantitativeCoverage n (i%n) k J) := by
  let J := goldInverse n i hn ho hi
  have hJ : IsGoldInverse i J := goldInverse_spec n i hn ho hi
  refine ⟨J,hJ,gold_inverse_strong_all n i hn ho hn5 hi J hJ,?_⟩
  intro k hk hl
  exact ⟨gold_inverse_high_all n k i hn ho hk hl hi J hJ,
    gold_inverse_quantitative_all n k i hn ho hk hl hi J hJ⟩

end GoldStrongD
