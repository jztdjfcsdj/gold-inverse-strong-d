import GoldStrongD.FieldBridge

/-! R11 main high-codimension existence theorem. UNVERIFIED proof scripts.
All field, affine-space and direction hypotheses of the abstract integration
are now connected to the actual parameters. Quantitative representation-count
and small-dimensional transport are separate targets. -/
namespace GoldStrongD.MainHigh
open Parameterization Integration FieldBridge GoodConcrete
variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
noncomputable section

/-- R11 exclusion bound is strictly smaller than q. -/
theorem exclusion_lt (k l i : ℕ) (hk : 1≤k) (hl : 3*k≤l) (hi : i≤l+1) :
    2+(2^k-1)*(2*2^i+4)+(2^k-1)^2 < 2^(2*l+3) := by
  let m : ℕ := 2^k
  let L : ℕ := 2^l
  have hm : m≤L := Nat.pow_le_pow_right (by decide) (by omega)
  have hL : 2≤L := by
    change 2^1≤2^l
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs : 2^i≤2*L := by
    have h : 2^i ≤ 2^(l+1) := Nat.pow_le_pow_right (by decide) hi
    simpa [L,pow_succ,mul_comm] using h
  have he : 2^(2*l+3)=8*L^2 := by
    rw [show 2*l+3=l+l+3 by omega,pow_add,pow_add]
    simp [L,pow_two]
    <;> ring
  change 2+(m-1)*(2*2^i+4)+(m-1)^2 < _
  rw [he]
  have h1 : (m-1)*(2*2^i+4) ≤ L*(4*L+4) := by
    apply Nat.mul_le_mul
    · omega
    · omega
  have h2 : (m-1)^2≤L^2 := by
    rw [pow_two,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : 2+L*(4*L+4)+L^2 < 8*L^2 := by
    have haux : 0≤(L:ℤ)-2 := by omega
    have hsq : 0≤((L:ℤ)-2)^2 := sq_nonneg _
    have hz : (2:ℤ)+(L:ℤ)*(4*(L:ℤ)+4)+(L:ℤ)^2 < 8*(L:ℤ)^2 := by nlinarith
    exact_mod_cast hz
  omega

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
  left_inv x := by change c⁻¹ * (c * x) = x; rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  right_inv x := by change c * (c⁻¹ * x) = x; rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  map_add' x y := mul_add c x y
  map_smul' a x := by simp [Algebra.smul_def]; ring

/-- The reduced Gold exponent, with the entire good-direction and trace-fiber
argument connected to actual finite-field data. -/
theorem reduced_one (n k i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hk : 1≤k) (hlarge : 6*k+3≤n) (hi : Nat.Coprime i n)
    (hsmall : 2*i<n) (J : K → K) (hJ : IsGoldInverse i J)
    (U : Submodule (ZMod 2) K) (hu : Module.finrank (ZMod 2) U+k=n) (p : K) :
    HasFour J (coset U p) 1 := by
  classical
  obtain ⟨l,hl',hl⟩ := Threshold.half_dimension n k ho hlarge
  let σ := sigma K i
  let T := trace K
  have h2 := characteristic_two K
  have hf := fixed K n i hn hi
  have hf2 := fixed_twice K n i hn hi ho
  have h1 := trace_one K n hn ho
  let B := annihilator K h1 U
  letI : Fintype B := Fintype.ofFinite B
  have hm : Fintype.card B=2^k := ann_card K h1 U n k hn hu
  have hq : Fintype.card K=2^(2*l+3) := (field_card K n hn).trans (by rw [hl'])
  have hlt : 2+(2^k-1)*(2*2^i+4)+(2^k-1)^2 < Fintype.card K := by
    rw [hq]
    exact exclusion_lt k l i hk hl (by omega)
  obtain ⟨u,hg⟩ := exists_good h2 σ (2^i) (sigma_apply K i) (GoldMap.g_injective σ hf2) B (2^k) hm hlt
  have hJ' : Function.LeftInverse J (g σ) := by
    intro x
    rw [gold_eq K i]
    exact hJ.1 x
  have h := good_four h2 σ T (trace_invariant K i) h1 hf hf2 J hJ' B
    (traceEval T B p) u hg k l hl hq hm
  rw [coset_trace K h1 U p]
  exact h

/-- Restore any nonzero color using an invertible scalar pullback. -/
theorem reduced_coverage (n k i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hk : 1≤k) (hlarge : 6*k+3≤n) (hi : Nat.Coprime i n)
    (hsmall : 2*i<n) (J : K → K) (hJ : IsGoldInverse i J) : CodimCoverage n k J := by
  intro U hu p c hc
  have hgc : gold i c≠0 := pow_ne_zero _ hc
  let e := mulEquiv (gold i c) hgc
  have he := (pullEquiv e U).finrank_eq
  have hu' : Module.finrank (ZMod 2) (U.comap e.toLinearMap)+k=n := by omega
  have h := reduced_one n k i hn ho hk hlarge hi hsmall J hJ (U.comap e.toLinearMap) hu' (e.symm p)
  rw [pull_coset e U p] at h
  exact scale_four hJ hc h

/-- Coverage is invariant under any invertible linear change of input coordinates. -/
theorem transport (n k : ℕ) (F J : K → K) (e : K ≃ₗ[ZMod 2] K)
    (he : ∀ x, J (e x)=F x) (hF : CodimCoverage n k F) : CodimCoverage n k J := by
  intro U hu p c hc
  have hr := (pullEquiv e U).finrank_eq
  obtain ⟨a,b,d,f,hd,ha,hb,hda,hfa,hz,hc'⟩ :=
    hF (U.comap e.toLinearMap) (by omega) (e.symm p) c hc
  have hm (x : K) (hx : x ∈ coset (U.comap e.toLinearMap) (e.symm p)) : e x ∈ coset U p := by
    rw [pull_coset e U p] at hx
    exact hx
  obtain ⟨hab,had,haf,hbd,hbf,hdf⟩ := hd
  refine ⟨e a,e b,e d,e f,⟨fun h => hab (e.injective h),fun h => had (e.injective h),
    fun h => haf (e.injective h),fun h => hbd (e.injective h),fun h => hbf (e.injective h),
    fun h => hdf (e.injective h)⟩,hm a ha,hm b hb,hm d hda,hm f hfa,?_,?_⟩
  · rw [← map_add,← map_add,← map_add,hz,map_zero]
  · simpa only [he] using hc'

/-- Complementary exponent equivalence, from the Frobenius period. -/
theorem complementary_gold (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n) (hi : i≤n) (x : K) :
    sigma K i (gold (n-i) x) = gold i x := by
  have hx : x^(2^n)=x := by rw [← field_card K n hn]; exact FiniteField.pow_card x
  rw [← gold_eq K (n-i),g,map_mul,← gold_eq K i,g]
  have he : sigma K i (sigma K (n-i) x)=x := by
    simp only [sigma_apply]
    rw [← pow_mul,← pow_add,show n-i+i=n by omega,hx]
  rw [he,mul_comm]

/-- Full original high-codimension existence statement (R11 Theorem B).
No good-direction, trace, Walsh or other mathematical hypotheses are added.
This declaration is a proof script awaiting actual Lean compilation. -/
theorem gold_inverse_high (n k i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hk : 1≤k) (hlarge : 6*k+3≤n) (hi : Nat.Coprime i n)
    (hi0 : 1 ≤ i) (hin : i<n) (J : K → K) (hJ : IsGoldInverse i J) : CodimCoverage n k J := by
  by_cases hsmall : 2*i<n
  · exact reduced_coverage n k i hn ho hk hlarge hi hsmall J hJ
  · let j := n-i
    have hj : Nat.Coprime j n := by
      have he : j+i=n := by dsimp [j]; omega
      change j.gcd n=1
      have hdj : j.gcd n ∣ j := Nat.gcd_dvd_left _ _
      have hdn : j.gcd n ∣ n := Nat.gcd_dvd_right _ _
      have hdi : j.gcd n ∣ i := by
        have hd := Nat.dvd_sub hdn hdj
        rw [show n-j=i by omega] at hd
        exact hd
      have hd := Nat.dvd_gcd hdi hdn
      rw [show i.gcd n=1 from hi] at hd
      exact Nat.dvd_one.mp hd
    have hjsmall : 2*j<n := by dsimp [j]; omega
    let e := (sigmaAlg K i).toLinearEquiv
    let F : K → K := fun x => J (e x)
    have hFleft : Function.LeftInverse F (gold j) := by
      intro x
      change J (sigma K i (gold (n-i) x))=x
      rw [complementary_gold n i hn (by omega)]
      exact hJ.1 x
    have hFright : Function.RightInverse F (gold j) := by
      intro x
      obtain ⟨y,rfl⟩ := (gold_bijective K n j hn hj ho).2 x
      rw [hFleft]
    exact transport n k F J e (fun _ => rfl)
      (reduced_coverage n k j hn ho hk hlarge hj hjsmall F ⟨hFleft,hFright⟩)

/-- The large odd-dimensional part of strong D-property. -/
theorem gold_inverse_strong_large (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hlarge : 9≤n) (hi : Nat.Coprime i n) (hi0 : 1 ≤ i) (hin : i<n)
    (J : K → K) (hJ : IsGoldInverse i J) : StrongDProperty n J :=
  gold_inverse_high n 1 i hn ho (by decide) (by omega) hi hi0 hin J hJ

end
end GoldStrongD.MainHigh
