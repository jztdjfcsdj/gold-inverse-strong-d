import GoldStrongD.Counting
import GoldStrongD.GoldMap
import GoldStrongD.TraceExpansion
import GoldStrongD.Threshold

/-! R11 §2.6, analytic integration for a fixed good direction.
UNVERIFIED. The finite-field, good-direction and coset-instantiation obligations
are not claimed as discharged here. -/
namespace GoldStrongD.Integration
open scoped BigOperators
open GoldStrongD.Parameterization
open GoldStrongD.TraceExpansion

variable {K : Type*} [Field K] [Fintype K] [Module (ZMod 2) K]
variable (T : K →+ ZMod 2) (B : Submodule (ZMod 2) K)

/-- Evaluation of all trace equations, before choosing a basis. -/
def traceEval : K →+ (B →+ ZMod 2) where
  toFun x := {
    toFun b := T ((b : K)*x)
    map_zero' := by simp
    map_add' := by intro a b; simp [add_mul, map_add] }
  map_zero' := by ext b; simp
  map_add' x y := by ext b; simp [mul_add, map_add]

/-- A triple of characters indexed by the annihilator B. -/
def constraint (eps : B →+ ZMod 2) (x y w : K) : (B × B × B) →+ ZMod 2 where
  toFun c := T ((c.1 : K)*x) + eps c.1 + T ((c.2.1 : K)*y) + eps c.2.1 + T ((c.2.2 : K)*w)
  map_zero' := by simp
  map_add' c d := by
    rcases c with ⟨a,b,h⟩
    rcases d with ⟨a',b',h'⟩
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_mul, map_add]
    abel

private theorem zadd_self (a : ZMod 2) : a+a=0 := by fin_cases a <;> decide

/-- The zero character map is equivalent to the three simultaneous trace constraints. -/
theorem constraint_zero (eps : B →+ ZMod 2) (x y w : K)
    (hc : constraint T B eps x y w = 0) :
    traceEval T B x = eps ∧ traceEval T B y = eps ∧ traceEval T B w = 0 := by
  have aux (a b : ZMod 2) (h : a+b=0) : a=b := by
    calc
      a = (a+b)+b := by rw [add_assoc,zadd_self,add_zero]
      _ = b := by rw [h,zero_add]
  refine ⟨?_,?_,?_⟩
  · ext b
    apply aux
    have he := DFunLike.congr_fun hc (b,0,0)
    simpa [constraint, traceEval] using he
  · ext b
    apply aux
    have he := DFunLike.congr_fun hc (0,b,0)
    simpa [constraint, traceEval] using he
  · ext b
    have he := DFunLike.congr_fun hc (0,0,b)
    simpa [constraint, traceEval] using he

/-- Explicit pure-difference character set. -/
noncomputable def pure [Fintype B] : Finset (B × B × B) := by
  classical
  exact Finset.univ.map ⟨fun h => (0,0,h), fun _ _ e => congrArg (fun c : B × B × B => c.2.2) e⟩

@[simp] theorem mem_pure [Fintype B] (c : B × B × B) :
    c ∈ pure B ↔ c.1 = 0 ∧ c.2.1 = 0 := by
  classical
  rcases c with ⟨a,b,h⟩
  constructor
  · intro hc
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hc
    exact ⟨(congrArg Prod.fst hv).symm,(congrArg (fun c : B × B × B => c.2.1) hv).symm⟩
  · rintro ⟨ha,hb⟩
    change a = 0 at ha
    change b = 0 at hb
    subst a; subst b
    exact Finset.mem_map.mpr ⟨h,Finset.mem_univ _,rfl⟩

@[simp] theorem card_pure [Fintype B] : (pure B).card = Fintype.card B := by
  classical
  simp [pure]

/-- The common derivative of an affine Frobenius parameter is itself affine. -/
def diffLinear (σ : K ≃+* K) (u A D : K) : K →+ K where
  toFun t := u * (σ A * σ (σ t) + σ D * σ t) + σ u * (A * σ t + D*t)
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; ring

theorem derivative_affine (h2 : (2 : K) = 0) (σ : K ≃+* K)
    (u A D C t : K) : derivative σ u (affine σ A D C t) =
      diffLinear σ u A D t + derivative σ u C := by
  rw [derivative_expand h2, derivative_expand h2]
  simp [affine,diffLinear,map_add,map_mul]
  <;> ring

/-- Full Fourier counting-to-four-points bridge for one good direction.
The two local good-direction conditions are still hypotheses of this lemma,
not additional assumptions in the intended final theorem. -/
theorem fixed_direction [Fintype B]
    (h2 : (2 : K) = 0) (σ : K ≃+* K) (hT : ∀ x, T (σ x) = T x)
    (h1 : T 1 = 1) (hfix : ∀ x : K, σ x = x → x = 0 ∨ x = 1)
    (J : K → K) (hJ : Function.LeftInverse J (g σ))
    (eps : B →+ ZMod 2) (u A D C A' D' C' : K)
    (hcommon : ∀ t, derivative σ u (affine σ A D C t) =
      derivative σ (u+1) (affine σ A' D' C' t))
    (hP : ∀ a b : B, ¬ (a = 0 ∧ b = 0) →
      P σ (a : K) A D + P σ (b : K) A' D' ≠ 0)
    (hPure : ∀ h : B, h ≠ 0 → ∃ t, T ((h : K)*diffLinear σ u A D t) ≠ 0)
    (k l : ℕ) (hl : 3*k ≤ l)
    (hq : Fintype.card K = 2^(2*l+3)) (hm : Fintype.card B = 2^k) :
    HasFour J {x | traceEval T B x = eps} 1 := by
  classical
  let y := affine σ A D C
  let z := affine σ A' D' C'
  let w := fun t => derivative σ u (y t)
  let F := fun t => constraint T B eps (g σ (y t)) (g σ (z t)) (w t)
  let W : ℤ := 2^(l+3)
  have hz : (0 : B × B × B) ∈ pure B := by simp
  have hp : ∀ c ∈ pure B, c ≠ 0 → (∑ t : K, Walsh.sign (F t c)) = 0 := by
    intro c hc hn
    rcases c with ⟨a,b,h⟩
    obtain ⟨ha,hb⟩ := (mem_pure B (a,b,h)).mp hc
    change a = 0 at ha
    change b = 0 at hb
    subst a; subst b
    have hh : h ≠ 0 := by intro he; subst h; exact hn rfl
    -- Use the additive character directly, rather than its expression via the dual.
    let L' : K →+ ZMod 2 := {
      toFun t := T ((h : K)*diffLinear σ u A D t)
      map_zero' := by simp
      map_add' := by intro x y; simp [map_add,mul_add] }
    have hL : ∃ t, L' t ≠ 0 := hPure h hh
    have he (t : K) : F t (0,0,h) = L' t + T ((h : K)*derivative σ u C) := by
      simp [F,constraint,w,y,derivative_affine h2,mul_add,map_add,L']
    simp_rw [he, Walsh.sign_add]
    rw [← Finset.sum_mul, Walsh.sum_char_eq_zero L' hL, zero_mul]
  have hn : ∀ c ∉ pure B, -W ≤ ∑ t : K, Walsh.sign (F t c) := by
    intro c hc
    rcases c with ⟨a,b,h⟩
    have hab : ¬ (a=0 ∧ b=0) := fun he => hc ((mem_pure B _).mpr he)
    let L : K →+ ZMod 2 := {
      toFun t := T ((h : K)*diffLinear σ u A D t)
      map_zero' := by simp
      map_add' := by intro x y; simp [map_add,mul_add] }
    let c0 := T ((h : K)*derivative σ u C) + eps a + eps b
    have he (t : K) : F t (a,b,h) = T ((a : K)*g σ (y t)) +
        T ((b : K)*g σ (z t)) + L t + c0 := by
      simp [F,constraint,w,y,z,derivative_affine h2,mul_add,map_add,L,c0]
      <;> abel
    have hq' : Fintype.card K = 2^(2*(l+1)+1) := by
      exact hq.trans (congrArg (fun e : ℕ => (2 : ℕ)^e) (by omega))
    have hs := mixed_bound h2 σ T hT h1 hfix (a : K) (b : K) A D C A' D' C' L c0 (hP a b hab) (l+1) hq'
    dsimp only at hs
    have hs' : (∑ t : K, Walsh.sign (F t (a,b,h))) *
        (∑ t : K, Walsh.sign (F t (a,b,h))) ≤ 8*(2 : ℤ)^(2*l+3) := by
      simp_rw [he]
      simpa [y,z,hq] using hs
    exact Threshold.integer_walsh_lower l _ hs'
  have hpos : 0 < (Fintype.card K : ℤ) -
      ((Fintype.card (B × B × B) : ℤ)-(pure B).card)*W := by
    rw [Fintype.card_prod,Fintype.card_prod,card_pure,hq,hm]
    push_cast
    have he : (2 : ℤ)^(3*k) = 2^k*(2^k*2^k) := by rw [show 3*k=k+(k+k) by omega,pow_add,pow_add]
    rw [← he]
    exact Threshold.numerator_positive k l hl
  obtain ⟨t,ht⟩ := Counting.count_positive F (pure B) W hz hp hn hpos
  have hconstraints := constraint_zero T B eps (g σ (y t)) (g σ (z t)) (w t) ht
  exact GoldMap.extract_four h2 σ J hJ (traceEval T B) eps u (y t) (z t) (hcommon t) hconstraints


/-- Quantitative form of the same character argument. -/
theorem fixed_direction_lower [Fintype B]
    (h2 : (2 : K) = 0) (σ : K ≃+* K) (hT : ∀ x, T (σ x) = T x)
    (h1 : T 1 = 1) (hfix : ∀ x : K, σ x = x → x = 0 ∨ x = 1)
    (eps : B →+ ZMod 2) (u A D C A' D' C' : K)
    (hcommon : ∀ t, derivative σ u (affine σ A D C t) =
      derivative σ (u+1) (affine σ A' D' C' t))
    (hP : ∀ a b : B, ¬ (a = 0 ∧ b = 0) →
      P σ (a : K) A D + P σ (b : K) A' D' ≠ 0)
    (hPure : ∀ h : B, h ≠ 0 → ∃ t, T ((h : K)*diffLinear σ u A D t) ≠ 0)
    (k l : ℕ) (hl : 3*k ≤ l)
    (hq : Fintype.card K = 2^(2*l+3)) (hm : Fintype.card B = 2^k) :
    (2 : ℤ)^(3*k) * (Counting.countSolutions (fun t : K => constraint T B eps
      (g σ (affine σ A D C t)) (g σ (affine σ A' D' C' t))
      (derivative σ u (affine σ A D C t))) : ℤ) ≥
      (2 : ℤ)^(2*l+3) - ((2 : ℤ)^(3*k)-2^k)*2^(l+3) := by
  classical
  let y := affine σ A D C
  let z := affine σ A' D' C'
  let w := fun t => derivative σ u (y t)
  let F := fun t => constraint T B eps (g σ (y t)) (g σ (z t)) (w t)
  let W : ℤ := 2^(l+3)
  have hz : (0 : B × B × B) ∈ pure B := by simp
  have hp : ∀ c ∈ pure B, c ≠ 0 → (∑ t : K, Walsh.sign (F t c)) = 0 := by
    intro c hc hn
    rcases c with ⟨a,b,h⟩
    obtain ⟨ha,hb⟩ := (mem_pure B (a,b,h)).mp hc
    change a = 0 at ha
    change b = 0 at hb
    subst a; subst b
    have hh : h ≠ 0 := by intro he; subst h; exact hn rfl
    -- Use the additive character directly, rather than its expression via the dual.
    let L' : K →+ ZMod 2 := {
      toFun t := T ((h : K)*diffLinear σ u A D t)
      map_zero' := by simp
      map_add' := by intro x y; simp [map_add,mul_add] }
    have hL : ∃ t, L' t ≠ 0 := hPure h hh
    have he (t : K) : F t (0,0,h) = L' t + T ((h : K)*derivative σ u C) := by
      simp [F,constraint,w,y,derivative_affine h2,mul_add,map_add,L']
    simp_rw [he, Walsh.sign_add]
    rw [← Finset.sum_mul, Walsh.sum_char_eq_zero L' hL, zero_mul]
  have hn : ∀ c ∉ pure B, -W ≤ ∑ t : K, Walsh.sign (F t c) := by
    intro c hc
    rcases c with ⟨a,b,h⟩
    have hab : ¬ (a=0 ∧ b=0) := fun he => hc ((mem_pure B _).mpr he)
    let L : K →+ ZMod 2 := {
      toFun t := T ((h : K)*diffLinear σ u A D t)
      map_zero' := by simp
      map_add' := by intro x y; simp [map_add,mul_add] }
    let c0 := T ((h : K)*derivative σ u C) + eps a + eps b
    have he (t : K) : F t (a,b,h) = T ((a : K)*g σ (y t)) +
        T ((b : K)*g σ (z t)) + L t + c0 := by
      simp [F,constraint,w,y,z,derivative_affine h2,mul_add,map_add,L,c0]
      <;> abel
    have hq' : Fintype.card K = 2^(2*(l+1)+1) := by
      exact hq.trans (congrArg (fun e : ℕ => (2 : ℕ)^e) (by omega))
    have hs := mixed_bound h2 σ T hT h1 hfix (a : K) (b : K) A D C A' D' C' L c0 (hP a b hab) (l+1) hq'
    dsimp only at hs
    have hs' : (∑ t : K, Walsh.sign (F t (a,b,h))) *
        (∑ t : K, Walsh.sign (F t (a,b,h))) ≤ 8*(2 : ℤ)^(2*l+3) := by
      simp_rw [he]
      simpa [y,z,hq] using hs
    exact Threshold.integer_walsh_lower l _ hs'
  have hbound := Counting.count_lower F (pure B) W hz hp hn
  rw [Fintype.card_prod,Fintype.card_prod,card_pure,hq,hm] at hbound
  push_cast at hbound
  have he : (2 : ℤ)^(3*k) = 2^k*(2^k*2^k) := by rw [show 3*k=k+(k+k) by omega,pow_add,pow_add]
  rw [← he] at hbound
  exact hbound

end GoldStrongD.Integration
