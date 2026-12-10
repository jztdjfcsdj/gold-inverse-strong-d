import GoldStrongD.Integration

/-! R11 §§2.1–2.5. Common-denominator parametrization and pure-character
annihilator. All new scripts are UNVERIFIED until compiled. -/
namespace GoldStrongD.Direction
open Parameterization TraceExpansion Integration SkewKernel
variable {K : Type*} [Field K] [Fintype K]

 def delta (σ : K ≃+* K) (r : K) : K := σ (σ r) + r
 def eta (σ : K ≃+* K) (u : K) : K := (g σ u)⁻¹
 def constant (σ : K ≃+* K) (r : K) : K := g σ (σ r) + g σ (σ (r+1))
 def A (σ : K ≃+* K) (r s : K) : K := s / delta σ r
 def D (σ : K ≃+* K) (r s : K) : K := σ (σ s) / delta σ r
 def C (σ : K ≃+* K) (r s : K) : K := A σ r s * constant σ r
 def param (σ : K ≃+* K) (r s t : K) : K := affine σ (A σ r s) (D σ r s) (C σ r s) t

theorem delta_ne (h2 : (2 : K)=0) (σ : K ≃+* K)
    (hf : ∀ x : K, σ (σ x)=x → x=0 ∨ x=1) {r : K} (hr : r≠0) (hr1 : r≠1) :
    delta σ r ≠ 0 := by
  intro h
  exact (hf r (Algebra.eq_of_add_eq_zero h2 h)).elim hr hr1

theorem parameter_rows (h2 : (2 : K)=0) (σ : K ≃+* K) (r t : K)
    (hd : delta σ r ≠ 0) :
    r*param σ r (r+1) t + (r+1)*param σ r r t = t ∧
    σ (σ r)*param σ r (r+1) t + σ (σ (r+1))*param σ r r t = σ t + constant σ r := by
  unfold param affine C A D
  simp only [map_add, map_one]
  constructor
  · field_simp [hd]
    unfold delta
    linear_combination (r * (r+1) * (σ t + constant σ r) + r * σ (σ r) * t) * h2
  · field_simp [hd]
    unfold delta
    linear_combination (σ (σ r) * r * (σ t + constant σ r) + σ (σ r) * (σ (σ r)+1) * t) * h2

 theorem common (h2 : (2 : K)=0) (σ : K ≃+* K) (r t : K) (hd : delta σ r ≠ 0) :
    derivative σ (σ r) (param σ r (r+1) t) = derivative σ (σ r+1) (param σ r r t) := by
  have rows := parameter_rows h2 σ r t hd
  have h := (derivative_iff h2 σ r (r+1) t _ _ rows.1).mpr (by simpa only [constant, add_assoc] using rows.2)
  simpa only [map_add,map_one] using h

theorem coefficient (σ : K ≃+* K) (r s a : K) (hd : delta σ r ≠ 0) :
    P σ a (A σ r s) (D σ r s) = a*g σ (σ s)/(delta σ r * σ (delta σ r)) := by
  have hsd : σ (delta σ r) ≠ 0 := by simpa using hd
  unfold P A D g
  simp only [map_div₀]
  field_simp [hd,hsd]
  <;> ring

theorem mixed_nonzero (σ : K ≃+* K) (r a b : K) (hd : delta σ r ≠ 0)
    (h : a*g σ (σ (r+1)) + b*g σ (σ r) ≠ 0) :
    P σ a (A σ r (r+1)) (D σ r (r+1)) + P σ b (A σ r r) (D σ r r) ≠ 0 := by
  rw [coefficient σ r _ _ hd, coefficient σ r _ _ hd, ← add_div]
  exact div_ne_zero h (mul_ne_zero hd (by simpa using hd))

/-- Each derivative lies in its trace-one hyperplane. -/
theorem eta_trace (h2 : (2 : K)=0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x)=T x) (h1 : T 1=1) (u y : K) (hu : u≠0) :
    T (eta σ u * derivative σ u y) = 1 := by
  have hsu : σ u ≠ 0 := by simpa using hu
  have he : eta σ u * derivative σ u y = σ (y/u)+y/u+1 := by
    rw [derivative_expand h2, map_div₀]
    unfold eta g
    field_simp [hu,hsu] <;> ring
  rw [he,map_add,map_add,hT,h1]
  have hh : T (y/u)+T (y/u)=0 := by generalize T (y/u)=a; fin_cases a <;> decide
  rw [hh,zero_add]

 def dlin (σ : K ≃+* K) (r : K) : K →+ K :=
  diffLinear σ (σ r) (A σ r (r+1)) (D σ r (r+1))

theorem dlin_as_difference (h2 : (2 : K)=0) (σ : K ≃+* K) (r t : K) :
    dlin σ r t = derivative σ (σ r) (param σ r (r+1) t) +
      derivative σ (σ r) (param σ r (r+1) 0) := by
  unfold dlin param
  have expand (u a d c x : K) : derivative σ u (affine σ a d c x) =
      diffLinear σ u a d x + derivative σ u c := by
    rw [derivative_expand h2, derivative_expand h2]
    simp [affine, diffLinear, map_add, map_mul] <;> ring
  rw [expand, expand, map_zero, zero_add]
  rw [add_assoc, Algebra.add_self_eq_zero h2,add_zero]

theorem eta_annihilates (h2 : (2 : K)=0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x)=T x) (h1 : T 1=1) (r : K) (hd : delta σ r ≠ 0)
    (hu : σ r ≠ 0) (hv : σ r+1 ≠ 0) (t : K) :
    T (eta σ (σ r)*dlin σ r t)=0 ∧ T (eta σ (σ r+1)*dlin σ r t)=0 := by
  rw [dlin_as_difference h2]
  constructor
  · rw [mul_add,map_add,eta_trace h2 σ T hT h1 _ _ hu,eta_trace h2 σ T hT h1 _ _ hu]
    decide
  · rw [common h2 σ r t hd,common h2 σ r 0 hd,mul_add,map_add,
      eta_trace h2 σ T hT h1 _ _ hv,eta_trace h2 σ T hT h1 _ _ hv]
    decide

/-- Coefficients of the additive derivative map. -/
 def c2 (σ : K ≃+* K) (r : K) : K := σ r * σ (A σ r (r+1))
 def c1 (σ : K ≃+* K) (r : K) : K := σ r * σ (D σ r (r+1)) + σ (σ r) * A σ r (r+1)
 def c0 (σ : K ≃+* K) (r : K) : K := σ (σ r) * D σ r (r+1)

theorem dlin_expand (σ : K ≃+* K) (r t : K) :
    dlin σ r t = c2 σ r * σ (σ t) + c1 σ r * σ t + c0 σ r * t := by
  simp [dlin,diffLinear,c2,c1,c0]
  <;> ring

 def adjPoly (σ : K ≃+* K) (r : K) : Twisted K :=
  .cons (c2 σ r) (.cons (σ (c1 σ r)) (.base (σ (σ (c0 σ r)))))

theorem adjoint_trace (σ : K ≃+* K) (T : K →+ ZMod 2) (hT : ∀ x, T (σ x)=T x)
    (r h t : K) : T (h*dlin σ r t) = T ((adjPoly σ r).eval σ h * σ (σ t)) := by
  rw [dlin_expand]
  have he : h*(c2 σ r*σ (σ t)+c1 σ r*σ t+c0 σ r*t) =
      h*c2 σ r*σ (σ t) + h*c1 σ r*σ t + h*c0 σ r*t := by ring
  rw [he,map_add,map_add]
  have hmid : T (h*c1 σ r*σ t) = T (σ h * σ (c1 σ r) * σ (σ t)) := by
    simpa only [map_mul] using (hT (h*c1 σ r*σ t)).symm
  have hlast : T (h*c0 σ r*t) = T (σ (σ h) * σ (σ (c0 σ r)) * σ (σ t)) := by
    calc
      _ = T (σ (h*c0 σ r*t)) := (hT _).symm
      _ = T (σ (σ (h*c0 σ r*t))) := (hT _).symm
      _ = _ := by simp only [map_mul]
  rw [hmid,hlast]
  rw [← map_add, ← map_add]
  apply congrArg T
  simp only [adjPoly, Twisted.eval]
  ring

theorem annihilator_root (σ : K ≃+* K) (T : K →+ ZMod 2) (hT : ∀ x, T (σ x)=T x)
    (h1 : T 1=1) (r h : K) :
    (∀ t, T (h*dlin σ r t)=0) ↔ (adjPoly σ r).eval σ h=0 := by
  constructor
  · intro hall
    apply nondegenerate_of_one T h1
    intro t
    simpa only [RingEquiv.apply_symm_apply] using
      (adjoint_trace σ T hT r h (σ.symm (σ.symm t))).symm.trans (hall _)
  · intro hh t
    rw [adjoint_trace σ T hT,hh,zero_mul,map_zero]

theorem adj_lead_ne (σ : K ≃+* K) (r : K) (hr : r≠0) (hs : r+1≠0) (hd : delta σ r≠0) :
    (adjPoly σ r).lead ≠ 0 := by
  have hc : c0 σ r ≠ 0 := by
    unfold c0 D
    exact mul_ne_zero (by simpa using hr) (div_ne_zero ((map_ne_zero σ).2 ((map_ne_zero σ).2 hs)) hd)
  simpa [adjPoly,Twisted.lead] using hc

/-- Exact four-element annihilator of the linear derivative part, obtained
by a degree-two skew kernel bound rather than a rank calculation. -/
theorem annihilator_four (h2 : (2 : K)=0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x)=T x) (h1 : T 1=1)
    (hf : ∀ x : K, σ x=x → x=0 ∨ x=1) (hf2 : ∀ x : K, σ (σ x)=x → x=0 ∨ x=1)
    (r h : K) (hr : r≠0) (hs : r+1≠0) (hd : delta σ r≠0)
    (hh : ∀ t, T (h*dlin σ r t)=0) :
    h=0 ∨ h=eta σ (σ r) ∨ h=eta σ (σ r+1) ∨ h=eta σ (σ r)+eta σ (σ r+1) := by
  classical
  let a := eta σ (σ r)
  let b := eta σ (σ r+1)
  have hu : σ r ≠ 0 := by simpa using hr
  have hv : σ r+1 ≠ 0 := by simpa only [map_add,map_one] using ((map_ne_zero σ).2 hs)
  have ha : a≠0 := by simp [a,eta,g,hu]
  have hb : b≠0 := by exact inv_ne_zero (mul_ne_zero hv ((map_ne_zero σ).2 hv))
  have hab : a≠b := by
    intro e
    have e' : g σ (σ r)=g σ (σ r+1) := inv_injective e
    have e'' := GoldMap.g_injective σ hf2 e'
    exact one_ne_zero (by linear_combination -e'')
  have hab0 : a+b≠0 := fun e => hab (Algebra.eq_of_add_eq_zero h2 e)
  have haba : a+b≠a := by intro e; apply hb; linear_combination e
  have habb : a+b≠b := by intro e; apply ha; linear_combination e
  let S : Finset K := {0,a,b,a+b}
  have hS : S.card=4 := by simp [S,ha,hb,hab,hab0,haba,habb,Ne.symm]
  have hsub : S ⊆ roots σ (adjPoly σ r) := by
    intro x hx
    rw [mem_roots, ← annihilator_root σ T hT h1]
    intro t
    have he := eta_annihilates h2 σ T hT h1 r hd hu hv t
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hx|hx|hx|hx
    · simp [hx]
    · simpa [hx,a] using he.1
    · simpa [hx,b] using he.2
    · rw [hx,add_mul,map_add]; simp [a,b,he.1,he.2]
  have hc := card_roots_le σ hf (adjPoly σ r) (adj_lead_ne σ r hr hs hd)
  have hc' : (roots σ (adjPoly σ r)).card ≤ S.card := by
    rw [hS]; simpa [adjPoly,Twisted.degree] using hc
  have he := Finset.eq_of_subset_of_card_le hsub hc'
  have hm : h ∈ roots σ (adjPoly σ r) := (mem_roots _ _ _).mpr ((annihilator_root σ T hT h1 r h).mp hh)
  rw [← he] at hm
  simpa [S,a,b] using hm

end GoldStrongD.Direction
