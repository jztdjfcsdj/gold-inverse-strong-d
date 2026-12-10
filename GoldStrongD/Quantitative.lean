import GoldStrongD.Multiplicity

/-! Quantitative analytic estimate, initially color one and the reduced Gold
exponent. All scripts await Lean compilation. -/
namespace GoldStrongD.Quantitative
open scoped BigOperators
open Parameterization Direction Integration GoodConcrete Multiplicity FieldBridge MainHigh
variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
noncomputable section

def constraints (σ : K ≃+* K) (T : K →+ ZMod 2) (B : Submodule (ZMod 2) K)
    (eps : B →+ ZMod 2) (u t : K) : (B × B × B) →+ ZMod 2 :=
  let r := σ.symm u
  constraint T B eps (g σ (param σ r (r+1) t)) (g σ (param σ r r t))
    (derivative σ u (param σ r (r+1) t))

 def solutionSet (σ : K ≃+* K) (T : K →+ ZMod 2) (B : Submodule (ZMod 2) K)
    (eps : B →+ ZMod 2) (u : K) : Finset K := by
  classical
  exact Finset.univ.filter fun t => constraints σ T B eps u t=0

 abbrev Parameters (σ : K ≃+* K) (T : K →+ ZMod 2) (B : Submodule (ZMod 2) K)
    (eps : B →+ ZMod 2) := Σ u : goodSet σ B, solutionSet σ T B eps u.val

 def points (σ : K ≃+* K) (u t : K) : Fin 4 → K :=
  let r := σ.symm u
  let y := param σ r (r+1) t
  let z := param σ r r t
  tuple (g σ y) (g σ (y+u)) (g σ z) (g σ (z+(u+1)))

 theorem points_injective (h2 : (2 : K)=0) (σ : K ≃+* K)
    (hf2 : ∀ x : K, σ (σ x)=x → x=0 ∨ x=1)
    (B : Submodule (ZMod 2) K) (T : K →+ ZMod 2) (eps : B →+ ZMod 2) :
    Function.Injective (fun d : Parameters σ T B eps => points σ d.1.val d.2.val) := by
  classical
  intro d e h
  have hg (u : goodSet σ B) : Good σ B u.val := (Finset.mem_filter.mp u.property).2
  have hdel (u : goodSet σ B) : delta σ (σ.symm u.val)≠0 := by
    apply delta_ne h2 σ hf2
    · intro hh; exact (hg u).1 (by simpa using congrArg σ hh)
    · intro hh; exact (hg u).2.1 (by simpa using congrArg σ hh)
  have hi := GoldMap.g_injective σ hf2
  have h0 := hi (congrFun h 0)
  have h1 := hi (congrFun h 1)
  have h2' := hi (congrFun h 2)
  change param σ (σ.symm d.1.val) (σ.symm d.1.val+1) d.2.val =
    param σ (σ.symm e.1.val) (σ.symm e.1.val+1) e.2.val at h0
  change param σ (σ.symm d.1.val) (σ.symm d.1.val+1) d.2.val+d.1.val =
    param σ (σ.symm e.1.val) (σ.symm e.1.val+1) e.2.val+e.1.val at h1
  change param σ (σ.symm d.1.val) (σ.symm d.1.val) d.2.val =
    param σ (σ.symm e.1.val) (σ.symm e.1.val) e.2.val at h2'
  have hu : d.1=e.1 := Subtype.ext (by rw [h0] at h1; exact add_left_cancel h1)
  rcases d with ⟨u,t⟩
  rcases e with ⟨v,s⟩
  change u=v at hu
  subst v
  have hd := (parameter_rows h2 σ (σ.symm u.val) t.val (hdel u)).1
  have he := (parameter_rows h2 σ (σ.symm u.val) s.val (hdel u)).1
  change param σ (σ.symm u.val) (σ.symm u.val+1) t.val =
    param σ (σ.symm u.val) (σ.symm u.val+1) s.val at h0
  change param σ (σ.symm u.val) (σ.symm u.val) t.val =
    param σ (σ.symm u.val) (σ.symm u.val) s.val at h2'
  rw [h0,h2',he] at hd
  have hts : t=s := Subtype.ext hd.symm
  subst s
  rfl

 theorem points_spec (h2 : (2 : K)=0) (σ : K ≃+* K)
    (hf2 : ∀ x : K, σ (σ x)=x → x=0 ∨ x=1)
    (T : K →+ ZMod 2) (B : Submodule (ZMod 2) K) (eps : B →+ ZMod 2)
    (J : K → K) (hJ : Function.LeftInverse J (g σ)) (d : Parameters σ T B eps) :
    Function.Injective (points σ d.1.val d.2.val) ∧
    planeOf (points σ d.1.val d.2.val) ∈ planes J {x | traceEval T B x=eps} 1 := by
  classical
  let u := d.1.val
  let t := d.2.val
  let r := σ.symm u
  let y := param σ r (r+1) t
  let z := param σ r r t
  have hg : Good σ B u := (Finset.mem_filter.mp d.1.property).2
  have hdel : delta σ r≠0 := by
    apply delta_ne h2 σ hf2
    · intro hh; apply hg.1; simpa [r] using congrArg σ hh
    · intro hh; apply hg.2.1; simpa [r] using congrArg σ hh
  have hc : derivative σ u y=derivative σ (u+1) z := by
    simpa [r,y,z] using common h2 σ r t hdel
  have hs := GoldMap.sum_images_zero h2 σ u (u+1) y z hc
  have hp := GoldMap.sum_preimages_one h2 u y z
  have hf := GoldMap.four_distinct h2 σ hJ.injective _ _ _ _ hs hp
  have hinj : Function.Injective (points σ u t) := tuple_inj hf
  have hsol : constraints σ T B eps u t=0 := (Finset.mem_filter.mp d.2.property).2
  have hcon := constraint_zero T B eps (g σ y) (g σ z) (derivative σ u y) hsol
  have hm := (GoldMap.affine_constraints h2 σ (traceEval T B) eps u (u+1) y z hc).mp hcon
  refine ⟨hinj,(mem_planes J _ _ _).mpr ⟨planeOf_card hinj,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨j,rfl⟩ := (planeOf_mem _ _).mp hx
    fin_cases j <;> simp only [points,tuple,Matrix.cons_val_zero,Matrix.cons_val_succ,Set.mem_setOf_eq] <;> tauto
  · rw [planeOf_sum hinj (fun x => x)]
    simpa [points,tuple,Fin.sum_univ_succ,add_assoc] using hs
  · rw [planeOf_sum hinj J]
    have hj (x : K) : J (g σ x) = x := hJ x
    simpa [points,tuple,Fin.sum_univ_succ,hj,add_assoc] using hp

set_option maxHeartbeats 2000000 in
 theorem reduced_one_count (n k i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hk : 1≤k) (hlarge : 6*k+3≤n) (hi : Nat.Coprime i n)
    (hsmall : 2*i<n) (J : K → K) (hJ : IsGoldInverse i J)
    (U : Submodule (ZMod 2) K) (hu : Module.finrank (ZMod 2) U+k=n) (p : K) :
    24*(2 : ℤ)^(3*k)*(representationCount J (coset U p) 1 : ℤ) ≥
      ((2 : ℤ)^n-(badBound n i k : ℤ))*((2 : ℤ)^n-((2 : ℤ)^(3*k)-2^k)*2^((n+3)/2)) := by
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
  let eps := traceEval T B p
  have hm : Fintype.card B=2^k := ann_card K h1 U n k hn hu
  have hq : Fintype.card K=2^(2*l+3) := (field_card K n hn).trans (by rw [hl'])
  have hJ' : Function.LeftInverse J (g σ) := by intro x; rw [gold_eq K i]; exact hJ.1 x
  let E := badBound n i k
  have hE : E=2+(2^k-1)*(2*2^i+4)+(2^k-1)^2 := by
    simp [E,badBound,min_eq_left (show i≤n-i by omega)]
  have hlt : E<Fintype.card K := by rw [hE,hq]; exact exclusion_lt k l i hk hl (by omega)
  have hgood := good_card_lower h2 σ (2^i) (sigma_apply K i) (GoldMap.g_injective σ hf2) B (2^k) hm
  rw [← hE] at hgood
  let D := Parameters σ T B eps
  let L : ℤ := 2^(3*k)
  let N : ℤ := (2 : ℤ)^(2*l+3)-((2 : ℤ)^(3*k)-2^k)*2^(l+3)
  have hN : 0≤N := (Threshold.numerator_positive k l hl).le
  have hL : 0≤L := by dsimp [L]; positivity
  have hlocal (u : goodSet σ B) : N≤L*(Fintype.card (solutionSet σ T B eps u.val) : ℤ) := by
    have hg : Good σ B u.val := (Finset.mem_filter.mp u.property).2
    have hh := good_lower h2 σ T (trace_invariant K i) h1 hf hf2 B eps u.val hg k l hl hq hm
    have heq : Counting.countSolutions (constraints σ T B eps u.val) =
        (solutionSet σ T B eps u.val).card := by
      unfold Counting.countSolutions solutionSet
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fintype.card_coe, ← heq]
    exact hh
  have hsum : (Fintype.card (goodSet σ B) : ℤ)*N≤L*(Fintype.card D : ℤ) := by
    rw [Fintype.card_sigma]
    push_cast
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hlocal u)
  have hgood' : ((Fintype.card K : ℤ)-(E:ℤ))≤(Fintype.card (goodSet σ B):ℤ) := by
    have he := (show E≤Fintype.card K from hlt.le)
    rw [← Nat.cast_sub he]
    exact_mod_cast (show Fintype.card K-E≤Fintype.card (goodSet σ B) by simpa using hgood)
  have htotal := (mul_le_mul_of_nonneg_right hgood' hN).trans hsum
  have hcount : Fintype.card D≤24*representationCount J {x | traceEval T B x=eps} 1 :=
    card_le_24 J _ _ (fun d : D => points σ d.1.val d.2.val)
      (points_injective h2 σ hf2 B T eps)
      (fun d => (points_spec h2 σ hf2 T B eps J hJ' d).1)
      (fun d => (points_spec h2 σ hf2 T B eps J hJ' d).2)
  have hcount' : (Fintype.card D : ℤ)≤24*(representationCount J {x | traceEval T B x=eps} 1 : ℤ) := by exact_mod_cast hcount
  have hfinal := htotal.trans (mul_le_mul_of_nonneg_left hcount' hL)
  rw [← coset_trace K h1 U p] at hfinal
  rw [hq] at hfinal
  have hw : (n+3)/2=l+3 := by omega
  rw [hw,hl']
  dsimp [L,N,E] at hfinal
  rw [hl'] at hfinal
  push_cast at hfinal
  linarith only [hfinal]

end
end GoldStrongD.Quantitative

namespace GoldStrongD.Quantitative
open scoped BigOperators
open Multiplicity FieldBridge MainHigh
variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
noncomputable section

/-- A linear input change and a linear output change preserve the number of
representations in the forward direction. This is enough for lower bounds. -/
theorem count_transport (F J : K → K) (e d : K ≃ₗ[ZMod 2] K)
    (he : ∀ x, J (e x)=d (F x)) (A : Set K) (c : K) :
    representationCount F {x | e x∈A} c ≤ representationCount J A (d c) := by
  classical
  let mapP : (planes F {x | e x∈A} c) → (planes J A (d c)) := fun P =>
    ⟨P.val.map e.toEquiv.toEmbedding, by
      obtain ⟨hc,hm,hs,hj⟩ := (mem_planes F _ c P.val).mp P.property
      apply (mem_planes J A (d c) _).mpr
      refine ⟨by simpa using hc,?_,?_,?_⟩
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact hm y hy
      · rw [Finset.sum_map]
        change (∑ x∈P.val,e x)=0
        rw [← map_sum,hs,map_zero]
      · rw [Finset.sum_map]
        change (∑ x∈P.val,J (e x))=d c
        simp_rw [he,← map_sum,hj]⟩
  have hinj : Function.Injective mapP := by
    intro P Q h
    apply Subtype.ext
    have hh : P.val.map e.toEquiv.toEmbedding=Q.val.map e.toEquiv.toEmbedding := congrArg Subtype.val h
    ext x
    have heq : e x∈P.val.map e.toEquiv.toEmbedding ↔ e x∈Q.val.map e.toEquiv.toEmbedding := by rw [hh]
    simpa using heq
  simpa [planes_card] using Fintype.card_le_of_injective mapP hinj

/-- R11 quantitative lower bound for the reduced exponent, any nonzero color. -/
theorem reduced_quantitative (n k i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hk : 1≤k) (hl : 6*k+3≤n) (hi : Nat.Coprime i n)
    (hsmall : 2*i<n) (J : K → K) (hJ : IsGoldInverse i J) : QuantitativeCoverage n i k J := by
  intro U hu p c hc
  dsimp only
  let e := mulEquiv (gold i c) (pow_ne_zero _ hc)
  let d := mulEquiv c hc
  have hr := (pullEquiv e U).finrank_eq
  have hu' : Module.finrank (ZMod 2) (U.comap e.toLinearMap)+k=n := by omega
  have h := reduced_one_count n k i hn ho hk hl hi hsmall J hJ (U.comap e.toLinearMap) hu' (e.symm p)
  have hmap : ∀ x, J (e x)=d (J x) := inverse_scale hJ c
  have hcount := count_transport J J e d hmap (coset U p) 1
  rw [← pull_coset e U p] at hcount
  have hd : d 1=c := by change c*1=c; simp
  rw [hd] at hcount
  have hcount' : (representationCount J (coset (U.comap e.toLinearMap) (e.symm p)) 1 : ℤ)≤
      (representationCount J (coset U p) c : ℤ) := by exact_mod_cast hcount
  have hcoef : 0≤24*(2:ℤ)^(3*k) := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left hcount' hcoef)
  have hp : (2:ℤ)^(3*k)=(2^k)^3 := by rw [← pow_mul,mul_comm]
  rw [hp] at h'
  exact h'

/-- R11 theorem C with the original denominator 24*2^(3k), for every reduced
exponent representative 1 ≤ i<n. No counting or good-direction assumptions. -/
theorem gold_inverse_quantitative (n k i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (ho : n%2=1) (hk : 1≤k) (hl : 6*k+3≤n) (hi : Nat.Coprime i n)
    (hi0 : 1 ≤ i) (hin : i<n) (J : K → K) (hJ : IsGoldInverse i J) : QuantitativeCoverage n i k J := by
  by_cases hs : 2*i<n
  · exact reduced_quantitative n k i hn ho hk hl hi hs J hJ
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
    have hF := reduced_quantitative n k j hn ho hk hl hj hjsmall F ⟨hFleft,hFright⟩
    intro U hu p c hc
    dsimp only
    have hr := (pullEquiv e U).finrank_eq
    have hu' : Module.finrank (ZMod 2) (U.comap e.toLinearMap)+k=n := by omega
    have h := hF (U.comap e.toLinearMap) hu' (e.symm p) c hc
    dsimp only at h
    have he : ∀ x, J (e x)=(LinearEquiv.refl (ZMod 2) K) (F x) := fun x => rfl
    have hcount := count_transport F J e (LinearEquiv.refl (ZMod 2) K) he (coset U p) c
    rw [← pull_coset e U p] at hcount
    have hcount' : (representationCount F (coset (U.comap e.toLinearMap) (e.symm p)) c : ℤ) ≤
      (representationCount J (coset U p) c : ℤ) := by exact_mod_cast hcount
    have hcoef : 0≤24*((2:ℤ)^k)^3 := by positivity
    have h' := h.trans (mul_le_mul_of_nonneg_left hcount' hcoef)
    have hE : badBound n j k=badBound n i k := by
      unfold badBound
      have he : n-j=i := by dsimp [j]; omega
      rw [he,min_comm]
    rw [hE] at h'
    exact h'

end
end GoldStrongD.Quantitative
