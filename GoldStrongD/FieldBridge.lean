import GoldStrongD.GoodConcrete

/-! R11 §§2.1–2.2. Instantiate the field and trace hypotheses using Mathlib.
UNVERIFIED; uses the canonical ZMod 2 algebra, not an arbitrary module structure. -/
namespace GoldStrongD.FieldBridge
open Parameterization Integration
open Function
variable (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
noncomputable section

 def frob : K ≃ₐ[ZMod 2] K := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K

 def sigmaAlg : ℕ → K ≃ₐ[ZMod 2] K
  | 0 => AlgEquiv.refl
  | i+1 => (sigmaAlg i).trans (frob K)

 def sigma (i : ℕ) : K ≃+* K := (sigmaAlg K i).toRingEquiv

 theorem frob_apply (x : K) : frob K x=x^2 := by
  simp [frob,FiniteField.frobeniusAlgEquivOfAlgebraic_apply]

 theorem sigma_apply (i : ℕ) (x : K) : sigma K i x=x^(2^i) := by
  induction i with
  | zero => simp [sigma,sigmaAlg]
  | succ i ih =>
    change frob K (sigma K i x) = _
    rw [frob_apply,ih,← pow_mul,pow_succ]

 theorem sigma_iterate (i : ℕ) (x : K) : sigma K i x=(frob K)^[i] x := by
  rw [sigma_apply]
  have he := FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate (ZMod 2) K i
  have hx := congrFun he x
  simpa [frob] using hx.symm

 theorem characteristic_two : (2 : K)=0 := by
  calc
    (2 : K) = algebraMap (ZMod 2) K (2 : ZMod 2) := by
      exact (map_natCast (algebraMap (ZMod 2) K) 2).symm
    _ = algebraMap (ZMod 2) K 0 :=
      congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
    _ = 0 := map_zero _

 theorem field_card (n : ℕ) (hn : Module.finrank (ZMod 2) K=n) : Fintype.card K=2^n := by
  rw [← hn]
  exact (FiniteField.pow_finrank_eq_card 2 K).symm

 theorem fixed (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n) (hi : Nat.Coprime i n)
    (x : K) (hx : sigma K i x=x) : x=0 ∨ x=1 := by
  have hpi : Function.IsPeriodicPt (frob K) i x := (sigma_iterate K i x).symm.trans hx
  have hpn : Function.IsPeriodicPt (frob K) n x := by
    change (frob K)^[n] x=x
    rw [← sigma_iterate K n x,sigma_apply,← field_card K n hn]
    exact FiniteField.pow_card x
  have hg := hpi.gcd hpn
  rw [show i.gcd n=1 from hi] at hg
  have hsq : x^2=x := by
    change (frob K)^[1] x=x at hg
    simpa [frob_apply] using hg
  have he : x*(x-1)=0 := by linear_combination hsq
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

 theorem fixed_twice (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n) (hi : Nat.Coprime i n)
    (ho : n%2=1) (x : K) (hx : sigma K i (sigma K i x)=x) : x=0 ∨ x=1 := by
  have htwo : Nat.Coprime 2 n := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    omega
  have hcop : Nat.Coprime (2*i) n := Nat.Coprime.mul_left htwo hi
  apply fixed K n (2*i) hn hcop x
  simp only [sigma_apply] at hx ⊢
  rw [← pow_mul,← pow_add] at hx
  simpa [two_mul] using hx

 theorem gold_eq (i : ℕ) (x : K) : g (sigma K i) x=gold i x := by
  rw [g,sigma_apply,gold,pow_succ,mul_comm]

 theorem gold_bijective (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n) (hi : Nat.Coprime i n)
    (ho : n%2=1) : Function.Bijective (gold i : K → K) := by
  have h := GoldMap.g_bijective (sigma K i) (fixed_twice K n i hn hi ho)
  rwa [show g (sigma K i) = (gold i : K → K) from funext (gold_eq K i)] at h

 def trace : K →+ ZMod 2 := (Algebra.trace (ZMod 2) K).toAddMonoidHom

 theorem trace_invariant (i : ℕ) (x : K) : trace K (sigma K i x)=trace K x :=
  Algebra.trace_eq_of_algEquiv (sigmaAlg K i) x

 theorem trace_one (n : ℕ) (hn : Module.finrank (ZMod 2) K=n) (ho : n%2=1) : trace K 1=1 := by
  change Algebra.trace (ZMod 2) K 1=1
  rw [← map_one (algebraMap (ZMod 2) K),Algebra.trace_algebraMap,hn]
  have hcast : (n : ZMod 2)=1 := by
    obtain ⟨m,hm⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
    rw [hm,Nat.cast_add,Nat.cast_mul]
    change (2 : ZMod 2) * (m : ZMod 2) + 1 = 1
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  simpa using hcast

/-- The trace pairing is a linear equivalence to the dual space. -/
 def pairing (h1 : trace K 1=1) : K ≃ₗ[ZMod 2] Module.Dual (ZMod 2) K :=
  LinearEquiv.ofInjectiveOfFinrankEq (Algebra.traceForm (ZMod 2) K)
    (by
      intro a b hab
      have hz : ∀ t : K, trace K ((a-b)*t)=0 := by
        intro t
        have ht := DFunLike.congr_fun hab t
        change trace K (a*t)=trace K (b*t) at ht
        rw [sub_mul,map_sub,ht,sub_self]
      exact sub_eq_zero.mp (TraceExpansion.nondegenerate_of_one (trace K) h1 _ hz)) (by simp)

 theorem pairing_apply (h1 : trace K 1=1) (b x : K) : pairing K h1 b x=trace K (b*x) := by
  rfl

 def annihilator (h1 : trace K 1=1) (U : Submodule (ZMod 2) K) : Submodule (ZMod 2) K :=
  U.dualAnnihilator.comap (pairing K h1).toLinearMap

 def annEquiv (h1 : trace K 1=1) (U : Submodule (ZMod 2) K) :
    annihilator K h1 U ≃ₗ[ZMod 2] U.dualAnnihilator where
  toFun b := ⟨pairing K h1 b,b.property⟩
  invFun f := ⟨(pairing K h1).symm f,by change pairing K h1 ((pairing K h1).symm f) ∈ U.dualAnnihilator; simpa using f.property⟩
  left_inv b := by ext; simp
  right_inv f := by ext x; simp
  map_add' a b := by ext x; simp
  map_smul' a b := by ext x; simp

 theorem ann_card (h1 : trace K 1=1) (U : Submodule (ZMod 2) K) (n k : ℕ)
    (hn : Module.finrank (ZMod 2) K=n) (hu : Module.finrank (ZMod 2) U+k=n)
    [Fintype (annihilator K h1 U)] : Fintype.card (annihilator K h1 U)=2^k := by
  have hr := (annEquiv K h1 U).finrank_eq
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hk : Module.finrank (ZMod 2) (annihilator K h1 U)=k := by omega
  rw [← hk]
  exact (FiniteField.pow_finrank_eq_card 2 _).symm

 theorem double_ann (U : Submodule (ZMod 2) K) : U.dualAnnihilator.dualCoannihilator=U := by
  exact Subspace.dualAnnihilator_dualCoannihilator_eq

 theorem coset_trace (h1 : trace K 1=1) (U : Submodule (ZMod 2) K) (p : K) :
    coset U p = {x | traceEval (trace K) (annihilator K h1 U) x = traceEval (trace K) (annihilator K h1 U) p} := by
  ext x
  change x-p ∈ U ↔ traceEval (trace K) (annihilator K h1 U) x = traceEval (trace K) (annihilator K h1 U) p
  constructor
  · intro hx
    ext b
    have hb : pairing K h1 b ∈ U.dualAnnihilator := b.property
    have he := ((Submodule.mem_dualAnnihilator _).mp hb) _ hx
    rw [pairing_apply,mul_sub,map_sub] at he
    exact sub_eq_zero.mp he
  · intro hx
    rw [← double_ann K U,Submodule.mem_dualCoannihilator]
    intro f hf
    let b : annihilator K h1 U := (annEquiv K h1 U).symm ⟨f,hf⟩
    have hb : pairing K h1 b=f := congrArg Subtype.val ((annEquiv K h1 U).apply_symm_apply ⟨f,hf⟩)
    rw [← hb,pairing_apply,mul_sub,map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hx b)

end
end GoldStrongD.FieldBridge
