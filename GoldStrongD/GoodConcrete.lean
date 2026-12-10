import GoldStrongD.Direction
import GoldStrongD.GoodDirections

/-! R11 §2.3. Explicit good-direction counting, with no assumed good direction.
UNVERIFIED. The exponent must be the smaller representative; the symmetry
step is implemented separately. -/
namespace GoldStrongD.GoodConcrete
open Parameterization Direction GoodDirections TraceExpansion Integration
variable {K : Type*} [Field K] [Fintype K] [Module (ZMod 2) K]

/-- Goodness expressed without ratios (the leading coefficient numerator). -/
def Good (σ : K ≃+* K) (B : Submodule (ZMod 2) K) (u : K) : Prop :=
  u ≠ 0 ∧ u ≠ 1 ∧ eta σ u ∉ B ∧ eta σ (u+1) ∉ B ∧
    eta σ u + eta σ (u+1) ∉ B ∧
    ∀ a b : B, ¬(a=0 ∧ b=0) → (a:K)*g σ (u+1)+(b:K)*g σ u ≠ 0

noncomputable def nz (B : Submodule (ZMod 2) K) [Fintype B] : Finset B := by
  classical
  exact Finset.univ.erase 0

/-- A collision among the reciprocal Gold values is a root of the ordinary
polynomial from §2.3. -/
theorem collision_mem (h2 : (2 : K)=0) (σ : K ≃+* K) (s : ℕ)
    (hs : ∀ x : K, σ x=x^s) (u h : K) (hu : u≠0) (hv : u+1≠0)
    (he : eta σ u + eta σ (u+1)=h) : u ∈ collisionRoots s h := by
  classical
  have hgu : g σ u ≠ 0 := mul_ne_zero hu (by simpa using hu)
  have hgv : g σ (u+1) ≠ 0 := mul_ne_zero hv ((map_ne_zero σ).2 hv)
  have he' : h*(g σ u*g σ (u+1)) = g σ u+g σ (u+1) := by
    rw [← he]
    unfold eta
    field_simp [hgu,hgv] <;> ring
  have hprod : g σ u*g σ (u+1)=(u*(u+1))^(s+1) := by
    simp only [g,hs,pow_succ,mul_pow] <;> ring
  have hsum : g σ u+g σ (u+1)=u^s+u+1 := by
    unfold g
    rw [map_add,map_one,hs u]
    linear_combination (u*u^s)*h2
  rw [hprod,hsum] at he'
  simp only [collisionRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  linear_combination he' + (u^s+u+1)*h2

private theorem card_at_most_one {α : Type*} [DecidableEq α] (S : Finset α)
    (h : ∀ x ∈ S, ∀ y ∈ S, x=y) : S.card ≤ 1 := by
  exact Finset.card_le_one.mpr h

theorem eta_injective (σ : K ≃+* K) (hi : Function.Injective (g σ)) :
    Function.Injective (eta σ) := by
  intro x y h
  exact hi (inv_injective h)

/-- Injectivity of the ratio (v/u)^d on the permitted directions. -/
theorem ratio_injective (σ : K ≃+* K) (hi : Function.Injective (g σ))
    {x y : K} (hx : x≠0) (hy : y≠0)
    (h : g σ (x+1)/g σ x = g σ (y+1)/g σ y) : x=y := by
  have hratio (t : K) : g σ ((t+1)/t)=g σ (t+1)/g σ t := by
    simp only [g,map_div₀,mul_div_mul_comm]
  have he := hi ((hratio x).trans (h.trans (hratio y).symm))
  have he' := (div_eq_div_iff hx hy).mp he
  linear_combination -he'

/-- A fixed nonzero ordered pair excludes at most one allowed direction. -/
theorem pair_unique (σ : K ≃+* K) (hi : Function.Injective (g σ))
    {a b x y : K} (ha : a≠0) (hx : x≠0) (hy : y≠0)
    (ex : a*g σ (x+1)+b*g σ x=0) (ey : a*g σ (y+1)+b*g σ y=0) : x=y := by
  have hxg : g σ x≠0 := mul_ne_zero hx (by simpa using hx)
  have hyg : g σ y≠0 := mul_ne_zero hy (by simpa using hy)
  apply ratio_injective σ hi hx hy
  have hcross : a*(g σ (x+1)*g σ y - g σ (y+1)*g σ x)=0 := by
    linear_combination g σ y*ex - g σ x*ey
  have he := (mul_eq_zero.mp hcross).resolve_left ha
  exact (div_eq_div_iff hxg hyg).mpr (sub_eq_zero.mp he)

noncomputable def goodSet (σ : K ≃+* K) (B : Submodule (ZMod 2) K) : Finset K := by
  classical
  exact Finset.univ.filter (fun u => Good σ B u)

/-- Concrete exclusion union and exact R11 bound. -/
theorem exists_good (h2 : (2 : K)=0) (σ : K ≃+* K) (s : ℕ)
    (hs : ∀ x : K, σ x=x^s) (hi : Function.Injective (g σ))
    (B : Submodule (ZMod 2) K) [Fintype B] (m : ℕ) (hm : Fintype.card B=m)
    (hq : 2+(m-1)*(2*s+4)+(m-1)^2 < Fintype.card K) : ∃ u, Good σ B u := by
  classical
  let S := nz B
  let f : B → Finset K := fun h => Finset.univ.filter fun u => eta σ u=(h:K)
  let j : B → Finset K := fun h => Finset.univ.filter fun u => eta σ (u+1)=(h:K)
  let p : B × B → Finset K := fun h => Finset.univ.filter fun u =>
    u≠0 ∧ u≠1 ∧ (h.1:K)*g σ (u+1)+(h.2:K)*g σ u=0
  let bad := ({0,1} : Finset K) ∪ S.biUnion f ∪ S.biUnion j ∪
    S.biUnion (fun h => collisionRoots s (h:K)) ∪ (S.product S).biUnion p
  have hS : S.card=m-1 := by simp [S,nz,hm]
  have hnon (h : B) (hh : h ∈ S) : (h:K) ≠ 0 := by
    have hh' : h≠0 := (Finset.mem_erase.mp hh).1
    simpa using hh'
  have hf (h : B) (_ : h ∈ S) : (f h).card ≤ 1 := by
    apply card_at_most_one
    intro x hx y hy
    have ex : eta σ x=(h:K) := (Finset.mem_filter.mp hx).2
    have ey : eta σ y=(h:K) := (Finset.mem_filter.mp hy).2
    exact eta_injective σ hi (ex.trans ey.symm)
  have hj (h : B) (_ : h ∈ S) : (j h).card ≤ 1 := by
    apply card_at_most_one
    intro x hx y hy
    have ex : eta σ (x+1)=(h:K) := (Finset.mem_filter.mp hx).2
    have ey : eta σ (y+1)=(h:K) := (Finset.mem_filter.mp hy).2
    exact add_right_cancel (eta_injective σ hi (ex.trans ey.symm))
  have hp (h : B × B) (hh : h ∈ S.product S) : (p h).card ≤ 1 := by
    apply card_at_most_one
    intro x hx y hy
    obtain ⟨hx0,_,ex⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy0,_,ey⟩ := (Finset.mem_filter.mp hy).2
    exact pair_unique σ hi (hnon h.1 (Finset.mem_product.mp hh).1) hx0 hy0 ex ey
  have hb := union_bound S ({0,1}:Finset K) f j (fun h => collisionRoots s (h:K)) p (s+1)
    (by simp) hf hj (fun h hh => collisionRoots_card s (h:K) (hnon h hh)) hp
  have hb' : bad.card ≤ 2+(m-1)*(2*s+4)+(m-1)^2 := by
    simpa [bad,hS, show 2*(s+1)+2=2*s+4 by omega] using hb
  obtain ⟨u,hu⟩ := good_exists bad _ hb' hq
  have hu0 : u≠0 := by intro he; apply hu; simp [bad,he]
  have hu1 : u≠1 := by intro he; apply hu; simp [bad,he]
  have hv0 : u+1≠0 := fun he => hu1 (Algebra.eq_of_add_eq_zero h2 he)
  have hgu : g σ u≠0 := mul_ne_zero hu0 (by simpa using hu0)
  have hgv : g σ (u+1)≠0 := mul_ne_zero hv0 ((map_ne_zero σ).2 hv0)
  have huv : eta σ u ≠ eta σ (u+1) := by
    intro he
    have hh := eta_injective σ hi he
    exact one_ne_zero (by linear_combination -hh)
  refine ⟨u,hu0,hu1,?_,?_,?_,?_⟩
  · intro h
    let b : B := ⟨eta σ u,h⟩
    have hb : b ∈ S := by simp [S,nz,b,eta,hgu,Subtype.ext_iff]
    apply hu
    simp only [bad,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,by simp [f,b]⟩))))
  · intro h
    let b : B := ⟨eta σ (u+1),h⟩
    have hb : b ∈ S := by simp [S,nz,b,eta,hgv,Subtype.ext_iff]
    apply hu
    simp only [bad,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,by simp [j,b]⟩)))
  · intro h
    let b : B := ⟨eta σ u+eta σ (u+1),h⟩
    have hne : eta σ u+eta σ (u+1)≠0 := fun he => huv (Algebra.eq_of_add_eq_zero h2 he)
    have hb : b ∈ S := by simp [S,nz,b,hne,Subtype.ext_iff]
    apply hu
    simp only [bad,Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,collision_mem h2 σ s hs u (b:K) hu0 hv0 rfl⟩))
  · intro a b hab he
    have ha : a≠0 := by
      intro ha; subst a
      simp only [Submodule.coe_zero,zero_mul,zero_add] at he
      have hb : b=0 := by simpa using (mul_eq_zero.mp he).resolve_right hgu
      exact hab ⟨rfl,hb⟩
    have hb : b≠0 := by
      intro hb; subst b
      simp only [Submodule.coe_zero,zero_mul,add_zero] at he
      have ha' : a=0 := by simpa using (mul_eq_zero.mp he).resolve_right hgv
      exact ha ha'
    apply hu
    simp only [bad,Finset.mem_union]
    exact Or.inr (Finset.mem_biUnion.mpr ⟨(a,b),by simp [S,nz,ha,hb],by simp [p,hu0,hu1,he]⟩)

/-- Connect the concrete good direction to the existing Fourier proof. -/
theorem good_four (h2 : (2 : K)=0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x)=T x) (h1 : T 1=1)
    (hf : ∀ x : K, σ x=x → x=0 ∨ x=1) (hf2 : ∀ x : K, σ (σ x)=x → x=0 ∨ x=1)
    (J : K → K) (hJ : Function.LeftInverse J (g σ))
    (B : Submodule (ZMod 2) K) [Fintype B] (eps : B →+ ZMod 2)
    (u : K) (hg : Good σ B u) (k l : ℕ) (hl : 3*k ≤ l)
    (hq : Fintype.card K=2^(2*l+3)) (hm : Fintype.card B=2^k) :
    HasFour J {x | traceEval T B x=eps} 1 := by
  let r := σ.symm u
  have hru : σ r=u := σ.apply_symm_apply u
  have hr : r≠0 := by intro h; apply hg.1; rw [← hru,h,map_zero]
  have hr1 : r≠1 := by intro h; apply hg.2.1; rw [← hru,h,map_one]
  have hs : r+1≠0 := fun he => hr1 (Algebra.eq_of_add_eq_zero h2 he)
  have hd := delta_ne h2 σ hf2 hr hr1
  apply fixed_direction T B h2 σ hT h1 hf J hJ eps u
    (A σ r (r+1)) (D σ r (r+1)) (C σ r (r+1))
    (A σ r r) (D σ r r) (C σ r r) ?_ ?_ ?_ k l hl hq hm
  · intro t
    simpa only [param,hru] using common h2 σ r t hd
  · intro a b hab
    apply mixed_nonzero σ r (a:K) (b:K) hd
    simpa only [map_add,map_one,hru] using hg.2.2.2.2.2 a b hab
  · intro h hh
    by_contra! hn
    have hn' : ∀ t, T ((h:K)*dlin σ r t)=0 := by simpa only [dlin,hru] using hn
    rcases annihilator_four h2 σ T hT h1 hf hf2 r (h:K) hr hs hd hn' with he|he|he|he
    · exact hh (by simpa using he)
    · rw [hru] at he; exact hg.2.2.1 (he ▸ h.property)
    · rw [hru] at he; exact hg.2.2.2.1 (he ▸ h.property)
    · rw [hru] at he; exact hg.2.2.2.2.1 (he ▸ h.property)


theorem good_card_lower (h2 : (2 : K)=0) (σ : K ≃+* K) (s : ℕ)
    (hs : ∀ x : K, σ x=x^s) (hi : Function.Injective (g σ))
    (B : Submodule (ZMod 2) K) [Fintype B] (m : ℕ) (hm : Fintype.card B=m)
    : Fintype.card K - (2+(m-1)*(2*s+4)+(m-1)^2) ≤
      (goodSet σ B).card := by
  classical
  let S := nz B
  let f : B → Finset K := fun h => Finset.univ.filter fun u => eta σ u=(h:K)
  let j : B → Finset K := fun h => Finset.univ.filter fun u => eta σ (u+1)=(h:K)
  let p : B × B → Finset K := fun h => Finset.univ.filter fun u =>
    u≠0 ∧ u≠1 ∧ (h.1:K)*g σ (u+1)+(h.2:K)*g σ u=0
  let bad := ({0,1} : Finset K) ∪ S.biUnion f ∪ S.biUnion j ∪
    S.biUnion (fun h => collisionRoots s (h:K)) ∪ (S.product S).biUnion p
  have hS : S.card=m-1 := by simp [S,nz,hm]
  have hnon (h : B) (hh : h ∈ S) : (h:K) ≠ 0 := by
    have hh' : h≠0 := (Finset.mem_erase.mp hh).1
    simpa using hh'
  have hf (h : B) (_ : h ∈ S) : (f h).card ≤ 1 := by
    apply card_at_most_one
    intro x hx y hy
    have ex : eta σ x=(h:K) := (Finset.mem_filter.mp hx).2
    have ey : eta σ y=(h:K) := (Finset.mem_filter.mp hy).2
    exact eta_injective σ hi (ex.trans ey.symm)
  have hj (h : B) (_ : h ∈ S) : (j h).card ≤ 1 := by
    apply card_at_most_one
    intro x hx y hy
    have ex : eta σ (x+1)=(h:K) := (Finset.mem_filter.mp hx).2
    have ey : eta σ (y+1)=(h:K) := (Finset.mem_filter.mp hy).2
    exact add_right_cancel (eta_injective σ hi (ex.trans ey.symm))
  have hp (h : B × B) (hh : h ∈ S.product S) : (p h).card ≤ 1 := by
    apply card_at_most_one
    intro x hx y hy
    obtain ⟨hx0,_,ex⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy0,_,ey⟩ := (Finset.mem_filter.mp hy).2
    exact pair_unique σ hi (hnon h.1 (Finset.mem_product.mp hh).1) hx0 hy0 ex ey
  have hb := union_bound S ({0,1}:Finset K) f j (fun h => collisionRoots s (h:K)) p (s+1)
    (by simp) hf hj (fun h hh => collisionRoots_card s (h:K) (hnon h hh)) hp
  have hb' : bad.card ≤ 2+(m-1)*(2*s+4)+(m-1)^2 := by
    simpa [bad,hS, show 2*(s+1)+2=2*s+4 by omega] using hb
  have hgood (u : K) (hu : u ∉ bad) : Good σ B u := by
    have hu0 : u≠0 := by intro he; apply hu; simp [bad,he]
    have hu1 : u≠1 := by intro he; apply hu; simp [bad,he]
    have hv0 : u+1≠0 := fun he => hu1 (Algebra.eq_of_add_eq_zero h2 he)
    have hgu : g σ u≠0 := mul_ne_zero hu0 (by simpa using hu0)
    have hgv : g σ (u+1)≠0 := mul_ne_zero hv0 ((map_ne_zero σ).2 hv0)
    have huv : eta σ u ≠ eta σ (u+1) := by
      intro he
      have hh := eta_injective σ hi he
      exact one_ne_zero (by linear_combination -hh)
    refine ⟨hu0,hu1,?_,?_,?_,?_⟩
    · intro h
      let b : B := ⟨eta σ u,h⟩
      have hb : b ∈ S := by simp [S,nz,b,eta,hgu,Subtype.ext_iff]
      apply hu
      simp only [bad,Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,by simp [f,b]⟩))))
    · intro h
      let b : B := ⟨eta σ (u+1),h⟩
      have hb : b ∈ S := by simp [S,nz,b,eta,hgv,Subtype.ext_iff]
      apply hu
      simp only [bad,Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,by simp [j,b]⟩)))
    · intro h
      let b : B := ⟨eta σ u+eta σ (u+1),h⟩
      have hne : eta σ u+eta σ (u+1)≠0 := fun he => huv (Algebra.eq_of_add_eq_zero h2 he)
      have hb : b ∈ S := by simp [S,nz,b,hne,Subtype.ext_iff]
      apply hu
      simp only [bad,Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,collision_mem h2 σ s hs u (b:K) hu0 hv0 rfl⟩))
    · intro a b hab he
      have ha : a≠0 := by
        intro ha; subst a
        simp only [Submodule.coe_zero,zero_mul,zero_add] at he
        have hb : b=0 := by simpa using (mul_eq_zero.mp he).resolve_right hgu
        exact hab ⟨rfl,hb⟩
      have hb : b≠0 := by
        intro hb; subst b
        simp only [Submodule.coe_zero,zero_mul,add_zero] at he
        have ha' : a=0 := by simpa using (mul_eq_zero.mp he).resolve_right hgv
        exact ha ha'
      apply hu
      simp only [bad,Finset.mem_union]
      exact Or.inr (Finset.mem_biUnion.mpr ⟨(a,b),by simp [S,nz,ha,hb],by simp [p,hu0,hu1,he]⟩)
  have hsub : Finset.univ \ bad ⊆ goodSet σ B := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood u (Finset.mem_sdiff.mp hu).2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ] at hc
  omega

theorem good_lower (h2 : (2 : K)=0) (σ : K ≃+* K) (T : K →+ ZMod 2)
    (hT : ∀ x, T (σ x)=T x) (h1 : T 1=1)
    (hf : ∀ x : K, σ x=x → x=0 ∨ x=1) (hf2 : ∀ x : K, σ (σ x)=x → x=0 ∨ x=1)
    (B : Submodule (ZMod 2) K) [Fintype B] (eps : B →+ ZMod 2)
    (u : K) (hg : Good σ B u) (k l : ℕ) (hl : 3*k ≤ l)
    (hq : Fintype.card K=2^(2*l+3)) (hm : Fintype.card B=2^k) :
    (2 : ℤ)^(3*k) * (Counting.countSolutions (fun t : K => constraint T B eps
      (g σ (param σ (σ.symm u) (σ.symm u+1) t))
      (g σ (param σ (σ.symm u) (σ.symm u) t))
      (derivative σ u (param σ (σ.symm u) (σ.symm u+1) t))) : ℤ) ≥
      (2 : ℤ)^(2*l+3) - ((2 : ℤ)^(3*k)-2^k)*2^(l+3) := by
  let r := σ.symm u
  have hru : σ r=u := σ.apply_symm_apply u
  have hr : r≠0 := by intro h; apply hg.1; rw [← hru,h,map_zero]
  have hr1 : r≠1 := by intro h; apply hg.2.1; rw [← hru,h,map_one]
  have hs : r+1≠0 := fun he => hr1 (Algebra.eq_of_add_eq_zero h2 he)
  have hd := delta_ne h2 σ hf2 hr hr1
  apply fixed_direction_lower T B h2 σ hT h1 hf eps u
    (A σ r (r+1)) (D σ r (r+1)) (C σ r (r+1))
    (A σ r r) (D σ r r) (C σ r r) ?_ ?_ ?_ k l hl hq hm
  · intro t
    simpa only [param,hru] using common h2 σ r t hd
  · intro a b hab
    apply mixed_nonzero σ r (a:K) (b:K) hd
    simpa only [map_add,map_one,hru] using hg.2.2.2.2.2 a b hab
  · intro h hh
    by_contra! hn
    have hn' : ∀ t, T ((h:K)*dlin σ r t)=0 := by simpa only [dlin,hru] using hn
    rcases annihilator_four h2 σ T hT h1 hf hf2 r (h:K) hr hs hd hn' with he|he|he|he
    · exact hh (by simpa using he)
    · rw [hru] at he; exact hg.2.2.1 (he ▸ h.property)
    · rw [hru] at he; exact hg.2.2.2.1 (he ▸ h.property)
    · rw [hru] at he; exact hg.2.2.2.2.1 (he ▸ h.property)

end GoldStrongD.GoodConcrete
