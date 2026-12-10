import Mathlib

/-! R11 §2.3. Ordinary polynomial root bound and finite union bound.
UNVERIFIED; reduction of the actual Gold bad directions to these sets is pending. -/
namespace GoldStrongD.GoodDirections
open Polynomial
variable {K : Type*} [Field K] [Fintype K]

noncomputable def collisionPoly (s : ℕ) (h : K) : K[X] :=
  C h * (X * (X + 1))^(s+1) + (X^s + X + 1)

theorem collisionPoly_eval (s : ℕ) (h u : K) :
    (collisionPoly s h).eval u = h*(u*(u+1))^(s+1)+(u^s+u+1) := by
  simp [collisionPoly]

theorem collisionPoly_degree (s : ℕ) (h : K) (hh : h ≠ 0) :
    (collisionPoly s h).natDegree = 2*(s+1) := by
  have hX : (X + 1 : K[X]).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hM : (X * (X + 1) : K[X]).natDegree = 2 := by
    rw [natDegree_mul (by simp) (by intro he; rw [he] at hX; simp at hX), natDegree_X, hX]
  have hM0 : (X * (X + 1) : K[X]) ≠ 0 := by
    intro he
    rw [he] at hM
    simp at hM
  have hL : (C h * (X * (X + 1))^(s+1) : K[X]).natDegree = 2*(s+1) := by
    rw [natDegree_mul (C_ne_zero.mpr hh) (pow_ne_zero _ hM0), natDegree_C, natDegree_pow, hM, zero_add]
    exact Nat.mul_comm _ _
  have hR : (X^s + X + 1 : K[X]).natDegree ≤ max s 1 := by
    calc
      _ ≤ max (X^s + X : K[X]).natDegree (1 : K[X]).natDegree := natDegree_add_le _ _
      _ ≤ max (max (X^s : K[X]).natDegree (X : K[X]).natDegree) (1 : K[X]).natDegree :=
        max_le_max (natDegree_add_le _ _) le_rfl
      _ = _ := by simp
  unfold collisionPoly
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hL
  · rw [hL]
    omega

theorem collisionPoly_ne_zero (s : ℕ) (h : K) (hh : h ≠ 0) : collisionPoly s h ≠ 0 := by
  intro he
  have hd := collisionPoly_degree s h hh
  rw [he, natDegree_zero] at hd
  omega

noncomputable def collisionRoots (s : ℕ) (h : K) : Finset K := by
  classical
  exact Finset.univ.filter fun u => h*(u*(u+1))^(s+1)+(u^s+u+1)=0

theorem collisionRoots_card (s : ℕ) (h : K) (hh : h ≠ 0) :
    (collisionRoots s h).card ≤ 2*(s+1) := by
  classical
  have hsub : collisionRoots s h ⊆ (collisionPoly s h).roots.toFinset := by
    intro u hu
    have he : h*(u*(u+1))^(s+1)+(u^s+u+1)=0 := by simpa [collisionRoots] using hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (collisionPoly_ne_zero s h hh)]
    exact (collisionPoly_eval s h u).trans he
  calc
    _ ≤ (collisionPoly s h).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (collisionPoly s h).roots.card := Multiset.toFinset_card_le _
    _ ≤ (collisionPoly s h).natDegree := Polynomial.card_roots' _
    _ = _ := collisionPoly_degree s h hh

/-- A union bound for the two special points, three G1 exclusions per h,
and one G2 exclusion per ordered pair. Each component bound is explicit. -/
theorem union_bound {A H : Type*} [DecidableEq A] [DecidableEq H]
    (S : Finset H) (special : Finset A) (f g r : H → Finset A)
    (p : H × H → Finset A) (d : ℕ)
    (hs : special.card ≤ 2)
    (hf : ∀ h ∈ S, (f h).card ≤ 1)
    (hg : ∀ h ∈ S, (g h).card ≤ 1)
    (hr : ∀ h ∈ S, (r h).card ≤ 2*d)
    (hp : ∀ h ∈ S.product S, (p h).card ≤ 1) :
    (special ∪ S.biUnion f ∪ S.biUnion g ∪ S.biUnion r ∪ (S.product S).biUnion p).card
      ≤ 2 + S.card*(2*d+2) + S.card^2 := by
  have aux (T : Finset H) (F : H → Finset A) (b : ℕ)
      (hb : ∀ h ∈ T, (F h).card ≤ b) : (T.biUnion F).card ≤ T.card*b := by
    calc
      _ ≤ ∑ h ∈ T, (F h).card := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ T, b := Finset.sum_le_sum hb
      _ = _ := by simp
  have hp' : ((S.product S).biUnion p).card ≤ S.card^2 := by
    calc
      _ ≤ ∑ h ∈ S.product S, (p h).card := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ S.product S, (1 : ℕ) := Finset.sum_le_sum hp
      _ = _ := by simp [pow_two]
  have hf' := aux S f 1 hf
  have hg' := aux S g 1 hg
  have hr' := aux S r (2*d) hr
  have hu := Finset.card_union_le (special ∪ S.biUnion f ∪ S.biUnion g ∪ S.biUnion r) ((S.product S).biUnion p)
  have hu1 := Finset.card_union_le (special ∪ S.biUnion f ∪ S.biUnion g) (S.biUnion r)
  have hu2 := Finset.card_union_le (special ∪ S.biUnion f) (S.biUnion g)
  have hu3 := Finset.card_union_le special (S.biUnion f)
  simp only [mul_one] at hf' hg'
  rw [mul_add, mul_two]
  omega

/-- Arithmetic suffices to choose a direction once the union bound is known. -/
theorem good_exists {A : Type*} [Fintype A] [DecidableEq A] (bad : Finset A)
    (E : ℕ) (hb : bad.card ≤ E) (hq : E < Fintype.card A) : ∃ u : A, u ∉ bad := by
  by_contra hn
  push_neg at hn
  have he : bad = Finset.univ := by ext u; simp [hn u]
  rw [he, Finset.card_univ] at hb
  omega

end GoldStrongD.GoodDirections
