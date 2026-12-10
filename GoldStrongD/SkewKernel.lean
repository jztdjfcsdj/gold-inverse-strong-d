import Mathlib

/-! R11 §2.4. Cardinality version of the skew-polynomial kernel bound.
All proofs in this file are UNVERIFIED until Lean is actually run. -/
namespace GoldStrongD.SkewKernel

variable {K : Type*} [Field K]

/-- Nonempty coefficient sequence, lowest coefficient first. -/
inductive Twisted (K : Type*) where
  | base : K → Twisted K
  | cons : K → Twisted K → Twisted K

namespace Twisted

def degree : Twisted K → ℕ
  | .base _ => 0
  | .cons _ p => p.degree + 1

def lead : Twisted K → K
  | .base a => a
  | .cons _ p => p.lead

def total : Twisted K → K
  | .base a => a
  | .cons a p => a + p.total

def eval (σ : K ≃+* K) : Twisted K → K → K
  | .base a, x => a*x
  | .cons a p, x => a*x + p.eval σ (σ x)

def scale (σ : K ≃+* K) : Twisted K → K → Twisted K
  | .base a, u => .base (a*u)
  | .cons a p, u => .cons (a*u) (p.scale σ (σ u))

/-- Cumulative sums of the coefficient tails. -/
def tails : Twisted K → Twisted K
  | .base a => .base a
  | .cons a p => .cons (a+p.total) p.tails

theorem eval_one (σ : K ≃+* K) (p : Twisted K) : p.eval σ 1 = p.total := by
  induction p with
  | base a => simp [eval, total]
  | cons a p ih => simp [eval, total, ih]

theorem eval_zero (σ : K ≃+* K) (p : Twisted K) : p.eval σ 0 = 0 := by
  induction p with
  | base a => simp [eval]
  | cons a p ih => simp [eval, ih]

theorem eval_scale (σ : K ≃+* K) (p : Twisted K) (u x : K) :
    (p.scale σ u).eval σ x = p.eval σ (u*x) := by
  induction p generalizing u x with
  | base a => simp [scale, eval, mul_assoc]
  | cons a p ih => simp [scale, eval, map_mul, ih, mul_assoc]

theorem degree_scale (σ : K ≃+* K) (p : Twisted K) (u : K) :
    (p.scale σ u).degree = p.degree := by
  induction p generalizing u with
  | base a => rfl
  | cons a p ih => simp [scale, degree, ih]

theorem lead_scale_ne_zero (σ : K ≃+* K) (p : Twisted K) (u : K)
    (hu : u ≠ 0) (hp : p.lead ≠ 0) : (p.scale σ u).lead ≠ 0 := by
  induction p generalizing u with
  | base a => exact mul_ne_zero hp hu
  | cons a p ih =>
    change (p.scale σ (σ u)).lead ≠ 0
    apply ih
    · intro h
      apply hu
      exact σ.injective (h.trans (map_zero σ).symm)
    · exact hp

@[simp] theorem degree_tails (p : Twisted K) : p.tails.degree = p.degree := by
  induction p with
  | base a => rfl
  | cons a p ih => simp [tails, degree, ih]

@[simp] theorem lead_tails (p : Twisted K) : p.tails.lead = p.lead := by
  induction p with
  | base a => rfl
  | cons a p ih => simp [tails, lead, ih]

/-- Telescoping identity: division by the operator σ - 1. -/
theorem eval_tails (σ : K ≃+* K) (p : Twisted K) (x : K) :
    p.tails.eval σ (σ x-x) = p.eval σ (σ x) - p.total*x := by
  induction p generalizing x with
  | base a => simp [tails, eval, total]; ring
  | cons a p ih =>
    simp only [tails, eval, total, map_sub]
    rw [ih (σ x)]
    ring

end Twisted

section Finite
variable [Fintype K]

noncomputable def roots (σ : K ≃+* K) (p : Twisted K) : Finset K := by
  classical
  exact Finset.univ.filter fun x => p.eval σ x = 0

@[simp] theorem mem_roots (σ : K ≃+* K) (p : Twisted K) (x : K) :
    x ∈ roots σ p ↔ p.eval σ x = 0 := by
  classical
  simp [roots]

/-- A map with fibers of size at most two, encoded by a chosen representative
and a Boolean. This avoids vector-space dimension and quotient APIs. -/
theorem card_le_twice_of_fibers {α β : Type*} [Nonempty α]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hm : ∀ x ∈ s, f x ∈ t)
    (hf : ∀ x y z : α, f x = f z → f y = f z → x = z ∨ y = z ∨ x = y) :
    s.card ≤ 2*t.card := by
  classical
  let rep : β → α := fun y => if h : ∃ x, f x = y then Classical.choose h else Classical.choice inferInstance
  have hrep (x : α) : f (rep (f x)) = f x := by
    dsimp [rep]
    rw [dif_pos (show ∃ z, f z = f x from ⟨x,rfl⟩)]
    exact Classical.choose_spec (show ∃ z, f z = f x from ⟨x,rfl⟩)
  let key : α → β × Bool := fun x => (f x, if x = rep (f x) then false else true)
  have hc : s.card ≤ (t.product (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn key
    · intro x hx
      exact Finset.mem_product.mpr ⟨hm x hx,Finset.mem_univ _⟩
    · intro x hx y hy he
      have hxy : f x = f y := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change (if x = rep (f x) then false else true) = (if y = rep (f y) then false else true) at hb
      rw [← hxy] at hb
      have hh := hf x y (rep (f x)) (hrep x).symm (hxy.symm.trans (hrep x).symm)
      rcases hh with h | h | h
      · rw [if_pos h] at hb
        have hy' : y = rep (f x) := by by_contra hn; simp [hn] at hb
        exact h.trans hy'.symm
      · rw [if_pos h] at hb
        have hx' : x = rep (f x) := by by_contra hn; simp [hn] at hb
        exact hx'.trans h.symm
      · exact h
  simpa [Finset.card_product, mul_comm] using hc

/-- Full R11 root-cardinality lemma, assuming only the stated fixed-field
property. It is not a Gold-specific assumption in the final target. -/
theorem card_roots_le (σ : K ≃+* K)
    (hfix : ∀ x : K, σ x = x → x = 0 ∨ x = 1)
    (p : Twisted K) (hp : p.lead ≠ 0) :
    (roots σ p).card ≤ 2^p.degree := by
  classical
  have aux (d : ℕ) : ∀ p : Twisted K, p.degree = d → p.lead ≠ 0 → (roots σ p).card ≤ 2^d := by
   induction d using Nat.strong_induction_on with
   | ind d ih =>
    intro p hd hp
    cases p with
    | base a =>
      have he : roots σ (.base a) = {0} := by
        ext x
        simp only [mem_roots, Twisted.eval, Finset.mem_singleton]
        exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hp, fun h => by simp [h]⟩
      have hpow : 0 < (2 : ℕ)^d := by positivity
      simp [he] <;> omega
    | cons a p =>
      by_cases hn : ∃ u : K, u ≠ 0 ∧ (Twisted.cons a p).eval σ u = 0
      · obtain ⟨u,hu,hroot⟩ := hn
        let P := p.scale σ (σ u)
        have hsu : σ u ≠ 0 := by
          intro he
          exact hu (σ.injective (he.trans (map_zero σ).symm))
        have htot : a*u + P.total = 0 := by
          have ht := Twisted.eval_scale σ (Twisted.cons a p) u 1
          rw [mul_one, hroot, Twisted.eval_one] at ht
          exact ht
        have hfac (x : K) : (Twisted.cons a p).eval σ (u*x) = P.tails.eval σ (σ x-x) := by
          rw [← Twisted.eval_scale]
          change a*u*x + P.eval σ (σ x) = _
          rw [Twisted.eval_tails]
          linear_combination x*htot
        let f : K → K := fun x => σ (x/u) - x/u
        have hmap : ∀ x ∈ roots σ (.cons a p), f x ∈ roots σ P.tails := by
          intro x hx
          rw [mem_roots] at hx ⊢
          have he : u*(x/u)=x := by field_simp
          rw [← he, hfac] at hx
          exact hx
        have hfib : ∀ x y z : K, f x = f z → f y = f z → x = z ∨ y = z ∨ x = y := by
          intro x y z hx hy
          have hfixed (w : K) (hw : f w = f z) : σ (w/u-z/u) = w/u-z/u := by
            change σ (w/u)-w/u = σ (z/u)-z/u at hw
            rw [map_sub]
            linear_combination hw
          rcases hfix _ (hfixed x hx) with hx0 | hx1
          · left
            have he := sub_eq_zero.mp hx0
            exact (div_left_inj' hu).mp he
          rcases hfix _ (hfixed y hy) with hy0 | hy1
          · right; left
            exact (div_left_inj' hu).mp (sub_eq_zero.mp hy0)
          · right; right
            have he : x/u = y/u := by linear_combination hx1-hy1
            exact (div_left_inj' hu).mp he
        have hc := card_le_twice_of_fibers (roots σ (.cons a p)) (roots σ P.tails) f hmap hfib
        have hp' : P.tails.lead ≠ 0 := by
          rw [Twisted.lead_tails]
          exact Twisted.lead_scale_ne_zero σ p (σ u) hsu hp
        have he : P.tails.degree = p.degree := by simp [P, Twisted.degree_scale]
        have hlt : P.tails.degree < d := by
          rw [he, ← hd, Twisted.degree]
          omega
        have hb := ih P.tails.degree hlt P.tails rfl hp'
        calc
          _ ≤ 2*(roots σ P.tails).card := hc
          _ ≤ 2*2^P.tails.degree := Nat.mul_le_mul_left 2 hb
          _ = 2^d := by rw [← hd, he, Twisted.degree, pow_succ, mul_comm]
      · have he : roots σ (.cons a p) = {0} := by
          ext x
          simp only [mem_roots, Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            exact hn ⟨x,hne,hx⟩
          · rintro rfl
            exact Twisted.eval_zero σ _
        have hpow : 0 < (2 : ℕ)^d := by positivity
        simp [he] <;> omega
  
  exact aux p.degree p rfl hp

end Finite
end GoldStrongD.SkewKernel
