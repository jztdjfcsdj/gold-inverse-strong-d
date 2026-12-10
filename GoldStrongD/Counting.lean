import GoldStrongD.Walsh

/-! R11 §2.6. Abstract character orthogonality and exact integer count.
UNVERIFIED; instantiate C with the triple of trace constraints in R11. -/
namespace GoldStrongD.Counting
open scoped BigOperators
open GoldStrongD.Walsh
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {T C : Type*} [Fintype T] [AddCommGroup C] [Fintype C]

noncomputable def countSolutions (F : T → C →+ ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter fun t => F t = 0).card

theorem orthogonality (L : C →+ ZMod 2) :
    (∑ c : C, sign (L c)) = if L = 0 then (Fintype.card C : ℤ) else 0 := by
  classical
  by_cases h : L = 0
  · subst L
    simp
  · have hn : ∃ c, L c ≠ 0 := by
      by_contra hh
      push_neg at hh
      apply h
      ext c
      exact hh c
    simp [h, sum_char_eq_zero L hn]

theorem exact_count (F : T → C →+ ZMod 2) :
    (Fintype.card C : ℤ) * countSolutions F = ∑ c : C, ∑ t : T, sign (F t c) := by
  classical
  rw [Finset.sum_comm]
  simp_rw [orthogonality]
  rw [← Finset.sum_filter]
  simp [countSolutions, mul_comm]

/-- The zero character contributes q. The other pure difference characters
contribute zero. Every remaining character contributes at least -W. -/
theorem count_lower (F : T → C →+ ZMod 2) (pure : Finset C) (W : ℤ)
    (hz : 0 ∈ pure)
    (hp : ∀ c ∈ pure, c ≠ 0 → (∑ t : T, sign (F t c)) = 0)
    (hn : ∀ c ∉ pure, -(W) ≤ ∑ t : T, sign (F t c)) :
    (Fintype.card C : ℤ) * countSolutions F ≥
      (Fintype.card T : ℤ) - ((Fintype.card C : ℤ) - pure.card)*W := by
  classical
  let S := Finset.univ \ pure
  have hsub : pure ⊆ (Finset.univ : Finset C) := Finset.subset_univ _
  have hcard : S.card = Fintype.card C - pure.card := by
    simp [S, Finset.card_sdiff_of_subset hsub]
  have hc : pure.card ≤ Fintype.card C := by simpa using Finset.card_le_card hsub
  have hs : (∑ c ∈ pure, ∑ t : T, sign (F t c)) = (Fintype.card T : ℤ) := by
    rw [← Finset.sum_erase_add _ _ hz]
    have he : (∑ c ∈ pure.erase 0, ∑ t : T, sign (F t c)) = 0 := by
      apply Finset.sum_eq_zero
      intro c h
      exact hp c (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1
    rw [he]
    simp
  have hrest : -(S.card : ℤ)*W ≤ ∑ c ∈ S, ∑ t : T, sign (F t c) := by
    calc
      _ = ∑ _c ∈ S, -W := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c h
        exact hn c (Finset.mem_sdiff.mp h).2
  have hsum := Finset.sum_sdiff hsub (f := fun c : C => ∑ t : T, sign (F t c))
  change (∑ c ∈ S, ∑ t : T, sign (F t c)) + (∑ c ∈ pure, ∑ t : T, sign (F t c)) = _ at hsum
  rw [hs] at hsum
  rw [exact_count F]
  rw [hcard, Nat.cast_sub hc] at hrest
  linarith

theorem count_positive (F : T → C →+ ZMod 2) (pure : Finset C) (W : ℤ)
    (hz : 0 ∈ pure)
    (hp : ∀ c ∈ pure, c ≠ 0 → (∑ t : T, sign (F t c)) = 0)
    (hn : ∀ c ∉ pure, -W ≤ ∑ t : T, sign (F t c))
    (hpos : 0 < (Fintype.card T : ℤ) - ((Fintype.card C : ℤ)-pure.card)*W) :
    ∃ t, F t = 0 := by
  classical
  have hl := count_lower F pure W hz hp hn
  have hc : countSolutions F ≠ 0 := by
    intro h
    simp [h] at hl
    linarith
  have he : (Finset.univ.filter fun t => F t = 0).Nonempty := by
    apply Finset.card_pos.mp
    exact Nat.pos_of_ne_zero hc
  obtain ⟨t, ht⟩ := he
  exact ⟨t, (Finset.mem_filter.mp ht).2⟩

end

end GoldStrongD.Counting
