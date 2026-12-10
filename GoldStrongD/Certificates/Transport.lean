import GoldStrongD.Certificates.Roots
import GoldStrongD.LinearTransport
import GoldStrongD.Certificates.N5I1
import GoldStrongD.Certificates.N5I2
import GoldStrongD.Certificates.N5I3
import GoldStrongD.Certificates.N5I4
import GoldStrongD.Certificates.N7I1
import GoldStrongD.Certificates.N7I2
import GoldStrongD.Certificates.N7I3
import GoldStrongD.Certificates.N7I4
import GoldStrongD.Certificates.N7I5
import GoldStrongD.Certificates.N7I6

/-! Transport the checked integer witnesses into the actual field.
No field structure on the integer codes is assumed. UNVERIFIED scripts. -/
namespace GoldStrongD.Certificates.Transport
open Decode PowerCodes LinearTransport
variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
noncomputable section

theorem hyperplane (n : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (U : Submodule (ZMod 2) K) (hu : Module.finrank (ZMod 2) U+1=n) :
    ∃ f : K →ₗ[ZMod 2] ZMod 2, f≠0 ∧ f.ker=U := by
  classical
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hdim : Module.finrank (ZMod 2) U.dualAnnihilator=1 := by omega
  have hne : U.dualAnnihilator ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hsub : U ≤ f.ker := by
    intro x hx
    exact ((Submodule.mem_dualAnnihilator _).mp hf) x hx
  have hs : Function.Surjective f := by
    have hx : ∃ x, f x≠0 := by
      by_contra! hh
      apply hf0
      ext x; exact hh x
    obtain ⟨x,hx⟩ := hx
    have he : f x=1 := by
      rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide) (f x) with h|h
      · exact False.elim (hx h)
      · exact h
    intro a
    refine ⟨a • x, ?_⟩
    simp [he,smul_eq_mul]
  have htop : f.range=⊤ := LinearMap.range_eq_top.mpr hs
  have hr := f.finrank_range_add_finrank_ker
  rw [htop,finrank_top] at hr
  have hr' : Module.finrank (ZMod 2) (ZMod 2)=1 := Module.finrank_self _
  exact ⟨f,hf0,(Submodule.eq_of_le_of_finrank_le hsub (by omega)).symm⟩

theorem coset_functional (U : Submodule (ZMod 2) K) (f : K →ₗ[ZMod 2] ZMod 2)
    (hf : f.ker=U) (p x : K) : x ∈ coset U p ↔ f x=f p := by
  change x-p ∈ U ↔ _
  rw [← hf, LinearMap.mem_ker,map_sub,sub_eq_zero]

theorem dot_zero_mask (n a : ℕ) : dotN n 0 a=0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [dotN,ih]

theorem transfer_one (n m i : ℕ) (hn : Module.finrank (ZMod 2) K=n) (hn0 : 0<n)
    (r : K) (hr : r≠0) (hroot : r^n=eval r n m)
    (hcover : ∀ a : Fin (2^n), a.val=0 ∨ ∃ e : ℕ, code n m e=a.val)
    (hcert : ∀ a : Fin (2^n), a.val≠0 → ∀ e : Bool, ∃ w : Quad, Valid n m i a.val e w)
    (J : K → K) (hJ : IsGoldInverse i J) (U : Submodule (ZMod 2) K)
    (hu : Module.finrank (ZMod 2) U+1=n) (p : K) : HasFour J (coset U p) 1 := by
  classical
  let decode : Fin (2^n) → K := fun a => eval r n a.val
  have hinj : Function.Injective decode := eval_injective r n m hn0 hr hroot hcover
  have hcard : Fintype.card (Fin (2^n))=Fintype.card K := by simp [field_card_small n hn]
  have hsurj : Function.Surjective decode := ((Fintype.bijective_iff_injective_and_card decode).mpr ⟨hinj,hcard⟩).2
  obtain ⟨f,hf,hker⟩ := hyperplane n hn U hu
  let a : Fin (2^n) := ⟨mask r f n,mask_bound r f n⟩
  have ha : a.val≠0 := by
    intro h
    apply hf
    ext x
    obtain ⟨b,rfl⟩ := hsurj x
    change f (eval r n b.val)=0
    rw [dot_eval,show mask r f n=0 from h,dot_zero_mask]
    simp
  let e : Bool := decide (f p=1)
  have he : ((if e then 1 else 0 : ℕ) : ZMod 2)=f p := by
    rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) (f p) with h|h <;> simp [e,h]
  obtain ⟨w,hw⟩ := hcert a ha e
  rcases hw with ⟨hab,hbc,hcd,hd,hpre,hx1,hx2,hx3,hx4,h12,h13,h14,h23,h24,h34,hpost,hf1,hf2,hf3,hf4⟩
  let x1 := Certificates.gold n m i w.a
  let x2 := Certificates.gold n m i w.b
  let x3 := Certificates.gold n m i w.c
  let x4 := Certificates.gold n m i w.d
  have hne (x y : ℕ) (hx : x<2^n) (hy : y<2^n) (h : x≠y) : eval r n x≠eval r n y := by
    intro hh
    exact h (congrArg Fin.val (hinj (show decode ⟨x,hx⟩=decode ⟨y,hy⟩ from hh)))
  have hmem (x : ℕ) (hx : dotN n a.val x=(if e then 1 else 0)) : eval r n x ∈ coset U p := by
    apply (coset_functional U f hker p _).mpr
    rw [dot_eval,show mask r f n=a.val from rfl,hx,he]
  refine ⟨eval r n x1,eval r n x2,eval r n x3,eval r n x4,
    ⟨hne _ _ hx1 hx2 h12,hne _ _ hx1 hx3 h13,hne _ _ hx1 hx4 h14,
      hne _ _ hx2 hx3 h23,hne _ _ hx2 hx4 h24,hne _ _ hx3 hx4 h34⟩,
    hmem _ hf1,hmem _ hf2,hmem _ hf3,hmem _ hf4,?_,?_⟩
  · rw [← eval_xor,← eval_xor,← eval_xor]
    change eval r n (xor4 n x1 x2 x3 x4)=0
    rw [show xor4 n x1 x2 x3 x4=0 from hpost,eval_zero]
  · dsimp only [x1,x2,x3,x4]
    rw [eval_gold r n m hn0 hroot i w.a (by omega),eval_gold r n m hn0 hroot i w.b (by omega),
      eval_gold r n m hn0 hroot i w.c (by omega),eval_gold r n m hn0 hroot i w.d hd,
      hJ.1,hJ.1,hJ.1,hJ.1,← eval_xor,← eval_xor,← eval_xor]
    change eval r n (xor4 n w.a w.b w.c w.d)=1
    rw [hpre]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn0)
    exact eval_one r s

theorem small_one (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (hs : n=5 ∨ n=7) (hi : 1 ≤ i) (hin : i<n) (J : K → K) (hJ : IsGoldInverse i J)
    (U : Submodule (ZMod 2) K) (hu : Module.finrank (ZMod 2) U+1=n) (p : K) : HasFour J (coset U p) 1 := by
  rcases hs with rfl|rfl
  · obtain ⟨r,hr,hroot⟩ := Roots.root5 (K:=K) (by simpa using field_card_small 5 hn)
    apply transfer_one 5 9 i hn (by decide) r hr hroot _ _ J hJ U hu p
    · intro a
      rcases cover5 a with h|⟨e,he⟩
      · exact Or.inl h
      · exact Or.inr ⟨e.val,he⟩
    · interval_cases i
      · exact N5I1.exists_witness
      · exact N5I2.exists_witness
      · exact N5I3.exists_witness
      · exact N5I4.exists_witness
  · obtain ⟨r,hr,hroot⟩ := Roots.root7 (K:=K) (by simpa using field_card_small 7 hn)
    apply transfer_one 7 9 i hn (by decide) r hr hroot _ _ J hJ U hu p
    · intro a
      rcases cover7 a with h|⟨e,he⟩
      · exact Or.inl h
      · exact Or.inr ⟨e.val,he⟩
    · interval_cases i
      · exact N7I1.exists_witness
      · exact N7I2.exists_witness
      · exact N7I3.exists_witness
      · exact N7I4.exists_witness
      · exact N7I5.exists_witness
      · exact N7I6.exists_witness

theorem small_strong (n i : ℕ) (hn : Module.finrank (ZMod 2) K=n)
    (hs : n=5 ∨ n=7) (hi : 1 ≤ i) (hin : i<n) (J : K → K) (hJ : IsGoldInverse i J) :
    StrongDProperty n J := by
  intro U hu p c hc
  let e := mulEquiv (GoldStrongD.gold i c) (pow_ne_zero _ hc)
  have he := (pullEquiv e U).finrank_eq
  have hu' : Module.finrank (ZMod 2) (U.comap e.toLinearMap)+1=n := by omega
  have h := small_one n i hn hs hi hin J hJ (U.comap e.toLinearMap) hu' (e.symm p)
  rw [pull_coset e U p] at h
  exact scale_four hJ hc h

end
end GoldStrongD.Certificates.Transport
