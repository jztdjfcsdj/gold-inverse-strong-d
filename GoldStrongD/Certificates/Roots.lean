import GoldStrongD.Certificates.PowerCodes
import Mathlib.FieldTheory.Finite.GaloisField

namespace GoldStrongD.Certificates.Roots
open Polynomial Decode
variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem root5 (hq : Fintype.card K=32) : ∃ r : K, r≠0 ∧ r^5=eval r 5 9 := by
  have h2 : (2 : K)=0 := by
    calc
      (2 : K) = algebraMap (ZMod 2) K (2 : ZMod 2) := by
        exact (map_natCast (algebraMap (ZMod 2) K) 2).symm
      _ = algebraMap (ZMod 2) K 0 :=
        congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
      _ = 0 := map_zero _
  have h2p : (2 : K[X])=0 := by
    exact ((map_natCast (Polynomial.C : K →+* K[X]) 2).symm.trans
      (congrArg (Polynomial.C : K →+* K[X]) h2)).trans (map_zero _)
  let f : K[X] := X^5+X^3+1
  have hd : f ∣ (X^32-X : K[X]) := by
    refine ⟨(1 : K[X]) * X^1 + (1 : K[X]) * X^4 + (1 : K[X]) * X^6 + (1 : K[X]) * X^7 + (1 : K[X]) * X^10 + (1 : K[X]) * X^11 + (1 : K[X]) * X^12 + (1 : K[X]) * X^13 + (1 : K[X]) * X^14 + (1 : K[X]) * X^18 + (1 : K[X]) * X^19 + (1 : K[X]) * X^21 + (1 : K[X]) * X^22 + (1 : K[X]) * X^23 + (1 : K[X]) * X^25 + (1 : K[X]) * X^27, ?_⟩
    dsimp [f]
    linear_combination ((-1 : K[X]) * X^1 + (-1 : K[X]) * X^4 + (-1 : K[X]) * X^6 + (-1 : K[X]) * X^7 + (-1 : K[X]) * X^9 + (-1 : K[X]) * X^10 + (-1 : K[X]) * X^11 + (-1 : K[X]) * X^12 + (-1 : K[X]) * X^13 + (-1 : K[X]) * X^14 + (-1 : K[X]) * X^15 + (-1 : K[X]) * X^16 + (-1 : K[X]) * X^17 + (-1 : K[X]) * X^18 + (-1 : K[X]) * X^19 + (-1 : K[X]) * X^21 + (-1 : K[X]) * X^22 + (-1 : K[X]) * X^23 + (-1 : K[X]) * X^24 + (-1 : K[X]) * X^25 + (-1 : K[X]) * X^26 + (-1 : K[X]) * X^27 + (-1 : K[X]) * X^28 + (-1 : K[X]) * X^30) * h2p
  have hs := FiniteField.splits_X_pow_card_sub_X 2 (K:=K)
  have hs' : (X^32-X : K[X]).Splits := by simpa [hq] using hs
  have hg : (X^32-X : K[X]) ≠ 0 := by
    intro h; have hc := congrArg (fun p : K[X] => p.coeff 32) h; norm_num [Polynomial.coeff_X_pow,Polynomial.coeff_X] at hc
  have hf : f.degree ≠ 0 := by
    have hn : f.natDegree=5 := by dsimp [f]; compute_degree!
    have hne : f≠0 := by intro h; rw [h,Polynomial.natDegree_zero] at hn; omega
    rw [Polynomial.degree_eq_natDegree hne,hn]; decide
  obtain ⟨r,hr⟩ := (hs'.of_dvd hg hd).exists_eval_eq_zero hf
  have he : r^5+r^3+1=0 := by simpa [f] using hr
  have hr0 : r≠0 := by intro h; subst r; norm_num at he
  refine ⟨r,hr0,?_⟩
  norm_num [Decode.eval]
  linear_combination he - (r^3+1)*h2

theorem root7 (hq : Fintype.card K=128) : ∃ r : K, r≠0 ∧ r^7=eval r 7 9 := by
  have h2 : (2 : K)=0 := by
    calc
      (2 : K) = algebraMap (ZMod 2) K (2 : ZMod 2) := by
        exact (map_natCast (algebraMap (ZMod 2) K) 2).symm
      _ = algebraMap (ZMod 2) K 0 :=
        congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
      _ = 0 := map_zero _
  have h2p : (2 : K[X])=0 := by
    exact ((map_natCast (Polynomial.C : K →+* K[X]) 2).symm.trans
      (congrArg (Polynomial.C : K →+* K[X]) h2)).trans (map_zero _)
  let f : K[X] := X^7+X^3+1
  have hd : f ∣ (X^128-X : K[X]) := by
    refine ⟨(1 : K[X]) * X^1 + (1 : K[X]) * X^4 + (1 : K[X]) * X^7 + (1 : K[X]) * X^8 + (1 : K[X]) * X^10 + (1 : K[X]) * X^13 + (1 : K[X]) * X^14 + (1 : K[X]) * X^15 + (1 : K[X]) * X^16 + (1 : K[X]) * X^18 + (1 : K[X]) * X^19 + (1 : K[X]) * X^20 + (1 : K[X]) * X^25 + (1 : K[X]) * X^26 + (1 : K[X]) * X^27 + (1 : K[X]) * X^28 + (1 : K[X]) * X^29 + (1 : K[X]) * X^30 + (1 : K[X]) * X^31 + (1 : K[X]) * X^35 + (1 : K[X]) * X^36 + (1 : K[X]) * X^37 + (1 : K[X]) * X^39 + (1 : K[X]) * X^40 + (1 : K[X]) * X^44 + (1 : K[X]) * X^46 + (1 : K[X]) * X^49 + (1 : K[X]) * X^51 + (1 : K[X]) * X^52 + (1 : K[X]) * X^53 + (1 : K[X]) * X^54 + (1 : K[X]) * X^55 + (1 : K[X]) * X^57 + (1 : K[X]) * X^59 + (1 : K[X]) * X^61 + (1 : K[X]) * X^66 + (1 : K[X]) * X^68 + (1 : K[X]) * X^69 + (1 : K[X]) * X^71 + (1 : K[X]) * X^72 + (1 : K[X]) * X^73 + (1 : K[X]) * X^74 + (1 : K[X]) * X^77 + (1 : K[X]) * X^78 + (1 : K[X]) * X^79 + (1 : K[X]) * X^82 + (1 : K[X]) * X^84 + (1 : K[X]) * X^86 + (1 : K[X]) * X^87 + (1 : K[X]) * X^90 + (1 : K[X]) * X^91 + (1 : K[X]) * X^97 + (1 : K[X]) * X^98 + (1 : K[X]) * X^100 + (1 : K[X]) * X^101 + (1 : K[X]) * X^103 + (1 : K[X]) * X^105 + (1 : K[X]) * X^106 + (1 : K[X]) * X^107 + (1 : K[X]) * X^109 + (1 : K[X]) * X^113 + (1 : K[X]) * X^114 + (1 : K[X]) * X^117 + (1 : K[X]) * X^121, ?_⟩
    dsimp [f]
    linear_combination ((-1 : K[X]) * X^1 + (-1 : K[X]) * X^4 + (-1 : K[X]) * X^7 + (-1 : K[X]) * X^8 + (-1 : K[X]) * X^10 + (-1 : K[X]) * X^11 + (-1 : K[X]) * X^13 + (-1 : K[X]) * X^14 + (-1 : K[X]) * X^15 + (-1 : K[X]) * X^16 + (-1 : K[X]) * X^17 + (-1 : K[X]) * X^18 + (-1 : K[X]) * X^19 + (-1 : K[X]) * X^20 + (-1 : K[X]) * X^21 + (-1 : K[X]) * X^22 + (-1 : K[X]) * X^23 + (-1 : K[X]) * X^25 + (-1 : K[X]) * X^26 + (-1 : K[X]) * X^27 + (-1 : K[X]) * X^28 + (-1 : K[X]) * X^29 + (-1 : K[X]) * X^30 + (-1 : K[X]) * X^31 + (-1 : K[X]) * X^32 + (-1 : K[X]) * X^33 + (-1 : K[X]) * X^34 + (-1 : K[X]) * X^35 + (-1 : K[X]) * X^36 + (-1 : K[X]) * X^37 + (-1 : K[X]) * X^38 + (-1 : K[X]) * X^39 + (-1 : K[X]) * X^40 + (-1 : K[X]) * X^42 + (-1 : K[X]) * X^43 + (-1 : K[X]) * X^44 + (-1 : K[X]) * X^46 + (-1 : K[X]) * X^47 + (-1 : K[X]) * X^49 + (-1 : K[X]) * X^51 + (-1 : K[X]) * X^52 + (-1 : K[X]) * X^53 + (-1 : K[X]) * X^54 + (-1 : K[X]) * X^55 + (-1 : K[X]) * X^56 + (-1 : K[X]) * X^57 + (-1 : K[X]) * X^58 + (-1 : K[X]) * X^59 + (-1 : K[X]) * X^60 + (-1 : K[X]) * X^61 + (-1 : K[X]) * X^62 + (-1 : K[X]) * X^64 + (-1 : K[X]) * X^66 + (-1 : K[X]) * X^68 + (-1 : K[X]) * X^69 + (-1 : K[X]) * X^71 + (-1 : K[X]) * X^72 + (-1 : K[X]) * X^73 + (-1 : K[X]) * X^74 + (-1 : K[X]) * X^75 + (-1 : K[X]) * X^76 + (-1 : K[X]) * X^77 + (-1 : K[X]) * X^78 + (-1 : K[X]) * X^79 + (-1 : K[X]) * X^80 + (-1 : K[X]) * X^81 + (-1 : K[X]) * X^82 + (-1 : K[X]) * X^84 + (-1 : K[X]) * X^85 + (-1 : K[X]) * X^86 + (-1 : K[X]) * X^87 + (-1 : K[X]) * X^89 + (-1 : K[X]) * X^90 + (-1 : K[X]) * X^91 + (-1 : K[X]) * X^93 + (-1 : K[X]) * X^94 + (-1 : K[X]) * X^97 + (-1 : K[X]) * X^98 + (-1 : K[X]) * X^100 + (-1 : K[X]) * X^101 + (-1 : K[X]) * X^103 + (-1 : K[X]) * X^104 + (-1 : K[X]) * X^105 + (-1 : K[X]) * X^106 + (-1 : K[X]) * X^107 + (-1 : K[X]) * X^108 + (-1 : K[X]) * X^109 + (-1 : K[X]) * X^110 + (-1 : K[X]) * X^112 + (-1 : K[X]) * X^113 + (-1 : K[X]) * X^114 + (-1 : K[X]) * X^116 + (-1 : K[X]) * X^117 + (-1 : K[X]) * X^120 + (-1 : K[X]) * X^121 + (-1 : K[X]) * X^124) * h2p
  have hs := FiniteField.splits_X_pow_card_sub_X 2 (K:=K)
  have hs' : (X^128-X : K[X]).Splits := by simpa [hq] using hs
  have hg : (X^128-X : K[X]) ≠ 0 := by
    intro h; have hc := congrArg (fun p : K[X] => p.coeff 128) h; norm_num [Polynomial.coeff_X_pow,Polynomial.coeff_X] at hc
  have hf : f.degree ≠ 0 := by
    have hn : f.natDegree=7 := by dsimp [f]; compute_degree!
    have hne : f≠0 := by intro h; rw [h,Polynomial.natDegree_zero] at hn; omega
    rw [Polynomial.degree_eq_natDegree hne,hn]; decide
  obtain ⟨r,hr⟩ := (hs'.of_dvd hg hd).exists_eval_eq_zero hf
  have he : r^7+r^3+1=0 := by simpa [f] using hr
  have hr0 : r≠0 := by intro h; subst r; norm_num at he
  refine ⟨r,hr0,?_⟩
  norm_num [Decode.eval]
  linear_combination he - (r^3+1)*h2

end GoldStrongD.Certificates.Roots
