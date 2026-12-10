import GoldStrongD.Certificates.Decode

namespace GoldStrongD.Certificates.PowerCodes
open Decode
variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- Integer encodings of successive powers of the chosen root. -/
def code (n p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => xtime n p (code n p e)

theorem code_bound (n p e : ℕ) (hn : 0<n) : code n p e < 2^n := by
  cases e with
  | zero =>
    have h : 2^1≤2^n := Nat.pow_le_pow_right (by decide) hn
    simp only [code]; omega
  | succ e => exact xtime_bound _ _ _

theorem eval_code (r : K) (n p : ℕ) (hn : 0<n) (hroot : r^n=eval r n p)
    (e : ℕ) : eval r n (code n p e)=r^e := by
  induction e with
  | zero => obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); simp [code]
  | succ e ih => rw [code,eval_xtime r n p hn hroot _ (code_bound n p e hn),ih,pow_succ,mul_comm]

theorem xor_zero_imp_eq (n a b : ℕ) (ha : a<2^n) (hb : b<2^n)
    (h : xorN n a b=0) : a=b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    rw [xorN] at h
    rw [pow_succ] at ha hb
    have ht : xorN n (a/2) (b/2)=0 := by omega
    have hq := ih (a/2) (b/2) (by omega) (by omega) ht
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cover5 : ∀ a : Fin 32, a.val=0 ∨ ∃ e : Fin 31, code 5 9 e.val=a.val := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cover7 : ∀ a : Fin 128, a.val=0 ∨ ∃ e : Fin 127, code 7 9 e.val=a.val := by decide

/-- A cycle covering every nonzero code proves injectivity without trusting a
field instance, a primitive-root assertion, or a Python-generated verdict. -/
theorem eval_injective (r : K) (n p : ℕ) (hn : 0<n) (hr : r≠0)
    (hroot : r^n=eval r n p)
    (hcover : ∀ a : Fin (2^n), a.val=0 ∨ ∃ e : ℕ, code n p e=a.val) :
    Function.Injective (fun a : Fin (2^n) => eval r n a.val) := by
  intro a b hab
  apply Fin.ext
  have hchar : (2 : K) = 0 := by
    calc
      (2 : K) = algebraMap (ZMod 2) K (2 : ZMod 2) := by
        exact (map_natCast (algebraMap (ZMod 2) K) 2).symm
      _ = algebraMap (ZMod 2) K 0 :=
        congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
      _ = 0 := map_zero _
  have hz : eval r n (xorN n a.val b.val)=0 := by
    rw [eval_xor]
    change eval r n a.val = eval r n b.val at hab
    rw [hab]
    exact GoldStrongD.Algebra.add_self_eq_zero hchar _
  let c : Fin (2^n) := ⟨xorN n a.val b.val,xor_bound _ _ _⟩
  rcases hcover c with hc|⟨e,he⟩
  · exact xor_zero_imp_eq n a.val b.val a.isLt b.isLt hc
  · change code n p e=xorN n a.val b.val at he
    rw [← he,eval_code r n p hn hroot] at hz
    exact False.elim (pow_ne_zero e hr hz)

end GoldStrongD.Certificates.PowerCodes
