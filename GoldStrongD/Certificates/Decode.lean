import GoldStrongD.Certificates.Model
import GoldStrongD.Targets
import GoldStrongD.Algebra

/-! Binary polynomial evaluation in an arbitrary characteristic-two field.
All new scripts in this file are UNVERIFIED. -/
namespace GoldStrongD.Certificates.Decode
open GoldStrongD
variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- Horner evaluation of the low n bits, from least significant bit upward. -/
def eval (r : K) : ℕ → ℕ → K
  | 0, _ => 0
  | n+1, a => (if a%2=1 then 1 else 0) + r*eval r n (a/2)

@[simp] theorem eval_zero (r : K) (n : ℕ) : eval r n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eval,ih]

@[simp] theorem eval_one (r : K) (n : ℕ) : eval r (n+1) 1 = 1 := by
  simp [eval]

theorem xor_bound (n a b : ℕ) : xorN n a b < 2^n := by
  induction n generalizing a b with
  | zero => simp [xorN]
  | succ n ih =>
    rw [xorN,pow_succ]
    have h := ih (a/2) (b/2)
    omega

theorem eval_xor (r : K) (n a b : ℕ) :
    eval r n (xorN n a b) = eval r n a + eval r n b := by
  induction n generalizing a b with
  | zero => simp [eval,xorN]
  | succ n ih =>
    have h2 : (2 : K)=0 := by
      calc
        (2 : K) = algebraMap (ZMod 2) K (2 : ZMod 2) := by
          exact (map_natCast (algebraMap (ZMod 2) K) 2).symm
        _ = algebraMap (ZMod 2) K 0 :=
          congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
        _ = 0 := map_zero _
    have hm : ((a%2+b%2)%2+2*xorN n (a/2) (b/2))%2=(a%2+b%2)%2 := by omega
    have hd : ((a%2+b%2)%2+2*xorN n (a/2) (b/2))/2=xorN n (a/2) (b/2) := by omega
    rw [xorN,eval,hm,hd,ih,eval,eval]
    rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
      rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb <;>
      simp [ha,hb,mul_add] <;> (try ring) <;> linear_combination -h2

theorem eval_mod (r : K) (n a : ℕ) : eval r n (a % 2^n)=eval r n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hp : 0 < 2^n := by positivity
    rw [pow_succ]
    have hmod : a%(2^n*2)%2=a%2 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left 2 (2^n))]
    have hdiv : a%(2^n*2)/2=(a/2)%2^n := by
      rw [mul_comm (2^n) 2, Nat.mod_mul_right_div_self]
    rw [eval,eval,hmod,hdiv,ih]

theorem eval_high (r : K) (n a : ℕ) :
    eval r (n+1) a = eval r n a + (if (a/2^n)%2=1 then r^n else 0) := by
  induction n generalizing a with
  | zero => simp [eval]
  | succ n ih =>
    rw [eval,ih,eval,pow_succ, Nat.div_div_eq_div_mul]
    rw [mul_comm 2 (2^n)]
    split_ifs <;> ring

theorem eval_shift (r : K) (n a : ℕ) :
    eval r (n+1) (2*a) = r * eval r n a := by
  have hm : (2*a)%2=0 := by omega
  have hd : (2*a)/2=a := by omega
  simp [eval,hm,hd]

/-- Reduction of a shifted polynomial is valid at a root of its modulus. -/
theorem eval_xtime (r : K) (n p : ℕ) (hn : 0<n)
    (hroot : r^n=eval r n p) (a : ℕ) (ha : a<2^n) :
    eval r n (xtime n p a)=r*eval r n a := by
  have htop : eval r (n+1) (2*a)=r*eval r n a := eval_shift r n a
  rw [eval_high] at htop
  unfold xtime
  split_ifs with h
  · have hh : (2*a/2^n)%2=0 := by rw [Nat.div_eq_of_lt h]
    simpa [hh] using htop
  · have hh : (2*a/2^n)%2=1 := by
      have hp : 0<2^n := by positivity
      have hq : 2^n≤2*a := by omega
      have hlt : 2*a<2^n*2 := by omega
      have hdiv : 2*a/2^n=1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv]
    rw [eval_xor,eval_mod,← hroot]
    simpa [hh] using htop

theorem xtime_bound (n p a : ℕ) : xtime n p a<2^n := by
  unfold xtime
  split_ifs with h
  · exact h
  · exact xor_bound _ _ _

theorem mulLoop_bound (n p t a b : ℕ) : mulLoop n p t a b<2^n := by
  cases t with
  | zero => simp [mulLoop]
  | succ t => exact xor_bound _ _ _

/-- The multiplication routine is correct even before taking a field inverse. -/
theorem eval_mulLoop (r : K) (n p : ℕ) (hn : 0<n) (hroot : r^n=eval r n p)
    (t a b : ℕ) (ht : t≤n) (ha : a<2^n) :
    eval r n (mulLoop n p t a b)=eval r n a * eval r t b := by
  induction t generalizing a b with
  | zero => simp [mulLoop,eval]
  | succ t ih =>
    rw [mulLoop,eval_xor,ih _ _ (by omega) (xtime_bound n p a),eval_xtime r n p hn hroot a ha,eval]
    split <;> simp_all <;> ring

theorem eval_mul (r : K) (n p : ℕ) (hn : 0<n) (hroot : r^n=eval r n p)
    (a b : ℕ) (ha : a<2^n) :
    eval r n (mul n p a b)=eval r n a*eval r n b :=
  eval_mulLoop r n p hn hroot n a b le_rfl ha

theorem frob_bound (n p i a : ℕ) (ha : a<2^n) : frob n p i a<2^n := by
  cases i with
  | zero => exact ha
  | succ i => exact mulLoop_bound _ _ _ _ _

theorem eval_frob (r : K) (n p : ℕ) (hn : 0<n) (hroot : r^n=eval r n p)
    (i a : ℕ) (ha : a<2^n) : eval r n (frob n p i a)=(eval r n a)^(2^i) := by
  induction i with
  | zero => simp [frob]
  | succ i ih =>
    rw [frob,eval_mul r n p hn hroot _ _ (frob_bound n p i a ha),ih,pow_succ,pow_mul,pow_two]

theorem eval_gold (r : K) (n p : ℕ) (hn : 0<n) (hroot : r^n=eval r n p)
    (i a : ℕ) (ha : a<2^n) :
    eval r n (Certificates.gold n p i a)=GoldStrongD.gold i (eval r n a) := by
  rw [Certificates.gold,eval_mul r n p hn hroot _ _ (frob_bound n p i a ha),eval_frob r n p hn hroot i a ha,GoldStrongD.gold,pow_succ]

/-- Encoding of a binary functional on the power basis. -/
def mask (r : K) (f : K →ₗ[ZMod 2] ZMod 2) : ℕ → ℕ
  | 0 => 0
  | n+1 => (f 1).val + 2*mask r (f.comp (Algebra.lmul (ZMod 2) K r)) n

theorem mask_bound (r : K) (f : K →ₗ[ZMod 2] ZMod 2) (n : ℕ) : mask r f n<2^n := by
  induction n generalizing f with
  | zero => simp [mask]
  | succ n ih =>
    rw [mask,pow_succ]
    have h := ih (f.comp (Algebra.lmul (ZMod 2) K r))
    have hf := ZMod.val_lt (f 1)
    omega

theorem dot_eval (r : K) (f : K →ₗ[ZMod 2] ZMod 2) (n a : ℕ) :
    f (eval r n a) = (dotN n (mask r f n) a : ZMod 2) := by
  induction n generalizing f a with
  | zero => simp [eval,dotN]
  | succ n ih =>
    let f' := f.comp (Algebra.lmul (ZMod 2) K r)
    have hf := ZMod.val_lt (f 1)
    have hm : (mask r f (n+1))%2=(f 1).val := by
      change ((f 1).val+2*mask r f' n)%2=(f 1).val
      omega
    have hd : (mask r f (n+1))/2=mask r f' n := by
      change ((f 1).val+2*mask r f' n)/2=mask r f' n
      omega
    rw [eval,map_add,dotN,hm,hd]
    have he := ih f' (a/2)
    change f (r*eval r n (a/2)) = _ at he
    rw [he]
    rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
      simp [ha,ZMod.natCast_mod,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul]

end GoldStrongD.Certificates.Decode
