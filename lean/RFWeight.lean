import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer logarithms, with all rounding in the inequalities. -/
namespace RadicalThreshold

def w (n : ℕ) := Nat.log 2 n

variable {a b c n t : ℕ}

lemma w_le (h : a ≤ b) : w a ≤ w b := Nat.log_mono_right h
lemma low (ha : 0 < a) : 2 ^ w a ≤ a := Nat.pow_log_le_self _ ha.ne'
lemma high (a : ℕ) : a < 2 ^ (w a + 1) := Nat.lt_pow_succ_log_self (by decide) a
lemma w_pow2 (n : ℕ) : w (2^n) = n := Nat.log_pow (by decide) _
lemma w_bound {n : ℕ} (ha : 0 < a) (h : a < 2^n) : w a < n :=
  Nat.log_lt_of_lt_pow ha.ne' h
lemma w_min {a n : ℕ} (h : n+1 ≤ w a) : 2^(n+1) ≤ a := by
  have ha : 0 < a := by
    by_contra! hz
    rw [show a = 0 by omega, show w 0 = 0 by decide] at h; omega
  exact (Nat.pow_le_pow_right (by decide) h).trans (low ha)

lemma w_mul_le (a b : ℕ) : w (a*b) ≤ w a + w b + 1 := by
  by_cases h : a*b=0
  · rw [h, show w 0 = 0 by decide]; omega
  have hh := Nat.mul_lt_mul_of_lt_of_lt (high a) (high b)
  rw [← pow_add] at hh
  have := w_bound (Nat.pos_of_ne_zero h) hh
  omega

lemma w_mul (ha : 0 < a) (hb : 0 < b) : w a + w b ≤ w (a*b) := by
  have h := Nat.mul_le_mul (low ha) (low hb)
  rw [← pow_add] at h
  exact Nat.le_log_of_pow_le (by decide) h

lemma w_mul_dvd (h : a*b ∣ c) (hc : 0 < c) : w a + w b ≤ w c := by
  have hab := Nat.pos_of_dvd_of_pos h hc
  exact (w_mul (Nat.pos_of_mul_pos_right hab) (Nat.pos_of_mul_pos_left hab)).trans
    (w_le (Nat.le_of_dvd hc h))

lemma w_mul_bd (h : a*b ≤ c) (ha : 0 < a) (hb : 0 < b) : w a + w b ≤ w c :=
  (w_mul ha hb).trans (w_le h)

lemma w_pow (ha : 0 < a) (t : ℕ) : t*w a ≤ w (a^t) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (low ha) t

lemma w_pow_le (a t : ℕ) : w (a^t) ≤ t*w a + t := by
  induction t with
  | zero => simp [show w 1 = 0 by decide]
  | succ t ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (w_mul_le _ _).trans (by omega)

lemma w_unit (ha : 0 < a) : w (2*a) = w a + 1 := by
  rw [mul_comm]
  exact Nat.log_mul_base (by decide) ha.ne'

lemma w_times2 (a : ℕ) : w (2*a) ≤ w a + 1 := by
  by_cases ha : a = 0
  · simp [ha]
  exact (w_unit (Nat.pos_of_ne_zero ha)).le

lemma w_succ (ha : 0 < a) : w (a+1) ≤ w a + 1 :=
  (w_le (by omega : a+1 ≤ 2*a)).trans (w_times2 a)

lemma w_unitPow (h : a ≤ 2^n*b) (_hb : 0 < b) : w a ≤ n + w b := by
  rw [mul_comm] at h
  have := Nat.mul_lt_mul_of_pos_right (high b) (by positivity : 0 < 2^n)
  rw [← pow_add] at this
  by_cases ha : a = 0
  · rw [ha,show w 0 = 0 by decide]; omega
  have := w_bound (Nat.pos_of_ne_zero ha) (h.trans_lt this)
  omega

lemma w_scaled {m : ℕ} (h : a^t ≤ 2^n*b^m) (ha : 0 < a) (hb : 0 < b) :
    t*w a ≤ n+m*w b + m := by
  have := w_unitPow h (pow_pos hb _)
  have := w_pow ha t
  have := w_pow_le b m
  omega

lemma w_strict {a t b n : ℕ} (h0 : t ≠ 0) (hb : 0 < b)
    (hc : t*w a ≤ w b + n) : a^t < 2^(n+t)*b := by
  have hl : 2 ^ (t * (w a+1)) ≤ 2^(n+t)*b := by
    apply le_trans _ (Nat.mul_le_mul_left (2^(n+t)) (low hb))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_add, mul_one]; omega)
  apply lt_of_lt_of_le _ hl
  rw [mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (high a) h0

end RadicalThreshold
