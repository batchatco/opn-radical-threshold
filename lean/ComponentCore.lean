import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Divisor sums, prime-power components, and Euler's form for odd perfect numbers.
All inputs are Mathlib's usual functions on natural numbers. -/

noncomputable section
open Finset
namespace ComponentReturn

def geo (p n : ℕ) := ∑ i ∈ range n, p ^ i
def source (N p : ℕ) := geo p (N.factorization p + 1)
def part (p N : ℕ) := p ^ N.factorization p

variable {N p q r m n : ℕ}

lemma geo_succ (p n : ℕ) : geo p (n+1) = p * geo p n + 1 := by
  exact geom_sum_succ

lemma geo_pos (p n : ℕ) : 0 < geo p (n+1) := by
  rw [geo_succ]
  omega

lemma geo_ge (p n : ℕ) : p^n ≤ geo p (n+1) := by
  rw [geo, sum_range_succ]
  omega

lemma geo_ne (hp : 1 < p) (n : ℕ) : ¬p ∣ geo p (n+1) := by
  rw [geo_succ, Nat.dvd_add_right (dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp

lemma geo_mul (hp : 1 ≤ p) (n : ℕ) : geo p n * (p-1) + 1 = p^n := by
  simpa only [Nat.sub_add_cancel hp, geo] using geom_sum_mul_add (p-1) n

lemma geo_prod (p n m : ℕ) : geo p (n*m) = geo p n * geo (p^n) m := by
  induction m with
  | zero => simp [geo]
  | succ m ih =>
    rw [Nat.mul_succ, add_comm, geo_succ, mul_add, mul_one, geo, sum_range_add]
    simp only [pow_add, ← mul_sum]
    change geo p n + p^n * geo p (n*m) = _
    rw [ih]
    ring

lemma geo_dvd_of_dvd (p : ℕ) (h : m ∣ n) : geo p m ∣ geo p n := by
  obtain ⟨k, rfl⟩ := h
  rw [geo_prod]
  exact dvd_mul_right _ _

lemma geo_even (hp : Odd p) (n : ℕ) : Even (geo p (n+1)) ↔ Odd n := by
  rw [geo, even_sum_iff_even_card_odd]
  simp [hp.pow, Nat.even_add_one, Nat.not_even_iff_odd]

lemma geo_bound (hp : 3 ≤ p) (n : ℕ) : 2*geo p (n+1) < 3*p^n := by
  have h := geo_mul (show 1 ≤ p from by omega) (n+1)
  rw [pow_succ, Nat.mul_sub, mul_one] at h
  have h' : geo p (n+1) + p^n * p = geo p (n+1)*p + 1 := by
    have := Nat.mul_le_mul_left (geo p (n+1)) (show 1 ≤ p by omega)
    rw [mul_one] at this
    omega
  nlinarith [Nat.mul_le_mul_right (geo p (n+1) - p^n) hp,
    Nat.mul_le_mul_left p (geo_ge p n)]

lemma sigma_product (h : N.Perfect) : ∏ p ∈ N.primeFactors, source N p = 2*N := by
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).1 h, Nat.sum_divisors h.2.ne']
  rfl

lemma product_eq (hn : N ≠ 0) : ∏ p ∈ N.primeFactors, part p N = N := by
  simpa only [Finsupp.prod, Nat.support_factorization, part] using
    Nat.prod_factorization_pow_eq_self hn

lemma part_pos (hp : p.Prime) (N : ℕ) : 0 < part p N := by
  exact pow_pos hp.pos _

lemma expo_pos (hp : p ∈ N.primeFactors) : 0 < N.factorization p := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.1 hp
  exact Nat.pos_of_ne_zero (by
    intro h
    have := (Nat.factorization_eq_zero_iff N p).1 h
    tauto)

lemma three_le_odd (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have := hp.two_le
  rw [Nat.odd_iff] at ho
  omega

structure Euler (N q : ℕ) : Prop where
  perfect : N.Perfect
  odd : Odd N
  mem : q ∈ N.primeFactors
  special : Odd (N.factorization q)
  rest : ∀ p ∈ N.primeFactors, p ≠ q → Even (N.factorization p)

lemma euler_exists (h : N.Perfect) (ho : Odd N) : ∃ q, Euler N q := by
  have hs := sigma_product h
  have hd : 2 ∣ ∏ p ∈ N.primeFactors, source N p := by rw [hs]; simp
  obtain ⟨q, hq, h2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 hd
  have oddp {p : ℕ} (hp : p ∈ N.primeFactors) := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨q, h, ho, hq, (geo_even (oddp hq) _).1 (even_iff_two_dvd.2 h2), ?_⟩
  intro p hp hne
  by_contra he
  have h2p : 2 ∣ source N p := even_iff_two_dvd.1
    ((geo_even (oddp hp) _).2 (Nat.not_even_iff_odd.1 he))
  have herr := Nat.mul_dvd_mul
    (h2p.trans (dvd_prod_of_mem (source N) (mem_erase.mpr ⟨hne, hp⟩))) h2
  rw [prod_erase_mul _ _ hq, hs, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at herr
  exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 herr)

namespace Euler
variable (H : Euler N q)

include H

lemma prime : q.Prime := Nat.prime_of_mem_primeFactors H.mem
lemma oddq : Odd q := H.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors H.mem)

lemma supply_dvd (hp : p ∈ N.primeFactors) : source N p ∣ 2*N :=
  (sigma_product H.perfect) ▸ dvd_prod_of_mem (source N) hp

lemma odd_half : ∃ m : ℕ, Odd m ∧ N.factorization q + 1 = 2*m := by
  obtain ⟨k,hk⟩ := H.special
  have hk' : N.factorization q + 1 = 2*(k+1) := by omega
  refine ⟨k+1,?_,hk'⟩
  by_contra h
  have h4 : 4 ∣ N.factorization q+1 := by
    obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp h
    rw [hk',ha]
    exact ⟨a, by omega⟩
  have ho := H.oddq
  have h2 : 2 ∣ geo q 2 := even_iff_two_dvd.1 ((geo_even ho 1).2 (by decide))
  have h2' : 2 ∣ geo (q^2) 2 := even_iff_two_dvd.1 ((geo_even (show Odd (q^2) from ho.pow) 1).2 (by decide))
  have h4' := Nat.mul_dvd_mul h2 h2'
  rw [← geo_prod] at h4'
  have herr := h4'.trans ((geo_dvd_of_dvd q h4).trans (H.supply_dvd H.mem))
  rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at herr
  exact (Nat.not_even_iff_odd.2 H.odd) (even_iff_two_dvd.2 herr)

lemma plus_one_dvd : q+1 ∣ source N q := by
  obtain ⟨m,_,hm⟩ := H.odd_half
  rw [source, hm, geo_prod, show geo q 2 = q+1 by simp [geo, sum_range_succ, add_comm]]
  exact dvd_mul_right _ _

end Euler

end ComponentReturn
