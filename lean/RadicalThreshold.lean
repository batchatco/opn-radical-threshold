import RFRemaining
import Mathlib.RingTheory.Radical.NatInt

/-! A radical bound for perfect numbers with exponent 73/122.
The statement uses Mathlib's Perfect predicate and radical. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset UniqueFactorizationMonoid
variable {N q m k : ℕ}

lemma even_shape (h : (2^k*m).Perfect) (hk : k ≠ 0) (hm : Odd m) :
    m+1=2*2^k := by
  have hpos := hm.pos
  have hh := (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h
  rw [((Nat.coprime_two_left.mpr hm).pow_left k).sum_divisors_mul,
    Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_eq_sum_properDivisors_add_self] at hh
  let t := ∑ d ∈ m.properDivisors, d
  let a := geo 2 (k+1)
  change a*(t+m)=2*(2^k*m) at hh
  have ha : a+1=2*2^k := by
    have := geo_mul (show 1 ≤ 2 by decide) (k+1)
    rw [pow_succ,mul_comm (2^k) 2,show 2-1=1 by decide,mul_one] at this
    exact this
  have ha2 : 1 < a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k)
    omega
  have hmt : m=a*t := by linarith only [hh,congrArg (fun n : ℕ => n*m) ha]
  have ht : 0 < t := Nat.pos_of_mul_pos_left (hmt ▸ hpos)
  have h1 : t = 1 := by
    by_contra hn
    have htm : t < m := by nlinarith only [Nat.mul_lt_mul_of_pos_right ha2 ht,hmt]
    have hsub : ({1,t} : Finset ℕ) ⊆ m.properDivisors := by
      refine insert_subset (Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩)
        (singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr ⟨?_,htm⟩))
      exact Dvd.intro_left _ hmt.symm
    have he := sum_le_sum_of_subset (f:=fun n : ℕ => n) hsub
    rw [sum_insert (by simpa using Ne.symm hn : 1 ∉ ({t} : Finset ℕ)),sum_singleton] at he
    change 1+t ≤ t at he
    omega
  rw [h1,mul_one] at hmt
  omega

theorem even_radical (h : N.Perfect) (he : Even N) : radical N ^ 2 < 8*N := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h.2.ne'
  have hk : k ≠ 0 := by
    rintro rfl;rw [pow_zero,one_mul] at he
    exact Nat.not_even_iff_odd.mpr hm he
  have h1 := even_shape h hk hm
  have h2 : radical (2^k*m) = 2*radical m := by
    have hno : 2 ∉ m.primeFactors :=
      fun hh => Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr (memD hh))
    rw [Nat.radical_eq_prod_primeFactors,Nat.radical_eq_prod_primeFactors,
      Nat.primeFactors_mul (by positivity) hm.pos.ne',Nat.primeFactors_prime_pow hk Nat.prime_two,
      singleton_union,prod_insert hno]
  have h3 : radical m ≤ m := Nat.le_of_dvd hm.pos radical_dvd_self
  rw [h2]
  nlinarith only [Nat.pow_le_pow_left h3 2,congrArg (fun n : ℕ => n*m) h1,hm.pos]

lemma thick_radical (E : Euler N q) (h : N.factorization q ≠ 1) : radical N ^ 2 ≤ N := by
  have hh : radical N ^ 2 ≤ ∏ p ∈ N.primeFactors, part p N := by
    rw [Nat.radical_eq_prod_primeFactors,← prod_pow]
    refine prod_le_prod (fun p hp => Nat.pow_le_pow_right (memP hp).pos ?_)
    by_cases he : p=q
    · subst p;have := expo_pos hp;omega
    exact nonSpecial_sq E hp he
  rwa [product_eq E.perfect.2.ne'] at hh

lemma cost_exponents (E : Euler N q) :
    (cost N (N.primeFactors \ {q}))^24 * (∏ p ∈ N.primeFactors \ {q}, p)^122 ≤
    (rest N {q})^73 := by
  unfold cost rest area
  rw [← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib]
  refine prod_le_prod fun p hp => ?_
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
  have h := nonSpecial_sq E hm (by simpa using hn)
  rw [part,charge,← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (memP hm).pos (by omega)

set_option exponentiation.threshold 100050 in
lemma thin_radical (E : Euler N q) (h : N.factorization q = 1) :
    radical N ^ 122 ≤ 2^100049 * N^73 := by
  let R := ∏ p ∈ N.primeFactors \ {q}, p
  have hR : radical N = R*q := by
    rw [Nat.radical_eq_prod_primeFactors]
    have := prod_sdiff (f:=fun p : ℕ => p) (singleton_subset_iff.mpr E.mem)
    rw [prod_singleton] at this
    exact this.symm
  have hN : rest N {q}*q=N := by
    have := total_area E.perfect.2.ne' (singleton_subset_iff.mpr E.mem)
    rw [area,prod_singleton,part,h,pow_one] at this
    exact this
  calc
    _ = q^49 * R^122 * q^73 := by rw [hR,mul_pow];ring
    _ ≤ (2^100049*(cost N (N.primeFactors \ {q}))^24) * R^122 * q^73 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (euler_cost E h).le)
    _ ≤ 2^100049*(rest N {q})^73*q^73 := by
      rw [mul_assoc (2^100049)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cost_exponents E))
    _ = _ := by rw [mul_assoc,← mul_pow,hN]

set_option exponentiation.threshold 100050 in
lemma small_square (hn : 0 < N) (h : radical N ^ 2 ≤ 8*N) :
    radical N ^ 122 ≤ 2^100049 * N^73 := by
  calc
    _ = (radical N ^ 2)^61 := pow_mul _ 2 61
    _ ≤ (8*N)^61 := Nat.pow_le_pow_left h 61
    _ = 2^(3*61)*N^61 := by rw [pow_mul,mul_pow];rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
      (Nat.pow_le_pow_right hn (by decide))

/-- An absolute radical bound strictly below exponent 3/5. -/
theorem radical_bound (N : ℕ) (h : N.Perfect) :
    UniqueFactorizationMonoid.radical N ^ 122 ≤ 2^100049 * N^73 := by
  rcases Nat.even_or_odd N with he|ho
  · exact small_square h.2 (even_radical h he).le
  obtain ⟨q,E⟩ := euler_exists h ho
  by_cases he : N.factorization q = 1
  · exact thin_radical E he
  · exact small_square h.2 ((thick_radical E he).trans (by omega))

end RadicalThreshold
