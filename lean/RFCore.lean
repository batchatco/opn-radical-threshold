import RFQuadratic

/-! Component costs for a hypothetical exception. Outside products are
taken over the complement of a marked subset of N.primeFactors. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z m u t : ℕ} {S V : Finset ℕ}

def charge (N r : ℕ) := r^(3*N.factorization r - 5)
def cost (N : ℕ) (S : Finset ℕ) := ∏ r ∈ S, charge N r
def area (N : ℕ) (S : Finset ℕ) := ∏ r ∈ S, part r N
def emit (N : ℕ) (S : Finset ℕ) := ∏ r ∈ S, source N r
def W (N : ℕ) (S : Finset ℕ) := w (cost N (N.primeFactors \ S))
def out (N : ℕ) (S : Finset ℕ) := emit N (N.primeFactors \ S)
def rest (N : ℕ) (S : Finset ℕ) := area N (N.primeFactors \ S)

structure Bad (N q : ℕ) : Prop extends Euler N q where
  one : N.factorization q = 1
  fail : 24*W N {q}+100000 ≤ 49*w q

structure Sq (N x : ℕ) : Prop where
  mem : x ∈ N.primeFactors
  expo : N.factorization x = 2

structure Tall (N x : ℕ) : Prop where
  mem : x ∈ N.primeFactors
  expo : 4 ≤ N.factorization x

lemma memP (h : x ∈ N.primeFactors) : x.Prime := Nat.prime_of_mem_primeFactors h
lemma memD (h : x ∈ N.primeFactors) : x ∣ N := Nat.dvd_of_mem_primeFactors h
lemma charge_pos (h : x ∈ N.primeFactors) : 0 < charge N x := pow_pos (memP h).pos _
lemma src_pos (N x : ℕ) : 0 < source N x := geo_pos x _
lemma no_self (h : x ∈ N.primeFactors) : ¬ x ∣ source N x :=
  geo_ne (memP h).one_lt _
lemma cost_pos (h : S ⊆ N.primeFactors) : 0 < cost N S :=
  prod_pos (fun _ hx => charge_pos (h hx))
lemma area_pos (h : S ⊆ N.primeFactors) : 0 < area N S :=
  prod_pos (fun _ hx => part_pos (memP (h hx)) N)
lemma emit_pos (N : ℕ) (S : Finset ℕ) : 0 < emit N S := prod_pos (fun _ _ => src_pos _ _)
lemma rest_pos (N : ℕ) (S : Finset ℕ) : 0 < rest N S := area_pos sdiff_subset
lemma out_pos (N : ℕ) (S : Finset ℕ) : 0 < out N S := emit_pos _ _

lemma area_emit (N : ℕ) (S : Finset ℕ) : area N S ≤ emit N S :=
  prod_le_prod (fun r _ => geo_ge r _)

lemma area_emit_lt (h : S ⊆ N.primeFactors) (hne : S.Nonempty) : area N S < emit N S := by
  obtain ⟨x,hx⟩ := hne
  have hxN := h hx
  have ha : part x N < source N x := by
    change x^(N.factorization x) < geo x (N.factorization x+1)
    rw [geo, sum_range_succ]
    have hg : 0 < ∑ i ∈ range (N.factorization x), x^i := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (expo_pos hxN).ne'
      rw [hk]
      exact geo_pos x k
    omega
  unfold area emit
  rw [← mul_prod_erase _ _ hx,← mul_prod_erase S (source N) hx]
  exact Nat.mul_lt_mul_of_lt_of_le ha (area_emit N (S.erase x))
    (emit_pos _ _)

lemma total_area (hn : N ≠ 0) (h : S ⊆ N.primeFactors) :
    rest N S * area N S = N := by
  unfold rest area
  rw [prod_sdiff h,product_eq hn]

lemma total_emit (hn : N.Perfect) (h : S ⊆ N.primeFactors) :
    out N S * emit N S = 2*N := by
  unfold out emit
  rw [prod_sdiff h,sigma_product hn]

lemma sdiff_erase {f : ℕ → ℕ} (h : r ∈ N.primeFactors \ S) :
    (∏ i ∈ N.primeFactors \ S, f i) = f r * ∏ i ∈ N.primeFactors \ insert r S, f i := by
  rw [sdiff_insert,mul_prod_erase _ _ h]

lemma W_step (h : r ∈ N.primeFactors \ S) :
    w (charge N r) + W N (insert r S) ≤ W N S := by
  unfold W cost
  rw [sdiff_erase (f:=charge N) h]
  exact w_mul (charge_pos (mem_sdiff.mp h).1) (cost_pos sdiff_subset)

lemma out_step (h : r ∈ N.primeFactors \ S) :
    out N S = source N r * out N (insert r S) := sdiff_erase h

lemma rest_step (h : r ∈ N.primeFactors \ S) :
    rest N S = part r N * rest N (insert r S) := sdiff_erase h

lemma cost_step (h : r ∈ N.primeFactors \ S) :
    cost N (N.primeFactors \ S) = charge N r * cost N (N.primeFactors \ insert r S) :=
  sdiff_erase h

lemma out_exists (hp : p.Prime) (h : p ∣ out N S) :
    ∃ r ∈ N.primeFactors \ S, p ∣ source N r :=
  (hp.prime.dvd_finsetProd_iff _).mp h

lemma out_dvd (h : r ∈ N.primeFactors \ S) : source N r ∣ out N S :=
  dvd_prod_of_mem _ h

namespace Bad
variable (B : Bad N q)
include B

lemma wq : 2040 ≤ w q := by have := B.fail;omega
lemma qb : 4096 ≤ q := large_of_w (by have := B.wq;omega)
lemma odd_of (h : x ∈ N.primeFactors) : Odd x := B.odd.of_dvd_nat (memD h)
lemma l3 (h : x ∈ N.primeFactors) : 3 ≤ x := three_le_odd (memP h) (B.odd_of h)
lemma partQ : part q N = q := by rw [part,B.one,pow_one]
lemma srcQ : source N q = q+1 := by
  rw [source,B.one,geo_succ,geo_succ]
  simp [geo]
lemma outQ : (q+1)*out N {q} = 2*N := by
  have := total_emit B.perfect (singleton_subset_iff.mpr B.mem)
  rw [emit,prod_singleton,B.srcQ,mul_comm] at this
  exact this
lemma clean (h : x ∈ N.primeFactors) (hn : x ≠ q) : 2 ≤ N.factorization x :=
  nonSpecial_sq B.toEuler h hn
lemma split (h : x ∈ N.primeFactors) (hn : x ≠ q) : Sq N x ∨ Tall N x := by
  have := B.clean h hn
  obtain ⟨d,hd⟩ := B.rest x h hn
  by_cases he : N.factorization x=2
  · exact Or.inl ⟨h,he⟩
  · exact Or.inr ⟨h,by omega⟩
omit B in
lemma clean_out (hq : q ∈ S) (h : x ∈ N.primeFactors \ S) : x ≠ q :=
  fun e => (mem_sdiff.mp h).2 (e ▸ hq)
lemma split_out (hq : q ∈ S) (h : x ∈ N.primeFactors \ S) : Sq N x ∨ Tall N x :=
  B.split (mem_sdiff.mp h).1 (clean_out hq h)

lemma out_le (h : S ⊆ N.primeFactors) : out N S ≤ 2*rest N S := by
  apply Nat.le_of_mul_le_mul_right _ (area_pos h)
  apply (Nat.mul_le_mul_left (out N S) (area_emit N S)).trans
  rw [total_emit B.perfect h,mul_assoc,total_area B.perfect.2.ne' h]

lemma rest_le (hq : q ∈ S) : rest N S ≤ (cost N (N.primeFactors \ S))^2 := by
  unfold cost
  rw [← prod_pow]
  refine prod_le_prod (fun x hx => ?_)
  have h := (mem_sdiff.mp hx).1
  have hc := B.clean h (clean_out hq hx)
  rw [part,charge,← pow_mul]
  exact Nat.pow_le_pow_right (memP h).pos (by omega)

lemma rest_w (hq : q ∈ S) : w (rest N S) ≤ 2*W N S + 2 :=
  (w_le (B.rest_le hq)).trans (w_pow_le _ _)

lemma out_w (h : S ⊆ N.primeFactors) (hq : q ∈ S) : w (out N S) ≤ 2*W N S + 3 := by
  have := (w_le (B.out_le h)).trans (w_times2 _)
  have := B.rest_w hq
  omega
lemma cap (h : S ⊆ N.primeFactors) (hq : q ∈ S) (hd : x ∣ out N S) :
    w x ≤ 2*W N S + 3 :=
  (w_le (Nat.le_of_dvd (out_pos _ _) hd)).trans (B.out_w h hq)
lemma cap2 (h : S ⊆ N.primeFactors) (hq : q ∈ S) (hd : x*y ∣ out N S) :
    w x+w y ≤ 2*W N S + 3 := (w_mul_dvd hd (out_pos _ _)).trans (B.out_w h hq)
lemma src_w (h : r ∈ N.primeFactors) : w (source N r) ≤ w (part r N)+1 := by
  have hh : source N r ≤ 2*part r N := by
    have := geo_bound (B.l3 h) (N.factorization r)
    unfold part source
    omega
  exact (w_le hh).trans (w_times2 _)

end Bad

namespace Sq
lemma prime (H : Sq N x) : x.Prime := memP H.mem
lemma pos (H : Sq N x) : 0 < x := H.prime.pos
lemma neq (H : Sq N x) (B : Bad N q) : x ≠ q := by
  rintro rfl; have := H.expo;have := B.one;omega
lemma odd (H : Sq N x) (B : Bad N q) : Odd x := B.odd_of H.mem
lemma src (H : Sq N x) : source N x = F x := by rw [source,H.expo,geo_three]
lemma part_eq (H : Sq N x) : part x N = x^2 := by rw [part,H.expo]
lemma unit (H : Sq N x) : charge N x = x := by rw [charge,H.expo];exact pow_one x
lemma step (H : Sq N x) (h : x ∉ S) : w x+W N (insert x S) ≤ W N S := by
  have := W_step (mem_sdiff.mpr ⟨H.mem,h⟩)
  rwa [H.unit] at this
lemma cost_w (H : Sq N x) : w (source N x) ≤ 2*w x+2 := by
  rw [H.src]; exact Fweight H.prime.two_le
lemma dvd_w (H : Sq N x) (hd : p ∣ source N x) : w p ≤ 2*w x+2 :=
  (w_le (Nat.le_of_dvd (src_pos _ _) hd)).trans H.cost_w
lemma dvd_w2 (H : Sq N x) (hd : p*r ∣ source N x) : w p+w r ≤ 2*w x+2 :=
  (w_mul_dvd hd (src_pos _ _)).trans H.cost_w
lemma dvd_sq (H : Sq N x) (hd : p^2 ∣ source N x) : w p ≤ w x+1 := by
  rw [sq] at hd
  have := H.dvd_w2 hd
  omega
end Sq

namespace Tall
lemma prime (H : Tall N r) : r.Prime := memP H.mem
lemma not_sq (H : Tall N r) (hx : Sq N x) : x ≠ r := by
  rintro rfl;have := H.expo;have := hx.expo;omega
lemma neq (H : Tall N r) (B : Bad N q) : r ≠ q := by
  rintro rfl;have := H.expo;have := B.one;omega
lemma step (H : Tall N r) (h : r ∉ S) : w (charge N r)+W N (insert r S) ≤ W N S :=
  W_step (mem_sdiff.mpr ⟨H.mem,h⟩)
lemma cost_w (H : Tall N r) : 7*w (part r N) ≤ 4*w (charge N r)+4 := by
  have hh : (part r N)^7 ≤ (charge N r)^4 := by
    unfold part charge
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right H.prime.pos (by have := H.expo;omega)
  have := (w_pow (part_pos H.prime N) 7).trans ((w_le hh).trans (w_pow_le _ _))
  omega
lemma cost6 (H : Tall N r) (h : 6 ≤ N.factorization r) :
    13*w (part r N) ≤ 6*w (charge N r)+6 := by
  have hh : (part r N)^13 ≤ (charge N r)^6 := by
    unfold part charge
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right H.prime.pos (by omega)
  exact (w_pow (part_pos H.prime N) 13).trans ((w_le hh).trans (w_pow_le _ _))
lemma dvd_w (H : Tall N r) (B : Bad N q) (hd : x ∣ source N r) :
    w x ≤ w (part r N)+1 :=
  (w_le (Nat.le_of_dvd (src_pos _ _) hd)).trans (B.src_w H.mem)
lemma dvd_w2 (H : Tall N r) (B : Bad N q) (hd : x*y ∣ source N r) :
    w x+w y ≤ w (part r N)+1 :=
  (w_mul_dvd hd (src_pos _ _)).trans (B.src_w H.mem)
lemma part4 (_H : Tall N r) (h : N.factorization r=4) : w (part r N) ≤ 4*w r+4 := by
  rw [part,h];exact w_pow_le _ _
lemma charge4 (_H : Tall N r) (h : N.factorization r=4) : 7*w r ≤ w (charge N r) := by
  rw [charge,h];exact w_pow _H.prime.pos 7
lemma cases (H : Tall N r) (B : Bad N q) : N.factorization r=4 ∨ 6 ≤ N.factorization r := by
  obtain ⟨d,hd⟩ := B.rest r H.mem (H.neq B)
  have := H.expo;omega
end Tall

end RadicalThreshold
