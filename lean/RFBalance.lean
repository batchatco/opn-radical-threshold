import RFCut

/-! Conservation of every prime's multiplicity, and the size of the
part of q+1 that must be absorbed by unmarked components. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z m u t a b k : ℕ} {S V : Finset ℕ}

def send (N r x : ℕ) := (source N r).factorization x
def need (N : ℕ) (S : Finset ℕ) (x : ℕ) := (out N S).factorization x

lemma send_one (hx : x.Prime) : 1 ≤ send N r x ↔ x ∣ source N r :=
  (hx.dvd_iff_one_le_factorization (src_pos _ _).ne').symm
lemma send_pow (hx : x.Prime) : k ≤ send N r x ↔ x^k ∣ source N r :=
  (hx.pow_dvd_iff_le_factorization (src_pos _ _).ne').symm
lemma send_zero (h : ¬x ∣ source N r) : send N r x = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h
lemma send_self (h : x ∈ N.primeFactors) : send N x x = 0 := send_zero (no_self h)
lemma send_lt (hx : x.Prime) (h : ¬x^k ∣ source N r) : send N r x < k :=
  lt_of_not_ge (fun he => h ((send_pow hx).mp he))
lemma need_one (hx : x.Prime) : 1 ≤ need N S x ↔ x ∣ out N S :=
  (hx.dvd_iff_one_le_factorization (out_pos _ _).ne').symm
lemma need_pow (hx : x.Prime) : k ≤ need N S x ↔ x^k ∣ out N S :=
  (hx.pow_dvd_iff_le_factorization (out_pos _ _).ne').symm
lemma need_step (h : r ∈ N.primeFactors \ S) (x : ℕ) :
    need N S x = send N r x + need N (insert r S) x := by
  unfold send need
  rw [out_step h,Nat.factorization_mul (src_pos _ _).ne' (out_pos _ _).ne']
  rfl
lemma Bad.begin_need (B : Bad N q) (hx : x ∈ N.primeFactors) :
    N.factorization x = send N q x + need N {q} x := by
  have h2 : (2*N).factorization x = N.factorization x := by
    rw [Nat.factorization_mul (by decide) B.perfect.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt (show 2 < x from B.l3 hx),zero_add]
  have h := need_step (mem_sdiff.mpr ⟨B.mem,notMem_empty _⟩) x
  have he : out N ∅ = 2*N := by unfold out emit;rw [sdiff_empty,sigma_product B.perfect]
  conv_lhs at h => unfold need;rw [he,h2]
  exact h

lemma Bad.at_q (B : Bad N q) : q ∣ out N {q} := by
  have h := B.begin_need B.mem
  rw [B.one,send_self B.mem,zero_add] at h
  exact (need_one B.prime).mp h.le

lemma residual (B : Bad N q) (hx : x ∈ N.primeFactors)
    (h : ¬x ∣ q+1) : need N {q} x = N.factorization x := by
  have hh := B.begin_need hx
  rw [send_zero (by rwa [B.srcQ] : ¬x ∣ source N q),zero_add] at hh
  exact hh.symm

lemma Bad.up (B : Bad N q) (hx : x ∈ N.primeFactors) (hp : p.Prime)
    (ho : Odd p) (hd : p ∣ source N x) : p ∈ N.primeFactors := by
  have h := hd.trans (B.supply_dvd hx)
  have hh := (Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left h
  exact Nat.mem_primeFactors.mpr ⟨hp,hh,B.perfect.2.ne'⟩

lemma need_shut (hp : p.Prime) (hx : need N S p = 0) : ¬p ∣ out N S := by
  intro h
  have := (need_one hp).mpr h
  omega

lemma close_first (B : Bad N q) (hr : r ∈ N.primeFactors \ {q}) (hd : q ∣ source N r) :
    ¬q ∣ out N {r,q} := by
  apply need_shut B.prime
  have h := B.begin_need B.mem
  rw [B.one,need_step hr] at h
  have : 1 ≤ send N r q := (send_one B.prime).mpr hd
  omega

lemma need_swap (h : r ∈ N.primeFactors \ S) (h' : x ∈ N.primeFactors \ S)
    (hn : r ≠ x) (p : ℕ) :
    need N S p = send N r p + send N x p + need N (insert x (insert r S)) p := by
  have hx : x ∈ N.primeFactors \ insert r S := by
    rw [sdiff_insert];exact mem_erase.mpr ⟨hn.symm,h'⟩
  rw [need_step h,need_step hx,add_assoc]

lemma out_more (_h : r ∈ N.primeFactors \ S) (h' : x ∈ N.primeFactors \ S) (hn : r ≠ x) :
    x ∈ N.primeFactors \ insert r S := by
  rw [sdiff_insert];exact mem_erase.mpr ⟨hn.symm,h'⟩

lemma moved {S : Finset ℕ} (hn : r ∉ S) (h : r ∈ N.primeFactors) : r ∈ N.primeFactors \ S :=
  mem_sdiff.mpr ⟨h,hn⟩

lemma close_more (h : ¬p ∣ out N S) (hs : S ⊆ V) : ¬ p ∣ out N V :=
  fun hh => h (hh.trans (out_mono N hs))

lemma drop_pow (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (hd : a ∣ p^k*b) :
    a ∣ p^(a.factorization p)*b := by
  have pp := hp.pos
  have pb := Nat.pos_of_ne_zero hb
  have hh := (Nat.factorization_le_iff_dvd ha (by positivity : p^k*b ≠ 0)).mpr hd
  apply (Nat.factorization_le_iff_dvd ha (by positivity)).mp
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb,hp.factorization_pow] at hh ⊢
  intro y
  by_cases he : y=p
  · subst y; simp
  · simpa [Finsupp.single_apply,Ne.symm he] using hh y

def Absorb (N q : ℕ) (S : Finset ℕ) (t : ℕ) := q+1 ∣ t*rest N S

lemma Bad.absorb (B : Bad N q) : Absorb N q {q} 2 := by
  have hd := B.plus_one_dvd.trans (B.supply_dvd B.mem)
  have hh := total_area B.perfect.2.ne' (singleton_subset_iff.mpr B.mem)
  rw [area,prod_singleton,B.partQ] at hh
  apply (show (q+1).Coprime q by simp).dvd_of_dvd_mul_right
  rwa [mul_assoc,hh]

lemma Absorb.skip (H : Absorb N q S t) (hr : r ∈ N.primeFactors \ S)
    (hd : ¬r ∣ q+1) : Absorb N q (insert r S) t := by
  unfold Absorb at H ⊢
  rw [rest_step hr,mul_left_comm] at H
  have h := (memP (mem_sdiff.mp hr).1).coprime_iff_not_dvd.mpr hd
  exact (h.pow_left _).symm.dvd_of_dvd_mul_left H

lemma Absorb.take (H : Absorb N q S t) (ht : 0 < t) (hr : r ∈ N.primeFactors \ S)
    (h : (q+1).factorization r ≤ k) : Absorb N q (insert r S) (r^k*t) := by
  unfold Absorb at H ⊢
  rw [rest_step hr,mul_left_comm] at H
  have he := drop_pow (memP (mem_sdiff.mp hr).1) (Nat.succ_ne_zero q)
    (Nat.mul_pos ht (rest_pos _ _)).ne' (show q+1 ∣ r^N.factorization r*(t*rest N (insert r S)) from H)
  rw [mul_assoc]
  exact he.trans (Nat.mul_dvd_mul (pow_dvd_pow _ h) dvd_rfl)

lemma Absorb.take_one (H : Absorb N q S t) (ht : 0 < t) (hr : r ∈ N.primeFactors \ S)
    (h : ¬ r^2 ∣ q+1) : Absorb N q (insert r S) (r*t) := by
  have h1 := (memP (mem_sdiff.mp hr).1).pow_dvd_iff_le_factorization (n:=q+1) (Nat.succ_ne_zero q) (k:=2)
  have hh : (q+1).factorization r ≤ 1 := by rw [h1] at h;omega
  simpa only [pow_one] using H.take ht hr hh

lemma Absorb.bound (H : Absorb N q S t) (B : Bad N q) (hq : q ∈ S) (ht : 0 < t) :
    w q ≤ w t + 2*W N S + 3 := by
  have hh := Nat.le_of_dvd (Nat.mul_pos ht (rest_pos _ _)) H
  have := (w_le (show q ≤ t*rest N S by omega)).trans (w_mul_le _ _)
  have := B.rest_w hq
  omega

lemma Absorb.bound2 (H : Absorb N q S 2) (B : Bad N q) (hq : q ∈ S) :
    w q ≤ 2*W N S + 4 := by
  have := H.bound B hq (by decide)
  rw [show w 2 = 1 by decide] at this;omega

lemma Absorb.bound_x (H : Absorb N q S (x*2)) (B : Bad N q) (hq : q ∈ S) (hx : 0 < x) :
    w q ≤ w x + 2*W N S + 5 := by
  have := H.bound B hq (by positivity)
  rw [mul_comm x 2,w_unit hx] at this;omega

end RadicalThreshold
