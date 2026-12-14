import RFRoot

/-! Helpers for continuing the chain when both copies come from squares. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z m u t : ℕ} {S : Finset ℕ}

/-- Every marked prime receiving further copies has weight at least m. -/
def Low (N : ℕ) (S : Finset ℕ) (m : ℕ) := ∀ r ∈ S, r ∣ out N S → m ≤ w r

lemma Low.push (h : Low N S m) (hx : m ≤ w x) : Low N (insert x S) m := by
  intro y hy hd
  rcases mem_insert.mp hy with rfl|h'
  · exact hx
  · exact h y h' (hd.trans (out_mono _ (subset_insert _ _)))

lemma Mark.pay (M : Mark N q S) (B : Bad N q) (h : Low N S m) : m ≤ W N S + 1 :=
  M.bound B m h

lemma Mark.pay_one (M : Mark N q S) (B : Bad N q) (h : Low N S m)
    (hd : x ∣ out N S) (hx : x.Prime) :
    w x ≤ W N S+4 ∨ w x + 2*m ≤ 2*W N S+6 := M.extra B m h hd hx

lemma Mark.pay_two (M : Mark N q S) (B : Bad N q) (h : Low N S (w p))
    (hp : p.Prime) (hh : 2 ≤ need N S p) :
    3*w p ≤ 2*W N S+16 := M.pair B hp hh h

lemma sq_ge_of_double (B : Bad N q) (X : Sq N x) (hd : p^2 ∣ source N x) :
    p ≤ x := by
  rw [X.src] at hd
  have h := double_big (X.odd B) hd
  have := Fsize X.prime.two_le
  nlinarith

lemma one_of_square (hd : p^2 ∣ r) : p ∣ r := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd

lemma sq_low_extra (X : Sq N x) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (h1 : p ∣ source N x) (h2 : r ∣ source N x) : w p + w r ≤ 2*w x+2 :=
  X.dvd_w2 (combine hp hr hne h1 h2)

lemma sq_low_double (X : Sq N x) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (h1 : p ∣ source N x) (h2 : r^2 ∣ source N x) : w p + 2*w r ≤ 2*w x+2 := by
  have hc := ((Nat.coprime_primes hp hr).mpr hne).pow_right 2
  have := X.dvd_w2 (hc.mul_dvd_of_dvd_of_dvd h1 h2)
  have := w_pow hr.pos 2
  omega

lemma first_lr (hp : p.Prime) (hd : p^2 ∣ source N x) (h : x ∈ N.primeFactors \ S)
    (hh : need N S p = 2) : ¬p ∣ out N (insert x S) := by
  apply need_shut hp
  have := need_step h p
  have := (send_pow hp).mpr hd
  omega

lemma both_lr (hp : p.Prime) (hd : p ∣ source N x) (hd' : p ∣ source N y)
    (h : x ∈ N.primeFactors \ S) (h' : y ∈ N.primeFactors \ insert x S)
    (hh : need N S p = 2) : ¬p ∣ out N (insert y (insert x S)) := by
  apply need_shut hp
  have := need_step h p
  have := need_step h' p
  have := (send_one hp).mpr hd
  have := (send_one hp).mpr hd'
  omega

namespace Root
variable (H : Root N q p)
include H

lemma no_two_z (X : Sq N x) (hxp : p ∣ source N x) (Z : Sq N z) (hpz : p ≤ 2*z) :
    send N q z < 2 := by
  apply send_lt Z.prime
  rw [H.B.srcQ]
  rintro ⟨k,hk⟩
  obtain ⟨_,u,_,hu,_,hu1⟩ := (H.path X hxp).coeffs
  rw [mul_comm] at hk
  have hh := two_T H.B.oddq (Z.odd H.B).pow hk
  have := H.pb
  unfold F at hu
  nlinarith only [hh,hu,Nat.pow_le_pow_left hpz 2,Nat.mul_le_mul_left q hu1,this,
    Nat.mul_le_mul_right p this]

lemma no_pz (Z : Sq N z) (h : 2*w p+2 < w q+w z) : ¬z ∣ source N p := by
  intro hd
  have := sq_low_extra H.P H.B.prime Z.prime (Z.neq H.B).symm H.hd hd
  omega

lemma z_start (Z : Sq N z) (hz : ¬z ∣ source N p) :
    2 = send N q z+need N {p,q} z := by
  have hh := H.B.begin_need Z.mem
  rwa [Z.expo,need_step H.po,send_zero hz,zero_add] at hh

lemma extra_limit (Z : Sq N z) (h : z ∈ N.primeFactors \ {p,q}) (hd : p ∣ source N z)
    (X : Sq N x) (hx : x ∈ N.primeFactors \ {p,q}) (hxz : x ≠ z)
    (hd' : p ∣ source N x) {m : ℕ} (hmx : m ≤ w x) (hmz : m ≤ w z) :
    Low N {z,x,p,q} m := by
  have hp := both_lr H.P.prime hd' hd hx (out_more hx h hxz) H.demand
  have hq := close_more H.close_q (show ({p,q} : Finset ℕ) ⊆ {z,x,p,q} by
    exact Subset.trans (subset_insert _ _) (subset_insert _ _))
  intro a ha hh
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact hmz
  · exact hmx
  · exact (hp hh).elim
  · exact (hq hh).elim

end Root
end RadicalThreshold
