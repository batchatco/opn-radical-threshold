import ComponentCore

/-! Cyclotomic order, root separation, and square-component lemmas for odd perfect numbers. -/

noncomputable section
open Finset
namespace ComponentReturn

def F (p : ℕ) := p^2+p+1

variable {N p q r x y z T n : ℕ}

lemma pow_mod_of_geo (hp : 1 ≤ p) (hd : r ∣ geo p n) :
    (p : ZMod r)^n = 1 := by
  have h := congrArg (fun a : ℕ => (a : ZMod r)) (geo_mul hp n)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).2 hd, zero_mul, zero_add] at h
  exact h.symm

lemma order_dvds (hr : r.Prime) (hp : 1 ≤ p) (hn : 0 < n) (hd : r ∣ geo p n) :
    orderOf (p : ZMod r) ∣ n ∧ orderOf (p : ZMod r) ∣ r-1 := by
  have : Fact r.Prime := ⟨hr⟩
  have h := pow_mod_of_geo hp hd
  refine ⟨orderOf_dvd_iff_pow_eq_one.2 h, ZMod.orderOf_dvd_card_sub_one ?_⟩
  intro hz
  rw [hz, zero_pow hn.ne'] at h
  exact zero_ne_one h

lemma geo_one_mod (h : p ≡ 1 [MOD q]) (n : ℕ) : geo p n ≡ n [MOD q] := by
  induction n with
  | zero => simp [geo, Nat.ModEq]
  | succ n ih =>
    rw [geo_succ]
    simpa only [one_mul] using (h.mul ih).add_right 1

lemma prime_order_of_geo (hp : 1 ≤ p) (hr : r.Prime) (hq : q.Prime) (hne : q ≠ r)
    (hd : q ∣ geo p r) : r ∣ q-1 := by
  obtain ⟨hd₁, hd₂⟩ := order_dvds hq hp hr.pos hd
  rcases (Nat.dvd_prime hr).mp hd₁ with he|he
  · have hs : p ≡ 1 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      exact orderOf_eq_one_iff.mp he
    have hd' : q ∣ r := ((geo_one_mod hs r).dvd_iff (dvd_refl q)).mp hd
    exact ((Nat.dvd_prime hr).mp hd').elim (fun h => (hq.ne_one h).elim) (fun h => (hne h).elim)
  · rwa [he] at hd₂

lemma two_T (hqo : Odd q) (hto : Odd T) (hz : q+1 = z*T) : 2*T ≤ q+1 := by
  have hge : 2 ≤ z := by
    by_contra! hl
    interval_cases z
    · simp at hz
    · rw [one_mul] at hz
      rw [Nat.odd_iff] at hqo hto
      omega
  exact (Nat.mul_le_mul_right _ hge).trans_eq hz.symm

lemma geo_three (p : ℕ) : geo p 3 = F p := by
  simp [geo, F, sum_range_succ]
  ring

lemma dvd_F_mod_three (hp : 0 < p) (hq : q.Prime) (hq3 : q ≠ 3) (hd : q ∣ F p) :
    3 ∣ q-1 :=
  prime_order_of_geo hp (by decide) hq hq3 (by rwa [geo_three])

/-- A square supplier and q+1 are coprime. -/
lemma no_back (hp : p.Prime) (ho : Odd p) (hq : Odd q) (hd : q ∣ F p) : ¬p ∣ q+1 := by
  obtain ⟨u,hu⟩ := hd
  have hodd : Odd (F p) := by
    rw [← geo_three]
    exact Nat.not_even_iff_odd.mp (by rw [geo_even ho 2]; decide)
  have huo : Odd u := hodd.of_dvd_nat (by rw [hu]; exact dvd_mul_left _ _)
  intro h
  have hpu : p ∣ u+1 := by
    have hpp : p ∣ F p-1 := by
      rw [F,Nat.add_sub_cancel, sq]
      exact dvd_add (dvd_mul_right _ _) (dvd_refl _)
    have hh := Nat.dvd_sub (dvd_mul_of_dvd_left h u) hpp
    have h1 : 1 ≤ F p := by unfold F; omega
    rw [add_mul, one_mul, ← hu, show F p+u-(F p-1)=u+1 by omega] at hh
    exact hh
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := hpu
  rw [mul_comm] at hv hw
  have h₁ := two_T hq ho hv
  have h₂ := two_T huo ho hw
  have h₃ := three_le_odd hp ho
  unfold F at hu
  nlinarith [Nat.mul_le_mul h₁ h₂]

lemma root_pair (hq : q.Prime) (hdx : q ∣ F x) (hdy : q ∣ F y) (hxy : x < y) :
    q ∣ y-x ∨ q ∣ y+x+1 := by
  have hd := Nat.dvd_sub hdy hdx
  rw [show F y-F x = (y-x)*(y+x+1) by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hxy.le
    unfold F
    rw [hk,Nat.add_sub_cancel_left]; ring] at hd
  exact hq.dvd_mul.mp hd

lemma nonSpecial_sq (H : Euler N q) (hp : p ∈ N.primeFactors) (hne : p ≠ q) :
    2 ≤ N.factorization p := by
  have he := H.rest p hp hne
  obtain ⟨n,hn⟩ := he
  have := expo_pos hp
  omega

end ComponentReturn
