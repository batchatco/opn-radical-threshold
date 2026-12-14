import RFLifts

/-! The two quartic return estimates with explicit constants. -/
namespace RadicalThreshold
open ComponentReturn
variable {x y p q u s r t m a k : ℕ}

lemma G_le (hr : 3 ≤ r) : geo r 5 ≤ 2*r^4 := by
  have : 2*geo r 5 < 3*r^4 := geo_bound hr 4
  omega

lemma G_mod (r : ℕ) : geo r 5 ≡ 1 [MOD r] := by
  rw [show 5=4+1 by decide,geo_succ]
  simp [Nat.ModEq]

lemma quartic_direct (hr : 3 ≤ r) 
    (hd : q ∣ geo r 5) (h : r ∣ q+1) : w q ≤ 3*w r + 5 := by
  obtain ⟨t,ht⟩ := hd
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ geo_pos r 4)
  have he := G_mod r
  rw [ht] at he
  have hm := (he.add_right t).symm
  rw [show q*t+t=(q+1)*t by ring] at hm
  have hh : r ∣ 1+t := (hm.dvd_iff dvd_rfl).mpr (dvd_mul_of_dvd_left h _)
  have h1 := Nat.le_of_dvd (by omega) hh
  have hq1 : q ≤ 2^2*r^3 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
    nlinarith only [Nat.mul_le_mul_left q (show r ≤ 2*t by omega),G_le hr,ht]
  have := w_unitPow (n:=2) hq1 (by positivity)
  have := w_pow_le r 3
  omega

lemma quartic_cost (hr : 3 ≤ r) (hp : 2 ≤ p) (hu : F p = q*u) (ht : geo r 5 = p*t) :
    q*(u*t^2) ≤ 8*r^8 := by
  have h := basic_cost (s:=t) hp hu
  rw [← ht] at h
  nlinarith only [h,Nat.pow_le_pow_left (G_le hr) 2]

lemma quartic_single (hr : 3 ≤ r) (hp : 2 ≤ p) (hd : q ∣ F p)
    (hg : p ∣ geo r 5) (h : r ∣ q+1) : w q ≤ 7*w r + 12 := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨t,ht⟩ := hg
  have hu1 : 1 ≤ u := Nat.pos_of_mul_pos_left (hu ▸ Fpos p)
  have ht1 : 1 ≤ t := Nat.pos_of_mul_pos_left (ht ▸ geo_pos r 4)
  have he := G_mod r
  rw [ht] at he
  have hm := ((he.pow 2).add (he.mul_left t)).add_right ((u+1)*t^2)
  rw [show (p*t)^2+t*(p*t)+(u+1)*t^2=(q+1)*(u*t^2) by
    unfold F at hu;linarith only [congrArg (fun n : ℕ => n*t^2) hu],one_pow, mul_one] at hm
  have hh := (hm.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_left h _)
  have h1 := (Nat.le_of_dvd (by omega) hh).trans (residue_le hu1 ht1)
  have hq : q ≤ 2^5*r^7 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
    nlinarith only [Nat.mul_le_mul_left q h1,quartic_cost hr hp hu ht]
  have := w_unitPow (n:=5) hq (by positivity)
  have := w_pow_le r 7
  omega

lemma quartic_K (hr : 3 ≤ r) (hu : F p = q*u) (ht : geo r 5 = p*t)
    (h : r^3 ∣ q+1) : ∃ k, 0 < k ∧ k+t*(r-1)=(u+1)*(t*(r-1))^2+1 ∧ r^3 ∣ k := by
  let a := t*(r-1)
  have ha : p*a+1=r^5 := by
    have := geo_mul (show 1 ≤ r by omega) 5
    rw [ht,mul_assoc] at this;exact this
  have hh : a < (u+1)*a^2+1 := by
    nlinarith only [show a ≤ a^2 by nlinarith,Nat.zero_le (u*a^2)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh.le
  rw [add_comm a] at hk
  refine ⟨k,by omega,hk.symm,?_⟩
  have hd := dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h u) (a^2))
    (dvd_mul_of_dvd_right (pow_dvd_pow r (by decide : 3 ≤ 5)) 2)
  rw [show (q+1)*u=F p+u by rw [hu];ring] at hd
  have he : a^2*(F p+u)+2*r^5 = k+r^5*(r^5+a) := by
    unfold F
    rw [← ha];linarith only [hk]
  rw [he] at hd
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow r (by decide)) _)).mp hd

lemma quartic_K_mod (hr : 3 ≤ r)
    (hk : r^3*m+t*(r-1)=(u+1)*(t*(r-1))^2+1) :
    m ≡ 1 [MOD r-1] ∧ (m=1 → r ≤ t+4) := by
  have hr1 : r ≡ 1 [MOD r-1] := by
    have he : r-1+1 ≡ 0+1 [MOD r-1] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).add_right 1
    rwa [Nat.sub_add_cancel (by omega),zero_add] at he
  have ht : t*(r-1) ≡ 0 [MOD r-1] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  constructor
  · have hm : r^3*m+t*(r-1) ≡ m [MOD r-1] := by
      simpa using (((hr1.pow 3).mul_right m).add ht)
    rw [hk] at hm
    exact hm.symm.trans (by simpa using ((ht.pow 2).mul_left (u+1)).add_right 1)
  intro hm
  rw [hm,mul_one] at hk
  have h1 : F r+t=(u+1)*t^2*(r-1) := by
    apply Nat.mul_right_cancel (by omega : 0 < r-1)
    have hpow := geo_mul (show 1 ≤ r by omega) 3
    rw [geo_three] at hpow
    linarith only [hpow,hk]
  have he := (((hr1.pow 2).add hr1).add_right 1).add_right t
  change F r+t ≡ 3+t [MOD r-1] at he
  rw [h1] at he
  have hd := (he.dvd_iff dvd_rfl).mp (dvd_mul_left _ _)
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma quartic_triple (hr : 8 ≤ r) (hp : 2 ≤ p) (hd : q ∣ F p)
    (hg : p ∣ geo r 5) (h : r^3 ∣ q+1) : w q ≤ 6*w r + 11 := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨t,ht⟩ := hg
  have hu1 : 1 ≤ u := Nat.pos_of_mul_pos_left (hu ▸ Fpos p)
  have ht1 : 1 ≤ t := Nat.pos_of_mul_pos_left (ht ▸ geo_pos r 4)
  have hr3 : 3 ≤ r := by omega
  obtain ⟨k,hk0,hk,m,hkm⟩ := quartic_K hr3 hu ht h
  subst k
  obtain ⟨hm,h1⟩ := quartic_K_mod hr3 hk
  have hq : q ≤ 2^5*r^6 := by
    by_cases hm1 : m=1
    · have hp3 : p ≤ 4*r^3 := by
        apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
        have := h1 hm1
        nlinarith only [Nat.mul_le_mul_left p (by omega : r ≤ 2*t),G_le hr3,ht]
      nlinarith only [Nat.pow_le_pow_left hp3 2,hu,Nat.mul_le_mul_left q hu1,Fsize hp]
    have hm0 := Nat.pos_of_mul_pos_left hk0
    have hmr : r ≤ m := by
      have hh := (hm.sub (show 1 ≤ m by omega) le_rfl (Nat.ModEq.refl 1))
      rw [Nat.sub_self] at hh
      have := Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp hh)
      omega
    have hmk : r^4 ≤ 4*(u*t^2)*r^2 := by
      have hg' : 1 ≤ t*(r-1) := Nat.mul_le_mul ht1 (show 1 ≤ r-1 by omega)
      have hh : (u+1)*(t*(r-1))^2 ≤ 2*u*(t*r)^2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
      nlinarith only [hk,Nat.mul_le_mul_left (r^3) hmr,hg',hh,Nat.zero_le (u*t^2*r^2)]
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < r^4)
    nlinarith only [Nat.mul_le_mul_left q hmk,Nat.mul_le_mul_right (r^2) (quartic_cost hr3 hp hu ht)]
  have := w_unitPow (n:=5) hq (by positivity)
  have := w_pow_le r 6
  omega

end RadicalThreshold
