import RFLifts

/-! An elimination for two successive squared divisibilities. -/
namespace RadicalThreshold
open ComponentReturn
variable {x y p q s t u a b c d r z : ℕ}

lemma sum_zero_sq (h : z ∣ a+b) : a^2 ≡ b^2 [MOD z] := by
  have he := Nat.modEq_zero_iff_dvd.mpr h
  have hx : a*(a+b) ≡ b*(a+b) [MOD z] :=
    (he.mul_left a).trans (by simpa using (he.mul_left b).symm)
  rw [show a*(a+b)=a^2+a*b by ring,show b*(a+b)=b^2+a*b by ring] at hx
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (a*b)) hx

lemma norm_dvd (hp : z ∣ p^2+p+r) (hc : z ∣ c*p+d) :
    z ∣ d^2+r*c^2-c*d := by
  have ha : z ∣ d^2+r*c^2+c^2*p := by
    have hm := (sum_zero_sq hc).symm.add_right (r*c^2)
    have he := hm.add_right (c^2*p)
    rw [show (c*p)^2+r*c^2+c^2*p=c^2*(p^2+p+r) by ring] at he
    exact (he.dvd_iff dvd_rfl).mpr (dvd_mul_of_dvd_right hp _)
  have hh := Nat.dvd_sub ha (dvd_mul_of_dvd_right hc c)
  rw [show c*(c*p+d)=c*d+c^2*p by ring,Nat.add_sub_add_right] at hh
  exact hh

lemma norm_elim (hp : z ∣ p^2+p+r) (hx : F x=p^2*s) (ht : t*x^2 ≡ 1 [MOD z])
    (ha : a=t*s) (hb : b=a*r+t+1) (hc : 2*a*b=c+a^2) (hd : b^2=d+t+a^2*r) :
    z ∣ d^2+r*c^2-c*d := by
  have hz := Nat.modEq_zero_iff_dvd.mpr hp
  have h1 : z ∣ a*p+b+t*x := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel ht
    rw [show a*p+b+t*x+t*x^2=a*(p^2+p+r)+1 by
      unfold F at hx
      rw [hb,ha];linarith only [congrArg (fun n : ℕ => n*t) hx]]
    simpa using (hz.mul_left a).add_right 1
  have h2 : (a*p+b)^2 ≡ t [MOD z] := by
    apply (sum_zero_sq h1).trans
    rw [show (t*x)^2=t*(t*x^2) by ring]
    simpa using ht.mul_left t
  apply norm_dvd hp
  apply Nat.modEq_zero_iff_dvd.mp
  have h3 : (a*p+b)^2=((c*p+d)+a^2*(p^2+p+r))+t := by
    linarith only [hd,congrArg (fun n : ℕ => n*p) hc]
  rw [h3] at h2
  have h4 := Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (show
    c*p+d+a^2*(p^2+p+r)+t ≡ 0+t [MOD z] by simpa using h2)
  have hh : a^2*(p^2+p+r) ≡ 0 [MOD z] := by simpa using hz.mul_left (a^2)
  exact Nat.ModEq.add_right_cancel hh (by simpa using h4 : c*p+d+a^2*(p^2+p+r) ≡ 0+0 [MOD z])

lemma norm_bound (hp : z ∣ p^2+p+r) (hx : F x=p^2*s) (ht : t*x^2 ≡ 1 [MOD z])
    (ht1 : 1 ≤ t) (hs1 : 1 ≤ s) (hr : 1 ≤ r) :
    z ≤ 128*(t*s*r)^4 := by
  let a := t*s
  let b := a*r+t+1
  have ha : 1 ≤ a := Nat.mul_le_mul ht1 hs1
  have har : a ≤ a*r := Nat.le_mul_of_pos_right a hr
  have ht' : t ≤ a := Nat.le_mul_of_pos_right t hs1
  have hb : b ≤ 3*(a*r) := by unfold b;omega
  have hb1 : a < b := by unfold b;omega
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show a^2 ≤ 2*a*b by nlinarith)
  rw [add_comm] at hc
  have hc1 : 0 < c := by nlinarith
  have hbr : a^2*r ≤ (a*r)^2 := by nlinarith only [Nat.mul_le_mul_right (a*r) har]
  have hbr' : t+a^2*r ≤ b^2 := by
    unfold b
    nlinarith only [hbr,Nat.zero_le (a*r*t),
      Nat.zero_le (a*r),Nat.zero_le (t^2),Nat.zero_le t]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hbr'
  rw [add_comm (t + a^2*r), ← add_assoc] at hd
  have hdv := norm_elim hp hx ht (a:=a) (b:=b) rfl rfl hc hd
  have hpos : 0 < d^2+r*c^2-c*d := Nat.sub_pos_of_lt (by
    nlinarith only [Nat.mul_le_mul_right (c^2) hr,show 0 < c^2 by positivity,
      sq_nonneg ((c:ℤ)-d)])
  have h1 : d^2 ≤ ((3*(a*r))^2)^2 := by
    exact Nat.pow_le_pow_left (le_trans (by omega : d ≤ b^2) (Nat.pow_le_pow_left hb 2)) 2
  have h2 : r*c^2 ≤ 36*(a*r)^4 := by
    have hc2 : c ≤ 6*a*(a*r) := by nlinarith only [Nat.mul_le_mul_left a hb,hc,Nat.zero_le (a^2)]
    nlinarith only [Nat.mul_le_mul_left r (Nat.pow_le_pow_left hc2 2),
      Nat.mul_le_mul_right ((a*r)^2) hbr]
  apply (Nat.le_of_dvd hpos hdv).trans
  apply (Nat.sub_le _ _).trans
  change _ ≤ 128*(a*r)^4
  nlinarith only [h1,h2,Nat.zero_le ((a*r)^4)]

lemma Path.doubles (H : Path x p q) (hy : 2 ≤ y) (h : p^2 ∣ F x) (g : x^2 ∣ F y)
    (hd : y ∣ q+1) : 4*w q ≤ 7*w y+30 := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  obtain ⟨u,hu⟩ := H.pq
  have pb := H.pbig
  have xb := H.xbig
  have qb := H.qbig
  have hu1 : 1 ≤ u := Nat.pos_of_mul_pos_left (hu ▸ Fpos p)
  have hs1 : 1 ≤ s := Nat.pos_of_mul_pos_left (hs ▸ Fpos x)
  have ht1 : 1 ≤ t := Nat.pos_of_mul_pos_left (ht ▸ Fpos y)
  have hp : y ∣ p^2+p+(u+1) := by
    rw [show p^2+p+(u+1)=(q+1)*u by unfold F at hu;linarith]
    exact dvd_mul_of_dvd_left hd _
  have hz : t*x^2 ≡ 1 [MOD y] := by rw [mul_comm,← ht];exact Fmod y
  have hb := norm_bound hp hs hz ht1 hs1 (by omega)
  have hu' : (u+1)*q ≤ 4*p^2 := by
    nlinarith only [hu,Fsize (by omega : 2 ≤ p),Nat.mul_le_mul_right q hu1]
  have hq : (t*s*(u+1))*q ≤ 16*y^2 := by
    nlinarith only [Nat.mul_le_mul_left (t*s) hu',congrArg (fun n : ℕ => t*n) hs,
      Nat.mul_le_mul_left t (Fsize (by omega : 2 ≤ x)),ht,Fsize hy]
  have h7 : q^4 ≤ 2^23*y^7 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < y)
    nlinarith only [Nat.mul_le_mul_right (q^4) hb,Nat.pow_le_pow_left hq 4]
  have := w_scaled h7 (by omega) (by omega)
  omega

end RadicalThreshold
