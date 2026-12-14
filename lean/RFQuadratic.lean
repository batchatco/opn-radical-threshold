import RFWeight
import SquareResidues

/-! Square-supplier inequalities and the Vieta descent for mutually supplying primes. -/
namespace RadicalThreshold
open ComponentReturn

variable {x y z q p k u : ℕ}

lemma Fpos (x : ℕ) : 0 < F x := by unfold F; omega
lemma Fsize (h : 2 ≤ x) : F x ≤ 2*x^2 := by unfold F; nlinarith
lemma Ffine (h : 4096 ≤ x) : 1000*(F x + 4) ≤ 1001*x^2 := by
  unfold F; nlinarith
lemma Fodd (h : Odd x) : Odd (F x) := by
  rw [← geo_three]; exact Nat.not_even_iff_odd.mp (by rw [geo_even h 2]; decide)
lemma Fmod (x : ℕ) : F x ≡ 1 [MOD x] := by
  simpa only [zero_add,F] using
    (Nat.modEq_zero_iff_dvd.mpr (show x ∣ x^2+x by rw [sq]; exact dvd_add (dvd_mul_right _ _) dvd_rfl)).add_right 1
lemma Fweight (h : 2 ≤ x) : w (F x) ≤ 2*w x + 2 := by
  have hh := (w_le (Fsize h)).trans (w_times2 _)
  rw [sq] at hh
  have := w_mul_le x x
  omega
lemma large_of_w (h : 12 ≤ w x) : 4096 ≤ x := w_min (n := 11) h

lemma xmod3 (hp : p.Prime) (hs : 3 < p) (hx : 0 < x) (hd : p ∣ F x) : 3 ∣ F p := by
  have := dvd_F_mod_three hx hp (by omega) hd
  have hm : p ≡ 1 [MOD 3] := by
    rw [Nat.ModEq]
    have := Nat.mod_eq_zero_of_dvd this
    omega
  exact Nat.modEq_zero_iff_dvd.mp (show F p ≡ 0 [MOD 3] from
    (((hm.pow 2).add hm).add_right 1).trans (by decide))

lemma ubound (hq : q.Prime) (hq3 : 3 < q) (h3 : 3 ∣ F p) (h : F p = q*u) :
    3 ≤ u := by
  have hu : 0 < u := Nat.pos_of_mul_pos_left (h ▸ Fpos p)
  rw [h] at h3
  have hn : ¬ 3 ∣ q := fun hd => by
    have := (Nat.dvd_prime hq).mp hd
    omega
  exact Nat.le_of_dvd hu ((Nat.prime_three.dvd_mul.mp h3).resolve_left hn)

lemma double_big (hx : Odd x) (hd : p^2 ∣ F x) : 3*p^2 ≤ F x := by
  obtain ⟨k,hk⟩ := hd
  have hko : Odd k := (Fodd hx).of_dvd_nat (hk ▸ dvd_mul_left _ _)
  have hn : k ≠ 1 := by
    intro he
    rw [he,mul_one,F] at hk
    rcases le_or_gt p x with h|h
    · nlinarith
    · nlinarith [Nat.pow_le_pow_left (show x+1 ≤ p by omega) 2, (show 0 < x from hx.pos)]
  have hk3 : 3 ≤ k := by rw [Nat.odd_iff] at hko; omega
  rw [hk,mul_comm]
  exact Nat.mul_le_mul_left _ hk3

lemma greater_parent (hp : p.Prime) (hxy : x < y) (hx : p ∣ F x) (hy : p ∣ F y) :
    p ≤ 2*y := by
  rcases root_pair hp hx hy hxy with h|h
  · have := Nat.le_of_dvd (by omega : 0 < y-x) h; omega
  · have := Nat.le_of_dvd (by omega : 0 < y+x+1) h; omega

lemma mutual_step (h : x^2+x+y^2+y+1=k*x*y) (hx : 0 < x) (hxy : x ≤ y) :
    (x=1 ∧ y=1 ∧ k=5) ∨
      ∃ z : ℕ, 0 < z ∧ z ≤ x ∧ z < y ∧ z^2+z+x^2+x+1=k*z*x := by
  have hr : y ∣ F x := by
    have : y ∣ y^2+y+F x := by
      rw [show y^2+y+F x = k*x*y by unfold F; linarith]; exact dvd_mul_left _ _
    exact (Nat.dvd_add_right (by rw [sq]; exact dvd_add (dvd_mul_right _ _) dvd_rfl)).mp this
  by_cases he : x=y
  · subst y
    have hh : x ∣ 1 := by
      rw [F,sq,Nat.dvd_add_right (by exact dvd_add (dvd_mul_right _ _) dvd_rfl)] at hr
      exact hr
    have := Nat.eq_one_of_dvd_one hh
    subst x
    norm_num at h
    exact Or.inl ⟨rfl,rfl,h.symm⟩
  have hplus : x+2 ≤ y := by
    by_contra! hl
    have : y = x+1 := by omega
    rw [show F x = (x+1)*x+1 by unfold F; ring,← this, Nat.dvd_add_right
      (dvd_mul_right _ _)] at hr
    have := Nat.eq_one_of_dvd_one hr
    omega
  obtain ⟨z,hz⟩ := hr
  have hz0 : 0 < z := Nat.pos_of_mul_pos_left (hz ▸ Fpos x)
  have hz1 : z ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < y by omega)
    rw [← hz,F]
    nlinarith
  have e : k*x=y+1+z := by
    apply Nat.mul_right_cancel (show 0 < y by omega)
    unfold F at hz
    linarith
  right
  refine ⟨z,hz0,hz1,by omega,?_⟩
  unfold F at hz
  linarith only [hz, congrArg (fun t : ℕ => t*z) e]

lemma mutual_value {x y k : ℕ} (h : x^2+x+y^2+y+1=k*x*y) (hx : 0 < x) (hxy : x ≤ y) :
    k = 5 := by
  rcases mutual_step h hx hxy with h|⟨z,h0,hx',hlt,he⟩
  · exact h.2.2
  · exact mutual_value he h0 hx'
termination_by x+y
decreasing_by omega

lemma mutual_eq (hx : x.Prime) (hy : y.Prime) (hne : x ≠ y) (h : x ∣ F y) (g : y ∣ F x) :
    x^2+x+y^2+y+1=5*x*y := by
  have h1 : x ∣ x^2+x+y^2+y+1 := by
    rw [show x^2+x+y^2+y+1 = x^2+x+F y by unfold F;ring, sq]
    exact dvd_add (dvd_add (dvd_mul_right _ _) dvd_rfl) h
  have h2 : y ∣ x^2+x+y^2+y+1 := by
    rw [show x^2+x+y^2+y+1 = y^2+y+F x by unfold F;ring, sq]
    exact dvd_add (dvd_add (dvd_mul_right _ _) dvd_rfl) g
  obtain ⟨k,hk⟩ := (Nat.coprime_primes hx hy).mpr hne |>.mul_dvd_of_dvd_of_dvd h1 h2
  rw [mul_comm (x*y),← mul_assoc] at hk
  have he : k=5 := by
    rcases le_total x y with h|h
    · exact mutual_value hk hx.pos h
    · exact mutual_value (by linarith : y^2+y+x^2+x+1=k*y*x) hy.pos h
  rwa [he] at hk

lemma mutual_ratio (h : x^2+x+y^2+y+1=5*x*y) (hy : 0 < y) :
    w y ≤ w x + 3 := by
  have hyx : y ≤ 8*x := by
    apply Nat.le_of_mul_le_mul_right _ hy
    nlinarith
  have hx : 0 < x := Nat.pos_of_mul_pos_left (hy.trans_le hyx)
  have := w_unitPow (n:=3) hyx hx
  omega

lemma mutual_double (h : x^2+x+y^2+y+1=5*x*y) (hy : 0 < y)
    (hd : y^2 ∣ F x) : y ≤ 31 := by
  obtain ⟨k,hk⟩ := hd
  have he : 5*x=y*(k+1)+1 := by
    apply Nat.mul_right_cancel hy
    unfold F at hk
    linarith
  have hm : 5*x ≡ 1 [MOD y] := by
    rw [he]
    simp [Nat.ModEq]
  have hh : 25*F x ≡ 31 [MOD y] := by
    rw [show 25*F x=(5*x)^2+5*(5*x)+25 by unfold F;ring]
    simpa only [one_pow, mul_one, Nat.reduceAdd] using ((hm.pow 2).add (hm.mul_left 5)).add_right 25
  have hd1 : y ∣ 25*F x := by
    rw [hk,sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact Nat.le_of_dvd (by decide) ((hh.dvd_iff dvd_rfl).mp hd1)

lemma cube_mod (h : z ∣ F x) : x^3 ≡ 1 [MOD z] := by
  have hm := Nat.modEq_zero_iff_dvd.mpr h
  have hh := (hm.mul_left x).add_right 1
  rw [show x * F x + 1 = x^3+F x by unfold F;ring, mul_zero,zero_add] at hh
  simpa only [add_zero] using ((hm.add_left (x^3)).symm.trans hh)

lemma mutual_common (h : x^2+x+y^2+y+1=5*x*y) (hx : z ∣ F x) (hy : z ∣ F y) :
    z ≤ 126 := by
  have hz : z ∣ 5*x*y + 1 := by
    rw [show 5*x*y+1=F x+F y by unfold F;linarith]; exact dvd_add hx hy
  have he : z ∣ (5*x*y)^3 + 1 := by
    apply dvd_trans hz
    generalize 5*x*y = n
    refine ⟨n^2+1-n,?_⟩
    rw [Nat.mul_sub,← Nat.add_sub_cancel (n^3+1) ((n+1)*n), show n^3+1+(n+1)*n=(n+1)*(n^2+1) by ring]
  have hm : (5*x*y)^3+1 ≡ 126 [MOD z] := by
    rw [mul_pow,mul_pow]
    exact (((cube_mod hx).mul_left 125).mul (cube_mod hy)).add_right 1
  exact Nat.le_of_dvd (by decide) ((hm.dvd_iff dvd_rfl).mp he)

end RadicalThreshold
