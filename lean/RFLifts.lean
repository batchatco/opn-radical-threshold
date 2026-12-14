import RFQuadratic

/-! Square suppliers two steps from the special prime. -/
namespace RadicalThreshold
open ComponentReturn
variable {x y z p q u s k : ℕ}

structure Path (x p q : ℕ) : Prop where
  xbig : 4096 ≤ x
  pbig : 4096 ≤ p
  qbig : 4096 ≤ q
  xo : Odd x
  po : Odd p
  qo : Odd q
  pp : p.Prime
  qp : q.Prime
  xp : p ∣ F x
  pq : q ∣ F p

lemma Path.coeffs (H : Path x p q) :
    ∃ s u, F x = p*s ∧ F p = q*u ∧ 1 ≤ s ∧ 3 ≤ u := by
  obtain ⟨s,hs⟩ := H.xp
  obtain ⟨u,hu⟩ := H.pq
  have := H.xbig
  have := H.pbig
  have := H.qbig
  exact ⟨s,u,hs,hu,Nat.pos_of_mul_pos_left (hs ▸ Fpos x),
    ubound H.qp (by omega) (xmod3 H.pp (by omega) (by omega) H.xp) hu⟩

lemma basic_cost (hp : 2 ≤ p) (hu : F p = q*u) :
    q*(u*s^2) ≤ 2*(p*s)^2 := by
  rw [← mul_assoc,← hu,mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Fsize hp)

lemma residue_le (hu : 1 ≤ u) (hs : 1 ≤ s) :
    1+s+(u+1)*s^2 ≤ 4*(u*s^2) := by
  nlinarith only [hs,Nat.mul_le_mul_right (s^2) hu, Nat.mul_le_mul_left s hs]

lemma return_id (hx : F x = p*s) :
    s^2*(F p + u) = x^2 * (x^2+2*x+3+s) + ((s+2)*x+(1+s+(u+1)*s^2)) := by
  calc
    s^2*(F p + u) = (p*s)^2 + s*(p*s) + (u+1)*s^2 := by unfold F;ring
    _ = _ := by rw [← hx]; unfold F;ring

lemma Path.cubic (H : Path x p q) (hd : x ∣ q+1) : w q ≤ 3*w x + 8 := by
  obtain ⟨s,u,hx,hp,hs,hu⟩ := H.coeffs
  have h := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd u) (s^2)
  rw [show (q+1)*u=F p + u by rw [hp];ring,return_id hx] at h
  have h1 : x ∣ 1+s+(u+1)*s^2 := by
    rw [sq,Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
      Nat.dvd_add_right (dvd_mul_left _ _)] at h
    exact h
  have hl := (Nat.le_of_dvd (by omega) h1).trans (residue_le (by omega) hs)
  have xb := H.xbig
  have pb := H.pbig
  have hb := basic_cost (s:=s) (by omega) hp
  rw [← hx] at hb
  have hw : q ≤ 2^5*x^3 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x by omega)
    nlinarith only [Nat.mul_le_mul_left q hl,hb,Nat.pow_le_pow_left (Fsize (by omega : 2 ≤ x)) 2]
  have := w_unitPow (n:=5) hw (by positivity)
  have := w_pow_le x 3
  omega

lemma sharp_prod (pb : 4096 ≤ p) (qb : 4096 ≤ q) (hu : F p = q*u) :
    1000*(F p + u) ≤ 1002*p^2 := by
  have := Ffine pb
  nlinarith only [hu,this,Nat.mul_le_mul_right u qb,Nat.zero_le (p^2)]

lemma Path.s_bound (H : Path x p q) (hx : F x = p*s) (hp : F p = q*u) (hk : q+1=k*x^2) :
    1000*(k*u)*s^2 ≤ 1005*x^2 := by
  have h := sharp_prod H.pbig H.qbig hp
  rw [show F p+u=k*x^2*u by rw [hp,← hk];ring] at h
  have he := Nat.pow_le_pow_left (show 1000*(p*s) ≤ 1001*x^2 by
    rw [← hx]; have := Ffine H.xbig;omega) 2
  have xb := H.xbig
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < x^2)
  nlinarith only [he,Nat.mul_le_mul_right (s^2) h,Nat.zero_le (x^4)]

lemma lift_upper (xb : 4096 ≤ x) (hu : 3 ≤ u) (hk : 2 ≤ k)
    (h : 1000*(k*u)*s^2 ≤ 1005*x^2) :
    (s+2)*x+(1+s+(u+1)*s^2) < 2*x^2 := by
  have h1 : 6000*s^2 ≤ 1005*x^2 := by
    nlinarith only [h,Nat.mul_le_mul_right (s^2) (Nat.mul_le_mul hk hu)]
  have h2 : 100*s ≤ 42*x := by nlinarith only [h1]
  have h3 : 100*(u+1)*s^2 ≤ 68*x^2 := by
    nlinarith only [h,h1,Nat.mul_le_mul_right (u*s^2) hk, Nat.zero_le (x^2)]
  nlinarith only [h2,h3,Nat.mul_le_mul_right x h2,xb,Nat.mul_le_mul_right x xb]

lemma lift_small (xb : 4096 ≤ x) (hu : 3 ≤ u) (hk : 2 ≤ k) (he : k ≠ 2 ∨ u ≠ 3)
    (h : 1000*(k*u)*s^2 ≤ 1005*x^2) :
    (s+2)*x+(1+s+(u+1)*s^2) < x^2 := by
  have ha : 8 ≤ k*u ∧ 8*(u+1) ≤ 5*k*u := by
    rcases he with he|he
    · constructor <;> nlinarith [show 3 ≤ k by omega]
    · constructor <;> nlinarith [show 4 ≤ u by omega]
  have h1 : 8000*s^2 ≤ 1005*x^2 := by
    nlinarith only [h,Nat.mul_le_mul_right (s^2) ha.1]
  have h2 : 1000*s ≤ 355*x := by nlinarith only [h1]
  have h3 : 100*(u+1)*s^2 ≤ 63*x^2 := by
    nlinarith only [h,Nat.mul_le_mul_right (s^2) ha.2, Nat.zero_le (x^2)]
  nlinarith only [h2,h3,Nat.mul_le_mul_right x h2,xb,Nat.mul_le_mul_right x xb]

lemma lift_large (xb : 4096 ≤ x) (hx : F x = p*s) (hp : F p = q*3) (hk : q+1=2*x^2) :
    x^2 < (s+2)*x+(1+s+(3+1)*s^2) := by
  have h1 : 2*p ≤ 5*x := by unfold F at hp;nlinarith only [hp,hk,Nat.zero_le p,xb]
  have h2 : 2*x ≤ 5*s := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x)
    unfold F at hx
    nlinarith only [Nat.mul_le_mul_right s h1,hx,Nat.zero_le x]
  nlinarith only [Nat.mul_le_mul_right x h2,Nat.pow_le_pow_left h2 2,Nat.zero_le s,Nat.zero_le x]

lemma Path.no_sq (H : Path x p q) : ¬x^2 ∣ q+1 := by
  rintro ⟨k,hk⟩
  rw [mul_comm] at hk
  have xb := H.xbig
  have h2 : 2 ≤ k := Nat.le_of_mul_le_mul_right (by
    rw [← hk]; exact two_T H.qo H.xo.pow hk) (by positivity : 0 < x^2)
  obtain ⟨s,u,hx,hp,hs,hu⟩ := H.coeffs
  have h := H.s_bound hx hp hk
  have hd : x^2 ∣ (s+2)*x+(1+s+(u+1)*s^2) := by
    apply (Nat.dvd_add_right (dvd_mul_right (x^2) (x^2+2*x+3+s))).mp
    rw [← return_id hx, hp,show q*u+u=(q+1)*u by ring,hk]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hi := lift_upper xb hu h2 h
  have lo := Nat.le_of_dvd (by omega) hd
  have he : k = 2 ∧ u = 3 := by
    by_contra! hn
    exact (lift_small xb hu h2 (by omega) h).not_ge lo
  obtain ⟨rfl,rfl⟩ := he
  have := lift_large xb hx hp hk
  obtain ⟨i,hi'⟩ := hd
  have : 2 ≤ i := by
    by_contra! hh
    have := Nat.mul_le_mul_left (x^2) (show i ≤ 1 by omega)
    omega
  nlinarith only [hi,hi',Nat.mul_le_mul_left (x^2) this]


lemma norm_return {v b : ℕ} (hd : p^2 ∣ F x) (hv : x*v=p^2+b) :
    p^2 ∣ b^2+b*v+v^2 := by
  have hm : x*v ≡ b [MOD p^2] := by
    rw [hv]; simp [Nat.ModEq]
  have h := ((hm.pow 2).add (hm.mul_right v)).add_right (v^2)
  rw [show (x*v)^2+x*v*v+v^2=F x*v^2 by unfold F;ring] at h
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_left hd _)

lemma Path.no_double (H : Path x p q) (hd : x ∣ q+1) : ¬p^2 ∣ F x := by
  intro hd2
  obtain ⟨s,u,_,hp,_,hu⟩ := H.coeffs
  obtain ⟨k,hk⟩ := hd
  have xb := H.xbig
  have pb := H.pbig
  have h2 : 2 ≤ k := Nat.le_of_mul_le_mul_right
    (by rw [mul_comm k x,← hk]
        exact two_T H.qo H.xo (by rwa [mul_comm] at hk)) (by omega : 0 < x)
  let v := k*u
  let b := p+1+u
  have hv : x*v=p^2+b := by
    unfold v b
    rw [← mul_assoc,← hk,add_mul,← hp,F]
    ring
  have hx : 17*p ≤ 10*x := by nlinarith only [double_big H.xo hd2,Ffine xb]
  have hv' : 10*v ≤ 6*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p)
    have h := sharp_prod pb H.qbig hp
    rw [show F p+u=x*v by unfold b at hv;rw [hv,F];ring] at h
    nlinarith only [Nat.mul_le_mul_right v hx,h,Nat.zero_le (p^2)]
  have hb : 100*b ≤ 131*p := by
    have : 2*u ≤ v := Nat.mul_le_mul_right u h2
    unfold b;omega
  let d := b^2+b*v+v^2
  have hi : d < 3*p^2 := by
    unfold d
    nlinarith only [Nat.pow_le_pow_left hb 2,Nat.pow_le_pow_left hv' 2,Nat.mul_le_mul hb hv',
      show 0 < p^2 by positivity]
  have lo : p^2 < d := by
    have : p^2 < b^2 := Nat.pow_lt_pow_left (by unfold b;omega) (by decide)
    unfold d;omega
  have ho : Odd d := by
    have hou : Odd u := (Fodd H.po).of_dvd_nat (by rw [hp];exact dvd_mul_left _ _)
    have hob : Odd b := by
      have := H.po; unfold b;rw [Nat.odd_iff] at *; omega
    have hev : Even v := by
      have hq := H.qo
      have h := H.xo
      have : Even (x*k) := by rw [← hk]; exact Odd.add_one hq
      exact ((Nat.even_mul.mp this).resolve_left (Nat.not_even_iff_odd.mpr h)).mul_right _
    exact (hob.pow.add_even (hev.mul_left _)).add_even (by rw [sq];exact hev.mul_right _)
  have dd : p^2 ∣ d := norm_return hd2 hv
  obtain ⟨i,hi'⟩ := dd
  have hio : Odd i := ho.of_dvd_nat (by rw [hi'];exact dvd_mul_left _ _)
  have : 1 < i := Nat.lt_of_mul_lt_mul_left (by rw [mul_one,← hi'];exact lo)
  have : i < 3 := Nat.lt_of_mul_lt_mul_left (by rw [← hi',mul_comm];exact hi)
  rw [Nat.odd_iff] at hio;omega

end RadicalThreshold
