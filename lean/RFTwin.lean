import RFLifts

/-! If two squares supply the Euler supplier, their larger member
cannot divide q+1 unless their product exceeds (q+1)/2. -/
namespace RadicalThreshold
open ComponentReturn
variable {x y p q u s j k : ℕ}

lemma Path.twin_bounds (H : Path x p q) (hxy : x < y) (hpy : p ∣ F y)
    (h : 2*x*y ≤ q+1) (hx : F x = p*s) (hp : F p = q*u) (hu : 3 ≤ u) :
    10*(u+1)*((x+1)*y+1) ≤ 7*p^2 ∧ 5*(y+x+1) ≤ 7*y ∧ 2*s ≤ x := by
  have xb := H.xbig
  have pb := H.pbig
  have hm := sharp_prod pb H.qbig hp
  rw [show F p+u=(q+1)*u by rw [hp];ring] at hm
  have hm' : 2000*x*y*u ≤ 1002*p^2 := by nlinarith only [hm,Nat.mul_le_mul_right u h]
  have ha : 100*((x+1)*y+1) ≤ 101*x*y := by nlinarith
  have hc : 3*(u+1) ≤ 4*u := by omega
  refine ⟨by nlinarith only [Nat.mul_le_mul hc ha,hm',Nat.zero_le (p^2)],?_⟩
  have hb : 100*x*y ≤ 17*p^2 := by
    nlinarith only [hm',Nat.mul_le_mul_left (x*y) hu,Nat.zero_le (p^2)]
  have h1 : p ≤ y+x+1 := by
    rcases root_pair H.pp H.xp hpy hxy with hy|hy
    · have := Nat.le_of_dvd (by omega : 0 < y-x) hy;omega
    · exact Nat.le_of_dvd (by omega) hy
  have h2 : 2*x ≤ p := by
    by_contra! h2
    nlinarith only [hb,Nat.pow_le_pow_left h2.le 2,Nat.mul_le_mul_left x hxy.le,
      show 0 < x^2 by positivity]
  have h4 : 4*x ≤ p := by
    by_contra! h4
    have hl := Nat.mul_le_mul_left x h1
    have hg := Nat.mul_le_mul_right p pb
    nlinarith only [hl,hb,h2,hg,mul_le_mul h4.le (show 4*x+p ≤ 3*p by omega)
      (Nat.zero_le _) (Nat.zero_le _),Nat.mul_le_mul_left x h2,Nat.zero_le p,
      Nat.mul_le_mul_left (4*x) h4.le,pb]
  refine ⟨by omega,?_⟩
  unfold F at hx
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p)
  nlinarith only [hx,xb,Nat.mul_le_mul_left x h4,Nat.mul_le_mul_right x xb]

lemma twin_lt (pb : 4096 ≤ p) (h0 : 0 < y) (h1 : 10*(u+1)*((x+1)*y+1) ≤ 7*p^2)
    (h2 : 5*(p*j) ≤ 7*y) (hk : p*k ≤ p*j+(u+1)*j*((x+1)*y+1)) :
    k < y := by
  apply Nat.lt_of_mul_lt_mul_left (a:=p^2)
  nlinarith only [Nat.mul_le_mul h2 h1,Nat.mul_le_mul_left p hk,
    Nat.mul_le_mul_left p h2,Nat.mul_le_mul_right (p*y) pb,
    show 0 < p*y by positivity]

lemma twin_dvd (hy : y.Prime) (hne : y ≠ p) (hprime : p.Prime)
    (hk : 0 < k) (hlt : k < y) (hd : y ∣ p*k) : False := by
  have hn : ¬y ∣ p := fun hh => ((Nat.dvd_prime hprime).mp hh).elim hy.ne_one hne
  exact hlt.not_ge (Nat.le_of_dvd hk ((hy.dvd_mul.mp hd).resolve_left hn))

lemma Path.twin_plus (H : Path x p q) (hy : y.Prime) (hne : y ≠ p) (hyd : y ∣ q+1)
    (hx : F x = p*s) (hp : F p = q*u)
    (h1 : 10*(u+1)*((x+1)*y+1) ≤ 7*p^2)
    (h2 : 5*(y+x+1) ≤ 7*y) (hj : 1 ≤ j) (he : y=x+p*j) : False := by
  have hd := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hyd u) j
  rw [show (q+1)*u=F p+u by rw [hp];ring] at hd
  have hxj : x < j+(u+1)*j*(s+j*(x+1)) := by
    have hm : 1 ≤ (u+1)*j := by nlinarith
    have ht : x+1 ≤ s+j*(x+1) := by nlinarith
    nlinarith only [Nat.mul_le_mul hm ht,Nat.zero_le j]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hxj.le
  have hk0 : 0 < k := by omega
  have hg : p * (s+j*(x+1)) = (x+1)*y+1 := by
    unfold F at hx; rw [he];linarith
  have hlt : k < y := twin_lt H.pbig hy.pos h1 (j:=j) (by omega)
    (by nlinarith only [congrArg (fun t : ℕ => (u+1)*j*t) hg,
      congrArg (fun t : ℕ => p*t) hk, Nat.zero_le (p*x)])
  apply twin_dvd hy hne H.pp hk0 hlt
  have hd' := dvd_add (dvd_mul_right y ((u+1)*j*(x+1))) hd
  have hei : y*((u+1)*j*(x+1))+j*(F p+u)=p*k+y*p := by
    unfold F
    nlinarith only [congrArg (fun t : ℕ => p*t) hk,
      congrArg (fun t : ℕ => (u+1)*j*t) hg, congrArg (fun t : ℕ => p*t) he]
  rw [hei] at hd'
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hd'

lemma Path.twin_minus (H : Path x p q) (hy : y.Prime) (hne : y ≠ p) (hyd : y ∣ q+1)
    (hx : F x = p*s) (hp : F p = q*u) (hu : 3 ≤ u)
    (h1 : 10*(u+1)*((x+1)*y+1) ≤ 7*p^2)
    (h2 : 5*(y+x+1) ≤ 7*y) (h3 : 2*s ≤ x) (hj : 1 ≤ j) (he : y+x+1=p*j) : False := by
  have hd := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hyd u) j
  rw [show (q+1)*u=F p+u by rw [hp];ring] at hd
  have xb := H.xbig
  have hxj : j+x+1+(u+1)*j*s < (u+1)*j*(j*x) := by
    have h4 : 4*j ≤ (u+1)*j := by nlinarith
    have ht : x ≤ 2*(j*x)-2*s := by
      have := Nat.mul_le_mul_right x hj;omega
    have ht' : x+2*s ≤ 2*(j*x) := by omega
    nlinarith only [Nat.mul_le_mul_right x h4,Nat.mul_le_mul_left ((u+1)*j) ht',
      Nat.mul_le_mul_left j xb,Nat.mul_le_mul_right x hj,xb,hj]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hxj.le
  have hk0 : 0 < k := by omega
  have hg : p*(j*x)+1=x*y+p*s := by
    unfold F at hx;linarith only [hx,congrArg (fun t : ℕ => t*x) he]
  have hlt : k < y := twin_lt H.pbig hy.pos h1 (j:=j) (by omega)
    (by nlinarith only [congrArg (fun t : ℕ => (u+1)*j*t) hg,
      congrArg (fun t : ℕ => p*t) hk,Nat.zero_le (p*j), Nat.zero_le (p*x),
      Nat.zero_le p,Nat.zero_le (u*j*y),Nat.zero_le (j*y),Nat.zero_le (u*j),Nat.zero_le j])
  apply twin_dvd hy hne H.pp hk0 hlt
  have hd' := dvd_mul_right y ((u+1)*j*x+p)
  have hei : y*((u+1)*j*x+p)=p*k+j*(F p+u) := by
    unfold F
    nlinarith only [congrArg (fun t : ℕ => p*t) hk,
      congrArg (fun t : ℕ => (u+1)*j*t) hg,congrArg (fun t : ℕ => p*t) he]
  rw [hei] at hd'
  exact (Nat.dvd_add_left hd).mp hd'

lemma Path.twin (H : Path x p q) (hy : y.Prime) (hne : y ≠ p)
    (hxy : x < y) (hpy : p ∣ F y) (hyd : y ∣ q+1) :
    q+1 < 2*x*y := by
  by_contra! hl
  obtain ⟨s,u,hx,hp,_,hu⟩ := H.coeffs
  obtain ⟨h1,h2,h3⟩ := H.twin_bounds hxy hpy hl hx hp hu
  rcases root_pair H.pp H.xp hpy hxy with ⟨j,hj⟩|⟨j,hj⟩
  · exact H.twin_plus hy hne hyd hx hp h1 h2
      (Nat.pos_of_mul_pos_left (by omega : 0 < p*j)) (by omega)
  · exact H.twin_minus hy hne hyd hx hp hu h1 h2 h3
      (Nat.pos_of_mul_pos_left (by omega : 0 < p*j)) hj

end RadicalThreshold
