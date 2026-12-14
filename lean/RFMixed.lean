import RFRoot

/-! The mixed square and higher-power case. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z m u t : ℕ} {S : Finset ℕ}

structure Mix (N q p x r : ℕ) : Prop where
  H : Root N q p
  X : Sq N x
  R : Tall N r
  dx : p ∣ source N x
  dr : p ∣ source N r

namespace Mix
variable (M : Mix N q p x r)
include M

lemma xo : x ∈ N.primeFactors \ {p,q} := M.H.next M.X M.dx
lemma ro : r ∈ N.primeFactors \ {x,p,q} :=
  moved (by simp [Ne.symm (M.R.not_sq M.X),Ne.symm (M.R.not_sq M.H.P),M.R.neq M.H.B]) M.R.mem
lemma sub : ({r,x,p,q} : Finset ℕ) ⊆ N.primeFactors :=
  insert_subset M.R.mem (insert_subset M.X.mem M.H.sub)
lemma cost : 24*(w p+w x+w (charge N r)+W N {r,x,p,q}) +100000 ≤ 49*w q := by
  have := M.X.step (mem_sdiff.mp M.xo).2
  have := M.R.step (mem_sdiff.mp M.ro).2
  have := M.H.budget
  omega
lemma part_min : w p ≤ w (part r N)+1 := M.R.dvd_w M.H.B M.dr
lemma x_min : w p ≤ 2*w x+2 := M.X.dvd_w M.dx
lemma no_rx : ¬x ∣ source N r := by
  intro hd
  have := M.R.dvd_w2 M.H.B (combine M.X.prime M.H.P.prime (separate_sq M.X M.dx) hd M.dr)
  have := M.x_min
  have := M.cost
  have := M.H.level
  have := M.R.cost_w
  omega
lemma x_req : 2 = send N q x + need N {r,x,p,q} x := by
  have h := M.H.at_next M.X M.dx
  rwa [need_step M.xo,send_self M.X.mem,zero_add,need_step M.ro,send_zero M.no_rx,zero_add] at h
lemma outside_x : x ∣ out N {r,x,p,q} := by
  have := M.H.no_sq M.X M.dx
  have := M.x_req
  exact (need_one M.X.prime).mp (by omega)
lemma no_qx (hn : ¬x ∣ q+1) : w x ≤ W N {r,x,p,q}+2 := by
  have hh := M.x_req
  rw [send_zero (by rwa [M.H.B.srcQ] : ¬x ∣ source N q),zero_add] at hh
  have h := (need_pow M.X.prime).mp hh.le
  rw [sq] at h
  have := M.H.B.cap2 M.sub (by simp) h
  omega
lemma min_out : w q ≤ 2*(w x+W N {r,x,p,q})+12 := by
  by_cases hd : x ∣ q+1
  · have := (M.H.path M.X M.dx).cubic hd
    have := M.H.B.cap M.sub (by simp) M.outside_x
    omega
  · have := M.no_qx hd
    have := M.H.level
    have := M.x_min
    omega
lemma expo4 : N.factorization r = 4 := by
  rcases M.R.cases M.H.B with h|h
  · exact h
  have := M.R.cost6 h
  have := M.H.level
  have := M.cost
  have := M.part_min
  have := M.min_out
  omega
lemma rb : 4096 ≤ r := by
  have := M.R.part4 M.expo4
  have := M.part_min
  have := M.H.wp
  exact large_of_w (by omega)
lemma G : p ∣ geo r 5 := by
  have h := M.dr
  rwa [source,M.expo4] at h
lemma rw7 : 7*w r ≤ w (charge N r) := M.R.charge4 M.expo4
lemma not_triple : ¬r^3 ∣ q+1 := by
  intro h
  have := quartic_triple (by have := M.rb;omega : 8 ≤ r) M.H.P.prime.two_le
    (M.H.path M.X M.dx).pq M.G h
  have := M.H.level
  have := M.cost
  have := M.min_out
  have := M.rw7
  omega
lemma must_r : r ∣ q+1 := by
  by_contra hn
  have := M.x_min
  have := M.cost
  have := M.part_min
  have := M.H.level
  have := M.rw7
  have := M.R.part4 M.expo4
  by_cases h : x ∣ q+1
  · have := (M.H.path M.X M.dx).cubic h
    have ha := M.H.absorb.take_one (by decide) M.xo (M.H.path M.X M.dx).no_sq
    have := (ha.skip M.ro hn).bound_x M.H.B (by simp) M.X.pos
    omega
  · have := ((M.H.absorb.skip M.xo h).skip M.ro hn).bound2 M.H.B (by simp)
    omega
lemma r_min : w q ≤ 7*w r+12 :=
  quartic_single (M.H.B.l3 M.R.mem) M.H.P.prime.two_le (M.H.path M.X M.dx).pq M.G M.must_r
lemma qr : send N q r ≤ 2 := by
  have h := send_lt (N:=N) M.R.prime
    (show ¬r^3 ∣ source N q by rw [M.H.B.srcQ];exact M.not_triple)
  omega
lemma must_x : x ∣ q+1 := by
  by_contra hn
  have he := M.qr
  rw [send,M.H.B.srcQ] at he
  have ha := (M.H.absorb.skip M.xo hn).take (by decide) M.ro he
  have := ha.bound_x M.H.B (by simp) (pow_pos M.R.prime.pos _)
  have := w_pow_le r 2
  have := M.H.level
  have := M.cost
  have := M.x_min
  have := M.rw7
  have := M.r_min
  omega

lemma impossible : False := by
  have := M.H.level
  have := M.cost
  have := M.rw7
  have := M.r_min
  have := M.min_out
  have := (M.H.path M.X M.dx).cubic M.must_x
  by_cases h : r ∣ source N p
  · have := M.H.P.dvd_w2
      (combine M.R.prime M.H.B.prime (M.R.neq M.H.B) h M.H.hd)
    omega
  by_cases g : r ∣ out N {r,x,p,q}
  · have := M.H.B.cap2 M.sub (by simp)
      (combine M.X.prime M.R.prime (M.R.not_sq M.X) M.outside_x g)
    omega
  have h1 := M.H.B.begin_need M.R.mem
  rw [M.expo4,need_step M.H.po,send_zero h,zero_add,need_step M.xo,need_step M.ro,
    send_self M.R.mem,zero_add] at h1
  have h2 := M.qr
  rw [← need_one M.R.prime] at g
  have h3 := (send_pow M.R.prime).mp (show 2 ≤ send N x r by omega)
  have hc := ((Nat.coprime_primes M.H.P.prime M.R.prime).mpr
    (M.R.not_sq M.H.P)).pow_right 2
  have h4 := M.X.dvd_w2 (hc.mul_dvd_of_dvd_of_dvd M.dx h3)
  have := w_pow M.R.prime.pos 2
  have := M.H.B.cap M.sub (by simp) M.outside_x
  omega

end Mix

lemma Root.all_square (H : Root N q p) : AllSq N {p,q} p := by
  intro r hr hd
  rcases H.B.split_out (by simp) hr with h|R
  · exact h
  exfalso
  have := H.budget
  have := H.level
  have := R.cost_w
  have := R.step (mem_sdiff.mp hr).2
  rcases take_second H.P.prime H.demand.ge hr with h2|h2
  · rw [sq] at h2
    have := R.dvd_w2 H.B h2
    omega
  obtain ⟨x,hx,hdx⟩ := out_exists H.P.prime h2
  rcases H.B.split_out (by simp) hx with X|T
  · exact Mix.impossible ⟨H,X,R,hdx,hd⟩
  · have := T.step (mem_sdiff.mp hx).2
    have := T.cost_w
    have := T.dvd_w H.B hdx
    have := R.dvd_w H.B hd
    omega

end RadicalThreshold
