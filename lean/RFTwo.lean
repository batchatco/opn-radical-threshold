import RFTrace
import RFTwin

/-! Distinct square suppliers. The two lie on different sides of a
separation inequality if the larger receives from q. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z t m : ℕ} {S : Finset ℕ}

structure Two (N q p x y : ℕ) : Prop where
  H : Root N q p
  X : Sq N x
  Y : Sq N y
  lt : x < y
  dx : p ∣ source N x
  dy : p ∣ source N y

namespace Two
variable (D : Two N q p x y)
include D

lemma xo : x ∈ N.primeFactors \ {p,q} := D.H.next D.X D.dx
lemma yo : y ∈ N.primeFactors \ {x,p,q} := out_more D.xo (D.H.next D.Y D.dy) D.lt.ne
lemma marked : Mark N q {y,x,p,q} := ((D.H.mark D.X D.dx).add D.X).add D.Y
lemma low : Low N {y,x,p,q} (w x) :=
  D.H.extra_limit D.Y (D.H.next D.Y D.dy) D.dy D.X D.xo D.lt.ne D.dx le_rfl (w_le D.lt.le)
lemma xw : w p ≤ 2*w x+2 := D.X.dvd_w D.dx
lemma yw : w p ≤ w y+1 := pairs_big D.H.P.prime D.X D.Y D.lt D.dx D.dy
lemma xy : w x ≤ w y := w_le D.lt.le
lemma budget : 24*(w p+w x+w y+W N {y,x,p,q})+100000 ≤ 49*w q := by
  have := D.H.budget
  have := D.X.step (mem_sdiff.mp D.xo).2
  have := D.Y.step (mem_sdiff.mp D.yo).2
  omega
lemma yneed : 2 = send N q y + (send N x y + need N {y,x,p,q} y) := by
  have hh := D.H.at_next D.Y D.dy
  rwa [need_step D.xo,need_step D.yo,send_self D.Y.mem,zero_add] at hh
lemma xneed : 2 = send N q x + (send N y x + need N {y,x,p,q} x) := by
  have hh := D.H.at_next D.X D.dx
  rwa [need_step D.xo,send_self D.X.mem,zero_add,need_step D.yo] at hh
lemma outside : AllSq N {y,x,p,q} y := by
  intro r hr hd
  rcases D.H.B.split_out D.marked.qm hr with h|R
  · exact h
  have := R.cost_w
  have := R.dvd_w D.H.B hd
  have := R.step (mem_sdiff.mp hr).2
  have := D.budget
  have := D.xw
  have := D.yw
  have := D.H.level
  omega

lemma separator (hd : y ∣ q+1) : q+1 < 2*x*y :=
  (D.H.path D.X D.dx).twin D.Y.prime (separate_sq D.Y D.dy)
    D.lt (by rw [← D.Y.src];exact D.dy) hd
lemma xy_w (hd : y ∣ q+1) : w q ≤ w x+w y+2 := by
  have h := D.separator hd
  rw [mul_assoc] at h
  have := (w_le (by omega : q ≤ 2*(x*y))).trans (w_times2 _)
  have := w_mul_le x y
  omega
lemma not_both (hd : y ∣ q+1) : ¬x ∣ q+1 := by
  intro hx
  obtain ⟨k,hk⟩ := combine D.X.prime D.Y.prime D.lt.ne hx hd
  rw [mul_comm] at hk
  have := two_T D.H.B.oddq ((D.X.odd D.H.B).mul (D.Y.odd D.H.B)) hk
  rw [← mul_assoc] at this
  exact (D.separator hd).not_ge this
lemma no_back (h : y ∣ source N x) : ¬ x ∣ source N y :=
  not_mutual_common D.X D.Y D.dx D.dy (by have := D.H.pb;omega) h

lemma linked (h : y ∣ source N x) : False := by
  have hxy := sq_low_extra D.X D.H.P.prime D.Y.prime (separate_sq D.Y D.dy).symm D.dx h
  have hw := D.xy
  have hl := D.H.level
  have hp := D.H.wp
  have hb := D.budget
  have hy := D.yw
  have hn : ¬y^2 ∣ source N x := by
    intro h2
    have := sq_low_double D.X D.H.P.prime D.Y.prime (separate_sq D.Y D.dy).symm D.dx h2
    omega
  have hxx := D.xneed
  rw [send_zero (D.no_back h),zero_add] at hxx
  by_cases hd : y ∣ q+1
  · rw [send_zero (by rw [D.H.B.srcQ];exact D.not_both hd : ¬x ∣ source N q),zero_add] at hxx
    have := D.marked.pay_two D.H.B D.low D.X.prime hxx.le
    omega
  have he := D.yneed
  rw [send_zero (by rwa [D.H.B.srcQ] : ¬ y ∣ source N q),zero_add] at he
  have := send_lt D.Y.prime hn
  obtain ⟨z,hz,hdy⟩ := out_exists D.Y.prime ((need_one D.Y.prime).mp
    (by omega : 1 ≤ need N {y,x,p,q} y))
  have Z := D.outside z hz hdy
  have hwz := Z.step (mem_sdiff.mp hz).2
  have hz1 := Z.dvd_w hdy
  have M := D.marked.add Z
  have hlow : Low N {z,y,x,p,q} (min (w x) (w z)) := by
    have h' : Low N {y,x,p,q} (min (w x) (w z)) :=
      fun a ha hh => (min_le_left _ _).trans (D.low a ha hh)
    exact h'.push (min_le_right _ _)
  by_cases hdx : x ∣ source N z
  · have := sq_low_extra Z D.X.prime D.Y.prime D.lt.ne hdx hdy
    have := M.pay D.H.B hlow
    omega
  rw [need_step hz,send_zero hdx,zero_add] at hxx
  have := D.H.no_sq D.X D.dx
  have hdx' := (need_one D.X.prime).mp (by omega : 1 ≤ need N {z,y,x,p,q} x)
  have := M.pay_one D.H.B hlow hdx' D.X.prime
  omega

lemma from_q (h : y ∣ q+1) : False := by
  have hw := D.xy
  have hl := D.H.level
  have hwq := D.xy_w h
  have hb := D.budget
  have hy := D.yw
  have hx := D.xw
  have he := D.yneed
  rw [send_zero (fun hh => D.linked hh : ¬y ∣ source N x),zero_add] at he
  have := D.H.no_sq D.Y D.dy
  obtain ⟨z,hz,hdy⟩ := out_exists D.Y.prime ((need_one D.Y.prime).mp
    (by omega : 1 ≤ need N {y,x,p,q} y))
  have Z := D.outside z hz hdy
  have hwz := Z.step (mem_sdiff.mp hz).2
  have hz1 := Z.dvd_w hdy
  have M := D.marked.add Z
  have hlow : Low N {z,y,x,p,q} (min (w x) (w z)) := by
    have h' : Low N {y,x,p,q} (min (w x) (w z)) :=
      fun a ha hh => (min_le_left _ _).trans (D.low a ha hh)
    exact h'.push (min_le_right _ _)
  have hp := M.pay D.H.B hlow
  have hn : ¬x ∣ source N z := by
    intro hd
    have := sq_low_extra Z D.X.prime D.Y.prime D.lt.ne hd hdy
    omega
  have h1 : ¬x^2 ∣ source N y := by
    intro hd
    have := sq_low_double D.Y D.H.P.prime D.X.prime (separate_sq D.X D.dx).symm D.dy hd
    omega
  have h2 := D.xneed
  have h3 := send_lt D.X.prime h1
  rw [need_step hz,send_zero hn,zero_add,
    send_zero (by rw [D.H.B.srcQ];exact D.not_both h : ¬x ∣ source N q),zero_add] at h2
  have hdx := (need_one D.X.prime).mp (by omega : 1 ≤ need N {z,y,x,p,q} x)
  have := M.pay_one D.H.B hlow hdx D.X.prime
  omega

end Two
end RadicalThreshold
