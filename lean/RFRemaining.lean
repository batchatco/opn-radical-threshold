import RFTwo
import RFDouble
import RFMixed

/-! Section 5.2, conclusion. All cases for odd perfect numbers. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p x y z t : ℕ}

namespace Two
variable (D : Two N q p x y)
include D

lemma remaining : need N {y,x,p,q} y = 2 := by
  have he := D.yneed
  rw [send_zero (fun h => D.linked h : ¬y ∣ source N x),zero_add,
    send_zero (by rw [D.H.B.srcQ];exact D.from_q : ¬ y ∣ source N q),zero_add] at he
  exact he.symm

lemma distinct (ht : t ∈ N.primeFactors \ {y,x,p,q}) (hz : z ∈ N.primeFactors \ {y,x,p,q})
    (T : Sq N t) (Z : Sq N z) (htz : t < z)
    (hdt : y ∣ source N t) (hdz : y ∣ source N z) : False := by
  have M := (D.marked.add T).add Z
  have hb := D.budget
  have hl := D.H.level
  have hx := D.xw
  have hy := D.yw
  have hc := T.step (mem_sdiff.mp ht).2
  have hc' := Z.step (mem_sdiff.mp (out_more ht hz htz.ne)).2
  have hw1 := pairs_big D.Y.prime T Z htz hdt hdz
  have hw2 := T.dvd_w hdt
  have hwtz := w_le htz.le
  have h0 : Low N {y,x,p,q} (min (w x) (w t)) :=
    fun a ha hh => (min_le_left _ _).trans (D.low a ha hh)
  have := M.pay D.H.B ((h0.push (min_le_right _ _)).push ((min_le_right _ _).trans hwtz))
  omega

lemma double (hz : z ∈ N.primeFactors \ {y,x,p,q}) (Z : Sq N z) (hd : y^2 ∣ source N z) :
    False := by
  have M := D.marked.add Z
  have hb := D.budget
  have hl := D.H.level
  have hx := D.xw
  have hy := D.yw
  have hz1 := Z.step (mem_sdiff.mp hz).2
  have hyz := sq_ge_of_double D.H.B Z hd
  have hyzw := w_le hyz
  have hlow := D.low.push (D.xy.trans hyzw)
  have he := M.pay D.H.B hlow
  have h1 := D.H.z_start Z (D.H.no_pz Z (by omega))
  have h2 := not_from_double Z D.Y hd (by have := D.H.xb D.Y D.dy;omega)
  have h3 : ¬z ∣ source N x := by
    intro h
    have hne : p ≠ z := by have := (mem_sdiff.mp hz).2;simp at this;omega
    have := sq_low_extra D.X D.H.P.prime Z.prime hne D.dx h
    omega
  have hpz : p ≤ 2*z := (pairs_large D.H.P.prime D.X D.Y D.lt D.dx D.dy).trans
    (Nat.mul_le_mul_left _ hyz)
  have hq := D.H.no_two_z D.Y D.dy Z hpz
  rw [need_step D.xo,send_zero h3,zero_add,need_step D.yo,send_zero h2,zero_add,
    need_step hz,send_self Z.mem,zero_add] at h1
  have ho := (need_one Z.prime).mp (by omega : 1 ≤ need N {z,y,x,p,q} z)
  have := M.pay_one D.H.B hlow ho Z.prime
  omega

lemma impossible : False := by
  rcases same_or_two D.Y.prime D.remaining.ge D.outside with
    ⟨z,hz,Z,hd⟩|⟨t,ht,z,hz,T,Z,htz,hdt,hdz⟩
  · exact D.double hz Z hd
  · exact D.distinct ht hz T Z htz hdt hdz

end Two

theorem no_bad (B : Bad N q) : False := by
  obtain ⟨p,H⟩ := B.root
  rcases same_or_two H.P.prime H.demand.ge H.all_square with
    ⟨y,_,Y,hd⟩|⟨x,_,y,_,X,Y,hxy,hdx,hdy⟩
  · exact Dbl.impossible ⟨H,Y,hd⟩
  · exact Two.impossible ⟨H,X,Y,hxy,hdx,hdy⟩

set_option exponentiation.threshold 100050 in
theorem euler_cost (E : Euler N q) (h : N.factorization q = 1) :
    q^49 < 2^100049 * (cost N (N.primeFactors \ {q}))^24 := by
  have hf : ¬24*W N {q}+100000 ≤ 49*w q := fun hh => no_bad (N:=N) (q:=q) ⟨E,h,hh⟩
  have hp := cost_pos (N:=N) (S:=N.primeFactors \ {q}) sdiff_subset
  have := w_pow hp 24
  unfold W at hf
  exact w_strict (n:=100000) (by decide) (pow_pos hp 24) (by omega)

end RadicalThreshold
