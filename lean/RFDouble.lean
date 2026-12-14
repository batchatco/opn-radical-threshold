import RFTrace
import RFChain

/-! Section 5.1. A single square cannot supply both copies of p. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z t m : ℕ} {S : Finset ℕ}

structure Dbl (N q p y : ℕ) : Prop where
  H : Root N q p
  Y : Sq N y
  hd : p^2 ∣ source N y

namespace Dbl
variable (D : Dbl N q p y)
include D

lemma dy : p ∣ source N y := one_of_square D.hd
lemma yo : y ∈ N.primeFactors \ {p,q} := D.H.next D.Y D.dy
lemma marked : Mark N q {y,p,q} := (D.H.mark D.Y D.dy).add D.Y
lemma ylarge : p ≤ y := sq_ge_of_double D.H.B D.Y D.hd
lemma wy : w p ≤ w y := w_le D.ylarge
lemma budget : 24*(w p+w y+W N {y,p,q})+100000 ≤ 49*w q := by
  have := D.H.budget
  have := D.Y.step (mem_sdiff.mp D.yo).2
  omega
lemma need_y : need N {y,p,q} y = 2 := by
  have hh := D.H.at_next D.Y D.dy
  have hn : ¬y ∣ source N q := by rw [D.H.B.srcQ];exact D.H.double_none D.Y D.hd
  rw [send_zero hn,zero_add,need_step D.yo,send_self D.Y.mem,zero_add] at hh
  exact hh.symm
lemma low : Low N {y,p,q} (w y) := by
  have hp := first_lr D.H.P.prime D.hd D.yo D.H.demand
  have hq := close_more D.H.close_q (subset_insert y _)
  intro a ha hh
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact le_rfl
  · exact (hp hh).elim
  · exact (hq hh).elim

lemma only_z (hz : z ∈ N.primeFactors \ {y,p,q}) (hd : y^2 ∣ source N z) :
    Low N {z,y,p,q} (w z) := by
  have hy := first_lr D.Y.prime hd hz D.need_y
  intro a ha hh
  rcases mem_insert.mp ha with rfl|ha
  · exact le_rfl
  have he : a = y := by
    have hp := first_lr D.H.P.prime D.hd D.yo D.H.demand
    have hq := close_more D.H.close_q (subset_insert y _)
    have hd' := hh.trans (out_mono N (subset_insert _ _))
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with e|rfl|rfl
    · exact e
    · exact (hp hd').elim
    · exact (hq hd').elim
  exact (hy (he ▸ hh)).elim

lemma double (hz : z ∈ N.primeFactors \ {y,p,q}) (Z : Sq N z) (hd : y^2 ∣ source N z) :
    False := by
  have M := D.marked.add Z
  have lowz := D.only_z hz hd
  have hz1 := M.pay D.H.B lowz
  have hz2 := Z.step (mem_sdiff.mp hz).2
  have hw := D.wy
  have hb := D.budget
  have hl := D.H.level
  have hyz := w_le (sq_ge_of_double D.H.B Z hd)
  by_cases h : z ∣ q+1
  · have := (D.H.path D.Y D.dy).doubles Z.prime.two_le
      (by rw [← D.Y.src];exact D.hd) (by rwa [← Z.src]) h
    omega
  have h1 := D.H.z_start Z (D.H.no_pz Z (by omega))
  have h2 : ¬z ∣ source N y :=
    not_from_double Z D.Y hd (by have := D.H.xb D.Y D.dy;omega)
  rw [need_step D.yo,send_zero h2,zero_add,send_zero (by rwa [D.H.B.srcQ] : ¬z ∣ source N q),
    zero_add,need_step hz,send_self Z.mem,zero_add] at h1
  have := M.pay_two D.H.B lowz Z.prime h1.le
  omega

lemma distinct (ht : t ∈ N.primeFactors \ {y,p,q}) (hz : z ∈ N.primeFactors \ {y,p,q})
    (T : Sq N t) (Z : Sq N z) (htz : t < z)
    (hdt : y ∣ source N t) (hdz : y ∣ source N z) : False := by
  have hzo := out_more ht hz htz.ne
  have M := (D.marked.add T).add Z
  have hw := D.wy
  have hb := D.budget
  have hl := D.H.level
  have hc := T.step (mem_sdiff.mp ht).2
  have hc' := Z.step (mem_sdiff.mp hzo).2
  have hw1 := pairs_big D.Y.prime T Z htz hdt hdz
  have hw2 := T.dvd_w hdt
  have hwtz := w_le htz.le
  let m := min (w y) (w t)
  have hlow : Low N {z,t,y,p,q} m := by
    have h0 : Low N {y,p,q} m := fun a ha hh => (min_le_left _ _).trans (D.low a ha hh)
    exact (h0.push (min_le_right _ _)).push ((min_le_right _ _).trans hwtz)
  have he := M.pay D.H.B hlow
  unfold m at he
  have h1 := D.H.z_start Z (D.H.no_pz Z (by omega))
  have h2 : ¬z ∣ source N y := by
    intro hd
    have hne : z ≠ p := by have := (mem_sdiff.mp hz).2;simp at this;tauto
    have := sq_low_double D.Y Z.prime D.H.P.prime hne hd D.hd
    omega
  have h3 : ¬z ∣ source N t := by
    intro hd
    have := sq_low_extra T D.Y.prime Z.prime (separate_sq Z hdz).symm hdt hd
    omega
  have hq := D.H.no_two_z D.Y D.dy Z
    (D.ylarge.trans (pairs_large D.Y.prime T Z htz hdt hdz))
  rw [need_step D.yo,send_zero h2,zero_add,need_step ht,send_zero h3,zero_add,
    need_step hzo,send_self Z.mem,zero_add] at h1
  have hd := (need_one Z.prime).mp (by omega : 1 ≤ need N {z,t,y,p,q} z)
  have := M.pay_one D.H.B hlow hd Z.prime
  unfold m at this
  omega

lemma impossible : False := by
  have h := force_sq D.H.B D.marked.sub D.marked.qm D.Y.prime D.need_y.ge (by
    have := D.budget;have := D.wy;have := D.H.level;omega)
  rcases same_or_two D.Y.prime D.need_y.ge h with
    ⟨z,hz,Z,hd⟩|⟨t,ht,z,hz,T,Z,htz,hdt,hdz⟩
  · exact D.double hz Z hd
  · exact D.distinct ht hz T Z htz hdt hdz

end Dbl
end RadicalThreshold
