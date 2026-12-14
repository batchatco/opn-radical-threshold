import RFPairs
import RFQuartic

/-! The supplier of q is a square. It receives neither copy from q,
and cannot supply one of its own square suppliers. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z m u t : ℕ} {S : Finset ℕ}

lemma combine (hx : x.Prime) (hy : y.Prime) (hne : x ≠ y) (hdx : x ∣ m) (hdy : y ∣ m) :
    x*y ∣ m := ((Nat.coprime_primes hx hy).mpr hne).mul_dvd_of_dvd_of_dvd hdx hdy

lemma separate_sq (hx : Sq N x) (hd : p ∣ source N x) : x ≠ p :=
  fun he => no_self hx.mem (he ▸ hd)

lemma new_at (hx : Sq N x) (B : Bad N q) : x ∈ N.primeFactors \ {q} :=
  moved (by simpa using hx.neq B) hx.mem

lemma Bad.no_tall_source (B : Bad N q) (hr : Tall N r) (hd : q ∣ source N r) : False := by
  have hf := B.fail
  have hw := hr.step (S:={q}) (by simpa using hr.neq B)
  have hq := hr.dvd_w B hd
  rcases hr.cases B with h|h
  · have := hr.charge4 h
    have := hr.part4 h
    by_cases hback : r ∣ q+1
    · rw [source,h] at hd
      have := quartic_direct (B.l3 hr.mem) hd hback
      omega
    · have hro : r ∈ N.primeFactors \ {q} := moved (by simpa using hr.neq B) hr.mem
      have := (B.absorb.skip hro hback).bound2 B (by simp)
      omega
  · have := hr.cost6 h
    omega

structure Root (N q p : ℕ) : Prop where
  B : Bad N q
  P : Sq N p
  hd : q ∣ source N p

lemma Bad.root (B : Bad N q) : ∃ p, Root N q p := by
  obtain ⟨p,hp,hd⟩ := out_exists B.prime B.at_q
  exact ⟨p,B,(B.split_out (mem_singleton_self _) hp).resolve_right
    (fun ht => B.no_tall_source ht hd),hd⟩

lemma mutual_sq (X : Sq N x) (Y : Sq N y) (hx : x ∣ source N y) (hy : y ∣ source N x) :
    x^2+x+y^2+y+1 = 5*x*y :=
  mutual_eq X.prime Y.prime (separate_sq X hy) (by rwa [← Y.src]) (by rwa [← X.src])

lemma not_from_double (X : Sq N x) (Y : Sq N y) (hy : y^2 ∣ source N x)
    (hb : 31 < y) : ¬x ∣ source N y := by
  intro hx
  have hy' := (dvd_pow_self y (by decide : 2 ≠ 0)).trans hy
  exact hb.not_ge (mutual_double (mutual_sq X Y hx hy') Y.pos (by rwa [← X.src]))

lemma not_mutual_common (X : Sq N x) (Y : Sq N y) (hxp : p ∣ source N x) (hyp : p ∣ source N y)
    (hb : 126 < p) (hy : y ∣ source N x) : ¬x ∣ source N y := by
  intro hx
  exact hb.not_ge (mutual_common (mutual_sq X Y hx hy) (by rwa [← X.src]) (by rwa [← Y.src]))

namespace Root
variable (H : Root N q p)
include H

lemma sub : ({p,q} : Finset ℕ) ⊆ N.primeFactors :=
  insert_subset H.P.mem (singleton_subset_iff.mpr H.B.mem)
lemma po : p ∈ N.primeFactors \ {q} := new_at H.P H.B
lemma close_q : ¬q ∣ out N {p,q} := close_first H.B H.po H.hd
lemma no_back_q : ¬p ∣ q+1 :=
  no_back H.P.prime (H.P.odd H.B) H.B.oddq (by rw [← H.P.src];exact H.hd)
lemma absorb : Absorb N q {p,q} 2 := H.B.absorb.skip H.po H.no_back_q
lemma demand : need N {p,q} p = 2 := by
  have h := residual H.B H.P.mem H.no_back_q
  rwa [need_step H.po,send_self H.P.mem,zero_add,H.P.expo] at h
lemma budget : 24*(w p+W N {p,q})+100000 ≤ 49*w q := by
  have := H.B.fail
  have := H.P.step (mem_sdiff.mp H.po).2
  omega
lemma level : w q ≤ 2*w p+2 := H.P.dvd_w H.hd
lemma wp : 1000 ≤ w p := by
  have := H.B.wq;have := H.level;omega
lemma pb : 4096 ≤ p := large_of_w (by have := H.wp;omega)
lemma next (X : Sq N x) (h : p ∣ source N x) : x ∈ N.primeFactors \ {p,q} :=
  out_more H.po (new_at X H.B) (separate_sq X h).symm
lemma wx (X : Sq N x) (h : p ∣ source N x) : 490 ≤ w x := by
  have := H.wp;have := X.dvd_w h;omega
lemma xb (X : Sq N x) (h : p ∣ source N x) : 4096 ≤ x :=
  large_of_w (by have := H.wx X h;omega)
lemma path (X : Sq N x) (h : p ∣ source N x) : Path x p q :=
  ⟨H.xb X h,H.pb,H.B.qb,X.odd H.B,H.P.odd H.B,H.B.oddq,H.P.prime,H.B.prime,
    by rwa [← X.src],by rw [← H.P.src];exact H.hd⟩
lemma mark (X : Sq N x) (h : p ∣ source N x) : Mark N q {p,q} := by
  have h3 := xmod3 H.P.prime (by have := H.pb;omega) X.pos (H.path X h).xp
  have hm := H.B.up H.P.mem Nat.prime_three (by decide) (by rwa [H.P.src])
  exact (Mark.start H.B (high_exists H.B hm)).add H.P
lemma no_back_p (X : Sq N x) (h : p ∣ source N x) : ¬x ∣ source N p := by
  intro hd
  have he := mutual_sq X H.P hd h
  have h1 := H.P.dvd_w2 (combine X.prime H.B.prime (X.neq H.B) hd H.hd)
  have h2 := mutual_ratio he H.P.pos
  have h3 := X.step (mem_sdiff.mp (H.next X h)).2
  have h4 := H.budget
  have h5 : ¬p^2 ∣ source N x := fun hh =>
    not_from_double X H.P hh (by have := H.pb;omega) hd
  have h6 := (take_second H.P.prime H.demand.ge (H.next X h)).resolve_left h5
  have h7 := H.B.cap (insert_subset X.mem H.sub) (by simp : q ∈ ({x,p,q} : Finset ℕ)) h6
  omega
lemma at_next (X : Sq N x) (h : p ∣ source N x) :
    2 = send N q x + need N {p,q} x := by
  have hh := H.B.begin_need X.mem
  rwa [X.expo,need_step H.po,send_zero (H.no_back_p X h),zero_add] at hh
lemma no_sq (X : Sq N x) (h : p ∣ source N x) : send N q x < 2 :=
  send_lt X.prime (by rw [H.B.srcQ];exact (H.path X h).no_sq)
lemma double_none (X : Sq N x) (h : p^2 ∣ source N x) : ¬x ∣ q+1 := by
  have hd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  exact fun ha => (H.path X hd).no_double ha (by rwa [← X.src])

end Root
end RadicalThreshold
