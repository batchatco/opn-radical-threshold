import RFBalance

/-! Charging two copies, and a short replacement for an external
theorem excluding the all-squares case. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z m u t : ℕ} {S : Finset ℕ}

lemma high_exists (B : Bad N q) (h3 : 3 ∈ N.primeFactors) : ∃ r, Tall N r := by
  by_contra! hn
  have qb := B.qb
  have hs (p : ℕ) (hp : p ∈ N.primeFactors) (hpq : p < 4096) : Sq N p :=
    (B.split hp (by omega)).resolve_right (hn p)
  have s3 := hs _ h3 (by decide)
  have s13 := hs 13 (B.up h3 (by decide) (by decide) (by rw [s3.src];decide)) (by decide)
  have s61 := hs 61 (B.up s13.mem (by decide) (by decide) (by rw [s13.src];decide)) (by decide)
  have s97 := hs 97 (B.up s61.mem (by decide) (by decide) (by rw [s61.src];decide)) (by decide)
  have ho : 13 ∈ N.primeFactors \ {q} := mem_sdiff.mpr ⟨s13.mem,by simpa using s13.neq B⟩
  have hp : 61 ∈ N.primeFactors \ {13,q} := mem_sdiff.mpr ⟨s61.mem,by simp;omega⟩
  have ht : 97 ∈ N.primeFactors \ {61,13,q} := mem_sdiff.mpr ⟨s97.mem,by simp;omega⟩
  have h := B.begin_need h3
  rw [s3.expo,need_step ho,need_step hp,need_step ht] at h
  have h1 : 1 ≤ send N 13 3 := (send_one s3.prime).mpr (by rw [s13.src];decide)
  have h2 : 1 ≤ send N 61 3 := (send_one s3.prime).mpr (by rw [s61.src];decide)
  have h3' : 1 ≤ send N 97 3 := (send_one s3.prime).mpr (by rw [s97.src];decide)
  omega

lemma pairs_large (hp : p.Prime) (hx : Sq N x) (hy : Sq N y) (hxy : x < y)
    (hdx : p ∣ source N x) (hdy : p ∣ source N y) : p ≤ 2*y := by
  rw [hx.src] at hdx
  rw [hy.src] at hdy
  exact greater_parent hp hxy hdx hdy

lemma pairs_big (hp : p.Prime) (hx : Sq N x) (hy : Sq N y) (hxy : x < y)
    (hdx : p ∣ source N x) (hdy : p ∣ source N y) : w p ≤ w y+1 :=
  (w_le (pairs_large hp hx hy hxy hdx hdy)).trans (w_times2 _)

lemma take_second (hp : p.Prime) (hh : 2 ≤ need N S p) (h : r ∈ N.primeFactors \ S) :
    p^2 ∣ source N r ∨ p ∣ out N (insert r S) := by
  rw [← send_pow hp,← need_one hp]
  have := need_step h p;omega

lemma take_tall (B : Bad N q) (h : S ⊆ N.primeFactors) (hq : q ∈ S)
    (hp : p.Prime) (hh : 2 ≤ need N S p)
    (hr : r ∈ N.primeFactors \ S) (ht : Tall N r) (hd : p ∣ source N r) :
    9*w p ≤ 4*W N S+30 := by
  have hw := W_step hr
  have hc := ht.cost_w
  rcases take_second hp hh hr with h2|h2
  · rw [sq] at h2
    have := ht.dvd_w2 B h2
    omega
  · have := ht.dvd_w B hd
    have := B.cap (insert_subset ht.mem h) (mem_insert_of_mem (b:=r) hq) h2
    omega

def AllSq (N : ℕ) (S : Finset ℕ) (p : ℕ) :=
  ∀ r ∈ N.primeFactors \ S, p ∣ source N r → Sq N r

lemma force_sq (B : Bad N q) (h : S ⊆ N.primeFactors) (hq : q ∈ S)
    (hp : p.Prime) (hh : 2 ≤ need N S p) (hw : 4*W N S +30 < 9*w p) : AllSq N S p := by
  intro r hr hd
  exact (B.split_out hq hr).resolve_right (fun ht =>
    hw.not_ge (take_tall B h hq hp hh hr ht hd))

lemma same_or_two (hp : p.Prime) (hh : 2 ≤ need N S p) (ha : AllSq N S p) :
    (∃ r ∈ N.primeFactors \ S, Sq N r ∧ p^2 ∣ source N r) ∨
    (∃ x ∈ N.primeFactors \ S, ∃ y ∈ N.primeFactors \ S,
      Sq N x ∧ Sq N y ∧ x < y ∧ p ∣ source N x ∧ p ∣ source N y) := by
  obtain ⟨x,hx,hdx⟩ := out_exists hp ((need_one hp).mp (by omega : 1 ≤ need N S p))
  have sx := ha x hx hdx
  rcases take_second hp hh hx with h2|h2
  · exact Or.inl ⟨x,hx,sx,h2⟩
  obtain ⟨y,hy,hdy⟩ := out_exists hp h2
  rw [sdiff_insert] at hy
  obtain ⟨hxy,hy⟩ := mem_erase.mp hy
  have sy := ha y hy hdy
  right
  rcases lt_or_gt_of_ne hxy with h|h
  · exact ⟨y,hy,x,hx,sy,sx,h,hdy,hdx⟩
  · exact ⟨x,hx,y,hy,sx,sy,h,hdx,hdy⟩

lemma Mark.pair (M : Mark N q S) (B : Bad N q)
    (hp : p.Prime) (hh : 2 ≤ need N S p) (ha : ∀ y ∈ S, y ∣ out N S → w p ≤ w y) :
    3*w p ≤ 2*W N S+16 := by
  by_contra! hw
  have hs := force_sq B M.sub M.qm hp hh (by omega)
  rcases same_or_two hp hh hs with ⟨r,hr,sr,hd⟩|⟨x,hx,y,hy,sx,sy,hxy,hdx,hdy⟩
  · have hw' := sr.step (mem_sdiff.mp hr).2
    have hb := sr.dvd_sq hd
    have he := (M.add sr).bound B (min (w p) (w r)) (by
      intro y hyo hyd
      rcases mem_insert.mp hyo with he|he
      · rw [he];exact min_le_right _ _
      · exact (min_le_left _ _).trans (ha y he (hyd.trans (out_mono N (subset_insert _ _)))))
    omega
  · have hh' := out_more hx hy hxy.ne
    have := sx.step (mem_sdiff.mp hx).2
    have := sy.step (mem_sdiff.mp hh').2
    have := pairs_big hp sx sy hxy hdx hdy
    have := sx.dvd_w hdx
    omega

end RadicalThreshold
