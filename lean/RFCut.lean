import RFCore

/-! A lower bound for the product of all costs outside a set of components.
No bound on the number of links in chains is used. -/
noncomputable section
namespace RadicalThreshold
open ComponentReturn Finset
variable {N q p r x y z m u t : ℕ} {S V : Finset ℕ}

structure Mark (N q : ℕ) (S : Finset ℕ) : Prop where
  sub : S ⊆ N.primeFactors
  qm : q ∈ S
  live : ∃ r ∈ N.primeFactors \ S, Tall N r

lemma Mark.start (B : Bad N q) (h : ∃ r, Tall N r) : Mark N q {q} := by
  obtain ⟨r,hr⟩ := h
  exact ⟨singleton_subset_iff.mpr B.mem,mem_singleton_self q,
    r,mem_sdiff.mpr ⟨hr.mem,by simpa using hr.neq B⟩,hr⟩

lemma Mark.add (M : Mark N q S) (hx : Sq N x) : Mark N q (insert x S) := by
  obtain ⟨r,hro,hr⟩ := M.live
  refine ⟨insert_subset hx.mem M.sub, mem_insert_of_mem M.qm,r,?_,hr⟩
  rw [sdiff_insert]
  exact mem_erase.mpr ⟨(hr.not_sq hx).symm,hro⟩

lemma out_mono (N : ℕ) (h : S ⊆ V) : out N V ∣ out N S :=
  prod_dvd_prod_of_subset _ _ _ (sdiff_subset_sdiff_right _ h)

lemma not_between (h : x ∣ y) (hl : x < y) (hg : y < 2*x) : False := by
  obtain ⟨t,rfl⟩ := h
  have h1 : 1 < t := Nat.lt_of_mul_lt_mul_left (by rw [mul_one];exact hl)
  have h2 : t < 2 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm x 2];exact hg)
  omega

lemma Mark.incoming (M : Mark N q S) (B : Bad N q) : ∃ p ∈ S, p ∣ out N S := by
  obtain ⟨r,hr,_⟩ := M.live
  have hout : rest N S < out N S := area_emit_lt sdiff_subset ⟨r,hr⟩
  have hin := area_emit_lt M.sub ⟨q,M.qm⟩
  have h2 : emit N S < 2*area N S := by
    apply Nat.lt_of_mul_lt_mul_left (a:=rest N S)
    calc
      _ < out N S*emit N S := Nat.mul_lt_mul_of_pos_right hout (emit_pos _ _)
      _ = 2*(rest N S*area N S) := by rw [total_emit B.perfect M.sub,total_area B.perfect.2.ne' M.sub]
      _ = _ := by ring
  by_contra! hh
  have hc : (area N S).Coprime (out N S) := by
    refine Nat.Coprime.prod_left fun x hx => Nat.Coprime.pow_left _ ?_
    exact (memP (M.sub hx)).coprime_iff_not_dvd.mpr (hh x hx)
  have hd : area N S ∣ out N S * emit N S := by
    rw [total_emit B.perfect M.sub]
    exact dvd_mul_of_dvd_right (Dvd.intro_left (rest N S) (total_area B.perfect.2.ne' M.sub)) _
  exact not_between (hc.dvd_of_dvd_mul_left hd) hin h2

lemma high_charge (H : Tall N r) : part r N ≤ charge N r :=
  Nat.pow_le_pow_right H.prime.pos (by have := H.expo;omega)

lemma trivial_out (N : ℕ) (S : Finset ℕ) :
    rest N S ≤ cost N (N.primeFactors \ S)*out N S := by
  have h : 1 ≤ cost N (N.primeFactors \ S) := cost_pos sdiff_subset
  exact (area_emit _ _).trans (Nat.le_mul_of_pos_left _ h)

lemma Mark.cross (B : Bad N q) {S : Finset ℕ} (M : Mark N q S) (m : ℕ)
    (ha : ∀ p ∈ S, p ∣ out N S → m ≤ p) :
    m*rest N S ≤ cost N (N.primeFactors \ S)*out N S := by
  obtain ⟨p,hp,hd⟩ := M.incoming B
  obtain ⟨r,hr,hpr⟩ := out_exists (memP (M.sub hp)) hd
  have hmr := (ha p hp hd).trans (Nat.le_of_dvd (src_pos N r) hpr)
  rw [rest_step hr,cost_step hr,out_step hr]
  rcases B.split_out M.qm hr with hs|ht
  · have hn : ∀ z ∈ insert r S, z ∣ out N (insert r S) → min m r ≤ z := by
      intro z hz hd'
      rcases mem_insert.mp hz with he|he
      · rw [he];exact min_le_right _ _
      · exact (min_le_left _ _).trans (ha z he (hd'.trans (out_mono N (subset_insert _ _))))
    have ih := Mark.cross B (M.add hs) (min m r) hn
    have he : m*part r N ≤ (charge N r*source N r) * min m r := by
      rw [hs.part_eq,hs.unit,hs.src]
      rw [hs.src] at hmr
      rcases le_total m r with h|h
      · rw [min_eq_left h]
        have hh : r ≤ F r := by unfold F;omega
        nlinarith only [Nat.mul_le_mul_left (m*r) hh]
      · rw [min_eq_right h]
        nlinarith only [Nat.mul_le_mul_left (r^2) hmr]
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ he).trans
    rw [mul_assoc (charge N r * source N r)]
    apply (Nat.mul_le_mul_left _ ih).trans
    exact le_of_eq (by ring)
  · have he := Nat.mul_le_mul hmr (high_charge ht)
    rw [← mul_assoc]
    apply (Nat.mul_le_mul he (trivial_out N (insert r S))).trans
    exact le_of_eq (by ring)
termination_by (N.primeFactors \ S).card
decreasing_by rw [sdiff_insert]; exact card_erase_lt_of_mem hr

lemma Mark.bound (M : Mark N q S) (B : Bad N q) (m : ℕ)
    (ha : ∀ p ∈ S, p ∣ out N S → m ≤ w p) :
    m ≤ W N S + 1 := by
  have hh := Mark.cross B M (2^m) (fun p hp hd =>
    (Nat.pow_le_pow_right (by decide) (ha p hp hd)).trans (low (memP (M.sub hp)).pos))
  have h : 2^m ≤ 2*cost N (N.primeFactors \ S) := by
    apply Nat.le_of_mul_le_mul_right _ (rest_pos N S)
    apply hh.trans
    apply (Nat.mul_le_mul_left _ (B.out_le M.sub)).trans
    exact le_of_eq (by ring)
  simpa only [w_pow2,W] using (w_le h).trans (w_times2 _)

lemma Mark.extra (M : Mark N q S) (B : Bad N q) (m : ℕ)
    (ha : ∀ p ∈ S, p ∣ out N S → m ≤ w p) (hd : x ∣ out N S) (hx : x.Prime) :
    w x ≤ W N S+4 ∨ w x + 2*m ≤ 2*W N S+6 := by
  obtain ⟨r,hr,hxr⟩ := out_exists hx hd
  have hw := W_step hr
  rcases B.split_out M.qm hr with hs|ht
  · rw [hs.unit] at hw
    have hb := (M.add hs).bound B (min m (w r)) (by
      intro p hp hd'
      rcases mem_insert.mp hp with he|he
      · rw [he];exact min_le_right _ _
      · exact (min_le_left _ _).trans (ha p he (hd'.trans (out_mono N (subset_insert _ _)))))
    have := hs.dvd_w hxr
    omega
  · have := ht.cost_w
    have := ht.dvd_w B hxr
    omega

end RadicalThreshold
