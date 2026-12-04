import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
/- References:
Squarefree prime product argument adapted from proofs/OeisA195441.conjecture.R3.H1.lean.
-/

private lemma lt_of_shift_dvd {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (h : p ∣ 1 + r) : p < r := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1 + r) h
  have hne : p ≠ r := by
    rintro rfl
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub h (dvd_refl p)
    exact hp.ne_one (Nat.dvd_one.mp h1)
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
  obtain ⟨b, hb⟩ := hr.odd_of_ne_two hr2
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro d c A T hd hd2 hdT hc hT hdiv he
  obtain ⟨u, hprod⟩ := hdiv
  have hsq : Squarefree (c * u) := by
    rw [← hprod]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hT p hp).1 (hT q hq).1).mpr hpq)
    · exact fun p hp => (hT p hp).1.squarefree
  have hcu := Nat.coprime_of_squarefree_mul hsq
  have hu := hsq.squarefree_of_dvd (dvd_mul_left u c)
  have hsplit : c.primeFactors ∪ u.primeFactors = T := by
    rw [← hcu.primeFactors_mul, ← hprod]
    exact Nat.primeFactors_prod fun p hp => (hT p hp).1
  have huT : u.primeFactors ⊆ T := fun p hp =>
    hsplit ▸ Finset.mem_union_right _ hp
  have hdu : d.Coprime u := by
    apply hd.coprime_iff_not_dvd.mpr
    intro h
    exact hdT (huT (Nat.mem_primeFactors.mpr ⟨hd, h, hu.ne_zero⟩))
  have heq : (1 + d) * (∏ p ∈ T, (1 + p)) = A * u := by
    apply Nat.mul_left_cancel hc
    calc
      _ = c * (1 + d) * (∏ p ∈ T, (1 + p)) := by ac_rfl
      _ = _ := he
      _ = _ := by rw [hprod]; ac_rfl
  refine ⟨u, hu, Nat.coprime_mul_iff_right.mpr ⟨hdu.symm, hcu.symm⟩, ?_, hprod.symm, ?_⟩
  · intro p hp
    let M := u.primeFactors.max' ⟨p, hp⟩
    have hM : M ∈ u.primeFactors := Finset.max'_mem _ _
    have hpM : p ≤ M := Finset.le_max' _ _ hp
    have hMT := hT M (huT hM)
    have hMdvd : M ∣ (1 + d) * (∏ t ∈ T, (1 + t)) := by
      rw [heq]
      exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hM).2.1 _
    rw [Nat.primeFactors_mul hd.ne_zero hc.ne', hd.primeFactors]
    rcases hMT.1.dvd_mul.mp hMdvd with h | h
    · exact ⟨d, Finset.mem_union_left _ (Finset.mem_singleton_self _),
        hpM.trans_lt (lt_of_shift_dvd hMT.1 hMT.2 hd hd2 h)⟩
    · obtain ⟨t, ht, hMt⟩ := (hMT.1.prime.dvd_finsetProd_iff _).mp h
      have hlt := lt_of_shift_dvd hMT.1 hMT.2 (hT t ht).1 (hT t ht).2 hMt
      rw [← hsplit, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exact ⟨t, Finset.mem_union_right _ ht, hpM.trans_lt hlt⟩
      · exact (hlt.not_ge (Finset.le_max' _ _ ht)).elim
  · rw [← hsplit, Finset.prod_union hcu.disjoint_primeFactors] at heq
    simpa only [Nat.mul_assoc] using heq
