import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

/- References:
None beyond Mathlib.
-/

private lemma mersenne_prime_not_dvd_pow_add_one {q a : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hlist : ((q + 1).primeFactorsList.filter fun p => p != 2).length = 0) :
    ¬ q ∣ 2 ^ a + 1 := by
  intro hdvd
  let l := (q + 1).primeFactorsList
  have hempty : l.filter (fun p => p != 2) = [] := by
    simpa [l] using hlist
  have hall : ∀ p ∈ l, p = 2 := by
    intro p hp
    by_contra hne
    exact List.filter_eq_nil_iff.mp hempty p hp (by simp [hne])
  have hpower : q + 1 = 2 ^ l.length :=
    (Nat.prod_primeFactorsList (by omega : q + 1 ≠ 0)).symm.trans
      (List.prod_eq_pow_card l 2 hall)
  have hlength1 : l.length ≠ 1 := by
    intro h
    rw [h, pow_one] at hpower
    exact hq.ne_one (by omega)
  have hmersenne : Nat.Prime (2 ^ l.length - 1) := by
    rwa [← hpower, Nat.add_sub_cancel]
  have hprime := (Nat.prime_of_pow_sub_one_prime hlength1 hmersenne).2
  have hlength2 : l.length ≠ 2 := by
    intro h
    rw [h] at hpower
    exact hq3 (by omega)
  have hodd := hprime.odd_of_ne_two hlength2
  have hone : (2 : ZMod q) ^ l.length = 1 := by
    simpa using (congrArg (fun n : ℕ => (n : ZMod q)) hpower).symm
  have hzero : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hdvd
  have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hzero
  have hsign : (1 : ZMod q) = -1 := calc
    1 = ((2 : ZMod q) ^ l.length) ^ a := by rw [hone, one_pow]
    _ = ((2 : ZMod q) ^ a) ^ l.length := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = -1 := by rw [hneg, hodd.neg_pow, one_pow]
  have htwo : (2 : ZMod q) = 0 := by linear_combination hsign
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using htwo)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro k
  refine ⟨0, ?_⟩
  intro m Q _ _ hprimes _
  change ((Q.filter fun q => ((q + 1).primeFactorsList.filter fun p =>
    p != 2).length = 0).filter fun q => q ∣ 2 ^ (2 ^ k * m) + 1).card ≤ 0
  apply le_of_eq
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hq, hdiv⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqQ, hlist⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqPrime, hExcluded⟩ := hprimes q hqQ
  exact mersenne_prime_not_dvd_pow_add_one hqPrime
    (fun h => hExcluded (by simp [h])) (fun h => hExcluded (by simp [h])) hlist hdiv
