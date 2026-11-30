import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1
/- References:
M. V. Subbarao and L. J. Warren, Unitary perfect numbers, 1966, https://doi.org/10.4153/CMB-1966-018-4
Left to Solve contributors, prod_eq_two_mul, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean
Left to Solve contributors, sibling proof of odd-part divisibility and prime closure, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R1.H3.R1.H2.lean
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1.H2 := by
  intro n hn _ _ _ _ ha _ _ hbalance _ _ _ _
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have htwo_pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
  have htwo_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo_pow.trans hpow, hpos.ne'⟩
  refine ⟨?_, ?_, ?_⟩
  · have hseed : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
      rw [← hfac2, ← hprod]
      exact Finset.dvd_prod_of_mem _ htwo_mem
    have hsplit : 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) = 2 * n := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow]
    have hodd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
      intro hd
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left htwo_pow).mp hd)
    have hcop : Nat.Coprime (1 + 2 ^ padicValNat 2 n) (2 ^ (padicValNat 2 n + 1)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right _
    rw [← hsplit] at hseed
    exact hcop.dvd_of_dvd_mul_left hseed
  · simpa only [Nat.factorization_def _ Nat.prime_two] using hbalance
  · intro q hq r hr hr2 hrdvd
    have hterm : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_of_mem_erase hq)
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp (hrdvd.trans hterm) with h | h
      · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).elim
      · exact h
    refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩⟩, ?_⟩
    intro heq
    subst q
    have hfacq : 1 ≤ n.factorization r := (hr.dvd_iff_one_le_factorization hpos.ne').mp hrn
    have hpowq : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
    exact hr.not_dvd_one ((Nat.dvd_add_left hpowq).mp hrdvd)
