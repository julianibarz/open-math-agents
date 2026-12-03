import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
/- References:
Open Math Agents, Erdős 1052 reduction R2 (2026), unitary divisor product formula.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean
-/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn h
  obtain ⟨hodd, hthree⟩ := h
  exfalso
  apply hthree
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    obtain ⟨k, hk⟩ := hodd
    omega
  have hseed : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    simpa only [one_pow, Nat.add_comm 1 (2 ^ _)] using hodd.nat_add_dvd_pow_add_pow 2 1
  have hd : 3 ∣ 2 * n := by
    rw [← hprod]
    exact dvd_trans hseed (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) htwo)
  exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)
