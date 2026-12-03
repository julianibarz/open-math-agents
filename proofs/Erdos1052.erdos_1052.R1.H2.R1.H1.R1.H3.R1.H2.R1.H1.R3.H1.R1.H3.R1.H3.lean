import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1
/- References:
M. V. Subbarao and L. J. Warren, Unitary perfect numbers (1966), Lemma 1 (3.2), https://doi.org/10.4153/CMB-1966-018-4
Adam M. Carter, card_odd_primeFactors_le (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1.H3 := by
  intro n hn
  have hset : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
  rw [hset]
  exact OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
