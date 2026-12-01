import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2
/- References:
Open Math Agents, odd_component_data and small_two_exponent (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean
-/

open OMA.R_Erdos1052_erdos_1052_R2 (odd_component_data small_two_exponent)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro n hn
  let a := n.factorization 2
  have ha : a ≠ 0 := by
    intro hz
    have hsmall : n.factorization 2 < 5 := by change a < 5; omega
    have hd : 2 ∣ n := by
      rcases small_two_exponent hn hsmall with h | h | h <;> rw [h] <;> decide
    exact (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' hd).ne' hz
  obtain ⟨Q, _, _, hself, hprod⟩ := odd_component_data hn
  change n = 2 ^ a * _ at hself
  change (if a = 0 then 1 else 1 + 2 ^ a) * _ = 2 * n at hprod
  rw [if_neg ha] at hprod
  have heven : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
  have hodd : ¬ 2 ∣ 1 + 2 ^ a := by omega
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
  have hd : 1 + 2 ^ a ∣ 2 * n := ⟨_, hprod.symm⟩
  have hdn := hc.dvd_of_dvd_mul_left hd
  constructor
  · rw [hself] at hdn
    change 1 + 2 ^ a ∣ n / 2 ^ a
    rw [hself, Nat.mul_div_cancel_left _ (by positivity)]
    exact (hc.pow_right a).dvd_of_dvd_mul_left hdn
  · intro r hr hrdiv
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hodd hrdiv,
      Nat.mem_primeFactors.mpr ⟨hr, hrdiv.trans hdn, hn.2.ne'⟩⟩
