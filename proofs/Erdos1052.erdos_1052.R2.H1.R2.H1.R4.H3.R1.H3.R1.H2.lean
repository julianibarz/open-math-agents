import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R1
/- References:
Maciejewski, arXiv:2605.20475v2, section 1.1 (2026), https://arxiv.org/abs/2605.20475v2
Open Math Agents, Erdos1052 R48.H2.R1.H1 (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R48.H2.R1.H1.lean
-/

open Finset OMA.R_Erdos1052_erdos_1052_R2

private theorem odd_component_contributes {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hp2, hp⟩ := mem_erase.mp hp
  have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have heven : Even (1 + p ^ n.factorization p) :=
    Odd.add_odd odd_one hodd.pow
  have hmem : 2 ∈ (1 + p ^ n.factorization p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, by positivity⟩
  have hsupport : 2 ∈ (1 + p ^ n.factorization p).factorization.support := by
    rwa [Nat.support_factorization]
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hsupport)

private theorem budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
  have h := congrArg (fun m : ℕ => m.factorization 2) ((sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at h
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1] at h
  by_cases hmem : 2 ∈ n.primeFactors
  · have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpos : n.factorization 2 ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        rwa [Nat.support_factorization]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hk, pow_succ]
      omega
    have he := Finset.sum_erase_add _ (fun p => (1 + p ^ n.factorization p).factorization 2) hmem
    rw [hzero, add_zero, h] at he
    exact he
  · rwa [Finset.erase_eq_of_notMem hmem]

private theorem support_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ n.factorization 2 + 2 := by
  have hodd : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    calc
      (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun _ hp => odd_component_contributes hp
      _ = n.factorization 2 + 1 := budget hn
  by_cases hmem : 2 ∈ n.primeFactors
  · rw [← Finset.card_erase_add_one hmem]
    omega
  · rw [Finset.erase_eq_of_notMem hmem] at hodd
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R1.H2 := by
  intro n hn
  exact support_bound hn
