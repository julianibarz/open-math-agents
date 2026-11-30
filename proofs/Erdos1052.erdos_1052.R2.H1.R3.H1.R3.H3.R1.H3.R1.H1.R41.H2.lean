import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41
/- References:
S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part, 1989, https://www.fq.math.ca/Scanned/27-5/graham.pdf
Left to Solve contributors, unitary divisor product identity, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean
Left to Solve contributors, reduction H2 and its prime divisor argument, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1.H3.R1.H1.R41.lean
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hdiv : p + 1 ∣ 2 * n := by
    rw [← hsum]
    simpa only [hfac, pow_one, add_comm 1 p] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have htwo : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hpprime.odd_of_ne_two hp2
    exact ⟨k + 1, by omega⟩
  have hsupport : (p + 1).primeFactors = {2} := by
    apply Finset.Subset.antisymm
    · intro r hr
      obtain ⟨hrprime, hrdiv, _⟩ := Nat.mem_primeFactors.mp hr
      apply Finset.mem_singleton.mpr
      by_contra hr2
      have hrn : r ∣ n :=
        ((Nat.coprime_primes hrprime Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left
          (hrdiv.trans hdiv)
      have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hrprime, hrn, hnpos.ne'⟩) hr2
      obtain ⟨k, hk⟩ := hrdiv
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
      have hk1 : k ≠ 1 := by
        rintro rfl
        simp only [mul_one] at hk
        exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hrprime).mp (hk ▸ htwo)).symm
      have hle := Nat.mul_le_mul_left r (show 2 ≤ k by omega)
      have hrge := hrprime.two_le
      omega
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, Nat.succ_ne_zero p⟩
  refine ⟨(p + 1).factorization 2, ?_⟩
  calc
    p + 1 = ∏ r ∈ (p + 1).primeFactors, r ^ (p + 1).factorization r := by
      exact (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self
        (Nat.succ_ne_zero p)).symm
    _ = 2 ^ (p + 1).factorization 2 := by rw [hsupport, Finset.prod_singleton]
