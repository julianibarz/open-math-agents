import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R3

/- References:
adammcarter, balance and forced-prime lemmas, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
adammcarter, odd-multiple divisibility lemma, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.lean
Open Math Agents contributors, exponent-13 sieve cases, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean
-/

/-! The four exponent classes are excluded by the unitary divisor product identity. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)

private lemma seed_dvd {a k p : ℕ} (ha : a % (16 * k) = 8 * k)
    (hp : p ∣ 2 ^ (8 * k) + 1) : p ∣ 2 ^ a + 1 := by
  apply hp.trans
  apply two_pow_add_one_dvd_of_odd_mul
  simpa only [← Nat.mul_assoc] using ha

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R3.H1 := by
  refine ⟨0, ?_⟩
  rintro n hn hRepeated ⟨k, hk, ha⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hSimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hPos := hPrime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hNotTwo : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hRepeated p).mp ⟨hPrime, hp2, (hPrime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hThree : 3 ∈ n.primeFactors := by
    have hSquare := ((hRepeated 3).mpr rfl).2.2
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by norm_num : 3 ∣ 3 ^ 2).trans hSquare, hn0⟩
  obtain ⟨hPrimes, balance⟩ := kernel_balance_one hn hThree (by norm_num) hSimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hKernel : ∀ p : ℕ, p.Prime → p ∣ 3 ^ n.factorization 3 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) :=
    fun h hp => h (Finset.mem_singleton.mp hp)
  obtain ⟨next, seed, unique, _, _, square, _, _⟩ := facts hPrimes hKernel balance
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  exfalso
  rcases hk with rfl | rfl | rfl | rfl
  · have hSeed := seed 99233 (by norm_num) (by norm_num) (outside (by norm_num))
      (seed_dvd ha (by
        change 99233 ∣ (2 : ℕ) ^ 3544 + 1
        rw [show (2 : ℕ) ^ 3544 = (2 ^ 200) ^ 17 * 2 ^ 144 by rw [← pow_mul, ← pow_add]]
        norm_num))
    have h149 := next 149 (by norm_num) (by norm_num) (outside (by norm_num)) 99233 hSeed
      (by norm_num)
    exact square 5 (by norm_num) (by norm_num) (outside (by norm_num)) 149 h149 (by norm_num)
  · have hSeed := seed 129313 (by norm_num) (by norm_num) (outside (by norm_num))
      (seed_dvd ha (by
        change 129313 ∣ (2 : ℕ) ^ 3592 + 1
        rw [show (2 : ℕ) ^ 3592 = (2 ^ 200) ^ 17 * 2 ^ 192 by rw [← pow_mul, ← pow_add]]
        norm_num))
    have h41 := next 41 (by norm_num) (by norm_num) (outside (by norm_num)) 129313 hSeed
      (by norm_num)
    have h83 := next 83 (by norm_num) (by norm_num) (outside (by norm_num)) 129313 hSeed
      (by norm_num)
    exact (by norm_num : 41 ≠ 83)
      (unique 7 (by norm_num) (by norm_num) (outside (by norm_num)) 41 h41 83 h83
        (by norm_num) (by norm_num))
  · have hSeed := seed 118529 (by norm_num) (by norm_num) (outside (by norm_num))
      (seed_dvd ha (by
        change 118529 ∣ (2 : ℕ) ^ 3704 + 1
        rw [show (2 : ℕ) ^ 3704 = (2 ^ 200) ^ 18 * 2 ^ 104 by rw [← pow_mul, ← pow_add]]
        norm_num))
    have h439 := next 439 (by norm_num) (by norm_num) (outside (by norm_num)) 118529 hSeed
      (by norm_num)
    exact (by norm_num : 118529 ≠ 439)
      (unique 5 (by norm_num) (by norm_num) (outside (by norm_num)) 118529 hSeed 439 h439
        (by norm_num) (by norm_num))
  · have hSeed := seed 15329 (by norm_num) (by norm_num) (outside (by norm_num))
      (seed_dvd ha (by
        change 15329 ∣ (2 : ℕ) ^ 3832 + 1
        rw [show (2 : ℕ) ^ 3832 = (2 ^ 200) ^ 19 * 2 ^ 32 by rw [← pow_mul, ← pow_add]]
        norm_num))
    have h73 := next 73 (by norm_num) (by norm_num) (outside (by norm_num)) 15329 hSeed
      (by norm_num)
    have h37 := next 37 (by norm_num) (by norm_num) (outside (by norm_num)) 73 h73
      (by norm_num)
    have h19 := next 19 (by norm_num) (by norm_num) (outside (by norm_num)) 37 h37
      (by norm_num)
    exact (by norm_num : 15329 ≠ 19)
      (unique 5 (by norm_num) (by norm_num) (outside (by norm_num)) 15329 hSeed 19 h19
        (by norm_num) (by norm_num))
