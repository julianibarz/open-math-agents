import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1
/- References:
moltobenegesserit, rank-two shift forcing and primality certificates, 2026.
https://github.com/lefttosolve2/open-math-agents/pull/106562
Mathlib, Lucas primality criterion.
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html
-/


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1
  (certify_prime forced_shift_two single_shift_sq_two distinct_shifts_sq_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prime_374857981681)

private lemma follow {n c b v p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (prev : b ∈ n.primeFactors ∧ v ∣ 1 + b ^ n.factorization b)
    (hd : p ∣ v) (hp : p.Prime) (hp5 : 5 ≤ p) (hpc : p ≠ c) :
    p ∈ n.primeFactors ∧ 1 + p ∣ 1 + p ^ n.factorization p :=
  forced_shift_two hn hpair prev.1 (hd.trans prev.2) hp hp5 hpc (dvd_refl _)

private lemma prime_107671 : Nat.Prime 107671 := by
  refine certify_prime 107671 6 [(2, 1), (3, 1), (5, 1), (37, 1), (97, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (6 : ZMod 107671) ^ 53835 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (6 : ZMod 107671) ^ 35890 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (6 : ZMod 107671) ^ 21534 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 37), ?_⟩
      change (6 : ZMod 107671) ^ 2910 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 97), ?_⟩
      change (6 : ZMod 107671) ^ 1110 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (6 : ZMod 107671) ^ 107670 = 1
    reduce_mod_char

private lemma prime_267131 : Nat.Prime 267131 := by
  refine certify_prime 267131 2 [(2, 1), (5, 1), (26713, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (2 : ZMod 267131) ^ 133565 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (2 : ZMod 267131) ^ 53426 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 26713), ?_⟩
      change (2 : ZMod 267131) ^ 10 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (2 : ZMod 267131) ^ 267130 = 1
    reduce_mod_char

private lemma prime_570461 : Nat.Prime 570461 := by
  refine certify_prime 570461 7 [(2, 2), (5, 1), (11, 1), (2593, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (7 : ZMod 570461) ^ 285230 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (7 : ZMod 570461) ^ 114092 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      change (7 : ZMod 570461) ^ 51860 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 2593), ?_⟩
      change (7 : ZMod 570461) ^ 220 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (7 : ZMod 570461) ^ 570460 = 1
    reduce_mod_char

private lemma prime_956353 : Nat.Prime 956353 := by
  refine certify_prime 956353 7 [(2, 6), (3, 1), (17, 1), (293, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (7 : ZMod 956353) ^ 478176 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (7 : ZMod 956353) ^ 318784 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 17), ?_⟩
      change (7 : ZMod 956353) ^ 56256 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 293), ?_⟩
      change (7 : ZMod 956353) ^ 3264 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (7 : ZMod 956353) ^ 956352 = 1
    reduce_mod_char

private lemma prime_10630441 : Nat.Prime 10630441 := by
  refine certify_prime 10630441 7 [(2, 3), (3, 4), (5, 1), (17, 1), (193, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (7 : ZMod 10630441) ^ 5315220 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (7 : ZMod 10630441) ^ 3543480 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (7 : ZMod 10630441) ^ 2126088 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 17), ?_⟩
      change (7 : ZMod 10630441) ^ 625320 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 193), ?_⟩
      change (7 : ZMod 10630441) ^ 55080 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (7 : ZMod 10630441) ^ 10630440 = 1
    reduce_mod_char

private lemma prime_21260881 : Nat.Prime 21260881 := by
  refine certify_prime 21260881 21 [(2, 4), (3, 4), (5, 1), (17, 1), (193, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (21 : ZMod 21260881) ^ 10630440 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (21 : ZMod 21260881) ^ 7086960 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (21 : ZMod 21260881) ^ 4252176 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 17), ?_⟩
      change (21 : ZMod 21260881) ^ 1250640 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 193), ?_⟩
      change (21 : ZMod 21260881) ^ 110160 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (21 : ZMod 21260881) ^ 21260880 = 1
    reduce_mod_char

private lemma prime_22996651 : Nat.Prime 22996651 := by
  refine certify_prime 22996651 2 [(2, 1), (3, 1), (5, 2), (19, 1), (8069, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (2 : ZMod 22996651) ^ 11498325 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (2 : ZMod 22996651) ^ 7665550 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (2 : ZMod 22996651) ^ 4599330 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 19), ?_⟩
      change (2 : ZMod 22996651) ^ 1210350 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 8069), ?_⟩
      change (2 : ZMod 22996651) ^ 2850 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (2 : ZMod 22996651) ^ 22996650 = 1
    reduce_mod_char

private lemma prime_42521761 : Nat.Prime 42521761 := by
  refine certify_prime 42521761 11 [(2, 5), (3, 4), (5, 1), (17, 1), (193, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (11 : ZMod 42521761) ^ 21260880 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (11 : ZMod 42521761) ^ 14173920 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (11 : ZMod 42521761) ^ 8504352 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 17), ?_⟩
      change (11 : ZMod 42521761) ^ 2501280 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 193), ?_⟩
      change (11 : ZMod 42521761) ^ 220320 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (11 : ZMod 42521761) ^ 42521760 = 1
    reduce_mod_char

private lemma prime_56737873 : Nat.Prime 56737873 := by
  refine certify_prime 56737873 5 [(2, 4), (3, 2), (23, 1), (37, 1), (463, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (5 : ZMod 56737873) ^ 28368936 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (5 : ZMod 56737873) ^ 18912624 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 23), ?_⟩
      change (5 : ZMod 56737873) ^ 2466864 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 37), ?_⟩
      change (5 : ZMod 56737873) ^ 1533456 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 463), ?_⟩
      change (5 : ZMod 56737873) ^ 122544 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (5 : ZMod 56737873) ^ 56737872 = 1
    reduce_mod_char

private lemma prime_1743831169 : Nat.Prime 1743831169 := by
  refine certify_prime 1743831169 7 [(2, 7), (3, 1), (17, 1), (267131, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (7 : ZMod 1743831169) ^ 871915584 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (7 : ZMod 1743831169) ^ 581277056 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 17), ?_⟩
      change (7 : ZMod 1743831169) ^ 102578304 ≠ 1
      reduce_mod_char <;> decide +kernel
    · refine ⟨prime_267131, ?_⟩
      change (7 : ZMod 1743831169) ^ 6528 ≠ 1
      reduce_mod_char <;> decide +kernel
  · change (7 : ZMod 1743831169) ^ 1743831168 = 1
    reduce_mod_char

private lemma row_34 {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (pm3 : 3 ∈ n.primeFactors) (hres : n.factorization 3 % 68 = 34) :
    False := by
  have seed : 3 ∈ n.primeFactors ∧ 1 + 3 ^ 34 ∣ 1 + 3 ^ n.factorization 3 :=
    ⟨pm3, one_add_pow_dvd_of_odd_mul hres⟩
  have h1 : c = 5 ∨ c = 1743831169 := by
    by_contra h
    have s1743831169 := follow hn hpair seed (by decide +kernel : 1743831169 ∣ 1 + 3 ^ 34)
      prime_1743831169 (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 5) (by decide) (by omega)
      (by decide) seed.1 s1743831169.1
      ((by decide +kernel : 5 ∣ 1 + 3 ^ 34).trans seed.2) ((by decide +kernel : 5 ∣ 1 + 1743831169).trans s1743831169.2)
  have h2 : c = 7 ∨ c = 8539 ∨ c = 68311 ∨ c = 956353 := by
    by_contra h
    have s956353 := follow hn hpair seed (by decide +kernel : 956353 ∣ 1 + 3 ^ 34)
      prime_956353 (by decide) (by omega)
    have s68311 := follow hn hpair s956353 (by decide +kernel : 68311 ∣ 1 + 956353)
      (by norm_num : Nat.Prime 68311) (by decide) (by omega)
    have s8539 := follow hn hpair s68311 (by decide +kernel : 8539 ∣ 1 + 68311)
      (by norm_num : Nat.Prime 8539) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 7) (by decide) (by omega)
      (by decide) s956353.1 s8539.1
      ((by decide +kernel : 7 ∣ 1 + 956353).trans s956353.2) ((by decide +kernel : 7 ∣ 1 + 8539).trans s8539.2)
  omega

private lemma row_37 {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (pm3 : 3 ∈ n.primeFactors) (hres : n.factorization 3 % 74 = 37) :
    False := by
  have seed : 3 ∈ n.primeFactors ∧ 1 + 3 ^ 37 ∣ 1 + 3 ^ n.factorization 3 :=
    ⟨pm3, one_add_pow_dvd_of_odd_mul hres⟩
  have h1 : c = 17 ∨ c = 271 ∨ c = 18427 := by
    by_contra h
    have s18427 := follow hn hpair seed (by decide +kernel : 18427 ∣ 1 + 3 ^ 37)
      (by norm_num : Nat.Prime 18427) (by decide) (by omega)
    have s271 := follow hn hpair s18427 (by decide +kernel : 271 ∣ 1 + 18427)
      (by norm_num : Nat.Prime 271) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 17) (by decide) (by omega)
      (by decide) s18427.1 s271.1
      ((by decide +kernel : 17 ∣ 1 + 18427).trans s18427.2) ((by decide +kernel : 17 ∣ 1 + 271).trans s271.2)
  have h2 : c = 11 ∨ c = 43 ∨ c = 2243 ∨ c = 53831 ∨ c = 107671 ∨ c = 56737873 := by
    by_contra h
    have s107671 := follow hn hpair seed (by decide +kernel : 107671 ∣ 1 + 3 ^ 37)
      prime_107671 (by decide) (by omega)
    have s43 := follow hn hpair s107671 (by decide +kernel : 43 ∣ 1 + 107671)
      (by norm_num : Nat.Prime 43) (by decide) (by omega)
    have s56737873 := follow hn hpair seed (by decide +kernel : 56737873 ∣ 1 + 3 ^ 37)
      prime_56737873 (by decide) (by omega)
    have s53831 := follow hn hpair s56737873 (by decide +kernel : 53831 ∣ 1 + 56737873)
      (by norm_num : Nat.Prime 53831) (by decide) (by omega)
    have s2243 := follow hn hpair s53831 (by decide +kernel : 2243 ∣ 1 + 53831)
      (by norm_num : Nat.Prime 2243) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 11) (by decide) (by omega)
      (by decide) s43.1 s2243.1
      ((by decide +kernel : 11 ∣ 1 + 43).trans s43.2) ((by decide +kernel : 11 ∣ 1 + 2243).trans s2243.2)
  omega

private lemma row_14 {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (pm3 : 3 ∈ n.primeFactors) (hres : n.factorization 3 % 28 = 14) :
    c = 5 := by
  have seed : 3 ∈ n.primeFactors ∧ 1 + 3 ^ 14 ∣ 1 + 3 ^ n.factorization 3 :=
    ⟨pm3, one_add_pow_dvd_of_odd_mul hres⟩
  have h1 : c = 5 ∨ c = 29 := by
    by_contra h
    have s29 := follow hn hpair seed (by decide +kernel : 29 ∣ 1 + 3 ^ 14)
      (by norm_num : Nat.Prime 29) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 5) (by decide) (by omega)
      (by decide) seed.1 s29.1
      ((by decide +kernel : 5 ∣ 1 + 3 ^ 14).trans seed.2) ((by decide +kernel : 5 ∣ 1 + 29).trans s29.2)
  have h2 : c = 5 ∨ c = 2749 ∨ c = 16493 := by
    by_contra h
    have s16493 := follow hn hpair seed (by decide +kernel : 16493 ∣ 1 + 3 ^ 14)
      (by norm_num : Nat.Prime 16493) (by decide) (by omega)
    have s2749 := follow hn hpair s16493 (by decide +kernel : 2749 ∣ 1 + 16493)
      (by norm_num : Nat.Prime 2749) (by decide) (by omega)
    exact single_shift_sq_two hn hpair (by norm_num : Nat.Prime 5) (by decide) (by omega)
      s2749.1 ((by decide +kernel : 5 ^ 2 ∣ 1 + 2749).trans s2749.2)
  omega

private lemma row_17 {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (pm3 : 3 ∈ n.primeFactors) (hres : n.factorization 3 % 34 = 17) :
    c = 7 := by
  have seed : 3 ∈ n.primeFactors ∧ 1 + 3 ^ 17 ∣ 1 + 3 ^ n.factorization 3 :=
    ⟨pm3, one_add_pow_dvd_of_odd_mul hres⟩
  have h1 : c = 7 ∨ c = 307 ∨ c = 1021 := by
    by_contra h
    have s307 := follow hn hpair seed (by decide +kernel : 307 ∣ 1 + 3 ^ 17)
      (by norm_num : Nat.Prime 307) (by decide) (by omega)
    have s1021 := follow hn hpair seed (by decide +kernel : 1021 ∣ 1 + 3 ^ 17)
      (by norm_num : Nat.Prime 1021) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 7) (by decide) (by omega)
      (by decide) s307.1 s1021.1
      ((by decide +kernel : 7 ∣ 1 + 307).trans s307.2) ((by decide +kernel : 7 ∣ 1 + 1021).trans s1021.2)
  have h2 : c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 307 := by
    by_contra h
    have s307 := follow hn hpair seed (by decide +kernel : 307 ∣ 1 + 3 ^ 17)
      (by norm_num : Nat.Prime 307) (by decide) (by omega)
    have s103 := follow hn hpair seed (by decide +kernel : 103 ∣ 1 + 3 ^ 17)
      (by norm_num : Nat.Prime 103) (by decide) (by omega)
    have s13 := follow hn hpair s103 (by decide +kernel : 13 ∣ 1 + 103)
      (by norm_num : Nat.Prime 13) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 7) (by decide) (by omega)
      (by decide) s307.1 s13.1
      ((by decide +kernel : 7 ∣ 1 + 307).trans s307.2) ((by decide +kernel : 7 ∣ 1 + 13).trans s13.2)
  have h3 : c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 1021 := by
    by_contra h
    have s1021 := follow hn hpair seed (by decide +kernel : 1021 ∣ 1 + 3 ^ 17)
      (by norm_num : Nat.Prime 1021) (by decide) (by omega)
    have s103 := follow hn hpair seed (by decide +kernel : 103 ∣ 1 + 3 ^ 17)
      (by norm_num : Nat.Prime 103) (by decide) (by omega)
    have s13 := follow hn hpair s103 (by decide +kernel : 13 ∣ 1 + 103)
      (by norm_num : Nat.Prime 13) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 7) (by decide) (by omega)
      (by decide) s1021.1 s13.1
      ((by decide +kernel : 7 ∣ 1 + 1021).trans s1021.2) ((by decide +kernel : 7 ∣ 1 + 13).trans s13.2)
  omega

private lemma row_20 {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (pm3 : 3 ∈ n.primeFactors) (hres : n.factorization 3 % 40 = 20) :
    c ∈ ([42521761, 21260881, 10630441] : List ℕ) := by
  have seed : 3 ∈ n.primeFactors ∧ 1 + 3 ^ 20 ∣ 1 + 3 ^ n.factorization 3 :=
    ⟨pm3, one_add_pow_dvd_of_odd_mul hres⟩
  have h1 : c = 7 ∨ c = 41 ∨ c = 139 ∨ c = 10630441 ∨ c = 21260881 ∨ c = 42521761 := by
    by_contra h
    have s41 := follow hn hpair seed (by decide +kernel : 41 ∣ 1 + 3 ^ 20)
      (by norm_num : Nat.Prime 41) (by decide) (by omega)
    have s42521761 := follow hn hpair seed (by decide +kernel : 42521761 ∣ 1 + 3 ^ 20)
      prime_42521761 (by decide) (by omega)
    have s21260881 := follow hn hpair s42521761 (by decide +kernel : 21260881 ∣ 1 + 42521761)
      prime_21260881 (by decide) (by omega)
    have s10630441 := follow hn hpair s21260881 (by decide +kernel : 10630441 ∣ 1 + 21260881)
      prime_10630441 (by decide) (by omega)
    have s139 := follow hn hpair s10630441 (by decide +kernel : 139 ∣ 1 + 10630441)
      (by norm_num : Nat.Prime 139) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 7) (by decide) (by omega)
      (by decide) s41.1 s139.1
      ((by decide +kernel : 7 ∣ 1 + 41).trans s41.2) ((by decide +kernel : 7 ∣ 1 + 139).trans s139.2)
  have h2 : c = 5 ∨ c = 239 ∨ c = 38239 ∨ c = 10630441 ∨ c = 21260881 ∨ c = 42521761 := by
    by_contra h
    have s42521761 := follow hn hpair seed (by decide +kernel : 42521761 ∣ 1 + 3 ^ 20)
      prime_42521761 (by decide) (by omega)
    have s21260881 := follow hn hpair s42521761 (by decide +kernel : 21260881 ∣ 1 + 42521761)
      prime_21260881 (by decide) (by omega)
    have s10630441 := follow hn hpair s21260881 (by decide +kernel : 10630441 ∣ 1 + 21260881)
      prime_10630441 (by decide) (by omega)
    have s38239 := follow hn hpair s10630441 (by decide +kernel : 38239 ∣ 1 + 10630441)
      (by norm_num : Nat.Prime 38239) (by decide) (by omega)
    have s239 := follow hn hpair s38239 (by decide +kernel : 239 ∣ 1 + 38239)
      (by norm_num : Nat.Prime 239) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 5) (by decide) (by omega)
      (by decide) s38239.1 s239.1
      ((by decide +kernel : 5 ∣ 1 + 38239).trans s38239.2) ((by decide +kernel : 5 ∣ 1 + 239).trans s239.2)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma row_22 {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (pm3 : 3 ∈ n.primeFactors) (hres : n.factorization 3 % 44 = 22) :
    c ∈ ([570461, 3067] : List ℕ) := by
  have seed : 3 ∈ n.primeFactors ∧ 1 + 3 ^ 22 ∣ 1 + 3 ^ n.factorization 3 :=
    ⟨pm3, one_add_pow_dvd_of_odd_mul hres⟩
  have h1 : c = 7 ∨ c = 13 ∨ c = 3067 ∨ c = 5501 ∨ c = 570461 := by
    by_contra h
    have s5501 := follow hn hpair seed (by decide +kernel : 5501 ∣ 1 + 3 ^ 22)
      (by norm_num : Nat.Prime 5501) (by decide) (by omega)
    have s570461 := follow hn hpair seed (by decide +kernel : 570461 ∣ 1 + 3 ^ 22)
      prime_570461 (by decide) (by omega)
    have s3067 := follow hn hpair s570461 (by decide +kernel : 3067 ∣ 1 + 570461)
      (by norm_num : Nat.Prime 3067) (by decide) (by omega)
    have s13 := follow hn hpair s3067 (by decide +kernel : 13 ∣ 1 + 3067)
      (by norm_num : Nat.Prime 13) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 7) (by decide) (by omega)
      (by decide) s5501.1 s13.1
      ((by decide +kernel : 7 ∣ 1 + 5501).trans s5501.2) ((by decide +kernel : 7 ∣ 1 + 13).trans s13.2)
  have h2 : c = 5 ∨ c = 59 ∨ c = 3067 ∨ c = 570461 := by
    by_contra h
    have s570461 := follow hn hpair seed (by decide +kernel : 570461 ∣ 1 + 3 ^ 22)
      prime_570461 (by decide) (by omega)
    have s3067 := follow hn hpair s570461 (by decide +kernel : 3067 ∣ 1 + 570461)
      (by norm_num : Nat.Prime 3067) (by decide) (by omega)
    have s59 := follow hn hpair s3067 (by decide +kernel : 59 ∣ 1 + 3067)
      (by norm_num : Nat.Prime 59) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 5) (by decide) (by omega)
      (by decide) seed.1 s59.1
      ((by decide +kernel : 5 ∣ 1 + 3 ^ 22).trans seed.2) ((by decide +kernel : 5 ∣ 1 + 59).trans s59.2)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma row_25 {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (pm3 : 3 ∈ n.primeFactors) (hres : n.factorization 3 % 50 = 25) :
    c = 22996651 := by
  have seed : 3 ∈ n.primeFactors ∧ 1 + 3 ^ 25 ∣ 1 + 3 ^ n.factorization 3 :=
    ⟨pm3, one_add_pow_dvd_of_odd_mul hres⟩
  have h1 : c = 5 ∨ c = 19 ∨ c = 29 ∨ c = 151 ∨ c = 22996651 := by
    by_contra h
    have s151 := follow hn hpair seed (by decide +kernel : 151 ∣ 1 + 3 ^ 25)
      (by norm_num : Nat.Prime 151) (by decide) (by omega)
    have s19 := follow hn hpair s151 (by decide +kernel : 19 ∣ 1 + 151)
      (by norm_num : Nat.Prime 19) (by decide) (by omega)
    have s22996651 := follow hn hpair seed (by decide +kernel : 22996651 ∣ 1 + 3 ^ 25)
      prime_22996651 (by decide) (by omega)
    have s29 := follow hn hpair s22996651 (by decide +kernel : 29 ∣ 1 + 22996651)
      (by norm_num : Nat.Prime 29) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 5) (by decide) (by omega)
      (by decide) s19.1 s29.1
      ((by decide +kernel : 5 ∣ 1 + 19).trans s19.2) ((by decide +kernel : 5 ∣ 1 + 29).trans s29.2)
  have h2 : c = 7 ∨ c = 223 ∨ c = 22996651 := by
    by_contra h
    have s22996651 := follow hn hpair seed (by decide +kernel : 22996651 ∣ 1 + 3 ^ 25)
      prime_22996651 (by decide) (by omega)
    have s223 := follow hn hpair s22996651 (by decide +kernel : 223 ∣ 1 + 22996651)
      (by norm_num : Nat.Prime 223) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 7) (by decide) (by omega)
      (by decide) s22996651.1 s223.1
      ((by decide +kernel : 7 ∣ 1 + 22996651).trans s22996651.2) ((by decide +kernel : 7 ∣ 1 + 223).trans s223.2)
  omega

private lemma row_35 {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (pm3 : 3 ∈ n.primeFactors) (hres : n.factorization 3 % 70 = 35) :
    c = 374857981681 := by
  have seed : 3 ∈ n.primeFactors ∧ 1 + 3 ^ 35 ∣ 1 + 3 ^ n.factorization 3 :=
    ⟨pm3, one_add_pow_dvd_of_odd_mul hres⟩
  have h1 : c = 23 ∨ c = 137 ∨ c = 547 ∨ c = 2851 ∨ c = 374857981681 := by
    by_contra h
    have s547 := follow hn hpair seed (by decide +kernel : 547 ∣ 1 + 3 ^ 35)
      (by norm_num : Nat.Prime 547) (by decide) (by omega)
    have s137 := follow hn hpair s547 (by decide +kernel : 137 ∣ 1 + 547)
      (by norm_num : Nat.Prime 137) (by decide) (by omega)
    have s374857981681 := follow hn hpair seed (by decide +kernel : 374857981681 ∣ 1 + 3 ^ 35)
      prime_374857981681 (by decide) (by omega)
    have s2851 := follow hn hpair s374857981681 (by decide +kernel : 2851 ∣ 1 + 374857981681)
      (by norm_num : Nat.Prime 2851) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 23) (by decide) (by omega)
      (by decide) s137.1 s2851.1
      ((by decide +kernel : 23 ∣ 1 + 137).trans s137.2) ((by decide +kernel : 23 ∣ 1 + 2851).trans s2851.2)
  have h2 : c = 61 ∨ c = 6709 ∨ c = 374857981681 := by
    by_contra h
    have s374857981681 := follow hn hpair seed (by decide +kernel : 374857981681 ∣ 1 + 3 ^ 35)
      prime_374857981681 (by decide) (by omega)
    have s6709 := follow hn hpair s374857981681 (by decide +kernel : 6709 ∣ 1 + 374857981681)
      (by norm_num : Nat.Prime 6709) (by decide) (by omega)
    exact distinct_shifts_sq_two hn hpair (by norm_num : Nat.Prime 61) (by decide) (by omega)
      (by decide) seed.1 s6709.1
      ((by decide +kernel : 61 ∣ 1 + 3 ^ 35).trans seed.2) ((by decide +kernel : 61 ∣ 1 + 6709).trans s6709.2)
  omega



theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro n hn c _hcp _hc5 _hcCap hpair
  obtain ⟨hp3, _, hsq⟩ := (hpair 3).mpr (Or.inl rfl)
  have pm3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp3, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans hsq, hn.2.ne'⟩
  exact ⟨row_34 hn hpair pm3, row_37 hn hpair pm3, row_14 hn hpair pm3, row_17 hn hpair pm3,
    row_20 hn hpair pm3, row_22 hn hpair pm3, row_25 hn hpair pm3, row_35 hn hpair pm3⟩
