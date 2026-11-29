import OMAStatements.S_oeis_a386257

namespace OMA.A386257Aux
open Polynomial

noncomputable def f1 : ℤ[X] := C 2 * X + C 1
noncomputable def f2 : ℤ[X] := C 21 * X ^ 2 + C 16 * X - C 22

lemma relprime {a b : ℤ} (h : Int.gcd a b = 1) : IsRelPrime a b :=
  (Int.isCoprime_iff_gcd_eq_one.mpr h).isRelPrime

lemma f1_irr : Irreducible f1 := by
  apply irreducible_of_degree_eq_one_of_isRelPrime_coeff
  · unfold f1; compute_degree!
  · unfold f1
    simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, coeff_X_one, coeff_C_succ]
    norm_num
    exact relprime (by norm_num)

lemma prim_of {p : ℤ[X]} (i j : ℕ) (h : Int.gcd (p.coeff i) (p.coeff j) = 1) : p.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 : r ∣ (Int.gcd (p.coeff i) (p.coeff j) : ℤ) := Int.dvd_coe_gcd (hr i) (hr j)
  rw [h] at h1
  exact isUnit_of_dvd_one (by exact_mod_cast h1)

lemma not_sq_2104 (y : ℚ) : y ^ 2 ≠ 2104 := by
  intro hy
  have hden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hq : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 = 2104 := by
    rwa [Rat.num_div_den]
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hq
  have hz : y.num ^ 2 = 2104 * (y.den : ℤ) ^ 2 := by
    exact_mod_cast hq
  have hn : y.num.natAbs ^ 2 = 2104 * y.den ^ 2 := by
    have h1 := congr_arg Int.natAbs hz
    simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at h1
    simpa using h1
  have hcop : Nat.Coprime (y.den ^ 2) (y.num.natAbs ^ 2) := (y.reduced.symm).pow 2 2
  have hdvd : y.den ^ 2 ∣ 1 := by
    have h2 : y.den ^ 2 ∣ y.num.natAbs ^ 2 := ⟨2104, by linarith⟩
    exact hcop.dvd_of_dvd_mul_right (by simpa using h2)
  have hden1 : y.den = 1 := by
    have : y.den ^ 2 = 1 := Nat.dvd_one.mp hdvd
    nlinarith
  rw [hden1, one_pow, mul_one, sq] at hn
  rcases le_or_gt y.num.natAbs 45 with h | h
  · have := Nat.mul_le_mul h h
    omega
  · have h' : 46 ≤ y.num.natAbs := h
    have := Nat.mul_le_mul h' h'
    omega

lemma f2_irr : Irreducible f2 := by
  have hp : f2.IsPrimitive := prim_of 1 2 (by unfold f2; simp [coeff_X]; norm_num)
  rw [hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (f2.map (algebraMap ℤ ℚ)).natDegree = 2 := by
      unfold f2
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        map_C, map_X]
      compute_degree!
    rw [h]; decide
  · intro x hx
    unfold f2 at hx
    simp only [IsRoot, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, map_C, map_X, eval_sub, eval_add, eval_mul, eval_pow, eval_C,
      eval_X] at hx
    norm_num at hx
    exact not_sq_2104 (42 * x + 16) (by linarith)

lemma lc1 : 0 < f1.leadingCoeff := by
  unfold f1
  rw [leadingCoeff, show (C 2 * X + C 1 : ℤ[X]).natDegree = 1 by compute_degree!]
  simp [coeff_one]

lemma lc2 : 0 < f2.leadingCoeff := by
  unfold f2
  rw [leadingCoeff, show (C 21 * X ^ 2 + C 16 * X - C 22 : ℤ[X]).natDegree = 2 by
    compute_degree!]
  simp [coeff_X]

noncomputable def F : Fin 2 → ℤ[X] := ![f1, f2]

lemma evalF (m : ℤ) : ∏ i, (F i).eval m = (2 * m + 1) * (21 * m ^ 2 + 16 * m - 22) := by
  simp [F, Fin.prod_univ_two, f1, f2]

lemma local_ok : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (F i).eval m := by
  intro p hp
  by_cases h0 : (p : ℤ) ∣ ∏ i, (F i).eval 0
  · refine ⟨1, fun h1 => ?_⟩
    rw [evalF] at h0 h1
    norm_num at h0 h1
    have hgcd := Int.dvd_coe_gcd h0 h1
    norm_num at hgcd
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast hgcd))
  · exact ⟨0, h0⟩

lemma sumSqPrimeFactors_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    OMA.S_oeis_a386257.sumSqPrimeFactors (a * b) =
      OMA.S_oeis_a386257.sumSqPrimeFactors a + OMA.S_oeis_a386257.sumSqPrimeFactors b := by
  unfold OMA.S_oeis_a386257.sumSqPrimeFactors
  change (a * b).factorization.sum (fun p e => e * p ^ 2) =
    a.factorization.sum (fun p e => e * p ^ 2) + b.factorization.sum (fun p e => e * p ^ 2)
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma sumSqPrimeFactors_prime {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a386257.sumSqPrimeFactors p = p ^ 2 := by
  unfold OMA.S_oeis_a386257.sumSqPrimeFactors
  rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self, one_mul]

end OMA.A386257Aux

open OMA.S_oeis_a386257 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386257.main := by
  refine ⟨?_, ?_⟩
  · intro H
    have hI := H 2 OMA.A386257Aux.F (by
      intro i
      fin_cases i
      · exact ⟨OMA.A386257Aux.f1_irr, OMA.A386257Aux.lc1⟩
      · exact ⟨OMA.A386257Aux.f2_irr, OMA.A386257Aux.lc2⟩) OMA.A386257Aux.local_ok
    let g : ℕ → ℕ × ℕ := fun m => (2 * m + 1, (21 * (m : ℤ) ^ 2 + 16 * m - 22).natAbs)
    have hinj : Function.Injective g := by
      intro a b hab
      have h1 : 2 * a + 1 = 2 * b + 1 := congr_arg Prod.fst hab
      omega
    refine (hI.image hinj.injOn).mono ?_
    rintro _ ⟨m, hm, rfl⟩
    have h0 := hm 0
    have h1 := hm 1
    simp only [OMA.A386257Aux.F, Matrix.cons_val_zero, Matrix.cons_val_one,
      OMA.A386257Aux.f1, OMA.A386257Aux.f2, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at h0 h1
    refine ⟨?_, h1.2, ?_⟩
    · convert h0.2 using 1
      dsimp only [g]
      zify
      rw [abs_of_nonneg (by positivity)]
    · have hq : ((21 * (m : ℤ) ^ 2 + 16 * m - 22).natAbs : ℤ) =
          21 * (m : ℤ) ^ 2 + 16 * m - 22 := Int.natAbs_of_nonneg (le_of_lt h1.1)
      dsimp only [g]
      rw [hq]
      push_cast
      ring
  · intro p q hp hq heq
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · norm_num at heq
        omega
      · exact hodd
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have hsum : sumSqPrimeFactors (5 * (2 * k + 1) * q) = 25 + (2 * k + 1) ^ 2 + q ^ 2 := by
      rw [OMA.A386257Aux.sumSqPrimeFactors_mul (Nat.mul_ne_zero (by norm_num) hp.ne_zero) hq.ne_zero,
        OMA.A386257Aux.sumSqPrimeFactors_mul (by norm_num) hp.ne_zero,
        OMA.A386257Aux.sumSqPrimeFactors_prime (by norm_num),
        OMA.A386257Aux.sumSqPrimeFactors_prime hp,
        OMA.A386257Aux.sumSqPrimeFactors_prime hq]
      norm_num
    refine ⟨?_, q + 5 * k + 2, ?_⟩
    · have h1 : 1 ≤ 2 * k + 1 := by omega
      have h2 : 1 ≤ q := hq.one_lt.le
      nlinarith
    · rw [hsum]
      zify at *
      linarith
