import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2
/- References:
none beyond Mathlib
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H4 := by
  refine ⟨4, 1, 1, le_rfl, le_rfl, zero_lt_one, ?_⟩
  intro N S hN _ _ hSpos hSsq _ _ hthreshold
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  have hNone : (1 : ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N by omega)
  have hspos : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  have hsq : (S.card : ℝ) ^ 2 < N := by exact_mod_cast hSsq
  let x : ℝ := 4 * (N : ℝ) / (S.card : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  change Real.exp (4 * Real.log x ^ (1 : ℝ)) ≤ (N : ℝ) at hthreshold
  have hexp : Real.exp (4 * Real.log x) = x ^ 4 := by
    simpa [Real.exp_log hx] using (Real.exp_nat_mul (Real.log x) 4)
  rw [Real.rpow_one, hexp] at hthreshold
  have hxsq : (N : ℝ) < x ^ 2 := by
    dsimp [x]
    rw [div_pow, lt_div_iff₀ (pow_pos hspos 2)]
    nlinarith [mul_lt_mul_of_pos_left hsq hNpos]
  have hxone : 1 ≤ x ^ 2 := hNone.trans hxsq.le
  have hpow : x ^ 2 ≤ x ^ 4 := by
    calc
      x ^ 2 = x ^ 2 * 1 := (mul_one _).symm
      _ ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hxone (sq_nonneg x)
      _ = x ^ 4 := by ring
  exact False.elim ((not_lt_of_ge hthreshold) (hxsq.trans_le hpow))
