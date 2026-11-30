import OMAStatements.S_arxiv_2603_29048

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_29048.main := by
  intro y C b ε hC hb hε hy hrec hinit
  let K := C ^ (-(1 / ε)) * b ^ (-(1 / ε ^ (2 : ℕ)))
  let q := b ^ (-(1 / ε))
  have hb₀ : 0 < b := by linarith
  have hq : 0 < q := Real.rpow_pos_of_pos hb₀ _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb
    (neg_neg_of_pos (one_div_pos.mpr hε))
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hb₀ _)
  have hq_exp : q ^ ε = b⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_mul hb₀.le, show -(1 / ε) * ε = -1 by field_simp,
      Real.rpow_neg_one]
  have hK_exp : C * K ^ ε = q := by
    dsimp [K, q]
    rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hb₀.le _),
      ← Real.rpow_mul hC.le, ← Real.rpow_mul hb₀.le,
      show -(1 / ε) * ε = -1 by field_simp,
      show -(1 / ε ^ (2 : ℕ)) * ε = -(1 / ε) by field_simp,
      Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  have hbound : ∀ n : ℕ, y n ≤ K * q ^ n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, mul_one] using hinit
    | succ n ih =>
        calc
          y (n + 1) ≤ C * b ^ n * y n ^ (1 + ε) := hrec n
          _ ≤ C * b ^ n * (K * q ^ n) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy n) ih (by positivity))
              (by positivity)
          _ = (C * K ^ ε) * (b ^ n * (b⁻¹) ^ n) * (K * q ^ n) := by
            rw [Real.rpow_add (mul_pos hK (pow_pos hq _)), Real.rpow_one,
              Real.mul_rpow hK.le (pow_nonneg hq.le _), ← Real.rpow_natCast q n,
              ← Real.rpow_mul hq.le, mul_comm (n : ℝ) ε, Real.rpow_mul hq.le,
              hq_exp, Real.rpow_natCast, Real.rpow_natCast]
            ring
          _ = K * q ^ (n + 1) := by
            rw [hK_exp, ← mul_pow, mul_inv_cancel₀ hb₀.ne', one_pow, mul_one, pow_succ]
            ring
  constructor
  · intro n
    change y n ≤ K * b ^ (-(n : ℝ) / ε)
    have hpow : q ^ n = b ^ (-(n : ℝ) / ε) := by
      rw [← Real.rpow_natCast]
      dsimp [q]
      rw [← Real.rpow_mul hb₀.le]
      congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    simpa only [hpow] using hbound n
  · apply squeeze_zero hy hbound
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).const_mul K
