import OMAStatements.S_arxiv_1908_10910

-- Problem: arxiv-1908.10910 (statement written in this run, statements/arxiv-1908.10910.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_1908_10910

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10910.main := by
  intro p q s hp hq hlo hhi
  have hrad : 0 < 1 - s ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + s by linarith)]
  have hsqrt : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hrad).ne'
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * s)) s := by
    simpa using ((hasDerivAt_id s).pow 2).const_sub (1 : ℝ)
  have hd : deriv (sprayQ p q) s = -p * s / Real.sqrt (1 - s ^ 2) + q := by
    have h : HasDerivAt (sprayQ p q)
        (p * (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) + q * 1) s :=
      ((hinner.sqrt hrad.ne').const_mul p).add
        ((hasDerivAt_id s).const_mul q)
    rw [h.deriv]
    field_simp [hsqrt]
  have hsq := Real.sq_sqrt hrad.le
  unfold sprayTheta
  rw [hd]
  unfold sprayQ
  generalize Real.sqrt (1 - s ^ 2) = r at hsqrt hsq ⊢
  have hscaled : (-p * s / r + q) * r = -p * s + q * r := by
    rw [add_mul, div_mul_cancel₀ _ hsqrt]
  have hnum : p * r + q * s - s * (-p * s / r + q) = p / r := by
    apply (eq_div_iff hsqrt).2
    rw [sub_mul, mul_assoc s, hscaled]
    linear_combination p * hsq
  have hden : 1 + s * (p * r + q * s) + (1 - s ^ 2) * (-p * s / r + q) = 1 + q := by
    rw [← hsq, pow_two, mul_assoc, mul_comm r (-p * s / r + q), hscaled]
    linear_combination q * hsq
  rw [hnum, hden]
  constructor
  · field_simp [hsqrt, hq]
  · field_simp [hp, hsqrt]
