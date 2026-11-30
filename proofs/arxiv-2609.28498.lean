import OMAStatements.S_arxiv_2609_28498

-- Problem: arxiv-2609.28498 (statement written in this run, statements/arxiv-2609.28498.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_2609_28498

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  let p : Coord := ![r, s, ρ, a]
  let pr (i : Fin 4) : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hx' : HasDerivAt x t (pr 1 p) := by simpa [pr, p] using hx
  have hy' : HasDerivAt y u (pr 3 p) := by simpa [pr, p] using hy
  let D := (pr 0 p • (ContinuousLinearMap.toSpanSingleton ℝ t).comp (pr 1) +
      (pr 0).smulRight (x (pr 1 p))) -
    (pr 2 p • (ContinuousLinearMap.toSpanSingleton ℝ u).comp (pr 3) +
      (pr 2).smulRight (y (pr 3 p)))
  have h : HasFDerivAt (fun q : Coord => q 0 • x (q 1) - q 2 • y (q 3)) D p :=
    ((pr 0).hasFDerivAt.smul (hx'.hasFDerivAt.comp p (pr 1).hasFDerivAt)).sub
      ((pr 2).hasFDerivAt.smul (hy'.hasFDerivAt.comp p (pr 3).hasFDerivAt))
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![x s, t, y a, u]
  let d : Fin 4 → ℝ := ![1, r, -1, -ρ]
  change jacobian _ p = r * ρ * |M.det|
  unfold jacobian
  rw [h.fderiv]
  have hmatrix : D.toLinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) =
      M.transpose * Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mul_diagonal]
    simp only [D, pr, Pi.basisFun_repr, Pi.basisFun_apply, ContinuousLinearMap.coe_coe,
      sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.transpose_apply]
    fin_cases j <;> simp [p, M, d, mul_comm]
  rw [hmatrix, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_four]
  change |M.det * (1 * r * -1 * -ρ)| = _
  rw [show (1 : ℝ) * r * -1 * -ρ = r * ρ by ring, abs_mul,
    abs_of_pos (mul_pos hr hρ), mul_comm]
