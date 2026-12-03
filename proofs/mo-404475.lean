import OMAStatements.S_mo_404475

/- References:
- MathOverflow 404475, Growth rate of quadratic exponential sums with monomial coefficients, https://mathoverflow.net/questions/404475 (source of the sum only).
-/

-- Problem: growth rate of quadratic exponential sums with monomial coefficients
-- Upstream: formal-conjectures statements/mo-404475.lean:0 (declaration OMA.S_mo_404475.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  have hs : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hs, Finset.sum_insert (by simp), Finset.sum_singleton]
  push_cast
  have h₁ : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) ^ 2 / (2 * 2)) =
      (↑(Real.pi / 2) : ℂ) * Complex.I := by push_cast; ring
  have h₂ : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (2 * 2)) =
      (2 * (Real.pi : ℂ)) * Complex.I := by ring
  rw [h₁, h₂]
  rw [Complex.exp_mul_I]
  simp [Complex.exp_two_pi_mul_I]
