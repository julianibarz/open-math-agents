import OMAStatements.S_mo_361022

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361022.main) := by
  intro h
  let P : Polynomial ℂ := monomial 2 25 + monomial 1 (-18) + monomial 0 9
  have hcoeff : P.coeff 2 = 25 := by
    norm_num [P, coeff_monomial]
  have hnonzero : P ≠ 0 := by
    intro he
    rw [he] at hcoeff
    norm_num at hcoeff
  have hdegree : P.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (natDegree_monomial_le _)
          ((natDegree_monomial_le _).trans (by decide)))
        ((natDegree_monomial_le _).trans (by decide))
    · rw [hcoeff]
      norm_num
  have hroots : ∀ w : ℂ, P.IsRoot w → ‖w‖ = (3 / 5 : ℝ) := by
    intro w hw
    change P.eval w = 0 at hw
    have hquad : 25 * w ^ 2 - 18 * w + 9 = 0 := by
      simpa [P, eval_monomial, sub_eq_add_neg] using hw
    have hfactor : (25 * w - 9 - 12 * Complex.I) * (25 * w - 9 + 12 * Complex.I) = 0 := by
      linear_combination 25 * hquad - 144 * Complex.I_sq
    have hscaled : ‖(25 : ℂ) * w‖ = 15 := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
      rw [Complex.sq_norm]
      rcases mul_eq_zero.mp hfactor with hpos | hneg
      · have he : 25 * w = 9 + 12 * Complex.I := by linear_combination hpos
        rw [he]
        norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
      · have he : 25 * w = 9 - 12 * Complex.I := by linear_combination hneg
        rw [he]
        norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im]
    rw [norm_mul, show ‖(25 : ℂ)‖ = 25 from Complex.norm_natCast 25] at hscaled
    linarith
  have hp : P.derivative.eval 1 = 32 := by
    norm_num [P, derivative_monomial, eval_monomial]
  have hq : (OMA.S_mo_361022.conjRecip P).derivative.eval 1 = 0 := by
    rw [OMA.S_mo_361022.conjRecip, hdegree]
    have hconstant : P.coeff 0 = 9 := by norm_num [P, coeff_monomial]
    have hlinear : P.coeff 1 = -18 := by norm_num [P, coeff_monomial]
    norm_num [Finset.sum_range_succ, hconstant, hlinear, hcoeff,
      Complex.conj_ofNat, derivative_C_mul_X, derivative_C_mul_X_sq]
  have hle := h P (3 / 5) hnonzero (by norm_num) (by norm_num) hroots 1 (norm_one)
  rw [hdegree, hp, hq, norm_zero, show ‖(32 : ℂ)‖ = 32 from Complex.norm_natCast 32] at hle
  norm_num at hle
