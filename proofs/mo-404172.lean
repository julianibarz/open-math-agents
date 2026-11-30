import OMAStatements.S_mo_404172

-- Problem: mo-404172 (statement written in this run, statements/mo-404172.lean)
-- Credit: @julianibarz

open scoped BigOperators
open Polynomial OMA.S_mo_404172

theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b hk hl hq hb hh hcop
  dsimp only
  generalize hn : k / k.gcd l = n
  generalize l / k.gcd l = m
  have hnpos : 0 < n := hn ▸ Nat.div_pos (Nat.gcd_le_left l hk)
    (Nat.gcd_pos_of_pos_left l hk)
  have hprim : IsPrimitiveRoot (root n) n :=
    Complex.isPrimitiveRoot_exp n hnpos.ne'
  have hmin : cyclotomic n ℚ = minpoly ℚ (root n) :=
    cyclotomic_eq_minpoly_rat hprim hnpos
  have hsum :
      (∑ a ∈ exponents n q b,
        Complex.exp (2 * Real.pi * Complex.I * (h * m * a : ℕ) / (n : ℂ))) =
      aeval (root n) (phasePolynomial h m n q b) := by
    rw [phasePolynomial, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_pow, aeval_X, root, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum, phaseRemainder, hmin, minpoly.aeval_modByMonic_minpoly]
  refine ⟨rfl, not_congr ?_⟩
  rw [← minpoly.dvd_iff, ← hmin, modByMonic_eq_zero_iff_dvd (cyclotomic.monic n ℚ)]
