import Mathlib

/-!
# A362406: Denominators of the expansion of the series reversion of sin(x) + x, odd powers only

Source: https://oeis.org/A362406
-- Credit: @julianibarz

Statement:
Conjecture: a(n) = 2 * A306254(n) / (4 ^ (n + 1)) for all n >= 0, where a(n) is OEIS A362406
(the denominator of the x^(2*n+1) coefficient in the formal series reversion of sin(x) + x)
and A306254(n) is OEIS A306254 (the denominator of the rational coefficient of pi^(2*n+1) in
Kaplan's series for the Dottie number).

Conventions:
- Both A362406 and A306254 have OEIS offset 0 (a(0) = 2, A306254(0) = 4), so n ranges over ℕ.
- `a362406 n` is defined as the reduced denominator of the `(2 * n + 1)`-th coefficient of
  `PowerSeries.substInvOfIsUnit` applied to `PowerSeries.sin ℚ + PowerSeries.X`.
- `a306254 n` is defined independently via Kaplan's series for the Dottie number: the inverse
  `dottieInv := Function.invFun (fun x : ℝ => x - Real.cos x)` expanded around `π / 2` and
  evaluated at `0`, giving rational coefficients `r_n` with `r_0 = 1/2 + (-1/2) * g'(π/2) = 1/4`
  and `r_n = (-1/2)^(2*n+1) / (2*n+1)! * g^(2*n+1)(π/2)` for `n ≥ 1`; `a306254 n` is the reduced
  denominator of `r_n`.
- Exact division in `ℚ` is used in `main` to avoid `ℕ` truncating division.
-/

namespace OMA.S_oeis_a362406

/-- The formal power series `sin(x) + x` over `ℚ`. -/
noncomputable def sinPlusX : PowerSeries ℚ :=
  PowerSeries.sin ℚ + PowerSeries.X

/-- The formal power series reversion (compositional inverse) of `sin(x) + x` over `ℚ`. -/
noncomputable def revSinPlusX : PowerSeries ℚ :=
  sinPlusX.substInvOfIsUnit (by
    change IsUnit (PowerSeries.coeff 1 (PowerSeries.sin ℚ + PowerSeries.X))
    simp [PowerSeries.sin])

/-- OEIS A362406 (offset 0): denominators of the odd-power coefficients in the series reversion
of `sin(x) + x`. -/
noncomputable def a362406 (n : ℕ) : ℕ :=
  (PowerSeries.coeff (2 * n + 1) revSinPlusX).den

/-- The function `f(x) = x - cos x`, whose unique real root is the Dottie number. -/
noncomputable def dottieFunc (x : ℝ) : ℝ :=
  x - Real.cos x

/-- The inverse function `g = f⁻¹` of `x ↦ x - cos x`. -/
noncomputable def dottieInv : ℝ → ℝ :=
  Function.invFun dottieFunc

/-- The real value of the `(2 * n + 1)`-th coefficient `r_n` in Kaplan's series
`d = ∑' n, r_n * π ^ (2 * n + 1)` for the Dottie number. -/
noncomputable def kaplanRealCoeff (n : ℕ) : ℝ :=
  (if n = 0 then (1 / 2 : ℝ) else 0) +
    (-1 / 2 : ℝ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
      iteratedDeriv (2 * n + 1) dottieInv (Real.pi / 2)

/-- OEIS A306254 (offset 0): denominators of the rational coefficients in Kaplan's series
for the Dottie number. -/
noncomputable def a306254 (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ q : ℚ, (q : ℝ) = kaplanRealCoeff n then h.choose.den else 0

theorem main :
    ∀ n : ℕ, (a362406 n : ℚ) = 2 * (a306254 n : ℚ) / (4 : ℚ) ^ (n + 1) := by
  sorry

end OMA.S_oeis_a362406
