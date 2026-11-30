import OMAStatements.S_arxiv_2407_21318

-- Problem: arxiv-2407.21318 (statement written in this run, statements/arxiv-2407.21318.lean)
-- Credit: @julianibarz

open scoped BigOperators
open OMA.S_arxiv_2407_21318

private lemma sum_range_mul_pow (x : ℂ) (k l : ℕ) :
    (∑ j ∈ Finset.range (k * l), x ^ j) =
      (∑ j ∈ Finset.range k, x ^ j) * (∑ j ∈ Finset.range l, (x ^ k) ^ j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have block :
        (∑ j ∈ Finset.range k, x ^ (k * l + j)) =
          (∑ j ∈ Finset.range k, x ^ j) * (x ^ k) ^ l := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add, pow_mul, mul_comm]
    rw [Nat.mul_succ, Finset.sum_range_add, ih, block, Finset.sum_range_succ, mul_add]

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_21318.main := by
  intro u hu k l
  have prefactor :
      u ^ (1 - ((k * l : ℕ) : ℤ)) = u ^ (1 - (k : ℤ)) * (u ^ k) ^ (1 - (l : ℤ)) := by
    have exponent :
        1 - ((k * l : ℕ) : ℤ) = (1 - (k : ℤ)) + (k : ℤ) * (1 - (l : ℤ)) := by
      push_cast
      ring
    rw [exponent, zpow_add₀ hu, zpow_mul, zpow_natCast]
  unfold quantumInteger
  rw [sum_range_mul_pow, prefactor, pow_right_comm u 2 k]
  ac_rfl
