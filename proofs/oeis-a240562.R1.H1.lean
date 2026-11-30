import OMAReductions.R_oeis_a240562_R1

-- Step H1 of reduction oeis-a240562.R1 (reductions/oeis-a240562.R1.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a240562

theorem OMA.solution : OMA.R_oeis_a240562_R1.H1 := by
  let cubic (a b c : ℤ) : ℤ :=
    a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 2 * a * b ^ 2 -
      2 * a * b * c - a * c ^ 2 + 2 * b ^ 3 - 2 * b * c ^ 2 + c ^ 3
  have cubic_step (a b c : ℤ) : cubic b c (a + b + c) = cubic a b c := by
    dsimp only [cubic]
    ring
  change ∀ n : ℕ, cubic (tribonacci n) (tribonacci (n + 1)) (tribonacci (n + 2)) = 1
  intro n
  induction n with
  | zero => norm_num [cubic, tribonacci]
  | succ n ih =>
    change cubic (tribonacci (n + 1)) (tribonacci (n + 2)) (tribonacci (n + 3)) = 1
    rw [tribonacci.eq_4, Nat.cast_add, Nat.cast_add, cubic_step]
    exact ih
