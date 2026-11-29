import OMAReductions.R_OeisA259667_conjecture_1_R3
import Mathlib.Data.Nat.Choose.Lucas

-- Step H1 of reduction OeisA259667.conjecture_1.R3 (reductions/OeisA259667.conjecture_1.R3.lean)
-- Credit: @julianibarz

/-! The ternary residue of the central binomial coefficient. -/

private theorem centralBinom_mod_three_step (n : ℕ) :
    n.centralBinom % 3 =
      if n % 3 = 2 then 0
      else ((if n % 3 = 0 then 1 else 2) * ((n / 3).centralBinom % 3)) % 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : n.centralBinom % 3 =
      (((2 * n) % 3).choose (n % 3) * ((2 * n) / 3).choose (n / 3)) % 3 :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 2 * n) (k := n)
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h₀ | h₁ | h₂
  · rw [h, if_neg (by omega), if_pos h₀, h₀, show 2 * n / 3 = 2 * (n / 3) by omega]
    simp [Nat.centralBinom]
  · rw [h, if_neg (by omega), if_neg (by omega), h₁, show (2 * n) % 3 = 2 by omega,
      show 2 * n / 3 = 2 * (n / 3) by omega]
    norm_num [Nat.choose_one_right, Nat.centralBinom, Nat.mul_mod]
  · rw [h, if_pos h₂, h₂, show (2 * n) % 3 = 1 by omega]
    simp

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [Nat.centralBinom]
    have hq := ih (n / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
    rw [centralBinom_mod_three_step, hq, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn)]
    simp only [List.mem_cons]
    by_cases hd : n % 3 = 2
    · simp [hd]
    by_cases ht : 2 ∈ Nat.digits 3 (n / 3)
    · simp [hd, ht]
    have hd' : 2 ≠ n % 3 := Ne.symm hd
    simp only [if_neg hd, if_neg ht, hd', false_or]
    by_cases hu : n % 3 = 0
    · have hp : n % 2 = n / 3 % 2 := by omega
      rw [if_pos hu, hp]
      split_ifs <;> decide
    · by_cases hp : n / 3 % 2 = 0
      · have hn' : n % 2 ≠ 0 := by omega
        simp [hu, hp, hn']
      · have hn' : n % 2 = 0 := by omega
        simp [hu, hp, hn']
