import OMAStatements.S_oeis_a205535

-- Problem: oeis-a205535 (statement written in this run, statements/oeis-a205535.lean)
-- Credit: @julianibarz

namespace OMA.A205535

open OMA.S_oeis_a205535

theorem jacobiTwo_ne_neg_one (z : ℤ) : jacobiSym z 2 ≠ -1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym 2 z, legendreSym]
  by_cases hz : (z : ZMod 2) = 0
  · simp [hz]
  · rw [quadraticChar_eq_one_of_char_two (ZMod.ringChar_zmod_n 2) hz]
    norm_num

theorem noWitnessAtTwo : ¬ ∃ y : ℕ, y ≤ 2 ∧ test 2 y := by
  rintro ⟨y, _, hy⟩
  exact jacobiTwo_ne_neg_one _ hy.1

theorem aAtTwo : a 2 = -1 := by
  simp [a, noWitnessAtTwo]

end OMA.A205535

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a205535.main) := by
  intro h
  exact (h 2 le_rfl).mp OMA.A205535.aAtTwo Nat.prime_two
