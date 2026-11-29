import OMAReductions.R_oeis_a002981_R1
import Mathlib.NumberTheory.Wilson

-- Step H1 of reduction oeis-a002981.R1 (reductions/oeis-a002981.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_oeis_a002981_R1.H1 := by
  intro p hp
  have hw := (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hw, neg_add_cancel]
