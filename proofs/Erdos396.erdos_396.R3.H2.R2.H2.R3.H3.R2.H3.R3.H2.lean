import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3
/- References:
None beyond Mathlib.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3.H2 := by
  intro n p L hp hn hL
  calc
    L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hj₁, hjL⟩ := Finset.mem_Icc.mp hj
      have hd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hL
      have htwo : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
      have hbound := Nat.le_of_dvd (by omega : 0 < n + 1) hd
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hj₁, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, ?_⟩
      by_contra h
      have hsmall : n % p ^ j + 1 < p ^ j := by omega
      have hz := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod, Nat.mod_eq_of_lt htwo, Nat.mod_eq_of_lt hsmall] at hz
      omega
