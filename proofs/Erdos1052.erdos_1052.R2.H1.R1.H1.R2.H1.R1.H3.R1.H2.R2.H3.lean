import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2

/- References:
Mathlib, Nat.Prime.pow_dvd_iff_le_factorization.
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorization/Basic.html
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2.H3
  refine ⟨1, ?_⟩
  intro n _ hcase _ _
  dsimp only
  intro _ _
  have hmod := hcase.1
  have hne : n.factorization 2 ≠ 0 := by omega
  by_contra hbound
  have hpow : 2 ^ 2 ∣ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr (by omega)
  change 4 ∣ n.factorization 2 at hpow
  have hzero := Nat.dvd_iff_mod_eq_zero.mp hpow
  omega
