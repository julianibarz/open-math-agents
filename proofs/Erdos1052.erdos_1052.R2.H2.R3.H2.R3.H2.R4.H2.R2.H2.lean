import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2
/- References:
None beyond Mathlib. The supplied triage hint suggested using modulus 31.
-/

-- Step H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H2.R2 (reductions/Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H2.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2.H2
  intro c _hc _hpow
  refine ⟨31, ?_⟩
  intro a S b u _ha _hcard hsub hS _hbal _hcons g hg hchain
  have hmod : ∀ j ≤ 30, (g (30 - j) + j) % 31 = g 30 % 31 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hindex : 30 - (j + 1) + 1 = 30 - j := by omega
      have hlink := hchain (30 - (j + 1)) (by omega)
      rw [hindex] at hlink
      have hsum : g (30 - (j + 1)) + (j + 1) =
          (g (30 - j) + j) + 31 * g (30 - j) := by
        omega
      calc
        (g (30 - (j + 1)) + (j + 1)) % 31 = (g (30 - j) + j) % 31 := by
          rw [hsum, Nat.add_mod (g (30 - j) + j), Nat.mul_mod 31]
          simp
        _ = g 30 % 31 := ih (by omega)
  let j := g 30 % 31
  have hj : j < 31 := Nat.mod_lt _ (by decide)
  have hjmod : (g (30 - j) + j) % 31 = j := hmod j (by omega)
  have hdvd : 31 ∣ g (30 - j) := by
    refine ⟨(g (30 - j) + j) / 31, ?_⟩
    have hdiv := Nat.mod_add_div (g (30 - j) + j) 31
    rw [hjmod] at hdiv
    omega
  have hp : (g (30 - j)).Prime := (hS _ (hg (30 - j) (by omega)).1).1
  have heq : 31 = g (30 - j) :=
    (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hdvd
  have hnext : 3 ≤ g (30 - j + 1) :=
    (Finset.mem_Icc.mp (hsub (hg (30 - j + 1) (by omega)).1)).1
  have hlink := hchain (30 - j) (by omega)
  omega
