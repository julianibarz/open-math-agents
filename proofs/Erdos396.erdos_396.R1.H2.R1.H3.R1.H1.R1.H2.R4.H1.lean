import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4
/- References:
Digit inequality adapted from proofs/Erdos396.erdos_396.R1.H2.R4.H3.R2.H1.R1.H2.lean.
-/

-- Step H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R4 (reductions/Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R4.lean)
-- Credit: @julianibarz

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4.H1 := by
  constructor
  · intro k B hk hkB
    let s := (range (B + 1)).filter Nat.Prime
    let M := (k + 2).factorial ^ 2 * (∏ q ∈ s, q)
    change k + 3 < M ∧ _ ∣ M ∧ _ ∧ _
    have hprod : 1 ≤ ∏ q ∈ s, q :=
      Finset.one_le_prod' fun q hq => (mem_filter.mp hq).2.pos
    have hfac := Nat.self_le_factorial (k + 2)
    have hsquare : (k + 2) * 2 ≤ (k + 2).factorial ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul hfac (by omega)
    have hM : k + 3 < M := by
      have hle : (k + 2).factorial ^ 2 ≤ M := by
        simpa only [mul_one] using Nat.mul_le_mul_left ((k + 2).factorial ^ 2) hprod
      omega
    refine ⟨hM, dvd_mul_right _ _, ?_, ?_⟩
    · intro p hp hd
      change p ∣ (k + 2).factorial ^ 2 * (∏ q ∈ s, q) at hd
      rcases hp.dvd_mul.mp hd with hf | hs
      · rw [pow_two] at hf
        rcases hp.dvd_mul.mp hf with hf | hf
        all_goals exact (hp.dvd_factorial.mp hf).trans hkB
      · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hs
        have hqB : q ≤ B := by
          have := mem_range.mp (mem_filter.mp hq).1
          omega
        exact (Nat.le_of_dvd (mem_filter.mp hq).2.pos hpq).trans hqB
    · intro t j hj hjk p hp hkp hpB hd
      have hpS : p ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
      have hpM : p ∣ M := (dvd_prod_of_mem (fun q => q) hpS).trans (dvd_mul_left _ _)
      have hpMt : p ∣ M * (t + 1) := hpM.trans (dvd_mul_right _ _)
      have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
      change p ∣ M * (t + 1) - (k + 3) + j at hd
      have hoffset : p ∣ k + 3 - j := by
        have hsub := Nat.dvd_sub hpMt hd
        rwa [show M * (t + 1) - (M * (t + 1) - (k + 3) + j) = k + 3 - j by omega] at hsub
      have hle := Nat.le_of_dvd (by omega : 0 < k + 3 - j) hoffset
      omega
  · intro m p r hp hdigit
    have hmod : p ^ r * ((m / p ^ r) % p) ≤ m % p ^ (r + 1) := by
      rw [pow_succ, ← Nat.mod_mul_right_div_self]
      exact Nat.mul_div_le _ _
    have hcarry : p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1)) := by
      calc
        p ^ (r + 1) = p ^ r * p := pow_succ _ _
        _ ≤ p ^ r * (2 * ((m / p ^ r) % p)) := Nat.mul_le_mul_left _ hdigit
        _ = 2 * (p ^ r * ((m / p ^ r) % p)) := by ac_rfl
        _ ≤ 2 * (m % p ^ (r + 1)) := Nat.mul_le_mul_left _ hmod
    have hlog : r + 1 ≤ Nat.log p (2 * m) :=
      Nat.le_log_of_pow_le hp.one_lt
        (hcarry.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))
    apply Finset.card_pos.mpr
    exact ⟨r + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩⟩
