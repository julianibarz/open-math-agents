import OMAStatements.S_oeis_a065941

-- Problem: oeis-a065941 (statement written in this run, statements/oeis-a065941.lean)
-- Credit: @julianibarz

namespace OMA.P_oeis_a065941

open OMA.S_oeis_a065941

private lemma two_mul_step_lt {N : ℕ} (hOdd : Odd N) (x : ℕ) :
    2 * step N x < N := by
  rcases hOdd with ⟨t, rfl⟩
  have hmod : 2 * x % (2 * t + 1) < 2 * t + 1 := Nat.mod_lt _ (by omega)
  unfold step
  omega

private lemma two_mul_iter_lt {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    ∀ k : ℕ, 2 * (step N)^[k] 1 < N
  | 0 => by simp; omega
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact two_mul_step_lt hOdd _

private lemma step_dvd_pm {N : ℕ} (hN : 0 < N) (x : ℕ) :
    (N : ℤ) ∣ ((step N x : ℤ) - 2 * x) ∨ (N : ℤ) ∣ ((step N x : ℤ) + 2 * x) := by
  unfold step
  set r := 2 * x % N
  have hr_le : r ≤ N := le_of_lt (Nat.mod_lt _ hN)
  have hdiv : (2 * x : ℤ) = (N : ℤ) * (2 * x / N : ℕ) + (r : ℤ) := by
    have := Nat.div_add_mod (2 * x) N
    exact_mod_cast this.symm
  by_cases h : r ≤ N - r
  · left
    rw [min_eq_left h]
    refine ⟨-((2 * x / N : ℕ) : ℤ), ?_⟩
    linarith
  · right
    rw [min_eq_right (le_of_not_ge h)]
    have hsub : ((N - r : ℕ) : ℤ) = (N : ℤ) - (r : ℤ) := Nat.cast_sub hr_le
    rw [hsub]
    refine ⟨1 + ((2 * x / N : ℕ) : ℤ), ?_⟩
    linarith

private lemma iter_dvd_pm {N : ℕ} (hN : 0 < N) :
    ∀ k : ℕ,
      (N : ℤ) ∣ (((step N)^[k] 1 : ℕ) : ℤ) - 2 ^ k ∨
      (N : ℤ) ∣ (((step N)^[k] 1 : ℕ) : ℤ) + 2 ^ k
  | 0 => by
    left
    simp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    set x := (step N)^[k] 1
    set y := step N x
    have hstep : (N : ℤ) ∣ (y : ℤ) - 2 * (x : ℤ) ∨ (N : ℤ) ∣ (y : ℤ) + 2 * (x : ℤ) :=
      step_dvd_pm hN x
    have ih := iter_dvd_pm hN k
    rcases hstep with hy | hy <;> rcases ih with hx | hx
    · left
      have hx2 : (N : ℤ) ∣ 2 * ((x : ℤ) - 2 ^ k) := dvd_mul_of_dvd_right hx 2
      have h := dvd_add hy hx2
      rwa [show ((y : ℤ) - 2 * (x : ℤ)) + 2 * ((x : ℤ) - 2 ^ k) = (y : ℤ) - 2 ^ (k + 1) by ring] at h
    · right
      have hx2 : (N : ℤ) ∣ 2 * ((x : ℤ) + 2 ^ k) := dvd_mul_of_dvd_right hx 2
      have h := dvd_add hy hx2
      rwa [show ((y : ℤ) - 2 * (x : ℤ)) + 2 * ((x : ℤ) + 2 ^ k) = (y : ℤ) + 2 ^ (k + 1) by ring] at h
    · right
      have hx2 : (N : ℤ) ∣ 2 * ((x : ℤ) - 2 ^ k) := dvd_mul_of_dvd_right hx 2
      have h := dvd_sub hy hx2
      rwa [show ((y : ℤ) + 2 * (x : ℤ)) - 2 * ((x : ℤ) - 2 ^ k) = (y : ℤ) + 2 ^ (k + 1) by ring] at h
    · left
      have hx2 : (N : ℤ) ∣ 2 * ((x : ℤ) + 2 ^ k) := dvd_mul_of_dvd_right hx 2
      have h := dvd_sub hy hx2
      rwa [show ((y : ℤ) + 2 * (x : ℤ)) - 2 * ((x : ℤ) + 2 ^ k) = (y : ℤ) - 2 ^ (k + 1) by ring] at h

private lemma a003558_set_nonempty {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    ({m : ℕ | 0 < m ∧ ((N : ℤ) ∣ 2 ^ m - 1 ∨ (N : ℤ) ∣ 2 ^ m + 1)}).Nonempty := by
  refine ⟨N.totient, Nat.totient_pos.mpr (by omega), Or.inl ?_⟩
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_two_left]
    exact hOdd
  have hmod : 2 ^ N.totient ≡ 1 [MOD N] := Nat.ModEq.pow_totient hcop
  have hdvd : N ∣ 2 ^ N.totient - 1 := by
    have hle : 1 ≤ 2 ^ N.totient := Nat.one_le_two_pow
    exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(q : ℤ), ?_⟩
  have hle : 1 ≤ 2 ^ N.totient := Nat.one_le_two_pow
  have hq' : (2 ^ N.totient : ℕ) = N * q + 1 := by omega
  have hq'' : ((2 ^ N.totient : ℕ) : ℤ) = (N : ℤ) * (q : ℤ) + 1 := by exact_mod_cast hq'
  push_cast at hq''
  linarith

private lemma dvd_pm_of_iter_eq {N j k : ℕ} (hOdd : Odd N) (hN : 0 < N) (hjk : j < k)
    (heq : (step N)^[k] 1 = (step N)^[j] 1) :
    (N : ℤ) ∣ 2 ^ (k - j) - 1 ∨ (N : ℤ) ∣ 2 ^ (k - j) + 1 := by
  have hk := iter_dvd_pm hN k
  have hj := iter_dvd_pm hN j
  rw [heq] at hk
  have hpow : (2 : ℤ) ^ k = (2 : ℤ) ^ j * (2 : ℤ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
  have hcop : IsCoprime (N : ℤ) ((2 : ℤ) ^ j) := by
    have hnat : Nat.Coprime N (2 ^ j) := (Nat.coprime_two_right.mpr hOdd).pow_right j
    exact_mod_cast hnat.isCoprime
  set x : ℤ := (((step N)^[j] 1 : ℕ) : ℤ)
  have hmul : (N : ℤ) ∣ (2 : ℤ) ^ j * ((2 : ℤ) ^ (k - j) - 1) ∨
      (N : ℤ) ∣ (2 : ℤ) ^ j * ((2 : ℤ) ^ (k - j) + 1) := by
    rcases hk with hk | hk <;> rcases hj with hj | hj
    · left
      have h := dvd_sub hj hk
      rwa [show (x - 2 ^ j) - (x - 2 ^ k) = (2 : ℤ) ^ j * ((2 : ℤ) ^ (k - j) - 1) by
        rw [hpow]; ring] at h
    · right
      have h := dvd_sub hj hk
      rwa [show (x + 2 ^ j) - (x - 2 ^ k) = (2 : ℤ) ^ j * ((2 : ℤ) ^ (k - j) + 1) by
        rw [hpow]; ring] at h
    · right
      have h := dvd_sub hk hj
      rwa [show (x + 2 ^ k) - (x - 2 ^ j) = (2 : ℤ) ^ j * ((2 : ℤ) ^ (k - j) + 1) by
        rw [hpow]; ring] at h
    · left
      have h := dvd_sub hk hj
      rwa [show (x + 2 ^ k) - (x + 2 ^ j) = (2 : ℤ) ^ j * ((2 : ℤ) ^ (k - j) - 1) by
        rw [hpow]; ring] at h
  rcases hmul with h | h
  · exact Or.inl (hcop.dvd_of_dvd_mul_left h)
  · exact Or.inr (hcop.dvd_of_dvd_mul_left h)

private lemma iter_eq_one_of_dvd_pm {N m : ℕ} (hOdd : Odd N) (hN : 3 ≤ N)
    (hdvd : (N : ℤ) ∣ 2 ^ m - 1 ∨ (N : ℤ) ∣ 2 ^ m + 1) :
    (step N)^[m] 1 = 1 := by
  have hm := iter_dvd_pm (by omega : 0 < N) m
  have hlt := two_mul_iter_lt hOdd hN m
  set x := (step N)^[m] 1
  have hpm : (N : ℤ) ∣ (x : ℤ) - 1 ∨ (N : ℤ) ∣ (x : ℤ) + 1 := by
    rcases hm with hm | hm <;> rcases hdvd with hd | hd
    · left
      have h := dvd_add hm hd
      rwa [show ((x : ℤ) - 2 ^ m) + (2 ^ m - 1) = (x : ℤ) - 1 by ring] at h
    · right
      have h := dvd_add hm hd
      rwa [show ((x : ℤ) - 2 ^ m) + (2 ^ m + 1) = (x : ℤ) + 1 by ring] at h
    · right
      have h := dvd_sub hm hd
      rwa [show ((x : ℤ) + 2 ^ m) - (2 ^ m - 1) = (x : ℤ) + 1 by ring] at h
    · left
      have h := dvd_sub hm hd
      rwa [show ((x : ℤ) + 2 ^ m) - (2 ^ m + 1) = (x : ℤ) - 1 by ring] at h
  rcases hpm with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq0 : q = 0 := by nlinarith
    rw [hq0] at hq
    omega
  · have hq0 : q = 0 := by nlinarith
    rw [hq0] at hq
    omega

end OMA.P_oeis_a065941

theorem OMA.solution : type_of% @OMA.S_oeis_a065941.main := by
  intro N hOdd hN
  unfold OMA.S_oeis_a065941.firstRowLength OMA.S_oeis_a065941.A003558
  set S1 := {k : ℕ | 0 < k ∧ ∃ j < k, (OMA.S_oeis_a065941.step N)^[k] 1 = (OMA.S_oeis_a065941.step N)^[j] 1}
  set S2 := {m : ℕ | 0 < m ∧ ((N : ℤ) ∣ 2 ^ m - 1 ∨ (N : ℤ) ∣ 2 ^ m + 1)}
  have hS2_ne : S2.Nonempty := OMA.P_oeis_a065941.a003558_set_nonempty hOdd hN
  have hsub : S2 ⊆ S1 := by
    intro m ⟨hm_pos, hm_dvd⟩
    refine ⟨hm_pos, 0, hm_pos, ?_⟩
    simp only [Function.iterate_zero_apply]
    exact OMA.P_oeis_a065941.iter_eq_one_of_dvd_pm hOdd hN hm_dvd
  have hS1_ne : S1.Nonempty := hS2_ne.mono hsub
  apply le_antisymm
  · exact Nat.sInf_le (hsub (Nat.sInf_mem hS2_ne))
  · obtain ⟨hk_pos, j, hjk, heq⟩ := Nat.sInf_mem hS1_ne
    have hmem : sInf S1 - j ∈ S2 :=
      ⟨by omega, OMA.P_oeis_a065941.dvd_pm_of_iter_eq hOdd (by omega) hjk heq⟩
    exact le_trans (Nat.sInf_le hmem) (Nat.sub_le _ _)
