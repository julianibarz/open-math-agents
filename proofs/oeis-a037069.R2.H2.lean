import OMAReductions.R_oeis_a037069_R2

-- Step H2 of reduction oeis-a037069.R2 (reductions/oeis-a037069.R2.lean)
-- Credit: @julianibarz

namespace OMA.R_oeis_a037069_R2_H2

open OMA.S_oeis_a037069 (countDigit)

lemma pow_ten_mod_nine (k : ℕ) : 10 ^ k % 9 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

lemma repunit_succ (k : ℕ) : 10 ^ (k + 1) / 9 = 10 * (10 ^ k / 9) + 1 := by
  have hm := pow_ten_mod_nine k
  rw [pow_succ]
  omega

lemma eight_mul_repunit_lt (k : ℕ) : 8 * (10 ^ k / 9) < 10 ^ k := by
  have hm := pow_ten_mod_nine k
  omega

lemma countDigit_div_of_mod_eq {x : ℕ} (hx : x ≠ 0) (h : x % 10 = 8) :
    countDigit 8 x = countDigit 8 (x / 10) + 1 := by
  simp [countDigit, Nat.digits_eq_cons_digits_div (by norm_num : 1 < (10 : ℕ)) hx, h]

lemma countDigit_div_of_mod_ne {x : ℕ} (hx : x ≠ 0) (h : x % 10 ≠ 8) :
    countDigit 8 x = countDigit 8 (x / 10) := by
  simp [countDigit, Nat.digits_eq_cons_digits_div (by norm_num : 1 < (10 : ℕ)) hx, h]

lemma countDigit_le_of_lt_pow : ∀ m y : ℕ, y < 10 ^ m → countDigit 8 y ≤ m := by
  intro m
  induction m with
  | zero =>
    intro y hy
    have h0 : y = 0 := by omega
    subst h0
    simp [countDigit]
  | succ m ih =>
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      simp [countDigit]
    · have hdiv : y / 10 < 10 ^ m := by
        rw [pow_succ] at hy
        omega
      have hle := ih (y / 10) hdiv
      by_cases hm : y % 10 = 8
      · rw [countDigit_div_of_mod_eq hy0 hm]
        omega
      · rw [countDigit_div_of_mod_ne hy0 hm]
        omega

lemma eq_all_eights : ∀ m x : ℕ, countDigit 8 x = m → x ≤ 8 * (10 ^ m / 9) →
    x = 8 * (10 ^ m / 9) := by
  intro m
  induction m with
  | zero =>
    intro x _ hx
    have h0 : 10 ^ 0 / 9 = 0 := by norm_num
    omega
  | succ m ih =>
    intro x hcnt hx
    have hrep := repunit_succ m
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      simp [countDigit] at hcnt
    by_cases hmod : x % 10 = 8
    · have hcnt' : countDigit 8 (x / 10) = m := by
        rw [countDigit_div_of_mod_eq hx0 hmod] at hcnt
        omega
      have hx' : x / 10 ≤ 8 * (10 ^ m / 9) := by omega
      have heq := ih (x / 10) hcnt' hx'
      omega
    · have hcnt' : countDigit 8 (x / 10) = m + 1 := by
        rw [countDigit_div_of_mod_ne hx0 hmod] at hcnt
        exact hcnt
      have hlt : x / 10 < 10 ^ m := by
        have := eight_mul_repunit_lt m
        omega
      have hle := countDigit_le_of_lt_pow m (x / 10) hlt
      omega

end OMA.R_oeis_a037069_R2_H2

theorem OMA.solution : OMA.R_oeis_a037069_R2.H2 := by
  intro n
  induction n with
  | zero =>
    intro r hcnt hr
    have h1 : 10 ^ (0 + 1) / 9 = 1 := by norm_num
    rw [h1] at hr ⊢
    have hne : r ≠ 8 := by
      intro h8
      subst h8
      have : OMA.S_oeis_a037069.countDigit 8 8 = 1 := by
        rw [OMA.S_oeis_a037069.countDigit, Nat.digits_of_lt 10 8 (by norm_num) (by norm_num)]
        simp
      omega
    exact ⟨0, r, by omega, by omega, by omega⟩
  | succ n ih =>
    intro r hcnt hr
    have hrep := OMA.R_oeis_a037069_R2_H2.repunit_succ (n + 1)
    have hr0 : r ≠ 0 := by
      intro h0
      subst h0
      simp [OMA.S_oeis_a037069.countDigit] at hcnt
    by_cases hmod : r % 10 = 8
    · have hcnt' : OMA.S_oeis_a037069.countDigit 8 (r / 10) = n := by
        rw [OMA.R_oeis_a037069_R2_H2.countDigit_div_of_mod_eq hr0 hmod] at hcnt
        omega
      have hr' : r / 10 ≤ 8 * (10 ^ (n + 1) / 9) := by omega
      obtain ⟨i, c, hi, hc, heq⟩ := ih (r / 10) hcnt' hr'
      refine ⟨i + 1, c, by omega, hc, ?_⟩
      have hmul : (8 - c) * 10 ^ (i + 1) = 10 * ((8 - c) * 10 ^ i) := by
        rw [pow_succ]
        ring
      omega
    · have hcnt' : OMA.S_oeis_a037069.countDigit 8 (r / 10) = n + 1 := by
        rw [OMA.R_oeis_a037069_R2_H2.countDigit_div_of_mod_ne hr0 hmod] at hcnt
        exact hcnt
      have hr' : r / 10 ≤ 8 * (10 ^ (n + 1) / 9) := by omega
      have heq := OMA.R_oeis_a037069_R2_H2.eq_all_eights (n + 1) (r / 10) hcnt' hr'
      refine ⟨0, r % 10, by omega, by omega, ?_⟩
      simp only [pow_zero, mul_one]
      omega
