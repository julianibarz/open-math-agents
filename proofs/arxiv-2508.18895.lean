import OMAStatements.S_arxiv_2508_18895

-- Problem: arxiv-2508.18895 (statement written in this run, statements/arxiv-2508.18895.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_18895.main := by
  intro p q hp hq hc r s _ _
  let d : ℤ := q * r - p * s
  let t : ℤ := |d|
  have ht : 0 ≤ t := abs_nonneg d
  have hqpos : 0 < q := by omega
  obtain ⟨u, v, huv⟩ := hc
  let s₀ : ℤ := -u * t
  let k : ℤ := (s₀ - 1) / q
  let b : ℤ := (s₀ - 1) % q + 1
  let a : ℤ := v * t - p * k
  have hb₁ : 1 ≤ b := by
    have := Int.emod_nonneg (s₀ - 1) (ne_of_gt hqpos)
    dsimp [b]
    omega
  have hb₂ : b ≤ q := by
    have := Int.emod_lt_of_pos (s₀ - 1) hqpos
    dsimp [b]
    omega
  have hb : b = s₀ - q * k := by
    have h := Int.emod_add_mul_ediv (s₀ - 1) q
    dsimp [b, k]
    omega
  have hab : q * a - p * b = t := by
    rw [hb]
    dsimp [a, s₀]
    calc
      _ = (u * p + v * q) * t := by ring
      _ = t := by rw [huv, one_mul]
  have ha : 1 ≤ a := by
    by_contra h
    have hqa : q * a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hqpos.le (by omega)
    have hpb : 0 < p * b := mul_pos (by omega) (by omega)
    omega
  have hden : (4 * (p : ℚ) * (q : ℚ)) ≠ 0 := by
    have hp' : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have hq' : 0 < (q : ℚ) := by exact_mod_cast hqpos
    positivity
  have weight_iff (x y : ℤ) :
      OMA.S_arxiv_2508_18895.conformalWeight p q x y = OMA.S_arxiv_2508_18895.conformalWeight p q r s ↔
        (q * x - p * y) ^ 2 = d ^ 2 := by
    unfold OMA.S_arxiv_2508_18895.conformalWeight
    rw [div_left_inj' hden, sub_left_inj]
    change (((q * x - p * y : ℤ) : ℚ) ^ 2 = (d : ℚ) ^ 2) ↔ _
    norm_cast
  have ht_sq : t ^ 2 = d ^ 2 := sq_abs d
  refine ⟨(a, b), ⟨ha, hb₁, hb₂, by change p * b ≤ q * a; omega, (weight_iff a b).2 ?_⟩, ?_⟩
  · rw [hab, ht_sq]
  rintro ⟨x, y⟩ ⟨_, hy₁, hy₂, hxy, hw⟩
  change p * y ≤ q * x at hxy
  have hsq := (weight_iff x y).1 hw
  rw [← ht_sq] at hsq
  have hxt : q * x - p * y = t := by
    have hfactor : (q * x - p * y - t) * (q * x - p * y + t) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfactor with h | h <;> omega
  have hdiff : p * (y - b) = q * (x - a) := by
    linear_combination hab - hxt
  have hdvd : q ∣ y - b := by
    refine ⟨u * (x - a) + v * (y - b), ?_⟩
    calc
      _ = (u * p + v * q) * (y - b) := by rw [huv, one_mul]
      _ = _ := by linear_combination u * hdiff
  obtain ⟨m, hm⟩ := hdvd
  have hm₀ : m = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hh := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) hqpos.le
      rw [mul_neg_one] at hh
      omega
    · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) hqpos.le
      rw [mul_one] at hh
      omega
  have hy : y = b := by simp [hm₀] at hm; omega
  have hx : x = a := by
    rw [hy, sub_self, mul_zero, eq_comm] at hdiff
    have h := (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hqpos)
    omega
  exact Prod.ext hx hy
