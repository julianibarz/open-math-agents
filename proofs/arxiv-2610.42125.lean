import OMAStatements.S_arxiv_2610_42125

-- Problem: arxiv-2610.42125 (statement written in this run, statements/arxiv-2610.42125.lean)
-- Credit: @julianibarz

open MeasureTheory Set OMA.S_arxiv_2610_42125
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_42125.main := by
  intro α t f hα _ ht hf hderiv
  dsimp only
  intro x
  let q : ℝ := 1 / (α - 1)
  change ENNReal.ofReal (t / (2 : ℝ) ^ (q + 1) * |f x| ^ (q + 1)) ≤ weakPower q f
  have hq : 0 < q := by dsimp [q]; positivity
  by_cases hx : f x = 0
  · simp [hx, Real.zero_rpow (by linarith : q + 1 ≠ 0)]
  let s : ℝ := |f x| / 2
  have hs : 0 < s := half_pos (abs_pos.mpr hx)
  have slope_bound (a b : ℝ) (hab : a < b) : f b - f a ≤ (b - a) / t := by
    obtain ⟨c, _, hc⟩ :=
      exists_deriv_eq_slope f hab hf.continuous.continuousOn hf.differentiableOn
    have h := hderiv c
    rw [hc, div_le_iff₀ (sub_pos.mpr hab), one_div_mul_eq_div] at h
    exact h
  have hvol : ENNReal.ofReal (t * s) ≤ volume {y | s < |f y|} := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hsub : Ioo x (x + t * s) ⊆ {y | s < |f y|} := by
        intro y hy
        have hdist : (y - x) / t < s := (div_lt_iff₀ ht).2 (by linarith [hy.2, mul_comm t s])
        have hval := slope_bound x y hy.1
        have hs' : s = -f x / 2 := by simp [s, abs_of_neg hneg]
        exact (show s < -f y by linarith).trans_le (neg_le_abs _)
      have h := measure_mono (μ := volume) hsub
      rwa [Real.volume_Ioo, add_sub_cancel_left] at h
    · have hsub : Ioo (x - t * s) x ⊆ {y | s < |f y|} := by
        intro y hy
        have hdist : (x - y) / t < s := (div_lt_iff₀ ht).2 (by linarith [hy.1, mul_comm t s])
        have hval := slope_bound y x hy.2
        have hs' : s = f x / 2 := by simp [s, abs_of_pos hpos]
        exact (show s < f y by linarith).trans_le (le_abs_self _)
      have h := measure_mono (μ := volume) hsub
      rwa [Real.volume_Ioo, sub_sub_cancel] at h
  calc
    ENNReal.ofReal (t / (2 : ℝ) ^ (q + 1) * |f x| ^ (q + 1)) =
        ENNReal.ofReal (s ^ q) * ENNReal.ofReal (t * s) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      congr 1
      have hmul : s ^ q * (t * s) = t * s ^ (q + 1) := by
        rw [Real.rpow_add_one hs.ne']
        ring
      rw [hmul, show s = |f x| / 2 from rfl]
      rw [Real.div_rpow (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ ≤ ENNReal.ofReal (s ^ q) * volume {y | s < |f y|} := by gcongr
    _ ≤ weakPower q f :=
      le_iSup (fun u : Ioi (0 : ℝ) =>
        ENNReal.ofReal ((u : ℝ) ^ q) * volume {y | (u : ℝ) < |f y|}) ⟨s, hs⟩
