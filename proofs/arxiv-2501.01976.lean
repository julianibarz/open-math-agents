import OMAStatements.S_arxiv_2501_01976

-- Problem: arxiv-2501.01976 (statement written in this run, statements/arxiv-2501.01976.lean)
-- Credit: @julianibarz

open Filter MeasureTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα _ hγ
  have hzero : S_arxiv_2501_01976.cumulative α γ 0 = 0 := by
    simp [S_arxiv_2501_01976.cumulative]
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (S_arxiv_2501_01976.cumulative α γ)
        (S_arxiv_2501_01976.density α γ t) t := by
    have hb : 0 < 1 + t / γ := by positivity
    have hlinear : HasDerivAt (fun x : ℝ => 1 + x / γ) (1 / γ) t :=
      ((hasDerivAt_id t).div_const γ).const_add 1
    have hnegative := hlinear.rpow_const (p := -α) (Or.inl hb.ne')
    have heq : (fun x : ℝ => 1 - (1 + x / γ) ^ (-α)) =ᶠ[𝓝 t]
        S_arxiv_2501_01976.cumulative α γ := by
      have hnear : ∀ᶠ x in 𝓝 t, 0 < 1 + x / γ :=
        hlinear.continuousAt.eventually (lt_mem_nhds hb)
      filter_upwards [hnear] with x hx
      simp [S_arxiv_2501_01976.cumulative, Real.rpow_neg hx.le, one_div]
    have hcoeff : -(1 / γ * -α * (1 + t / γ) ^ (-α - 1)) =
        S_arxiv_2501_01976.density α γ t := by
      rw [S_arxiv_2501_01976.density, show -α - 1 = -(1 + α) by ring,
        Real.rpow_neg hb.le]
      ring
    rw [← hcoeff]
    exact (hnegative.const_sub 1).congr_of_eventuallyEq heq.symm
  have hlinearTop : Tendsto (fun t : ℝ => 1 + t / γ) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop ((b - 1) * γ)] with t ht
    have h := (le_div_iff₀ hγ).2 ht
    linarith
  have hlim : Tendsto (S_arxiv_2501_01976.cumulative α γ) atTop (𝓝 1) := by
    have hz := ((tendsto_rpow_atTop hα).comp hlinearTop).inv_tendsto_atTop
    change Tendsto (fun t : ℝ => 1 - 1 / (1 + t / γ) ^ α) atTop (𝓝 1)
    simpa [Function.comp_def, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hint : IntegrableOn (S_arxiv_2501_01976.density α γ) (Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (fun t ht => hd t ht) (fun t ht => ?_) hlim
    have ht' : 0 < t := ht
    unfold S_arxiv_2501_01976.density
    positivity
  refine ⟨hzero, fun t ht => hd t ht.le, hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hd t ht) hint hlim, hzero, sub_zero]
