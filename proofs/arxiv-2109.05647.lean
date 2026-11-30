import OMAStatements.S_arxiv_2109_05647

-- Problem: arxiv-2109.05647 (statement written in this run, statements/arxiv-2109.05647.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_2109_05647

private theorem power_sub_one_bound {p x : ℝ} (hp : 0 ≤ p)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    |x ^ (-p) - 1| ≤ (p * (1 / 2 : ℝ) ^ (-p - 1)) * |x - 1| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (f := fun y : ℝ => y ^ (-p)) (f' := fun y : ℝ => -p * y ^ (-p - 1))
    (s := Set.Icc (1 / 2 : ℝ) (3 / 2))
    (C := p * (1 / 2 : ℝ) ^ (-p - 1)) (x := 1) (y := x)
    (fun y hy => (Real.hasDerivAt_rpow_const (Or.inl (by
      have hy' := hy.1
      linarith))).hasDerivWithinAt)
    (fun y hy => by
      have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hp,
        abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hy.1 (by linarith)) hp)
    (convex_Icc _ _) (by norm_num) hx
  simpa only [Real.norm_eq_abs, Real.one_rpow] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_05647.main := by
  intro N s hN _ hs
  let p : ℝ := ((N : ℝ) - 2 * s) / 2
  let c := rieszConstant N s
  let K := p * (1 / 2 : ℝ) ^ (-p - 1)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hK : 0 ≤ K := mul_nonneg hp (Real.rpow_nonneg (by norm_num) _)
  refine ⟨3 * (|c| * K + 1), by positivity, ?_⟩
  intro M t t' hM ht ht' ω ω' hω hω'
  let u := Real.exp (t - t')
  let a := inner ℝ ω ω'
  let x := 1 + u ^ 2 - 2 * u * a
  have hu : 0 < u := Real.exp_pos _
  have ht_pos : 0 < t := by linarith
  have hu_decay : u ≤ t ^ (-M) := by
    rw [Real.rpow_def_of_pos ht_pos]
    apply Real.exp_le_exp.mpr
    linarith
  have hu_small : u ≤ 1 / 8 :=
    hu_decay.trans <| (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hM)).trans <| by
      rw [Real.rpow_neg_one]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) ht
  have ha : |a| ≤ 1 := by simpa [a, hω, hω'] using abs_real_inner_le_norm ω ω'
  have hdist : |x - 1| ≤ 3 * u := by
    have hprod : |2 * u * a| ≤ 2 * u := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * u by positivity)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * u by positivity)
    have hu_sq : u ^ 2 ≤ u := by nlinarith [mul_nonneg hu.le (show 0 ≤ 1 - u by linarith)]
    have heq : x - 1 = u ^ 2 - 2 * u * a := by dsimp [x]; ring
    rw [heq]
    calc
      |u ^ 2 - 2 * u * a| ≤ |u ^ 2| + |2 * u * a| := abs_sub _ _
      _ ≤ 3 * u := by rw [abs_of_nonneg (sq_nonneg u)]; linarith
  have hx : x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    have h := abs_le.mp hdist
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hexp : Real.exp (2 * (t - t')) = u ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  unfold kernel
  rw [hexp]
  change |c / x ^ p - c| ≤ _
  rw [div_eq_mul_inv, ← Real.rpow_neg (show 0 ≤ x by linarith [hx.1]), ← mul_sub_one, abs_mul]
  calc
    |c| * |x ^ (-p) - 1| ≤ |c| * (K * |x - 1|) :=
      mul_le_mul_of_nonneg_left (power_sub_one_bound hp hx) (abs_nonneg _)
    _ = (|c| * K) * |x - 1| := by ring
    _ ≤ (|c| * K) * (3 * u) :=
      mul_le_mul_of_nonneg_left hdist (mul_nonneg (abs_nonneg _) hK)
    _ ≤ (|c| * K) * (3 * t ^ (-M)) := by gcongr
    _ ≤ 3 * (|c| * K + 1) * t ^ (-M) := by
      nlinarith [Real.rpow_nonneg ht_pos.le (-M)]
