import OMAStatements.S_arxiv_2312_05064

open OMA.S_arxiv_2312_05064

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_05064.main := by
  intro n A hn
  have profileDeriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (heightProfile n A)
        ((A - (Real.log (t ^ n) + 1)) * ((n : ℝ) * t ^ (n - 1))) t := by
    have hlinear : HasDerivAt (fun u : ℝ => u * A) A (t ^ n) := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (t ^ n)).mul_const A
    exact (hlinear.sub (Real.hasDerivAt_mul_log (pow_pos ht n).ne')).comp t (hasDerivAt_pow n t)
  constructor
  · intro hmono
    have hderiv := (profileDeriv 1 zero_lt_one).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one 1 (by simp))
    have hnonneg : 0 ≤ derivWithin (heightProfile n A) (Set.Icc 0 1) 1 :=
      hmono.monotoneOn.derivWithin_nonneg
    rw [hderiv] at hnonneg
    have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [one_pow, Real.log_one, zero_add, mul_one] at hnonneg
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hnonneg hnReal)
  · intro hA
    have hpow : Continuous (fun t : ℝ => t ^ n) := continuous_id.pow n
    have hcont : Continuous (heightProfile n A) :=
      (hpow.mul continuous_const).sub (Real.continuous_mul_log.comp hpow)
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have hlt : t ^ n < 1 := by
      simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le (Nat.ne_of_gt hn)
    have hlog := Real.log_neg (pow_pos ht.1 n) hlt
    rw [(profileDeriv t ht.1).deriv]
    exact mul_pos (by linarith) (mul_pos (by exact_mod_cast hn) (pow_pos ht.1 _))
