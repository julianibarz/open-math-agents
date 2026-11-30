import OMAStatements.S_mo_388559
/- References:
  MathOverflow, Boundary terms in integration by parts for the fractional Laplacian (2021), https://mathoverflow.net/questions/388559
-/
import Mathlib

-- Problem: Boundary terms in integration by parts for the fractional Laplacian
-- Upstream: formal-conjectures statements/mo-388559.lean:0 (declaration OMA.S_mo_388559.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_388559
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Mo388559

noncomputable def eig (dirichlet : Bool) (n : ℕ) (x : ℝ) : ℝ :=
  if dirichlet then dirEig n x else neuEig n x

noncomputable def eigDeriv (dirichlet : Bool) (n : ℕ) (x : ℝ) : ℝ :=
  if dirichlet then Real.sqrt (2 / Real.pi) * (Real.cos ((n : ℝ) * x) * n)
  else Real.sqrt (2 / Real.pi) * (-Real.sin ((n : ℝ) * x) * n)

lemma hasDerivAt_eig (d : Bool) (n : ℕ) (x : ℝ) :
    HasDerivAt (eig d n) (eigDeriv d n x) x := by
  have hn : HasDerivAt (fun y : ℝ => (n : ℝ) * y) n x := by
    simpa using (hasDerivAt_id x).const_mul (n : ℝ)
  cases d
  · exact hn.cos.const_mul (Real.sqrt (2 / Real.pi))
  · exact hn.sin.const_mul (Real.sqrt (2 / Real.pi))

lemma hasDerivAt_eigDeriv (d : Bool) (n : ℕ) (x : ℝ) :
    HasDerivAt (eigDeriv d n) (-(n : ℝ)^2 * eig d n x) x := by
  have hn : HasDerivAt (fun y : ℝ => (n : ℝ) * y) n x := by
    simpa using (hasDerivAt_id x).const_mul (n : ℝ)
  cases d
  · have heq : -(n : ℝ)^2 * eig false n x =
        Real.sqrt (2 / Real.pi) * (-(Real.cos ((n : ℝ) * x) * n) * n) := by
      change -(n : ℝ)^2 * (Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x)) = _
      ring
    rw [heq]
    exact (hn.sin.neg.mul_const (n : ℝ)).const_mul (Real.sqrt (2 / Real.pi))
  · have heq : -(n : ℝ)^2 * eig true n x =
        Real.sqrt (2 / Real.pi) * (-Real.sin ((n : ℝ) * x) * n * n) := by
      change -(n : ℝ)^2 * (Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x)) = _
      ring
    rw [heq]
    exact (hn.cos.mul_const (n : ℝ)).const_mul (Real.sqrt (2 / Real.pi))

lemma continuous_eig (d : Bool) (n : ℕ) : Continuous (eig d n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_eig d n x).continuousAt

lemma norm_eig_le (d : Bool) (n : ℕ) (x : ℝ) :
    ‖eig d n x‖ ≤ Real.sqrt (2 / Real.pi) := by
  have aux (z : ℝ) (hz : |z| ≤ 1) :
      ‖Real.sqrt (2 / Real.pi) * z‖ ≤ Real.sqrt (2 / Real.pi) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
  cases d
  · exact aux _ (Real.abs_cos_le_one _)
  · exact aux _ (Real.abs_sin_le_one _)

noncomputable def coeff (d : Bool) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, w x * eig d n x

-- The endpoint data vanish in both integrations by parts.
lemma coeff_bound (d : Bool) {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖coeff d w n‖ ≤ C / (n : ℝ)^2 := by
  obtain ⟨hsmooth, a, b, ha, hab, hb, hzero⟩ := hw
  have zero_left : w =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [eventually_lt_nhds ha] with x hx
    exact hzero x (fun hm => (not_le_of_gt hx) hm.1)
  have zero_right : w =ᶠ[𝓝 Real.pi] 0 := by
    filter_upwards [eventually_gt_nhds hb] with x hx
    exact hzero x (fun hm => (not_le_of_gt hx) hm.2)
  have z0 : w 0 = 0 := zero_left.eq_of_nhds
  have zp : w Real.pi = 0 := zero_right.eq_of_nhds
  have dz0 : deriv w 0 = 0 := by simpa using zero_left.deriv_eq
  have dzp : deriv w Real.pi = 0 := by simpa using zero_right.deriv_eq
  have hw' : ContDiff ℝ 1 (deriv w) := by
    apply ContDiff.deriv' (n := 1)
    apply hsmooth.of_le
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hwd : ∀ x, HasDerivAt w (deriv w x) x :=
    fun x => (hsmooth.differentiable (by simp) x).hasDerivAt
  have hw'd : ∀ x, HasDerivAt (deriv w) (deriv (deriv w) x) x :=
    fun x => (hw'.differentiable (by simp) x).hasDerivAt
  have hc := hw'.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).bddAbove_image
    (f := fun x => ‖deriv (deriv w) x‖) hc.norm.continuousOn
  refine ⟨max M 0 * Real.sqrt (2 / Real.pi) * Real.pi, by positivity, ?_⟩
  intro n hn
  have he := continuous_eig d n
  have he' : Continuous (eigDeriv d n) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_eigDeriv d n x).continuousAt
  have ip1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hwd x) (fun x _ => hasDerivAt_eigDeriv d n x)
    ((hsmooth.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 Real.pi)
    (((continuous_const (y := -(n : ℝ)^2)).mul he).intervalIntegrable (μ := volume) 0 Real.pi)
  have ip2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hw'd x) (fun x _ => hasDerivAt_eig d n x)
    (hc.intervalIntegrable (μ := volume) 0 Real.pi) (he'.intervalIntegrable (μ := volume) 0 Real.pi)
  simp only [zp, z0, zero_mul, sub_zero, zero_sub] at ip1
  simp only [dzp, dz0, zero_mul, sub_zero, zero_sub] at ip2
  have ip :
      -(n : ℝ)^2 * coeff d w n = ∫ x in (0 : ℝ)..Real.pi, deriv (deriv w) x * eig d n x := by
    unfold coeff
    rw [← intervalIntegral.integral_const_mul]
    have heq (x : ℝ) :
        -(n : ℝ)^2 * (w x * eig d n x) = w x * (-(n : ℝ)^2 * eig d n x) := by ring
    simp only [heq, ip1, ip2, neg_neg]
  have hbound : ‖∫ x in (0 : ℝ)..Real.pi, deriv (deriv w) x * eig d n x‖ ≤
      max M 0 * Real.sqrt (2 / Real.pi) * Real.pi := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := Real.pi)
      (f := fun x => deriv (deriv w) x * eig d n x)
      (C := max M 0 * Real.sqrt (2 / Real.pi)) (by
        intro x hx
        rw [uIoc_of_le Real.pi_pos.le] at hx
        rw [norm_mul]
        exact mul_le_mul
          ((hM ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩).trans (le_max_left _ _))
          (norm_eig_le d n x) (norm_nonneg _) (le_max_right _ _))
    simpa only [sub_zero, abs_of_pos Real.pi_pos] using hh
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)^2)).2
  rw [mul_comm, ← abs_of_nonneg (sq_nonneg (n : ℝ)), ← Real.norm_eq_abs,
    ← norm_neg ((n : ℝ)^2), ← norm_mul, ip]
  exact hbound

lemma integral_local_of_vanishes {w : ℝ → ℝ} (hw : Continuous w)
    {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi)
    (hl : ∀ x ≤ a, w x = 0) (hr : ∀ x ≥ b, w x = 0) :
    ∫ x in (0 : ℝ)..Real.pi, w x = ∫ x in a..b, w x := by
  have h0 : (∫ x in (0 : ℝ)..a, w x) = 0 := by
    calc
      _ = ∫ x in (0 : ℝ)..a, (0 : ℝ) := intervalIntegral.integral_congr (by
        rw [uIcc_of_le ha.le]
        exact fun x hx => hl x hx.2)
      _ = 0 := intervalIntegral.integral_zero
  have h1 : (∫ x in b..Real.pi, w x) = 0 := by
    calc
      _ = ∫ x in b..Real.pi, (0 : ℝ) := intervalIntegral.integral_congr (by
        rw [uIcc_of_le hb.le]
        exact fun x hx => hr x hx.1)
      _ = 0 := intervalIntegral.integral_zero
  have h01 := intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable (μ := volume) 0 a) (hw.intervalIntegrable (μ := volume) a b)
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable (μ := volume) 0 b) (hw.intervalIntegrable (μ := volume) b Real.pi)
  linarith

lemma vanish_of_local_energy {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi)
    (he : (∫ x in (0 : ℝ)..Real.pi, g x * g x) = ∫ x in a..b, g x * g x)
    {y : ℝ} (hy : y ∈ Icc 0 a) : g y = 0 := by
  have hcont : Continuous (fun x => g x * g x) := hg.mul hg
  have h01 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 b) (hcont.intervalIntegrable (μ := volume) b Real.pi)
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hb.le
    (f := fun x => g x * g x) (fun x _ => mul_self_nonneg _)
  by_contra! hne
  have hpos := intervalIntegral.integral_pos ha hcont.continuousOn
    (fun x _ => mul_self_nonneg (g x)) ⟨y, hy, mul_self_pos.mpr hne⟩
  linarith

noncomputable def testBump : ContDiffBump (Real.pi / 4) where
  rIn := Real.pi / 32
  rOut := Real.pi / 16
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.pi_pos]

lemma testBump_left (x : ℝ) (hx : x ≤ Real.pi / 8) : testBump x = 0 := by
  apply testBump.zero_of_le_dist
  change Real.pi / 16 ≤ dist x (Real.pi / 4)
  rw [Real.dist_eq, abs_of_neg (by linarith [Real.pi_pos] : x - Real.pi / 4 < 0)]
  linarith [Real.pi_pos]

lemma testBump_right (x : ℝ) (hx : Real.pi * 3 / 8 ≤ x) : testBump x = 0 := by
  apply testBump.zero_of_le_dist
  change Real.pi / 16 ≤ dist x (Real.pi / 4)
  rw [Real.dist_eq, abs_of_pos (by linarith [Real.pi_pos] : 0 < x - Real.pi / 4)]
  linarith [Real.pi_pos]

lemma testBump_supported :
    ∀ x, x ∉ Icc (Real.pi / 8) (Real.pi * 3 / 8) → testBump x = 0 := by
  intro x hx
  simp only [mem_Icc, not_and_or, not_le] at hx
  exact hx.elim (fun h => testBump_left x h.le) (fun h => testBump_right x h.le)

lemma testBump_smooth : IsSmoothCompactlySupportedInIoo testBump := by
  refine ⟨testBump.contDiff, Real.pi / 8, Real.pi * 3 / 8, ?_, ?_, ?_, testBump_supported⟩ <;>
    linarith [Real.pi_pos]

lemma testBump_center : testBump (Real.pi / 4) = 1 := by
  apply testBump.one_of_mem_closedBall
  simp [testBump]
  positivity

noncomputable def freq (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ)

noncomputable def weight (k : ℕ) : ℝ := freq k ^ 2

lemma one_le_freq (k : ℕ) : 1 ≤ freq k := by
  unfold freq
  exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))

lemma freq_pos (k : ℕ) : 0 < freq k := zero_lt_one.trans_le (one_le_freq k)

lemma weight_pos (k : ℕ) : 0 < weight k := pow_pos (freq_pos k) 2

lemma summable_majorant (C : ℝ) : Summable (fun k => C * freq k ^ (-(3 / 2) : ℝ)) := by
  apply Summable.mul_left
  exact (summable_nat_add_iff (f := fun k => (k : ℝ) ^ (-(3 / 2) : ℝ)) 1).2
    (Real.summable_nat_rpow.2 (by norm_num))

lemma weighted_bound {C c t : ℝ} (hC : 0 ≤ C) {k : ℕ}
    (hc : ‖c‖ ≤ C / weight k) (ht : t ≤ 1 / 4) :
    weight k ^ t * ‖c‖ ≤ C * freq k ^ (-(3 / 2) : ℝ) := by
  calc
    _ ≤ weight k ^ t * (C / weight k) :=
      mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (weight_pos k).le _)
    _ = C * freq k ^ (2 * t - 2) := by
      rw [Real.rpow_sub (freq_pos k), Real.rpow_mul (freq_pos k).le, Real.rpow_two]
      unfold weight
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_freq k) (by linarith)) hC

noncomputable def cseries (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k, (weight k : ℂ) ^ z * (c k : ℂ)

lemma cseries_ofReal (c : ℕ → ℝ) (t : ℝ) :
    cseries c (t : ℂ) = ((∑' k, weight k ^ t * c k : ℝ) : ℂ) := by
  simp only [cseries, Complex.ofReal_tsum, Complex.ofReal_mul,
    Complex.ofReal_cpow (weight_pos _).le]

lemma analytic_cseries {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k, ‖c k‖ ≤ C / weight k) :
    AnalyticOnNhd ℂ (cseries c) {z | z.re < 1 / 4} := by
  have ho : IsOpen {z : ℂ | z.re < 1 / 4} := isOpen_lt Complex.continuous_re continuous_const
  apply DifferentiableOn.analyticOnNhd _ ho
  have hu := tendstoUniformlyOn_tsum
    (f := fun k (z : ℂ) => (weight k : ℂ) ^ z * (c k : ℂ))
    (s := {z : ℂ | z.re < 1 / 4}) (summable_majorant C) (by
      intro k z hz
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (weight_pos k), Complex.norm_real]
      exact weighted_bound hC (hc k) (le_of_lt hz))
  apply hu.tendstoLocallyUniformlyOn.differentiableOn _ ho
  filter_upwards [] with ns
  apply DifferentiableOn.fun_sum
  intro k _
  apply Differentiable.differentiableOn
  have hne : (weight k : ℂ) ≠ 0 := by exact_mod_cast (weight_pos k).ne'
  simp only [Complex.cpow_def_of_ne_zero hne]
  exact (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).mul_const _

-- Complexifying the exponent extends the zeros on a real interval to the half-plane.
lemma cseries_eq_zero_on_halfPlane {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k, ‖c k‖ ≤ C / weight k)
    (hz : ∀ t : ℝ, 0 < t → t < 1 / 8 → ∑' k, weight k ^ t * c k = 0) :
    ∀ t : ℝ, t < 1 / 4 → ∑' k, weight k ^ t * c k = 0 := by
  have hpre : IsPreconnected {z : ℂ | z.re < 1 / 4} :=
    (convex_halfSpace_lt (Complex.reCLM.toLinearMap.isLinear) (1 / 4)).isPreconnected
  have htend : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[{(0 : ℂ)}ᶜ] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · have hcont : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      simpa using (show t ≠ 0 from (show 0 < t from ht).ne')
  have hfw : ∃ᶠ z in 𝓝[{(0 : ℂ)}ᶜ] (0 : ℂ), cseries c z = 0 := by
    apply htend.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 8 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    rw [cseries_ofReal, hz t ht ht', Complex.ofReal_zero]
  have hall := (analytic_cseries hC hc).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hpre (show (0 : ℂ) ∈ {z : ℂ | z.re < 1 / 4} by norm_num) hfw
  intro t ht
  have h := hall (show (t : ℂ) ∈ {z : ℂ | z.re < 1 / 4} from ht)
  simpa only [cseries_ofReal, Pi.zero_apply, ← Complex.ofReal_zero, Complex.ofReal_inj] using h

-- Negative integer exponents keep the first weight equal to one and suppress the tail.
lemma first_coeff_eq_zero {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k, ‖c k‖ ≤ C / weight k)
    (hz : ∀ t : ℝ, 0 < t → t < 1 / 8 → ∑' k, weight k ^ t * c k = 0) :
    c 0 = 0 := by
  have hall := cseries_eq_zero_on_halfPlane hC hc hz
  have hs : Summable (fun k => ‖c k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_majorant C)
    simpa only [Real.rpow_zero, one_mul] using weighted_bound hC (hc k)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hs' : Summable (fun k => ‖c (k + 1)‖) := (summable_nat_add_iff 1).2 hs
  have ht (m : ℕ) := hall (-(m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m] : -(m : ℝ) < 1 / 4)
  have hle (k m : ℕ) : weight (k + 1) ^ (-(m : ℝ)) ≤ (1 / 4 : ℝ)^m := by
    have hbase : (4 : ℝ) ≤ weight (k + 1) := by
      have hn : (2 : ℝ) ≤ freq (k + 1) := by
        unfold freq
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      unfold weight
      nlinarith [sq_nonneg (freq (k + 1) - 2)]
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4) hbase
      (neg_nonpos.mpr (Nat.cast_nonneg m))
    rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast, ← inv_pow,
      show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] at h
  have hnorm (m : ℕ) :
      ‖c 0‖ ≤ (1 / 4 : ℝ)^m * ∑' k, ‖c (k + 1)‖ := by
    let f : ℕ → ℝ := fun k => weight k ^ (-(m : ℝ)) * c k
    have hf : Summable (fun k => ‖f k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_majorant C)
      simpa only [f, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos k).le _)]
        using weighted_bound hC (hc k) (show -(m : ℝ) ≤ 1 / 4 by linarith [Nat.cast_nonneg (α := ℝ) m])
    have h0 := hf.of_norm.sum_add_tsum_nat_add 1
    have hsplit : c 0 + ∑' k, f (k + 1) = 0 := by
      have hzero : f 0 = c 0 := by norm_num [f, weight, freq]
      have hfzero : ∑' k, f k = 0 := ht m
      simpa only [hfzero, Finset.sum_range_one, hzero] using h0
    have heq : c 0 = -(∑' k, f (k + 1)) := eq_neg_of_add_eq_zero_left hsplit
    have hft : Summable (fun k => ‖f (k + 1)‖) := (summable_nat_add_iff 1).2 hf
    rw [heq, norm_neg]
    refine (norm_tsum_le_tsum_norm hft).trans
      ((hft.tsum_le_tsum (fun k => ?_) (hs'.mul_left _)).trans_eq tsum_mul_left)
    change ‖weight (k + 1) ^ (-(m : ℝ)) * c (k + 1)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos _).le _)]
    exact mul_le_mul_of_nonneg_right (hle k m) (norm_nonneg _)
  have hlim : Tendsto (fun m : ℕ => (1 / 4 : ℝ)^m * ∑' k, ‖c (k + 1)‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (∑' k, ‖c (k + 1)‖)
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hnorm)

noncomputable def frac (d : Bool) (s : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k, weight k ^ s * (coeff d w (k + 1) * eig d (k + 1) x)

lemma frac_dir (s : ℝ) (w : ℝ → ℝ) : frac true s w = specFracDir s w := by
  funext x
  unfold frac specFracDir
  apply tsum_congr
  intro k
  rw [← mul_assoc]
  rfl

lemma frac_neu (s : ℝ) (w : ℝ → ℝ) : frac false s w = specFracNeu s w := by
  funext x
  unfold frac specFracNeu
  apply tsum_congr
  intro k
  rw [← mul_assoc]
  rfl

lemma continuous_frac_of_bound (d : Bool) (s : ℝ) (w : ℝ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ k x, ‖coeff d w (k + 1) * eig d (k + 1) x‖ ≤ C / weight k)
    (hs : s ≤ 1 / 4) : Continuous (frac d s w) := by
  refine continuous_tsum ?_ (summable_majorant C) ?_
  · intro k
    exact continuous_const.mul (continuous_const.mul (continuous_eig d (k + 1)))
  · intro k x
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos k).le _)]
    exact weighted_bound hC (hbound k x) hs

lemma eig_one_pos (d : Bool) {x : ℝ} (hx : 0 < x) (hx' : x < Real.pi / 2) :
    0 < eig d 1 x := by
  have hscale : 0 < Real.sqrt (2 / Real.pi) := by positivity
  cases d
  · change 0 < Real.sqrt (2 / Real.pi) * Real.cos ((1 : ℕ) * x)
    simp only [Nat.cast_one, one_mul]
    exact mul_pos hscale (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx'⟩)
  · change 0 < Real.sqrt (2 / Real.pi) * Real.sin ((1 : ℕ) * x)
    simp only [Nat.cast_one, one_mul]
    exact mul_pos hscale (Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos]))

lemma testBump_coeff_pos (d : Bool) : 0 < coeff d testBump 1 := by
  unfold coeff
  refine intervalIntegral.integral_pos Real.pi_pos ?_ ?_ ?_
  · exact (testBump_smooth.1.continuous.mul (continuous_eig d 1)).continuousOn
  · intro x _
    by_cases hx : x ∈ Icc (Real.pi / 8) (Real.pi * 3 / 8)
    · exact mul_nonneg testBump.nonneg
        (eig_one_pos d (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])).le
    · rw [testBump_supported x hx, zero_mul]
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [testBump_center, one_mul]
    exact eig_one_pos d (by positivity) (by linarith [Real.pi_pos])

lemma not_testBump_identities (d : Bool) :
    ¬ (∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in (0 : ℝ)..Real.pi, testBump x * frac d s testBump x =
        ∫ x in (0 : ℝ)..Real.pi, frac d (s / 2) testBump x * frac d (s / 2) testBump x) ∧
      (∫ x in (Real.pi / 8)..(Real.pi * 3 / 8), testBump x * frac d s testBump x =
        ∫ x in (Real.pi / 8)..(Real.pi * 3 / 8),
          frac d (s / 2) testBump x * frac d (s / 2) testBump x)) := by
  intro h
  obtain ⟨C, hC, hcoef⟩ := coeff_bound d testBump_smooth
  let B := C * Real.sqrt (2 / Real.pi)
  have hB : 0 ≤ B := mul_nonneg hC (Real.sqrt_nonneg _)
  have hbound (k : ℕ) (x : ℝ) :
      ‖coeff d testBump (k + 1) * eig d (k + 1) x‖ ≤ B / weight k := by
    rw [norm_mul]
    refine (mul_le_mul (hcoef (k + 1) (Nat.succ_pos k)) (norm_eig_le d (k + 1) x)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    change (C / weight k) * Real.sqrt (2 / Real.pi) = _
    unfold B
    ring
  let y := Real.pi / 16
  let c : ℕ → ℝ := fun k => coeff d testBump (k + 1) * eig d (k + 1) y
  have hfirst : c 0 = 0 := by
    apply first_coeff_eq_zero hB (fun k => hbound k y)
    intro t ht ht'
    have ha : 0 < Real.pi / 8 := by positivity
    have hb : Real.pi * 3 / 8 < Real.pi := by linarith [Real.pi_pos]
    have hct := continuous_frac_of_bound d t testBump hB hbound (by linarith)
    have hcs := continuous_frac_of_bound d (2 * t) testBump hB hbound (by linarith)
    have hlocal := integral_local_of_vanishes
      (w := fun x => testBump x * frac d (2 * t) testBump x)
      (testBump_smooth.1.continuous.mul hcs)
      ha hb
      (fun x hx => by rw [testBump_left x hx, zero_mul])
      (fun x hx => by rw [testBump_right x hx, zero_mul])
    obtain ⟨hg, hl⟩ := h (2 * t) (by positivity) (by linarith)
    rw [show 2 * t / 2 = t by ring] at hg hl
    exact vanish_of_local_energy hct ha hb
      (hg.symm.trans (hlocal.trans hl))
      (show y ∈ Icc 0 (Real.pi / 8) from
        ⟨by dsimp [y]; positivity, by dsimp [y]; linarith [Real.pi_pos]⟩)
  exact (mul_pos (testBump_coeff_pos d)
    (eig_one_pos d (by dsimp [y]; positivity) (by dsimp [y]; linarith [Real.pi_pos]))).ne' hfirst

end Mo388559

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388559.main) := by
  open Mo388559 in
  intro h
  have ha : 0 < Real.pi / 8 := by positivity
  have hab : Real.pi / 8 < Real.pi * 3 / 8 := by linarith [Real.pi_pos]
  have hb : Real.pi * 3 / 8 < Real.pi := by linarith [Real.pi_pos]
  rcases h with h | h
  · apply not_testBump_identities true
    intro s hs hs'
    simpa only [frac_dir] using
      h s hs hs' _ _ ha hab hb _ _ testBump_smooth testBump_smooth testBump_supported
  · apply not_testBump_identities false
    intro s hs hs'
    simpa only [frac_neu] using
      h s hs hs' _ _ ha hab hb _ _ testBump_smooth testBump_smooth testBump_supported
