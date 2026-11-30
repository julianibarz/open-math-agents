import OMAStatements.S_mo_492299
/- References:
Ali Taghavi, Existence of normal element whose spectrum coincides with a realizable spectrum (2025), https://mathoverflow.net/questions/492299
John von Neumann, von Neumann inequality (1951), https://en.wikipedia.org/wiki/Von_Neumann%27s_inequality
Mathlib contributors, Weierstrass polynomial approximation, https://leanprover-community.github.io/mathlib4_docs/find/?pattern=exists_polynomial_near_continuousMap
Mathlib contributors, Cauchy power series on a disk, https://leanprover-community.github.io/mathlib4_docs/find/?pattern=DifferentiableOn.hasFPowerSeriesOnBall
Mathlib contributors, continuous functional calculus, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.html
Open Math Agents, bounded product coordinate map, .oma/swarm/related/files/mo-35207.lean
-/

-- Problem: mo-492299 (statement written in this run, statements/mo-492299.lean)
-- Credit: @julianibarz

open Set Filter Topology Polynomial unitInterval
open scoped ENNReal NNReal Polynomial Matrix.Norms.L2Operator

namespace MO492299
noncomputable section

def graphPoint (r : ℝ) : ℂ := ⟨r, Real.sin r⁻¹⟩

/-- The closure of the oscillating graph includes the vertical limit segment. -/
def curve : Set ℂ := closure (insert 0 (graphPoint '' Ioc (0 : ℝ) 1))

theorem graphPoint_mem {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : graphPoint r ∈ curve :=
  subset_closure (Or.inr ⟨r, hr, rfl⟩)

theorem zero_mem_curve : 0 ∈ curve := subset_closure (Or.inl rfl)

theorem curve_re_nonneg {z : ℂ} (hz : z ∈ curve) : 0 ≤ z.re := by
  apply closure_minimal _ (isClosed_le continuous_const Complex.continuous_re) hz
  rintro w (rfl | ⟨r, hr, rfl⟩)
  · norm_num
  · exact hr.1.le

theorem curve_norm_le {z : ℂ} (hz : z ∈ curve) : ‖z‖ ≤ 2 := by
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const) hz
  rintro w (rfl | ⟨r, hr, rfl⟩)
  · norm_num
  have hsum : graphPoint r = (r : ℂ) + (Real.sin r⁻¹ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp only [graphPoint, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  rw [hsum]
  calc
    _ ≤ ‖(r : ℂ)‖ + ‖(Real.sin r⁻¹ : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = r + |Real.sin r⁻¹| := by simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    _ ≤ 2 := by linarith [abs_le.mpr ⟨Real.neg_one_le_sin r⁻¹, Real.sin_le_one r⁻¹⟩, hr.2]

theorem curve_im {z : ℂ} (hz : z ∈ curve) (hp : 0 < z.re) :
    z.im = Real.sin z.re⁻¹ := by
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  have hre := (Complex.continuous_re.tendsto z).comp hlim
  have him := (Complex.continuous_im.tendsto z).comp hlim
  have hsin : Tendsto (fun n => Real.sin (q n).re⁻¹) atTop (𝓝 (Real.sin z.re⁻¹)) :=
    (Real.continuous_sin.tendsto _).comp (hre.inv₀ hp.ne')
  have hpos : ∀ᶠ n in atTop, 0 < (q n).re := hre.eventually (lt_mem_nhds hp)
  apply tendsto_nhds_unique him
  apply hsin.congr'
  filter_upwards [hpos] with n hn
  rcases hq n with h0 | ⟨r, _, hr⟩
  · simp [h0] at hn
  · simp [← hr, graphPoint]

theorem arbitrarily_small_sine_value {a c : ℝ} (ha : 0 < a) (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∃ x ∈ Ioo (0 : ℝ) a, Real.sin x⁻¹ = c := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((a⁻¹ - Real.arcsin c) / (2 * Real.pi))
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlt : a⁻¹ < Real.arcsin c + (n : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ hπ).1 hn
    linarith
  have hr : 0 < Real.arcsin c + (n : ℝ) * (2 * Real.pi) := (inv_pos.2 ha).trans hlt
  refine ⟨_, ⟨inv_pos.2 hr, ?_⟩, ?_⟩
  · simpa using (inv_lt_inv₀ hr (inv_pos.2 ha)).2 hlt
  · rw [inv_inv, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hc.1 hc.2]

end
end MO492299

namespace MO492299
noncomputable section

def realPart {A : Type*} [CStarAlgebra A] (a : A) : A := (2 : ℂ)⁻¹ • (a + star a)

theorem realPart_cfc {A : Type*} [CStarAlgebra A] {a : A} (ha : IsStarNormal a) :
    realPart a = cfc (fun z : ℂ => (z.re : ℂ)) a := by
  have hfun : (fun z : ℂ => (z.re : ℂ)) =
      fun z : ℂ => (2 : ℂ)⁻¹ * (id z + star (id z)) := by
    funext z
    simp only [id_eq, Complex.star_def]
    rw [Complex.add_conj]
    push_cast
    ring
  rw [hfun, cfc_const_mul _ _ _ (by fun_prop), cfc_add a id (fun z => star (id z)),
    cfc_star, cfc_id ℂ a ha, realPart]

theorem realPart_norm_max {A : Type*} [CStarAlgebra A] [Nontrivial A]
    {a : A} (ha : IsStarNormal a) (hsp : spectrum ℂ a ⊆ curve) :
    ∃ z ∈ spectrum ℂ a, (∀ w ∈ spectrum ℂ a, w.re ≤ z.re) ∧ ‖realPart a‖ = z.re := by
  obtain ⟨z, hz, hmax⟩ := (spectrum.isCompact a).exists_isMaxOn (spectrum.nonempty a)
    Complex.continuous_re.continuousOn
  have hzp := curve_re_nonneg (hsp hz)
  refine ⟨z, hz, fun w hw => hmax hw, ?_⟩
  rw [realPart_cfc ha]
  apply le_antisymm
  · apply norm_cfc_le hzp
    intro w hw
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (curve_re_nonneg (hsp hw))]
    exact hmax hw
  · have hm : (z.re : ℂ) ∈ spectrum ℂ (cfc (fun z : ℂ => (z.re : ℂ)) a) := by
      rw [cfc_map_spectrum _ _ ha (by fun_prop)]
      exact ⟨z, hz, rfl⟩
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzp] using spectrum.norm_le_norm_of_mem hm

open unitInterval

/-- At the last zero of the largest spectral real part, select a height absent
from the finite fiber spectrum. The oscillations force a nearby eigenvalue
at that height, contradicting openness of invertibility. -/
theorem normal_path_axis {n : ℕ} (f : C(unitInterval, Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
    (h0 : f 0 = 0) (hn : ∀ t, IsStarNormal (f t)) (hs : ∀ t, spectrum ℂ (f t) ⊆ curve) :
    ∀ t, realPart (f t) = 0 := by
  let F : unitInterval → ℝ := fun t => ‖realPart (f t)‖
  have hF : Continuous F := by
    change Continuous fun t => ‖(2 : ℂ)⁻¹ • (f t + star (f t))‖
    fun_prop
  have hF0 : F 0 = 0 := by simp [F, h0, realPart]
  intro t
  by_contra ht
  have hFt : 0 < F t := norm_pos_iff.mpr ht
  let S : Set unitInterval := {s | s ≤ t ∧ F s = 0}
  have hS : IsCompact S := (isClosed_le continuous_id continuous_const).inter
    (isClosed_eq hF continuous_const) |>.isCompact
  have hSn : S.Nonempty := ⟨0, unitInterval.nonneg t, hF0⟩
  obtain ⟨s, hsS, hmax⟩ := hS.exists_isMaxOn hSn continuous_id.continuousOn
  have hst : s < t := lt_of_le_of_ne hsS.1 (fun eq => hFt.ne' (eq ▸ hsS.2))
  have hspos : ∀ u ∈ Ioc s t, 0 < F u := by
    intro u hu
    exact lt_of_le_of_ne (norm_nonneg _) (fun he =>
      (not_lt_of_ge (hmax (show u ∈ S from ⟨hu.2, he.symm⟩))) hu.1)
  let E := spectrum ℂ (f s)
  have hE : E.Finite := Matrix.finite_spectrum _
  obtain ⟨c, hc, hcs⟩ : ∃ c ∈ Ioo (-1 : ℝ) 1, (⟨0, c⟩ : ℂ) ∉ E := by
    have hpre : ((fun c : ℝ => (⟨0,c⟩ : ℂ)) ⁻¹' E).Finite :=
      hE.preimage (by
        intro x hx y hy hxy
        exact congrArg Complex.im hxy)
    exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finite hpre
  let w : ℂ := ⟨0, c⟩
  have hnot : w ∉ spectrum ℂ (f s) := hcs
  have hd : Continuous (fun q : unitInterval × ℂ =>
      ((algebraMap ℂ (Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) q.2 - f q.1).det) := by
    apply Continuous.matrix_det
    fun_prop
  have hdet : ((algebraMap ℂ (Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) w - f s).det ≠ 0 := by
    simpa [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] using hnot
  obtain ⟨δ, hδ, hdδ⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hd continuous_const)
    (s,w) hdet
  let v : unitInterval := ⟨(s : ℝ) + min (δ / 2) (((t : ℝ) - s) / 2), by
    have hh : 0 ≤ min (δ / 2) (((t : ℝ) - s) / 2) := by
      apply le_min <;> linarith [show (s : ℝ) < t from hst]
    constructor
    · linarith [unitInterval.nonneg s]
    · linarith [min_le_right (δ / 2) (((t : ℝ) - s) / 2), unitInterval.le_one t,
        show (s : ℝ) < t from hst]⟩
  have hsv : s < v := by
    change (s : ℝ) < _
    dsimp [v]
    have : 0 < min (δ / 2) (((t : ℝ) - s) / 2) := lt_min (by linarith)
      (by linarith [show (s : ℝ) < t from hst])
    linarith
  have hvt : v ≤ t := by
    change (v : ℝ) ≤ (t : ℝ)
    dsimp [v]
    linarith [min_le_right (δ / 2) (((t : ℝ) - s) / 2), show (s : ℝ) < t from hst]
  obtain ⟨x, hx, hsin⟩ := arbitrarily_small_sine_value (lt_min (hspos v ⟨hsv, hvt⟩) hδ)
    (Ioo_subset_Icc_self hc)
  obtain ⟨u, hu, huF⟩ := (intermediate_value_Icc hsv.le hF.continuousOn) (show x ∈ Icc (F s) (F v) from
    ⟨hsS.2 ▸ hx.1.le, (hx.2.trans_le (min_le_left _ _)).le⟩)
  obtain ⟨z, hz, _, hzF⟩ := realPart_norm_max (hn u) (hs u)
  have hre : z.re = x := hzF.symm.trans huF
  have him : z.im = c := by rw [curve_im (hs u hz) (hre ▸ hx.1), hre, hsin]
  have hzdist : dist z w < δ := by
    rw [Complex.dist_eq]
    have he : z - w = (x : ℂ) := by
      apply Complex.ext
      · simp [w, hre]
      · simp [w, him]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.trans_le (min_le_right _ _)
  have hudist : dist u s < δ := by
    change dist (u : ℝ) (s : ℝ) < δ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (u : ℝ) from hu.1))]
    have huv : (u : ℝ) ≤ v := hu.2
    dsimp [v] at huv
    linarith [min_le_left (δ / 2) (((t : ℝ) - s) / 2)]
  have hδm : (u,z) ∈ Metric.ball (s,w) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hudist hzdist
  have hh := hdδ hδm
  have hz' : ((algebraMap ℂ (Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) z - f u).det = 0 := by
    simpa [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] using hz
  exact hh hz'

end
end MO492299

namespace MO492299
noncomputable section

theorem holomorphic_polynomial_approx {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z - f z‖ < ε := by
  let r : ℝ≥0 := ⟨(R + 1) / 2, by linarith⟩
  let s : ℝ≥0 := ⟨((r : ℝ) + 1) / 2, by dsimp [r]; linarith⟩
  have hrR : (r : ℝ) < R := by change (R + 1) / 2 < R; linarith
  have hrpos : 0 < r := by change 0 < (R + 1) / 2; linarith
  have hs1 : (1 : ℝ) < s := by change 1 < ((R + 1) / 2 + 1) / 2; linarith
  have hsr : s < r := by change ((R + 1) / 2 + 1) / 2 < (R + 1) / 2; linarith
  have H := (hf.mono (Metric.closedBall_subset_ball hrR)).hasFPowerSeriesOnBall hrpos
  obtain ⟨a, ha, C, hC, htail⟩ := H.uniform_geometric_approx (ENNReal.coe_lt_coe.2 hsr)
  have hlim : Tendsto (fun n : ℕ => C * a ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.le ha.2)
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  let T := cauchyPowerSeries f (0 : ℂ) (r : ℝ)
  let p : ℂ[X] := ∑ i ∈ Finset.range n, monomial i (T i (fun _ => 1))
  refine ⟨p, ?_⟩
  intro z hz
  have hz' : z ∈ Metric.ball (0 : ℂ) (s : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt hs1
  have hh := (htail z hz' n).trans_lt hn
  rw [zero_add] at hh
  rw [norm_sub_rev] at hh
  have hp : p.eval z = T.partialSum n z := by
    change (∑ i ∈ Finset.range n, monomial i (T i (fun _ => 1))).eval z = _
    rw [Polynomial.eval_finsetSum, FormalMultilinearSeries.partialSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial]
    rw [← show (fun _ : Fin i => z • (1 : ℂ)) = (fun _ => z) by simp]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp [smul_eq_mul, mul_comm]
  rw [hp]
  exact hh

end
end MO492299

namespace MO492299
noncomputable section

/-- The normalized logarithm sends the disk close to the real unit interval.
Approximate it by a polynomial and subtract the constant term. -/
theorem squeeze_disk {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], p.eval 0 = 0 ∧ ‖p.eval 1 - 1‖ < ε ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ u ∈ Icc (0 : ℝ) 1, ‖p.eval z - (u : ℂ)‖ < ε := by
  let L := (Real.log 2 + Real.pi + 1) / (ε / 2)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  have hLε : Real.log 2 + Real.pi < L * (ε / 2) := by
    dsimp [L]
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  let r := 1 - Real.exp (-L)
  have hr : 0 < r := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.mpr hL))
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  let g : ℂ → ℂ := fun z => ((-L⁻¹ : ℝ) : ℂ) * Complex.log (1 - (r : ℂ) * z)
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r⁻¹) := by
    intro z hz
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa [mul_comm] using (lt_div_iff₀ hr).1 (show ‖z‖ < 1 / r by simpa [one_div] using hz)
    have hslit : 1 - (r : ℂ) * z ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simp only [Complex.sub_re, Complex.one_re]
      exact sub_pos.2 ((Complex.re_le_norm _).trans_lt hnorm)
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_mul
    exact (Complex.differentiableAt_log hslit).comp z
      (show DifferentiableAt ℂ (fun w : ℂ => 1 - (r : ℂ) * w) z by fun_prop)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by
    have harg : 1 - (r : ℂ) * 1 = (Real.exp (-L) : ℂ) := by
      rw [mul_one]
      change 1 - ((1 - Real.exp (-L) : ℝ) : ℂ) = _
      push_cast
      ring
    dsimp [g]
    rw [harg, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, ← Complex.ofReal_mul]
    norm_cast
    field_simp
  have hnear (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ∃ u ∈ Icc (0 : ℝ) 1, ‖g z - (u : ℂ)‖ < ε / 2 := by
    let a := 1 - (r : ℂ) * z
    have hraz : ‖(r : ℂ) * z‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa using mul_le_mul_of_nonneg_left hz hr.le
    have ha1 : Real.exp (-L) ≤ ‖a‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z)
      rw [norm_one] at h
      change 1 - ‖(r : ℂ) * z‖ ≤ ‖a‖ at h
      dsimp [r] at hraz
      linarith
    have ha2 : ‖a‖ ≤ 2 := by
      have h := norm_sub_le (1 : ℂ) ((r : ℂ) * z)
      rw [norm_one] at h
      change ‖a‖ ≤ 1 + ‖(r : ℂ) * z‖ at h
      linarith
    have hlog1 : -L ≤ Real.log ‖a‖ := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-L)) ha1
    have hlog2 : Real.log ‖a‖ ≤ Real.log 2 :=
      Real.log_le_log ((Real.exp_pos _).trans_le ha1) ha2
    have hre : (g z).re = -Real.log ‖a‖ / L := by
      simp only [g, a, Complex.re_ofReal_mul, Complex.log_re, div_eq_mul_inv, neg_mul]
      ring
    have him : (g z).im = -a.arg / L := by
      simp only [g, a, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.log_im, zero_mul, add_zero, div_eq_mul_inv, neg_mul]
      ring
    have hgr1 : (g z).re ≤ 1 := by
      rw [hre, div_le_iff₀ hL]
      linarith
    have hgr2 : -(Real.log 2 / L) ≤ (g z).re := by
      rw [hre, ← neg_div, div_le_div_iff_of_pos_right hL]
      linarith
    have hgi : |(g z).im| ≤ Real.pi / L := by
      rw [him, abs_div, abs_neg, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi a) hL.le
    let u := max 0 (g z).re
    refine ⟨u, ⟨le_max_left _ _, max_le (by norm_num) hgr1⟩, ?_⟩
    have hu : |(g z).re - u| ≤ Real.log 2 / L := by
      by_cases h : 0 ≤ (g z).re
      · simp [u, max_eq_right h, div_nonneg hl2 hL.le]
      · simp only [u, max_eq_left (le_of_not_ge h), sub_zero, abs_of_neg (lt_of_not_ge h)]
        linarith
    calc
      ‖g z - (u : ℂ)‖ ≤ |(g z).re - u| + |(g z).im| := by
        simpa only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          sub_zero] using Complex.norm_le_abs_re_add_abs_im (g z - (u : ℂ))
      _ ≤ Real.log 2 / L + Real.pi / L := add_le_add hu hgi
      _ < ε / 2 := by
        rw [← add_div, div_lt_iff₀ hL, mul_comm]
        exact hLε
  obtain ⟨q, hq⟩ := holomorphic_polynomial_approx (one_lt_inv₀ hr |>.2 hr1) hg (show 0 < ε/4 by positivity)
  let p := q - Polynomial.C (q.eval 0)
  have herr0 : ‖q.eval 0‖ < ε / 4 := by simpa [hg0] using hq 0 (by norm_num)
  have herr (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖p.eval z - g z‖ < ε / 2 := by
    have he : p.eval z - g z = (q.eval z - g z) + (-q.eval 0) := by
      simp [p]
      ring
    rw [he]
    exact (norm_add_le _ _).trans_lt (by rw [norm_neg]; linarith [hq z hz])
  refine ⟨p, by simp [p], ?_, ?_⟩
  · have hh := herr 1 (by simp)
    rw [hg1] at hh
    linarith
  · intro z hz
    obtain ⟨u, hu, hgu⟩ := hnear z hz
    refine ⟨u, hu, ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith [herr z hz])

end
end MO492299

namespace MO492299
noncomputable section

theorem curve_near_path {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Path (0 : ℂ) (graphPoint 1),
      ∀ t : unitInterval, ∃ w ∈ curve, ‖γ t - w‖ < ε := by
  obtain ⟨a, ha, hasin⟩ := arbitrarily_small_sine_value
    (lt_min hε zero_lt_one) (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
  have ha1 : a < 1 := ha.2.trans_le (min_le_right _ _)
  have hae : a < ε := ha.2.trans_le (min_le_left _ _)
  let r : unitInterval → ℝ := fun t => a + (1 - a) * (t : ℝ)
  have hr : Continuous r := by unfold r; fun_prop
  have hrI (t : unitInterval) : r t ∈ Ioc (0 : ℝ) 1 := by
    have hpos := mul_nonneg (sub_nonneg.mpr ha1.le) (unitInterval.nonneg t)
    have hup := mul_le_mul_of_nonneg_left (unitInterval.le_one t) (sub_nonneg.mpr ha1.le)
    constructor <;> dsimp [r] <;> linarith [ha.1]
  let ζ : Path (graphPoint a) (graphPoint 1) :=
    { toFun := fun t => graphPoint (r t)
      continuous_toFun := by
        have hinv : Continuous fun t => (r t)⁻¹ :=
          hr.inv₀ (fun t => (hrI t).1.ne')
        have hcont : Continuous (fun t => Real.sin ((r t)⁻¹)) := Real.continuous_sin.comp hinv
        have hsum : (fun t => graphPoint (r t)) = fun t => ((r t : ℝ) : ℂ) +
            ((Real.sin ((r t)⁻¹) : ℝ) : ℂ) * Complex.I := by
          funext t
          apply Complex.ext <;> simp only [graphPoint, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
        rw [hsum]
        fun_prop
      source' := by simp [r]
      target' := by
        have h : r 1 = 1 := by simp [r]
        simp [h] }
  refine ⟨(Path.segment (0 : ℂ) (graphPoint a)).trans ζ, ?_⟩
  intro t
  rw [Path.trans_apply]
  split
  · rename_i ht
    refine ⟨0, zero_mem_curve, ?_⟩
    rw [sub_zero, Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add, norm_smul]
    have hnorm : ‖graphPoint a‖ = a := by
      have h : graphPoint a = (a : ℂ) := by apply Complex.ext <;> simp [graphPoint, hasin]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha.1]
    rw [hnorm]
    have hnon : 0 ≤ 2 * (t : ℝ) := by linarith [unitInterval.nonneg t]
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    have hh : (2 * (t : ℝ)) * a ≤ 1 * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha.1.le
    linarith
  · rename_i ht
    let t' : unitInterval := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [unitInterval.le_one t]⟩
    refine ⟨graphPoint (r t'), graphPoint_mem (hrI t'), ?_⟩
    change ‖graphPoint (r t') - graphPoint (r t')‖ < ε
    simpa using hε

theorem approx_complex_path (γ : C(unitInterval, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ t : unitInterval, ‖P.eval ((t : ℝ) : ℂ) - γ t‖ < ε := by
  let f : C(unitInterval, ℝ) := ⟨fun t => (γ t).re, Complex.continuous_re.comp γ.continuous⟩
  let g : C(unitInterval, ℝ) := ⟨fun t => (γ t).im, Complex.continuous_im.comp γ.continuous⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / 2) (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap 0 1 g (ε / 2) (by positivity)
  let P := p.map Complex.ofRealHom + C Complex.I * q.map Complex.ofRealHom
  refine ⟨P, fun t => ?_⟩
  have hpr : ‖p.eval (t : ℝ) - (γ t).re‖ < ε / 2 :=
    (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn _ - f) t).trans_lt hp
  have hqi : ‖q.eval (t : ℝ) - (γ t).im‖ < ε / 2 :=
    (ContinuousMap.norm_coe_le_norm (q.toContinuousMapOn _ - g) t).trans_lt hq
  have he : P.eval ((t : ℝ) : ℂ) =
      ((p.eval (t : ℝ) : ℝ) : ℂ) + Complex.I * ((q.eval (t : ℝ) : ℝ) : ℂ) := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    · rw [Polynomial.eval_map]
      exact Polynomial.eval₂_at_apply Complex.ofRealHom _
    · congr 1
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_at_apply Complex.ofRealHom _
  rw [he]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_add, sub_zero, one_mul, add_zero]
  rw [Real.norm_eq_abs] at hpr hqi
  linarith

theorem disk_polynomial_near_curve {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], p.eval 0 = 0 ∧ ‖p.eval 1 - graphPoint 1‖ < ε ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w ∈ curve, ‖p.eval z - w‖ < ε := by
  obtain ⟨γ, hγ⟩ := curve_near_path (show 0 < ε/4 by positivity)
  obtain ⟨P, hP⟩ := approx_complex_path γ.toContinuousMap (show 0 < ε/4 by positivity)
  let B := Metric.closedBall (0 : ℂ) 2
  obtain ⟨δ, hδ, hPδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 2).uniformContinuousOn_of_continuous P.continuous.continuousOn)
    (ε / 4) (by positivity)
  obtain ⟨q, hq0, hq1, hq⟩ := squeeze_disk (lt_min hδ zero_lt_one)
  let p := P.comp q - C (P.eval 0)
  have hP0 : ‖P.eval 0‖ < ε / 4 := by
    simpa [γ.source] using hP 0
  have hshift (z w : ℂ) : ‖p.eval z - w‖ ≤ ‖P.eval (q.eval z) - w‖ + ‖P.eval 0‖ := by
    have he : p.eval z - w = (P.eval (q.eval z) - w) + (-P.eval 0) := by
      simp [p, Polynomial.eval_comp]
      ring
    rw [he]
    simpa only [norm_neg] using norm_add_le (P.eval (q.eval z) - w) (-P.eval 0)
  have hnear (z : ℂ) (t : unitInterval) (hz : ‖q.eval z - ((t : ℝ) : ℂ)‖ < min δ 1) :
      ‖P.eval (q.eval z) - γ t‖ < ε / 2 := by
    have ht : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg t)]
      exact unitInterval.le_one t
    have htB : ((t : ℝ) : ℂ) ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hzB : q.eval z ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hh := norm_sub_norm_le (q.eval z) ((t : ℝ) : ℂ)
      linarith [hz.trans_le (min_le_right δ 1)]
    have hzδ : dist (q.eval z) ((t : ℝ) : ℂ) < δ :=
      (show dist (q.eval z) ((t : ℝ) : ℂ) < min δ 1 by simpa only [Complex.dist_eq] using hz).trans_le (min_le_left _ _)
    have hh := hPδ (q.eval z) hzB ((t : ℝ) : ℂ) htB hzδ
    have hPt : ‖P.eval ((t : ℝ) : ℂ) - γ t‖ < ε / 4 := hP t
    exact (norm_sub_le_norm_sub_add_norm_sub (P.eval (q.eval z))
      (P.eval ((t : ℝ) : ℂ)) (γ t)).trans_lt
      (by linarith [show ‖P.eval (q.eval z) - P.eval ((t : ℝ) : ℂ)‖ < ε/4 by simpa only [Complex.dist_eq] using hh, hPt])
  refine ⟨p, by simp [p, Polynomial.eval_comp, hq0], ?_, ?_⟩
  · have hh : ‖P.eval (q.eval 1) - graphPoint 1‖ < ε / 2 := by
      simpa [γ.target] using hnear 1 1 (by simpa using hq1)
    exact (hshift 1 _).trans_lt (by linarith)
  · intro z hz
    obtain ⟨a, ha, hqa⟩ := hq z hz
    let t : unitInterval := ⟨a, ha⟩
    obtain ⟨w, hw, hwt⟩ := hγ t
    refine ⟨w, hw, (hshift z w).trans_lt ?_⟩
    have hh := norm_sub_le_norm_sub_add_norm_sub (P.eval (q.eval z)) (γ t) w
    linarith [hnear z t hqa]

end
end MO492299

namespace MO492299
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

def shift (n : ℕ) : Mat n := fun i j => if j.val = i.val + 1 then 1 else 0

theorem shift_pow_apply (n k : ℕ) (i j : Fin (n + 1)) :
    (shift n ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    by_cases h : i = j
    · subst j
      simp
    · have hv : j.val ≠ i.val := by
        intro he
        exact h (Fin.ext he.symm)
      simp [h, hv]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hi : i.val + k < n + 1
    · let a : Fin (n + 1) := ⟨i.val + k, hi⟩
      rw [Finset.sum_eq_single a]
      · rw [ih]
        simp [a, shift, Nat.add_assoc]
      · intro b _ hb
        rw [ih, if_neg (fun he => hb (Fin.ext he)), zero_mul]
      · simp
    · have hv : j.val ≠ i.val + (k + 1) := by omega
      rw [if_neg hv]
      apply Finset.sum_eq_zero
      intro b _
      rw [ih, if_neg (by omega), zero_mul]

theorem shift_nilpotent (n : ℕ) : shift n ^ (n + 1) = 0 := by
  ext i j
  have h : j.val ≠ i.val + (n + 1) := by have := j.isLt; omega
  simp [shift_pow_apply, h]

def cycle (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  (Equiv.addRight (1 : ZMod N)).permMatrix ℂ

theorem cycle_pow_apply (N k : ℕ) [NeZero N] (i j : ZMod N) :
    (cycle N ^ k) i j = if j = i + (k : ZMod N) then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp [Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (i + (k : ZMod N))]
    · rw [ih]
      simp [cycle, Equiv.Perm.permMatrix, Nat.cast_succ, add_assoc, eq_comm]
    · intro b _ hb
      rw [ih, if_neg hb, zero_mul]
    · simp

end
end MO492299

namespace MO492299
noncomputable section

open Matrix

theorem compression_norm {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] (e : α ↪ β) (A : Matrix β β ℂ) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  classical
  let B : Matrix β α ℂ := fun i j => if i = e j then 1 else 0
  have hBt (i : α) (j : β) : Bᴴ i j = if j = e i then 1 else 0 := by
    rw [Matrix.conjTranspose_apply]
    change star (if j = e i then (1 : ℂ) else 0) = _
    split <;> simp
  have hB : Bᴴ * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [hBt, B, Matrix.one_apply, e.injective.eq_iff, eq_comm]
  have hnorm : ‖B‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self B
    rw [hB, norm_one] at h
    exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).1 (by simpa using h.symm)
  have heq : A.submatrix e e = Bᴴ * (A * B) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, hBt, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Matrix.mul_apply]
    simp [B, mul_ite]
  calc
    ‖A.submatrix e e‖ = ‖Bᴴ * (A * B)‖ := by rw [heq]
    _ ≤ ‖Bᴴ‖ * ‖A * B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, hnorm, one_mul]
      simpa only [hnorm, mul_one] using Matrix.l2_opNorm_mul A B

theorem cycle_unitary (N : ℕ) [NeZero N] : cycle N ∈ unitary (Matrix (ZMod N) (ZMod N) ℂ) := by
  let e := Equiv.addRight (1 : ZMod N)
  constructor
  · change (e.permMatrix ℂ)ᴴ * e.permMatrix ℂ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  · change e.permMatrix ℂ * (e.permMatrix ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Every power used by the polynomial is a compression of the corresponding
power of a cyclic shift, with the cycle chosen long enough to avoid wraparound. -/
theorem shift_aeval_norm_le (n : ℕ) (p : ℂ[X]) {t : ℂ} (ht : ‖t‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ B) :
    ‖aeval (t • shift n) p‖ ≤ B := by
  let N := n + p.natDegree + 2
  have : NeZero N := ⟨by dsimp [N]; omega⟩
  let e : Fin (n+1) ↪ ZMod N := {
    toFun i := (i.val : ZMod N)
    inj' := by
      intro i j h
      apply Fin.ext
      have hi : i.val < N := by dsimp [N]; have := i.isLt; omega
      have hj : j.val < N := by dsimp [N]; have := j.isLt; omega
      have hh := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using hh }
  have heq :
      aeval (t • shift n) p = (aeval (t • cycle N) p : Matrix (ZMod N) (ZMod N) ℂ).submatrix e e := by
    ext i j
    simp only [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, _root_.smul_pow]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [shift_pow_apply, cycle_pow_apply]
    change p.coeff k • t ^ k • (if j.val = i.val + k then 1 else 0) =
      p.coeff k • t ^ k • (if (j.val : ZMod N) = (i.val : ZMod N) + (k : ZMod N) then 1 else 0)
    rw [← Nat.cast_add]
    have hi : i.val + k < N := by
      have := i.isLt
      have := Finset.mem_range.mp hk
      dsimp [N]
      omega
    have hj : j.val < N := by dsimp [N]; have := j.isLt; omega
    have hiff : ((j.val : ZMod N) = ((i.val + k : ℕ) : ZMod N)) ↔ j.val = i.val + k := by
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h
      · intro h
        rw [h]
    simp only [hiff]
  have hunit := cycle_unitary N
  have hn : IsStarNormal (t • cycle N) := by
    have hn' : IsStarNormal (cycle N) := by
      constructor
      exact hunit.1.trans hunit.2.symm
    let := hn'
    exact IsStarNormal.smul t (cycle N)
  have hnorm : ‖t • cycle N‖ ≤ 1 := by
    simpa only [norm_smul, CStarRing.norm_of_mem_unitary hunit, mul_one] using ht
  rw [heq]
  apply (compression_norm _ _).trans
  rw [← cfc_polynomial p _ hn]
  exact norm_cfc_le hB (fun z hz => hp z ((spectrum.norm_le_norm_of_mem hz).trans hnorm))

end
end MO492299

namespace MO492299
noncomputable section

theorem polynomial_reciprocal_differentiable (q : ℂ[X]) {m : ℝ}
    (hm : 0 < m) (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → m ≤ ‖q.eval z‖) :
    ∃ r > 1, DifferentiableOn ℂ (fun z => (q.eval z)⁻¹) (Metric.ball 0 r) := by
  let B := Metric.closedBall (0 : ℂ) 2
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 2).uniformContinuousOn_of_continuous q.continuous.continuousOn)
    m hm
  let r : ℝ := 1 + min δ 1 / 2
  have hr : 1 < r := by dsimp [r]; linarith [lt_min hδ zero_lt_one]
  have hr2 : r < 2 := by dsimp [r]; linarith [min_le_right δ 1]
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hr0 : 0 < r := zero_lt_one.trans hr
  let y : ℂ := r⁻¹ • z
  have hy : ‖y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)]
    simpa [mul_comm, div_eq_mul_inv] using ((div_lt_one hr0).2 hz).le
  have hyB : y ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hzB : z ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hz.trans hr2).le
  have hdist : dist z y < δ := by
    have he : z - y = (1 - r⁻¹) • z := by simp [y, sub_smul]
    rw [Complex.dist_eq, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg]
    · have hmul := mul_le_mul_of_nonneg_left hz.le
          (sub_nonneg.mpr ((inv_lt_one₀ hr0).2 hr).le)
      have hmul' : (1 - r⁻¹) * r = r - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hr0.ne']
      rw [hmul'] at hmul
      dsimp [r] at hmul
      linarith [min_le_left δ 1]
    · exact sub_nonneg.mpr ((inv_lt_one₀ hr0).2 hr).le
  have hd := huc z hzB y hyB hdist
  have hnz : q.eval z ≠ 0 := by
    intro h
    rw [h, dist_zero_left] at hd
    exact (not_lt_of_ge (hq y hy)) hd
  exact ((q.hasDerivAt z).differentiableAt.inv hnz).differentiableWithinAt

/-- Approximate the scalar reciprocal on the disk and apply the polynomial norm
bound to the approximation and its multiplicative error. -/
theorem shift_inverse_norm (n : ℕ) {t : ℂ} (ht : ‖t‖ ≤ 1) (q : ℂ[X])
    (u : (Mat n)ˣ) (hu : (u : Mat n) = aeval (t • shift n) q)
    {m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → m ≤ ‖q.eval z‖)
    (hqB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ B) :
    ‖(↑u⁻¹ : Mat n)‖ ≤ m⁻¹ := by
  obtain ⟨r, hr, hdiff⟩ := polynomial_reciprocal_differentiable q hm hq
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let L := ‖(↑u⁻¹ : Mat n)‖
  have hL : 0 ≤ L := norm_nonneg _
  let δ := ε / (1 + L * B)
  have hD : 0 < 1 + L * B := by positivity
  have hδ : 0 < δ := div_pos hε hD
  obtain ⟨p, hp⟩ := holomorphic_polynomial_approx hr hdiff hδ
  let T := t • shift n
  let P : Mat n := aeval T p
  have hP : ‖P‖ ≤ m⁻¹ + δ := by
    apply shift_aeval_norm_le n p ht (by positivity)
    intro z hz
    have hnorm : ‖(q.eval z)⁻¹‖ ≤ m⁻¹ := by
      rw [norm_inv]
      exact (inv_le_inv₀ ((hm.trans_le (hq z hz))) hm).mpr (hq z hz)
    have hh : ‖p.eval z‖ ≤ ‖p.eval z - (q.eval z)⁻¹‖ + ‖(q.eval z)⁻¹‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (p.eval z) ((q.eval z)⁻¹) 0
    linarith [hp z hz]
  have hres : ‖1 - (u : Mat n) * P‖ ≤ B * δ := by
    have he : 1 - (u : Mat n) * P = aeval T (1 - q * p) := by
      rw [map_sub, map_one, map_mul, hu]
    rw [he]
    apply shift_aeval_norm_le n (1 - q * p) ht (by positivity)
    intro z hz
    have hnz : q.eval z ≠ 0 := by
      apply norm_pos_iff.mp
      exact hm.trans_le (hq z hz)
    have hzEq : (1 - q * p).eval z = q.eval z * ((q.eval z)⁻¹ - p.eval z) := by
      simp [mul_sub, mul_inv_cancel₀ hnz]
    rw [hzEq, norm_mul, norm_sub_rev]
    exact mul_le_mul (hqB z hz) (hp z hz).le (norm_nonneg _) hB
  have hdec : (↑u⁻¹ : Mat n) = P + (↑u⁻¹ : Mat n) * (1 - (u : Mat n) * P) := by
    rw [mul_sub, mul_one, ← mul_assoc, Units.inv_mul, one_mul]
    abel
  have hf : L ≤ m⁻¹ + δ + L * (B * δ) := by
    calc
      L = ‖P + (↑u⁻¹ : Mat n) * (1 - (u : Mat n) * P)‖ := congrArg norm hdec
      _ ≤ ‖P‖ + ‖(↑u⁻¹ : Mat n) * (1 - (u : Mat n) * P)‖ := norm_add_le _ _
      _ ≤ m⁻¹ + δ + L * (B * δ) :=
        add_le_add hP ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hres hL))
  have he : δ * (1 + L * B) = ε := div_mul_cancel₀ ε hD.ne'
  calc
    L ≤ m⁻¹ + δ + L * (B * δ) := hf
    _ = m⁻¹ + ε := by rw [← he]; ring

end
end MO492299

namespace MO492299
noncomputable section

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

def act {n : ℕ} : Mat n ≃⋆ₐ[ℂ] (Vec n →L[ℂ] Vec n) := Matrix.toEuclideanCLM

theorem act_norm {n : ℕ} (A : Mat n) : ‖act A‖ = ‖A‖ :=
  (Matrix.l2_opNorm_def A).symm

theorem act_apply_ofLp {n : ℕ} (A : Mat n) (v : Vec n) :
    (act A v).ofLp = A.mulVec v.ofLp := rfl

def ones (n : ℕ) : Vec n := (EuclideanSpace.equiv (Fin (n+1)) ℂ).symm fun _ => 1

theorem ones_norm (n : ℕ) : ‖ones n‖ = Real.sqrt ((n : ℝ) + 1) := by
  rw [EuclideanSpace.norm_eq]
  simp [ones, Nat.cast_add]

theorem shift_ones_error (n : ℕ) : ‖act (shift n - 1) (ones n)‖ = 1 := by
  have hv : act (shift n - 1) (ones n) = EuclideanSpace.single (Fin.last n) (-1 : ℂ) := by
    apply (EuclideanSpace.equiv _ _).injective
    funext i
    change ((act _ (ones n)).ofLp i) = (EuclideanSpace.single _ _).ofLp i
    rw [act_apply_ofLp, Matrix.sub_mulVec, Matrix.one_mulVec]
    change (∑ j : Fin (n + 1), (if j.val = i.val + 1 then (1 : ℂ) else 0) * 1) - 1 =
      (EuclideanSpace.single (Fin.last n) (-1 : ℂ)).ofLp i
    by_cases h : i = Fin.last n
    · subst i
      simp [show ∀ j : Fin (n + 1), j.val ≠ n + 1 from fun j => Nat.ne_of_lt j.isLt]
    · have hi : i.val + 1 < n + 1 := by
        have hne : i.val ≠ n := fun he => h (Fin.ext he)
        have := i.isLt
        omega
      let j : Fin (n + 1) := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single j]
      · simp [j, h]
      · intro y _ hy
        simp [show y.val ≠ i.val + 1 from fun he => hy (Fin.ext he)]
      · simp
  rw [hv, PiLp.norm_single, norm_neg, norm_one]

/-- The all-ones vector has growing norm and fixed shift residual. Factoring
the polynomial difference at 1 gives the same relative estimate for polynomials. -/
theorem shift_approx_eigenvalue (p : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ v : Vec n, 0 < ‖v‖ ∧
      ‖act (aeval (shift n) p - algebraMap ℂ (Mat n) (p.eval 1)) v‖ ≤ ε * ‖v‖ := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : ℂ)) (p := p)
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    (show (Metric.closedBall (0 : ℂ) 1).Nonempty from ⟨0, by simp⟩)
    q.continuous.norm.continuousOn
  let B := ‖q.eval z‖
  have hB : 0 ≤ B := norm_nonneg _
  obtain ⟨n, hn⟩ := exists_nat_gt ((B / ε) ^ 2)
  have hlarge : B / ε < ‖ones n‖ := by
    rw [ones_norm]
    exact (Real.lt_sqrt (by positivity)).mpr (hn.trans (by linarith))
  have hpos : 0 < ‖ones n‖ := by rw [ones_norm]; positivity
  refine ⟨n, ones n, hpos, ?_⟩
  have heq : aeval (shift n) p - algebraMap ℂ (Mat n) (p.eval 1) =
      aeval (shift n) q * (shift n - 1) := by
    have hh := congrArg (aeval (shift n)) (hq.trans (mul_comm _ _))
    simpa using hh
  have hqle : ‖aeval (shift n) q‖ ≤ B := by
    rw [← one_smul ℂ (shift n)]
    apply shift_aeval_norm_le n q (by simp) hB
    intro w hw
    exact hmax (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
  rw [heq, map_mul]
  change ‖act (aeval (shift n) q) (act (shift n - 1) (ones n))‖ ≤ _
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by
    rw [act_norm, shift_ones_error, mul_one]
    exact hqle.trans ((div_lt_iff₀ hε).mp hlarge |> le_of_lt |>.trans_eq (mul_comm _ _)))

end
end MO492299

namespace MO492299
noncomputable section

abbrev Fields (d : ℕ → ℕ) (k : ℕ) := C(unitInterval, Mat (d k))
abbrev Bounded (d : ℕ → ℕ) := lp (Fields d) ∞

instance boundedStarModule (d : ℕ → ℕ) : StarModule ℂ (Bounded d) where
  star_smul r f := by
    apply lp.ext
    funext k
    exact star_smul r (f k)

instance boundedCStar (d : ℕ → ℕ) : CStarAlgebra (Bounded d) := {}

def fieldEval (d : ℕ → ℕ) (k : ℕ) : Bounded d →⋆ₐ[ℂ] Fields d k where
  toFun f := f k
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def matrixEval (n : ℕ) (t : unitInterval) : C(unitInterval, Mat n) →⋆ₐ[ℂ] Mat n where
  toFun f := f t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def pointEval (d : ℕ → ℕ) (k : ℕ) (t : unitInterval) : Bounded d →⋆ₐ[ℂ] Mat (d k) :=
  (matrixEval (d k) t).comp (fieldEval d k)

theorem pointEval_apply (d : ℕ → ℕ) (k : ℕ) (t : unitInterval) (f : Bounded d) :
    pointEval d k t f = f k t := rfl

theorem pointEval_continuous (d : ℕ → ℕ) (k : ℕ) (t : unitInterval) :
    Continuous (pointEval d k t) :=
  (ContinuousMap.evalCLM ℂ t).continuous.comp (lp.evalCLM ℂ (Fields d) ∞ k).continuous

/-- The counterexample algebra consists of bounded matrix paths based at zero. -/
def Vanish (d : ℕ → ℕ) : NonUnitalStarSubalgebra ℂ (Bounded d) where
  carrier := {f | ∀ k, pointEval d k 0 f = 0}
  zero_mem' k := map_zero _
  add_mem' hf hg k := by rw [map_add, hf k, hg k, add_zero]
  mul_mem' hf hg k := by rw [map_mul, hf k, hg k, mul_zero]
  smul_mem' r _ hf k := by rw [map_smul, hf k, smul_zero]
  star_mem' hf k := by rw [map_star, hf k, star_zero]

instance vanishIsClosed (d : ℕ → ℕ) : IsClosed (Vanish d : Set (Bounded d)) := by
  change IsClosed {x | ∀ k, pointEval d k 0 x = 0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun k => isClosed_eq (pointEval_continuous d k 0) continuous_const)

abbrev closedCStar {B : Type} [CStarAlgebra B] (S : NonUnitalStarSubalgebra ℂ B)
    [IsClosed (S : Set B)] : NonUnitalCStarAlgebra S := by
  letI : CompleteSpace S := IsClosed.completeSpace_coe
  exact {}

instance vanishCStar (d : ℕ → ℕ) : NonUnitalCStarAlgebra (Vanish d) := closedCStar (Vanish d)

theorem unitization_injective (d : ℕ → ℕ) :
    Function.Injective (NonUnitalStarSubalgebra.unitization (Vanish d)) := by
  intro a b hab
  have hx (k : ℕ) : a.fst • (1 : Mat (d k)) = b.fst • (1 : Mat (d k)) := by
    have h := congrArg (pointEval d k 0) hab
    change pointEval d k 0 (algebraMap ℂ (Bounded d) a.fst + (a.snd : Bounded d)) =
      pointEval d k 0 (algebraMap ℂ (Bounded d) b.fst + (b.snd : Bounded d)) at h
    simpa only [map_add, a.snd.property k, b.snd.property k, add_zero, AlgHomClass.commutes,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one] using h
  have hfst : a.fst = b.fst := by
    have h := congrArg (fun M : Mat (d 0) => M 0 0) (hx 0)
    simpa [Matrix.smul_apply, Matrix.one_apply] using h
  apply Unitization.ext hfst
  apply Subtype.ext
  change algebraMap ℂ (Bounded d) a.fst + (a.snd : Bounded d) =
    algebraMap ℂ (Bounded d) b.fst + (b.snd : Bounded d) at hab
  rw [hfst] at hab
  exact add_left_cancel hab

theorem spectrum_star_embedding {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (hφ : Function.Injective φ) (a : A) :
    spectrum ℂ a = spectrum ℂ (φ a) := by
  let e := StarAlgEquiv.ofInjective φ hφ
  have : IsClosed (φ.range : Set B) :=
    (NonUnitalStarAlgHom.isometry φ hφ).isClosedEmbedding.isClosed_range
  rw [← AlgEquiv.spectrum_eq e, StarSubalgebra.spectrum_eq φ.range]
  rfl

theorem quasispectrum_of_unitization {A B : Type} [NonUnitalCStarAlgebra A] [CStarAlgebra B]
    (φ : Unitization ℂ A →⋆ₐ[ℂ] B) (hφ : Function.Injective φ) (a : A) :
    quasispectrum ℂ a = spectrum ℂ (φ (a : Unitization ℂ A)) :=
  (Unitization.quasispectrum_eq_spectrum_inr ℂ a).trans (spectrum_star_embedding φ hφ _)

theorem quasispectrum_as_bounded_spectrum (d : ℕ → ℕ) (a : Vanish d) :
    quasispectrum ℂ a = spectrum ℂ (a : Bounded d) := by
  let φ := NonUnitalStarSubalgebra.unitization (R := ℂ) (Vanish d)
  have he : φ (a : Unitization ℂ (Vanish d)) = (a : Bounded d) := by
    change algebraMap ℂ (Bounded d) (0 : ℂ) + (a : Bounded d) = _
    rw [map_zero, zero_add]
  rw [← he]
  exact quasispectrum_of_unitization φ (unitization_injective d) a

end
end MO492299

namespace MO492299
noncomputable section

def fieldShift (n : ℕ) : C(unitInterval, Mat n) :=
  ⟨fun t => (((t : ℝ) : ℂ) • shift n), by fun_prop⟩

def fieldPoly (n : ℕ) (p : ℂ[X]) : C(unitInterval, Mat n) :=
  aeval (fieldShift n) p

theorem fieldPoly_apply (n : ℕ) (p : ℂ[X]) (t : unitInterval) :
    fieldPoly n p t = aeval (((t : ℝ) : ℂ) • shift n) p := by
  exact (Polynomial.aeval_algHom_apply (matrixEval n t).toAlgHom (fieldShift n) p).symm

theorem fieldShift_nilpotent (n : ℕ) : IsNilpotent (fieldShift n) := by
  refine ⟨n + 1, ?_⟩
  ext t : 1
  change ((((t : ℝ) : ℂ) • shift n) ^ (n + 1)) = 0
  rw [_root_.smul_pow, shift_nilpotent, smul_zero]

theorem nilpotent_spectrum_subset {A : Type*} [Ring A] [Algebra ℂ A]
    {a : A} (ha : IsNilpotent a) : spectrum ℂ a ⊆ {0} := by
  intro z hz
  by_contra h
  have hn : z ≠ 0 := h
  have hk : IsNilpotent (z⁻¹ • a) := by
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, by rw [_root_.smul_pow, hn, smul_zero]⟩
  have he : algebraMap ℂ A z - a = algebraMap ℂ A z * (1 - z⁻¹ • a) := by
    rw [mul_sub, mul_one, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn,
      map_one, one_mul]
  rw [spectrum.mem_iff, he] at hz
  exact hz (((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ A)).mul hk.isUnit_one_sub)

theorem fieldPoly_unit (n : ℕ) (p : ℂ[X]) (hp0 : p.eval 0 = 0)
    {lam : ℂ} (hlam : lam ≠ 0) :
    IsUnit (algebraMap ℂ (C(unitInterval, Mat n)) lam - fieldPoly n p) := by
  by_contra h
  have hmem : lam ∈ spectrum ℂ (aeval (fieldShift n) p) := spectrum.mem_iff.mpr h
  rw [spectrum.map_polynomial_aeval] at hmem
  obtain ⟨z, hz, he⟩ := hmem
  have hz0 : z = 0 := nilpotent_spectrum_subset (fieldShift_nilpotent n) hz
  exact hlam (he.symm.trans (by simpa only [hz0] using hp0))

theorem interval_coe_norm_le (t : unitInterval) : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg t)]
  exact unitInterval.le_one t

theorem fieldPoly_norm_le (n : ℕ) (p : ℂ[X]) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ b) : ‖fieldPoly n p‖ ≤ b := by
  apply (ContinuousMap.norm_le _ hb).2
  intro t
  rw [fieldPoly_apply]
  exact shift_aeval_norm_le n p (interval_coe_norm_le t) hb hp

def precision (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

theorem precision_pos (k : ℕ) : 0 < precision k := by unfold precision; positivity

theorem precision_le_one (k : ℕ) : precision k ≤ 1 := by
  unfold precision
  apply (inv_le_one₀ (by positivity)).2
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem precision_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, precision k < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  refine ⟨N, fun k hk => ?_⟩
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hlt : δ⁻¹ < (k : ℝ) + 1 := by linarith
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  simpa [precision] using (inv_lt_inv₀ hpos (inv_pos.2 hδ)).2 hlt

theorem fieldPoly_inverse_norm (n : ℕ) (p : ℂ[X]) (lam : ℂ) (m : ℝ) (hm : 0 < m)
    (u : (C(unitInterval, Mat n))ˣ)
    (hu : (u : C(unitInterval, Mat n)) = algebraMap ℂ _ lam - fieldPoly n p)
    (hgap : ∀ z : ℂ, ‖z‖ ≤ 1 → m ≤ ‖lam - p.eval z‖)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ 3) :
    ‖(↑u⁻¹ : C(unitInterval, Mat n))‖ ≤ m⁻¹ := by
  apply (ContinuousMap.norm_le _ (inv_nonneg.mpr hm.le)).2
  intro t
  let v := u.map (matrixEval n t).toMonoidHom
  change ‖(↑v⁻¹ : Mat n)‖ ≤ m⁻¹
  refine shift_inverse_norm n (interval_coe_norm_le t) (C lam - p) v ?_
    hm (show 0 ≤ ‖lam‖ + 3 by positivity) ?_ ?_
  · change (u : C(unitInterval, Mat n)) t = _
    rw [hu, map_sub, Polynomial.aeval_C, ← fieldPoly_apply]
    rfl
  · intro z hz
    simpa only [Polynomial.eval_sub, Polynomial.eval_C] using hgap z hz
  · intro z hz
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (hbound z hz))

end
end MO492299

namespace MO492299
noncomputable section

theorem disk_polys_bounded (p : ℕ → ℂ[X])
    (hp : ∀ k z, ‖z‖ ≤ 1 → ∃ w ∈ curve, ‖(p k).eval z - w‖ < precision k) :
    ∀ k z, ‖z‖ ≤ 1 → ‖(p k).eval z‖ ≤ 3 := by
  intro k z hz
  obtain ⟨w, hw, hzw⟩ := hp k z hz
  have hnorm : ‖(p k).eval z‖ ≤ ‖(p k).eval z - w‖ + ‖w‖ := by
    simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub ((p k).eval z) w 0
  linarith [curve_norm_le hw, precision_le_one k]

def boundedPolys (d : ℕ → ℕ) (p : ℕ → ℂ[X])
    (hB : ∀ k z, ‖z‖ ≤ 1 → ‖(p k).eval z‖ ≤ 3) : Bounded d :=
  ⟨fun k => fieldPoly (d k) (p k), memℓp_infty ⟨3, by
    rintro _ ⟨k, rfl⟩
    exact fieldPoly_norm_le (d k) (p k) (by norm_num) (hB k)⟩⟩

/-- Away from the curve the coordinate inverses are uniformly bounded from
some index onwards. Finitely many earlier inverses also form a bounded family. -/
theorem boundedPolys_spectrum_subset (d : ℕ → ℕ) (p : ℕ → ℂ[X])
    (h0 : ∀ k, (p k).eval 0 = 0)
    (hp : ∀ k z, ‖z‖ ≤ 1 → ∃ w ∈ curve, ‖(p k).eval z - w‖ < precision k) :
    spectrum ℂ (boundedPolys d p (disk_polys_bounded p hp)) ⊆ curve := by
  intro lam hz
  by_contra hlam
  have hlam0 : lam ≠ 0 := fun h => hlam (h.symm ▸ zero_mem_curve)
  let x := boundedPolys d p (disk_polys_bounded p hp)
  change lam ∈ spectrum ℂ x at hz
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl lam hlam
  have hdist (w : ℂ) (hw : w ∈ curve) : δ ≤ ‖lam - w‖ := by
    by_contra hh
    apply (hd (show w ∈ Metric.ball lam δ by
      rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev]
      exact lt_of_not_ge hh)) hw
  let m := δ / 2
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨N, hN⟩ := precision_small hm
  let u (k : ℕ) : (Fields d k)ˣ := (fieldPoly_unit (d k) (p k) (h0 k) hlam0).unit
  have hu (k : ℕ) : (u k : Fields d k) = algebraMap ℂ _ lam - x k :=
    IsUnit.unit_spec _
  have hinv (k : ℕ) (hk : N ≤ k) : ‖(↑(u k)⁻¹ : Fields d k)‖ ≤ m⁻¹ := by
    apply fieldPoly_inverse_norm (d k) (p k) lam m hm (u k) (hu k) _ (disk_polys_bounded p hp k)
    intro z hh
    obtain ⟨w, hw, hzw⟩ := hp k z hh
    have htriangle := norm_sub_le_norm_sub_add_norm_sub lam ((p k).eval z) w
    dsimp [m] at hm ⊢
    have he := hN k hk
    dsimp [m] at he
    linarith [hdist w hw]
  let v (k : ℕ) : Fields d k := ↑(u k)⁻¹
  have hfinite : BddAbove ((fun k => ‖v k‖) '' Iio N) :=
    ((Set.finite_Iio N).image _).bddAbove
  obtain ⟨B, hB⟩ := hfinite
  let invx : Bounded d := ⟨v, memℓp_infty ⟨max B m⁻¹, by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact le_max_of_le_left (hB ⟨k, hk, rfl⟩)
    · exact le_max_of_le_right (hinv k (le_of_not_gt hk))⟩⟩
  apply (spectrum.mem_iff.mp hz)
  refine ⟨⟨algebraMap ℂ _ lam - x, invx, ?_, ?_⟩, rfl⟩
  · apply lp.ext
    funext k
    change ((algebraMap ℂ (Fields d k) lam) - x k) * v k = 1
    rw [← hu k]
    exact Units.mul_inv (u k)
  · apply lp.ext
    funext k
    change v k * ((algebraMap ℂ (Fields d k) lam) - x k) = 1
    rw [← hu k]
    exact Units.inv_mul (u k)

/-- A bounded inverse would give the same lower bound on every fiber residual,
contradicting the approximate eigenvectors at the endpoints of the paths. -/
theorem boundedPolys_spectrum_mem (d : ℕ → ℕ) (p : ℕ → ℂ[X])
    (hB : ∀ k z, ‖z‖ ≤ 1 → ‖(p k).eval z‖ ≤ 3)
    {w : ℂ} (hw : ∀ k, ‖(p k).eval 1 - w‖ < precision k)
    (v : ∀ k, Vec (d k)) (hv : ∀ k, 0 < ‖v k‖)
    (hr : ∀ k, ‖act (aeval (shift (d k)) (p k) -
      algebraMap ℂ (Mat (d k)) ((p k).eval 1)) (v k)‖ ≤ precision k * ‖v k‖) :
    w ∈ spectrum ℂ (boundedPolys d p hB) := by
  let x := boundedPolys d p hB
  by_contra h
  have hu : IsUnit (algebraMap ℂ (Bounded d) w - x) := by
    by_contra hh
    exact h (spectrum.mem_iff.mpr hh)
  let u := hu.unit
  let L := ‖(↑u⁻¹ : Bounded d)‖
  have hL : 0 ≤ L := norm_nonneg _
  obtain ⟨N, hN⟩ := precision_small (show 0 < (2 * (L + 1))⁻¹ by positivity)
  let k := N
  let q := pointEval d k (1 : unitInterval)
  let T := aeval (shift (d k)) (p k)
  have hq : q x = T := by
    change fieldPoly (d k) (p k) 1 = _
    simp [fieldPoly_apply, T]
  have hval : q (u : Bounded d) = algebraMap ℂ (Mat (d k)) w - T := by
    rw [show (u : Bounded d) = _ from hu.unit_spec, map_sub, hq]
    exact congrArg (fun z : Mat (d k) => z - T) (q.commutes w)
  have hprod : q (↑u⁻¹ : Bounded d) * (algebraMap ℂ (Mat (d k)) w - T) = 1 := by
    rw [← hval, ← map_mul, Units.inv_mul, map_one]
  let a := act (q (↑u⁻¹ : Bounded d))
  let b := act (algebraMap ℂ (Mat (d k)) w - T)
  have hab : a * b = 1 := by
    change act _ * act _ = 1
    rw [← map_mul, hprod, map_one]
  have hnorm : ‖a‖ ≤ L := by
    rw [show a = act (q (↑u⁻¹ : Bounded d)) from rfl, act_norm]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (lp.norm_apply_le_norm (by norm_num) _ _)
  have hsmall : ‖b (v k)‖ ≤ 2 * precision k * ‖v k‖ := by
    have he : b (v k) = (w - (p k).eval 1) • v k -
        act (T - algebraMap ℂ (Mat (d k)) ((p k).eval 1)) (v k) := by
      change act (algebraMap ℂ (Mat (d k)) w - T) (v k) = _
      have heq : algebraMap ℂ (Mat (d k)) w - T =
          algebraMap ℂ (Mat (d k)) (w - (p k).eval 1) -
          (T - algebraMap ℂ (Mat (d k)) ((p k).eval 1)) := by rw [map_sub]; abel
      rw [heq, map_sub]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [he]
    have h₁ : ‖(w - (p k).eval 1) • v k‖ ≤ precision k * ‖v k‖ := by
      rw [norm_smul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hw k).le (norm_nonneg _)
    have h₂ := hr k
    exact (norm_sub_le _ _).trans (by dsimp [T] at h₂ ⊢; linarith)
  have hveq : a (b (v k)) = v k := by
    change (a * b) (v k) = _
    rw [hab]
    rfl
  have hle : ‖v k‖ ≤ L * (2 * precision k * ‖v k‖) := by
    calc
      ‖v k‖ = ‖a (b (v k))‖ := congrArg norm hveq.symm
      _ ≤ ‖a‖ * ‖b (v k)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * (2 * precision k * ‖v k‖) := mul_le_mul hnorm hsmall (norm_nonneg _) hL
  have hl : 1 ≤ L * (2 * precision k) := by
    apply le_of_mul_le_mul_right _ (hv k)
    rw [one_mul, mul_assoc]
    exact hle
  have hlt : precision k < (2 * (L + 1))⁻¹ := hN k (by rfl)
  have hc : 2 * (L + 1) * precision k < 1 := by
    simpa [mul_comm, one_div] using (lt_div_iff₀ (show 0 < 2 * (L + 1) by positivity)).1
      (show precision k < 1 / (2 * (L + 1)) by simpa [one_div] using hlt)
  nlinarith [precision_pos k]

theorem exists_curve_counterexample :
    ∃ d : ℕ → ℕ, ∃ x : Vanish d, quasispectrum ℂ x ⊆ curve ∧
      graphPoint 1 ∈ quasispectrum ℂ x := by
  choose p h0 hw hp using fun k => disk_polynomial_near_curve (precision_pos k)
  choose d v hv hr using fun k => shift_approx_eigenvalue (p k) (precision_pos k)
  let xb := boundedPolys d p (disk_polys_bounded p hp)
  have hx : xb ∈ Vanish d := by
    intro k
    change fieldPoly (d k) (p k) 0 = 0
    rw [fieldPoly_apply, show ((↑(0 : unitInterval) : ℝ) : ℂ) = 0 by simp, zero_smul, Polynomial.aeval_def]
    simpa only [map_zero, h0 k] using
      (Polynomial.eval₂_at_apply (p := p k) (algebraMap ℂ (Mat (d k))) (0 : ℂ))
  let x : Vanish d := ⟨xb, hx⟩
  refine ⟨d, x, ?_, ?_⟩
  · rw [quasispectrum_as_bounded_spectrum]
    exact boundedPolys_spectrum_subset d p h0 hp
  · rw [quasispectrum_as_bounded_spectrum]
    exact boundedPolys_spectrum_mem d p (disk_polys_bounded p hp) hw v hv hr

theorem normal_cannot_match (d : ℕ → ℕ) (y : Bounded d) (hy : y ∈ Vanish d)
    (hn : IsStarNormal y) (hs : spectrum ℂ y ⊆ curve) : graphPoint 1 ∉ spectrum ℂ y := by
  have hz : realPart y = 0 := by
    apply lp.ext
    funext k
    ext t : 1
    change realPart (y k t) = 0
    apply normal_path_axis (y k) (hy k) _ _ t
    · intro s
      constructor
      have h := congrArg (pointEval d k s) ((isStarNormal_iff y).mp hn).eq
      simpa only [Commute, SemiconjBy, map_mul, map_star, pointEval_apply] using h
    · intro s z hz
      exact hs (AlgHom.spectrum_apply_subset (pointEval d k s) _ hz)
  intro h
  have hm : ((graphPoint 1).re : ℂ) ∈ spectrum ℂ (cfc (fun z : ℂ => (z.re : ℂ)) y) := by
    rw [cfc_map_spectrum _ _ hn (by fun_prop)]
    exact ⟨graphPoint 1, h, rfl⟩
  rw [← realPart_cfc hn, hz, spectrum.mem_iff] at hm
  apply hm
  change IsUnit (algebraMap ℂ (Bounded d) 1 - 0)
  simp

theorem normal_map {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) {a : A} (ha : IsStarNormal a) : IsStarNormal (φ a) := by
  constructor
  have h := congrArg φ ((isStarNormal_iff a).mp ha).eq
  simpa only [Commute, SemiconjBy, map_mul, map_star] using h

end
end MO492299

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492299.main) := by
  intro h
  obtain ⟨d, x, hs, hw⟩ := MO492299.exists_curve_counterexample
  obtain ⟨y, hn, he⟩ := h.2 (MO492299.Vanish d) x
  have hspec := (MO492299.quasispectrum_as_bounded_spectrum d y).symm.trans he
  have hnormal : IsStarNormal (y : MO492299.Bounded d) :=
    MO492299.normal_map (NonUnitalStarSubalgebraClass.subtype (MO492299.Vanish d)) hn
  apply MO492299.normal_cannot_match d y y.property hnormal
  · rw [hspec]
    exact hs
  · rw [hspec]
    exact hw
