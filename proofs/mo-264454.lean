import OMAStatements.S_mo_264454
/- References:
Ali Taghavi, Is the closed orbit of the Van der Pol equation a stable periodic orbit? (2017), https://mathoverflow.net/questions/264454
Yulij Ilyashenko and Sergei Yakovenko, Lectures on Analytic Differential Equations (2008), https://doi.org/10.1090/gsm/086
-/
open Set Filter
open scoped Topology
namespace OMA.Mo264454
open S_mo_264454

/- The real orbit has a strictly positive angular determinant. -/
def cross {K : Type*} [Ring K] (x y : K) : K :=
  x ^ 2 + y ^ 2 - (x ^ 3 - x) * y

theorem cross_deriv {x y : ℝ → ℝ} (h : IsRealSolution x y) (t : ℝ) :
    HasDerivAt (fun t => cross (x t) (y t))
      (2 * x t ^ 4 - (3 * x t ^ 2 - 1) * cross (x t) (y t)) t := by
  obtain ⟨hx, hy⟩ := h t
  unfold cross
  convert ((hx.pow 2).add (hy.pow 2)).sub (((hx.pow 3).sub hx).mul hy) using 1 <;>
    first | rfl | (simp only [Pi.sub_apply, Pi.pow_apply]; norm_num <;> ring)

theorem nonzero_x {x y : ℝ → ℝ} (h : IsRealSolution x y)
    (hn : ¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) : ∃ t, x t ≠ 0 := by
  by_contra! hx
  apply hn
  have hy t : y t = 0 := by
    have hh := (h t).1
    simp only [hx, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, sub_self,
      sub_zero] at hh
    have he : x = fun _ => 0 := funext hx
    rw [he] at hh
    exact hh.unique (hasDerivAt_const t (0 : ℝ))
  intro t
  rw [hx, hx, hy, hy]
  exact ⟨rfl, rfl⟩

theorem cross_pos {x y : ℝ → ℝ} {p : ℝ} (h : IsRealSolution x y) (hp : 0 < p)
    (hper : ∀ t, x (t + p) = x t ∧ y (t + p) = y t)
    (hn : ¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) :
    ∀ t, 0 < cross (x t) (y t) := by
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
  have hperx : Function.Periodic x p := fun t => (hper t).1
  have hperv : Function.Periodic (fun t => cross (x t) (y t)) p := by
    intro t
    change cross (x (t + p)) (y (t + p)) = _
    rw [(hper t).1, (hper t).2]
  obtain ⟨t₀, ht₀⟩ := nonzero_x h hn
  have hsq : Function.Periodic (fun t => x t ^ 2) p := by
    intro t
    change x (t + p) ^ 2 = _
    rw [hperx t]
  obtain ⟨c, hc, hmax⟩ := (isCompact_Icc (α := ℝ)).exists_isMaxOn
    (nonempty_Icc.mpr hp.le) ((hx.pow 2).continuousOn : ContinuousOn (fun t => x t ^ 2) (Icc 0 p))
  have hglobal : ∀ t, x t ^ 2 ≤ x c ^ 2 := by
    intro t
    obtain ⟨s, hs, he⟩ := hsq.exists_mem_Ico₀ hp t
    rw [he]
    exact hmax ⟨hs.1, hs.2.le⟩
  have hxc : x c ≠ 0 := by
    intro hz
    have hlt := sq_pos_of_ne_zero ht₀
    have hh := hglobal t₀
    simp [hz] at hh
    exact ht₀ hh
  have hd := (h c).1.pow 2
  have hm : IsLocalMax (fun t => x t ^ 2) c := Filter.Eventually.of_forall hglobal
  have hdz := hm.hasDerivAt_eq_zero hd
  have hcy : y c = x c ^ 3 - x c := by
    norm_num at hdz
    exact sub_eq_zero.mp (hdz.resolve_left hxc)
  have hcv : 0 < cross (x c) (y c) := by
    rw [cross, ← hcy]
    have := sq_pos_of_ne_zero hxc
    nlinarith
  let a := fun t => 3 * x t ^ 2 - 1
  let G := fun t => ∫ u in c..t, a u
  have ha : Continuous a := ((continuous_const.mul (hx.pow 2)).sub continuous_const)
  have hG t : HasDerivAt G (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  let W := fun t => Real.exp (G t) * cross (x t) (y t)
  have hW t : HasDerivAt W (Real.exp (G t) * (2 * x t ^ 4)) t := by
    have hh := ((hG t).exp).mul (cross_deriv h t)
    convert hh using 1
    all_goals first | rfl | (dsimp [a, W]; ring)
  have hmono : Monotone W := monotone_of_deriv_nonneg
    (fun t => (hW t).differentiableAt) (fun t => by
      rw [(hW t).deriv]
      positivity)
  intro t
  obtain ⟨s, hs, he⟩ := hperv.exists_mem_Ico hp t c
  have hwp : 0 < W s := lt_of_lt_of_le (show 0 < W c from mul_pos (Real.exp_pos _) hcv)
    (hmono (show c ≤ s from hs.1))
  rw [he]
  exact pos_of_mul_pos_right hwp (Real.exp_nonneg _)

theorem cross_average_pos {x y : ℝ → ℝ} {p : ℝ} (h : IsRealSolution x y) (hp : 0 < p)
    (hper : ∀ t, x (t + p) = x t ∧ y (t + p) = y t)
    (hn : ¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) :
    0 < ∫ t in (0 : ℝ)..p, 2 * x t ^ 4 / cross (x t) (y t) := by
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
  have hv := cross_pos h hp hper hn
  have hcont : Continuous (fun t => cross (x t) (y t)) :=
    continuous_iff_continuousAt.mpr fun t => (cross_deriv h t).continuousAt
  apply intervalIntegral.integral_pos hp
  · exact ((continuous_const.mul (hx.pow 4)).div hcont fun t => (hv t).ne').continuousOn
  · intro t _
    exact div_nonneg (by positivity) (hv t).le
  · obtain ⟨t, ht⟩ := nonzero_x h hn
    have hperx : Function.Periodic x p := fun t => (hper t).1
    obtain ⟨s, hs, he⟩ := hperx.exists_mem_Ico₀ hp t
    refine ⟨s, ⟨hs.1, hs.2.le⟩, div_pos ?_ (hv s)⟩
    have : x s ≠ 0 := he ▸ ht
    positivity

end OMA.Mo264454
open Set Filter
open scoped Topology
namespace OMA.Mo264454
noncomputable section

/- Solve the ODE in a Banach algebra of holomorphic functions to extend time locally. -/
abbrev Disc := Metric.closedBall (0 : ℂ) 1
local instance : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

def outside (f : C(Disc, ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (Disc : Set ℂ) then f ⟨z, hz⟩ else 0

theorem outside_locally (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᶠ q in 𝓝 z, q ∈ (Disc : Set ℂ) :=
  Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall

def holoAlg : Subalgebra ℂ C(Disc, ℂ) where
  carrier := {f | DifferentiableOn ℂ (outside f) (Metric.ball 0 1)}
  mul_mem' := by
    intro f g hf hg z hz
    change DifferentiableOn ℂ (outside f) (Metric.ball 0 1) at hf
    change DifferentiableOn ℂ (outside g) (Metric.ball 0 1) at hg
    change DifferentiableWithinAt ℂ (outside (f * g)) (Metric.ball 0 1) z
    apply DifferentiableAt.differentiableWithinAt
    apply (((hf z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).mul
      ((hg z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))).congr_of_eventuallyEq
    filter_upwards [outside_locally z hz] with q hq
    simp [outside, hq]
  add_mem' := by
    intro f g hf hg z hz
    change DifferentiableOn ℂ (outside f) (Metric.ball 0 1) at hf
    change DifferentiableOn ℂ (outside g) (Metric.ball 0 1) at hg
    change DifferentiableWithinAt ℂ (outside (f + g)) (Metric.ball 0 1) z
    apply DifferentiableAt.differentiableWithinAt
    apply (((hf z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).add
      ((hg z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))).congr_of_eventuallyEq
    filter_upwards [outside_locally z hz] with q hq
    simp [outside, hq]
  algebraMap_mem' c := by
    intro z hz
    change DifferentiableWithinAt ℂ (outside (algebraMap ℂ C(Disc, ℂ) c))
      (Metric.ball 0 1) z
    apply DifferentiableAt.differentiableWithinAt
    apply (differentiableAt_const (c := c)).congr_of_eventuallyEq
    filter_upwards [outside_locally z hz] with q hq
    simp [outside, hq]

theorem holoAlg_closed : IsClosed (holoAlg : Set C(Disc, ℂ)) := by
  apply isClosed_of_closure_subset
  intro f hf
  obtain ⟨g, hg, hgf⟩ := mem_closure_iff_seq_limit.mp hf
  have hu : TendstoUniformlyOn (fun n => outside (g n)) (outside f) atTop (Metric.ball 0 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hl := (Metric.tendsto_nhds.mp hgf) ε hε
    filter_upwards [hl] with n hn z hz
    have hzd := Metric.ball_subset_closedBall hz
    have hdist := (ContinuousMap.dist_le (f := f) (g := g n) (dist_nonneg)).mp le_rfl ⟨z, hzd⟩
    have hh : dist f (g n) < ε := by simpa only [dist_comm] using hn
    simpa [outside, hzd] using hdist.trans_lt hh
  exact hu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hg) Metric.isOpen_ball

abbrev Holo := ↥holoAlg
local instance : CompleteSpace Holo :=
  @IsClosed.completeSpace_coe C(Disc, ℂ) _ _ _ holoAlg_closed

def coord : Holo :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, by
    intro z hz
    change DifferentiableWithinAt ℂ (outside ⟨Subtype.val, continuous_subtype_val⟩)
      (Metric.ball 0 1) z
    apply DifferentiableAt.differentiableWithinAt
    apply (differentiableAt_id (𝕜 := ℂ)).congr_of_eventuallyEq
    filter_upwards [outside_locally z hz] with q hq
    simp [outside, hq]⟩

def field {K : Type*} [Ring K] (v : K × K) : K × K :=
  (v.2 - (v.1 ^ 3 - v.1), -v.1)

def scaledField (v : Holo × Holo) : Holo × Holo :=
  (coord * (field v).1, coord * (field v).2)


theorem smooth_scaledField : ContDiff ℝ 1 scaledField := by
  unfold scaledField field
  fun_prop

def atDisc (z : Disc) : Holo →L[ℝ] ℂ :=
  (ContinuousMap.evalCLM ℝ z).comp
    (holoAlg.toSubmodule.restrictScalars ℝ).subtypeL

def atPair (z : Disc) : (Holo × Holo) →L[ℝ] (ℂ × ℂ) :=
  ((atDisc z).comp (ContinuousLinearMap.fst ℝ Holo Holo)).prod
    ((atDisc z).comp (ContinuousLinearMap.snd ℝ Holo Holo))

theorem readField (q : Disc) (v : Holo × Holo) :
    atPair q (scaledField v) = q.val • field (atPair q v) := by
  ext <;> rfl

theorem smooth_field : ContDiff ℝ 1 (field : ℂ × ℂ → ℂ × ℂ) := by
  unfold field
  fun_prop

theorem restrict_holo (v : Holo) :
    DifferentiableOn ℂ (outside v.val) (Metric.ball 0 1) := v.property

open S_mo_264454

def embedOrbit (x y : ℝ → ℝ) (t : ℝ) : ℂ × ℂ := ((x t : ℂ), (y t : ℂ))

theorem embedOrbit_deriv {x y : ℝ → ℝ} (h : IsRealSolution x y) (t : ℝ) :
    HasDerivAt (embedOrbit x y) (field (embedOrbit x y t)) t := by
  have hx := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h t).1
  have hy := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h t).2
  change HasDerivAt (fun s => ((x s : ℂ), (y s : ℂ))) _ t
  simpa [embedOrbit, field, Function.comp_def, Complex.ofRealCLM_apply] using hx.prodMk hy

theorem atPair_contracts (q : Disc) (a b : Holo × Holo) :
    dist (atPair q a) (atPair q b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  apply max_le_max
  · exact ContinuousMap.norm_coe_le_norm (a - b).1.val q
  · exact ContinuousMap.norm_coe_le_norm (a - b).2.val q

theorem local_holomorphic_extension {x y : ℝ → ℝ} (h : IsRealSolution x y) (c : ℝ) :
    ∃ b > 0, ∃ C : ℂ → ℂ × ℂ, DifferentiableOn ℂ C (Metric.ball (c : ℂ) b) ∧
      ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (c : ℂ) b → C t = embedOrbit x y t := by
  let a : Holo × Holo := (algebraMap ℂ Holo (x c), algebraMap ℂ Holo (y c))
  have ha (q : Disc) : atPair q a = embedOrbit x y c := rfl
  obtain ⟨α, hα⟩ := (smooth_scaledField.contDiffAt (x := a)).exists_eventually_eq_hasDerivAt 0
  obtain ⟨P, hP, Q, hQ, hpq⟩ := Filter.eventually_prod_iff.mp hα
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℝ),
      α a 0 = a ∧ HasDerivAt (α a) (scaledField (α a t)) t :=
    hQ.mono fun t ht => hpq (hP.self_of_nhds) ht
  have hinit := hlocal.self_of_nhds.1
  have hcont := hlocal.self_of_nhds.2.continuousAt
  obtain ⟨K, S, hS, hLip⟩ :=
    (smooth_field.contDiffAt (x := embedOrbit x y c)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hS
  have haNear : ∀ᶠ t in 𝓝 (0 : ℝ), dist (α a t) a < δ := by
    have hm := hcont.eventually (Metric.ball_mem_nhds (α a 0) hδ)
    simpa only [Metric.mem_ball, hinit] using hm
  have hbNear : ∀ᶠ t in 𝓝 (0 : ℝ), dist (embedOrbit x y (c + t)) (embedOrbit x y c) < δ := by
    have hc : ContinuousAt (fun t : ℝ => embedOrbit x y (c + t)) 0 :=
      (embedOrbit_deriv h (c + 0)).continuousAt.comp (continuousAt_const.add continuousAt_id)
    have hm := hc.eventually
      (show Metric.ball (embedOrbit x y c) δ ∈ 𝓝 (embedOrbit x y (c + 0)) by
        rw [add_zero]; exact Metric.ball_mem_nhds _ hδ)
    simpa only [Metric.mem_ball, add_zero] using hm
  obtain ⟨B, hB, hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hlocal.and (haNear.and hbNear))
  let b := B / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound : ∀ t ∈ Icc (-b) b, t ∈ Metric.ball (0 : ℝ) B := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> dsimp [b] at * <;> linarith [ht.1, ht.2]
  have htrace (r : ℝ) (hr : |r| ≤ 1) :
      atPair ⟨(r : ℂ), by simpa [Disc, Metric.mem_closedBall, dist_zero_right,
        Complex.norm_real, Real.norm_eq_abs] using hr⟩ (α a b) = embedOrbit x y (c + b * r) := by
    let q : Disc := ⟨(r : ℂ), by simpa [Disc, Metric.mem_closedBall, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs] using hr⟩
    let f := fun t => atPair q (α a t)
    let g := fun t => embedOrbit x y (c + t * r)
    let V := fun v : ℂ × ℂ => (r : ℂ) • field v
    have fh (t) (ht : t ∈ Icc (-b) b) : HasDerivAt f (V (f t)) t := by
      have hd := (atPair q).hasFDerivAt.comp_hasDerivAt t (hBall t (hbound t ht)).1.2
      simpa only [f, V, Function.comp_def, readField] using hd
    have gh (t) : HasDerivAt g (V (g t)) t := by
      have hdr := (hasDerivAt_const t c).add ((hasDerivAt_id t).mul_const r)
      have hd := (embedOrbit_deriv h (c + t * r)).scomp t hdr
      have hh : HasDerivAt g (r • field (g t)) t := by
        simpa only [g, Function.comp_def, Pi.add_apply, id_eq, zero_add, one_mul] using hd
      convert hh using 1
      exact Prod.ext (by simp [V, Complex.real_smul, smul_eq_mul])
        (by simp [V, Complex.real_smul, smul_eq_mul])
    have hLipV : LipschitzOnWith (‖(r : ℂ)‖₊ * K) V S := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro u hu v hv
      dsimp [V]
      rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, mul_assoc]
      simp only [Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hLip.dist_le_mul u hu v hv) (norm_nonneg _)
    have fs (t) (ht : t ∈ Ioo (-b) b) : f t ∈ S := by
      apply hsub
      simpa only [Metric.mem_ball, f, ha] using
        ((atPair_contracts q (α a t) a).trans_lt (hBall t (hbound t (Ioo_subset_Icc_self ht))).2.1)
    have gs (t) (ht : t ∈ Ioo (-b) b) : g t ∈ S := by
      have ht' : t * r ∈ Metric.ball (0 : ℝ) B := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg t) hr).trans_lt
          (by simpa [Metric.mem_ball, Real.dist_eq] using hbound t (Ioo_subset_Icc_self ht))
      exact hsub ((hBall (t * r) ht').2.2)
    have he : f 0 = g 0 := by simp [f, g, hinit, ha]
    have agree := ODE_solution_unique_of_mem_Icc (v := fun _ => V) (s := fun _ => S)
      (fun _ _ => hLipV) (show (0 : ℝ) ∈ Ioo (-b) b from ⟨neg_lt_zero.mpr hb, hb⟩)
      (fun t ht => (fh t ht).continuousAt.continuousWithinAt)
      (fun t ht => fh t (Ioo_subset_Icc_self ht)) fs
      (fun t _ => (gh t).continuousAt.continuousWithinAt) (fun t _ => gh t) gs he
    exact agree (show b ∈ Icc (-b) b from ⟨by linarith, le_rfl⟩)
  let g := fun z : ℂ => (z - c) / b
  have hg (z) (hz : z ∈ Metric.ball (c : ℂ) b) : g z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, show g z = (z - ↑c) / ↑b from rfl,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, div_lt_one hb, ← dist_eq_norm]
    exact hz
  let v := α a b
  let C := fun z => (outside v.1.val (g z), outside v.2.val (g z))
  refine ⟨b, hb, C, ?_, ?_⟩
  · apply DifferentiableOn.prodMk
    · exact (restrict_holo v.1).comp (by fun_prop) hg
    · exact (restrict_holo v.2).comp (by fun_prop) hg
  · intro t ht
    have hbr (z : ℝ) : g (z : ℂ) = (((z - c) / b : ℝ) : ℂ) := by push_cast; rfl
    have hgd := hg _ ht
    rw [hbr] at hgd
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hgd
    have hr : |(t - c) / b| ≤ 1 := hgd.le
    have hh := htrace _ hr
    have htime : c + b * ((t - c) / b) = t := by field_simp; ring
    rw [htime] at hh
    have hgD := Metric.ball_subset_closedBall (hg _ ht)
    dsimp [C]
    rw [outside, outside, dif_pos hgD, dif_pos hgD, ← hh]
    change atPair ⟨g (t : ℂ), hgD⟩ v = atPair _ v
    have heq (hq : (((t - c) / b : ℝ) : ℂ) ∈ Disc) :
        (⟨g (t : ℂ), hgD⟩ : Disc) = ⟨_, hq⟩ := Subtype.ext (hbr t)
    rw [heq]

end
end OMA.Mo264454
open Set Filter
open scoped Topology
namespace OMA.Mo264454
noncomputable section

def strip (d : ℝ) : Set ℂ := {z | |z.im| < d}

theorem isOpen_strip (d : ℝ) : IsOpen (strip d) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

theorem convex_strip (d : ℝ) : Convex ℝ (strip d) := by
  have h : strip d = Complex.imCLM ⁻¹' Ioo (-d) d := by
    ext z
    change |z.im| < d ↔ -d < z.im ∧ z.im < d
    exact abs_lt
  rw [h]
  exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap

theorem phase_rep {p : ℝ} (hp : 0 < p) (z : ℂ) :
    ∃ n : ℤ, (z - n • (p : ℂ)).re ∈ Icc 0 p ∧ (z - n • (p : ℂ)).im = z.im := by
  let n : ℤ := ⌊z.re / p⌋
  refine ⟨n, ?_, ?_⟩
  · have h₁ := (le_div_iff₀ hp).mp (Int.floor_le (z.re / p))
    have h₂ := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (z.re / p))
    have h₁' : (n : ℝ) * p ≤ z.re := h₁
    have h₂' : z.re < ((n : ℝ) + 1) * p := h₂
    simp only [zsmul_eq_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
      Complex.sub_re, Complex.ofReal_re, mem_Icc]
    constructor <;> linarith
  · simp [zsmul_eq_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]

theorem dist_re (z : ℂ) : dist z (z.re : ℂ) = |z.im| := by
  rw [dist_eq_norm, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I from
    sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (Complex.re_add_im z).symm)]
  simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem periodic_open_tube {E : Type*} [PseudoMetricSpace E] {c : E} {p : ℝ}
    (hp : 0 < p) {U : Set (ℂ × E)} (ho : IsOpen U)
    (hper : ∀ w, Function.Periodic (fun z : ℂ => (z,w) ∈ U) (p : ℂ))
    (hreal : ∀ t : ℝ, ((t : ℂ), c) ∈ U) :
    ∃ d > 0, ∀ z w, |z.im| < d → dist w c < d → (z,w) ∈ U := by
  let f := fun t : ℝ => ((t : ℂ), c)
  have hc : IsCompact (f '' Icc 0 p) :=
    isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  obtain ⟨d, hd, hthick⟩ := hc.exists_thickening_subset_open ho (by
    rintro _ ⟨t, _, rfl⟩
    exact hreal t)
  refine ⟨d, hd, fun z w hz hw => ?_⟩
  obtain ⟨n, hn, him⟩ := phase_rep hp z
  let q := z - n • (p : ℂ)
  have hterm : (q,w) ∈ U := hthick (Metric.mem_thickening_iff.mpr
    ⟨f q.re, ⟨q.re, hn, rfl⟩, by
      change max (dist q (q.re : ℂ)) (dist w c) < d
      rw [dist_re]
      exact max_lt (him ▸ hz) hw⟩)
  have hperiod := (hper w).zsmul n q
  have hsum : q + n • (p : ℂ) = z := sub_add_cancel _ _
  rw [hsum] at hperiod
  exact hperiod.mpr hterm

/- The identity theorem glues the local extensions across the real axis. -/
structure Patch (b : ℝ → ℂ × ℂ) where
  center : ℝ
  radius : ℝ
  map : ℂ → ℂ × ℂ
  holo : DifferentiableOn ℂ map (Metric.ball (center : ℂ) radius)
  trace : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (center : ℂ) radius → map t = b t

def Patch.dom {b : ℝ → ℂ × ℂ} (d : Patch b) : Set ℂ :=
  Metric.ball (d.center : ℂ) d.radius

theorem frequently_eq_real {E : Type*} {f g : ℂ → E} {U : Set ℂ}
    (ho : IsOpen U) {r : ℝ} (hr : (r : ℂ) ∈ U)
    (heq : ∀ t : ℝ, (t : ℂ) ∈ U → f t = g t) :
    ∃ᶠ z in 𝓝[≠] (r : ℂ), f z = g z := by
  have h₁ : Tendsto Complex.ofReal (𝓝[≠] r) (𝓝 (r : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto Complex.ofReal (𝓝[≠] r) (𝓝[≠] (r : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₁, by
      filter_upwards [self_mem_nhdsWithin (s := ({r}ᶜ : Set ℝ)) (a := r)] with t ht
      simpa using ht⟩
  have h₃ : ∀ᶠ t : ℝ in 𝓝[≠] r, f (t : ℂ) = g (t : ℂ) :=
    (h₁.eventually (ho.mem_nhds hr)).mono fun t ht => heq t ht
  exact h₂.frequently h₃.frequently

theorem diff_eq_on_real_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f g : ℂ → E} {U : Set ℂ} (ho : IsOpen U)
    (hc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    {r : ℝ} (hr : (r : ℂ) ∈ U)
    (heq : ∀ t : ℝ, (t : ℂ) ∈ U → f t = g t) :
    EqOn f g U :=
  (hf.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd ho) hc hr
    (frequently_eq_real ho hr heq)

theorem re_in_ball {z : ℂ} {r d : ℝ} (hz : z ∈ Metric.ball (r : ℂ) d) :
    (z.re : ℂ) ∈ Metric.ball (r : ℂ) d := by
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [Metric.mem_ball, dist_eq_norm] at hz
  exact (show |z.re - r| ≤ ‖z - (r : ℂ)‖ by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (r : ℂ)))
    |>.trans_lt hz

theorem Patch.agree {b : ℝ → ℂ × ℂ} (a d : Patch b) {z : ℂ}
    (ha : z ∈ a.dom) (hd : z ∈ d.dom) : a.map z = d.map z := by
  have ho : IsOpen (a.dom ∩ d.dom) := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hc : IsPreconnected (a.dom ∩ d.dom) :=
    ((convex_ball (a.center : ℂ) a.radius).inter
      (convex_ball (d.center : ℂ) d.radius)).isPreconnected
  exact diff_eq_on_real_open ho hc (a.holo.mono inter_subset_left)
    (d.holo.mono inter_subset_right) (r := z.re) ⟨re_in_ball ha, re_in_ball hd⟩
    (fun t ht => (a.trace t ht.1).trans (d.trace t ht.2).symm) ⟨ha, hd⟩

def Patch.shift {b : ℝ → ℂ × ℂ} {p : ℝ} (hp : Function.Periodic b p)
    (d : Patch b) : Patch b where
  center := d.center + p
  radius := d.radius
  map := fun z => d.map (z - p)
  holo := by
    apply d.holo.comp (by fun_prop)
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    push_cast at hz
    exact (by convert hz using 2 <;> ring)
  trace := by
    intro t ht
    have ht' : ((t - p : ℝ) : ℂ) ∈ d.dom := by
      change _ ∈ Metric.ball (d.center : ℂ) d.radius
      rw [Metric.mem_ball, dist_eq_norm] at ht ⊢
      push_cast at ht ⊢
      convert ht using 2 <;> ring
    rw [← Complex.ofReal_sub, d.trace _ ht']
    simpa only [sub_add_cancel] using (hp (t-p)).symm

theorem Patch.mem_shift {b : ℝ → ℂ × ℂ} {p : ℝ} (hp : Function.Periodic b p)
    {d : Patch b} {z : ℂ} (hz : z ∈ d.dom) : z + (p : ℂ) ∈ (d.shift hp).dom := by
  change z + (p : ℂ) ∈ Metric.ball ((d.center + p : ℝ) : ℂ) d.radius
  change z ∈ Metric.ball (d.center : ℂ) d.radius at hz
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  push_cast
  convert hz using 2 <;> ring

def region (b : ℝ → ℂ × ℂ) : Set ℂ := ⋃ d : Patch b, d.dom

theorem region_open (b : ℝ → ℂ × ℂ) : IsOpen (region b) :=
  isOpen_iUnion (fun _ => Metric.isOpen_ball)

theorem region_shift {b : ℝ → ℂ × ℂ} {p : ℝ} (hp : Function.Periodic b p)
    {z : ℂ} (hz : z ∈ region b) : z + (p : ℂ) ∈ region b := by
  obtain ⟨d, hd⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨d.shift hp, d.mem_shift hp hd⟩

def glue (b : ℝ → ℂ × ℂ) (z : ℂ) : ℂ × ℂ := by
  classical
  exact if hz : z ∈ region b then (Classical.choose (mem_iUnion.mp hz)).map z else 0

theorem glue_patch {b : ℝ → ℂ × ℂ} {d : Patch b} {z : ℂ} (hz : z ∈ d.dom) :
    glue b z = d.map z := by
  have hr : z ∈ region b := mem_iUnion.mpr ⟨d, hz⟩
  rw [glue, dif_pos hr]
  exact Patch.agree _ d (Classical.choose_spec (mem_iUnion.mp hr)) hz

theorem glue_diff {b : ℝ → ℂ × ℂ} : DifferentiableOn ℂ (glue b) (region b) := by
  intro z hz
  obtain ⟨d, hd⟩ := mem_iUnion.mp hz
  apply DifferentiableAt.differentiableWithinAt
  apply ((d.holo z hd).differentiableAt (Metric.isOpen_ball.mem_nhds hd)).congr_of_eventuallyEq
  have hn : ∀ᶠ q in 𝓝 z, q ∈ d.dom := Metric.isOpen_ball.mem_nhds hd
  exact hn.mono fun _ hq => glue_patch hq

theorem glue_periodic {b : ℝ → ℂ × ℂ} {p : ℝ} (hp : Function.Periodic b p) :
    Function.Periodic (glue b) (p : ℂ) := by
  intro z
  by_cases hz : z ∈ region b
  · obtain ⟨d, hd⟩ := mem_iUnion.mp hz
    rw [glue_patch (d.mem_shift hp hd), glue_patch hd]
    change d.map (z + (p : ℂ) - p) = d.map z
    rw [add_sub_cancel_right]
  · have hz' : z + (p : ℂ) ∉ region b := by
      intro hh
      apply hz
      have tt := region_shift hp.neg hh
      push_cast at tt
      simpa using tt
    rw [glue, glue, dif_neg hz', dif_neg hz]

open S_mo_264454

theorem periodic_holomorphic_extension {x y : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (h : IsRealSolution x y) (hper : ∀ t, x (t+p) = x t ∧ y (t+p) = y t) :
    ∃ d > 0, ∃ C : ℂ → ℂ × ℂ, Function.Periodic C (p : ℂ) ∧
      (∀ t : ℝ, C t = embedOrbit x y t) ∧
      ∀ z ∈ strip d, HasDerivAt C (field (C z)) z := by
  let b := embedOrbit x y
  have hbp : Function.Periodic b p := by
    intro t
    show embedOrbit x y (t+p) = embedOrbit x y t
    simp only [embedOrbit, (hper t).1, (hper t).2]
  have hpch (t : ℝ) : ∃ d : Patch b, (t : ℂ) ∈ d.dom := by
    obtain ⟨r, hr, C, hd, ht⟩ := local_holomorphic_extension h t
    exact ⟨⟨t,r,C,hd,ht⟩, Metric.mem_ball_self hr⟩
  have htrace (t : ℝ) : glue b t = b t := by
    obtain ⟨d, hd⟩ := hpch t
    exact (glue_patch hd).trans (d.trace t hd)
  have hreg (t : ℝ) : (t : ℂ) ∈ region b := mem_iUnion.mpr (hpch t)
  have hperU (w : ℂ) : Function.Periodic
      (fun z : ℂ => (z,w) ∈ Prod.fst ⁻¹' region b) (p : ℂ) := by
    intro z
    apply propext
    change (z + (p : ℂ) ∈ region b) ↔ z ∈ region b
    refine ⟨fun hh => ?_, region_shift hbp⟩
    have ht := region_shift hbp.neg hh
    push_cast at ht
    simpa using ht
  obtain ⟨d, hd, hb⟩ := periodic_open_tube (c := (0 : ℂ)) hp
    ((region_open b).preimage continuous_fst) hperU (fun t => hreg t)
  have hsub : strip d ⊆ region b := fun z hz => hb z 0 hz (by simpa using hd)
  let C := glue b
  have hC : DifferentiableOn ℂ C (strip d) := glue_diff.mono hsub
  refine ⟨d,hd,C,glue_periodic hbp,htrace,?_⟩
  have hD := (hC.analyticOnNhd (isOpen_strip d)).deriv.differentiableOn
  have hF : DifferentiableOn ℂ (fun t => field (C t)) (strip d) := by
    unfold field
    fun_prop
  have hmem (t : ℝ) : (t : ℂ) ∈ strip d := by simpa [strip] using hd
  have hder (t : ℝ) : deriv C (t : ℂ) = field (C t) := by
    have hc := ((hC (t : ℂ) (hmem t)).differentiableAt
      ((isOpen_strip d).mem_nhds (hmem t))).hasDerivAt
    have ho : HasDerivAt Complex.ofReal (1 : ℂ) t := by
      have hh : HasDerivAt Complex.ofReal (Complex.ofRealCLM 1) t :=
        (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
      convert hh using 1
      exact Complex.ofReal_one.symm
    have hh : HasDerivAt (embedOrbit x y) (deriv C (t : ℂ)) t := by
      have he : (C ∘ Complex.ofReal) = embedOrbit x y := funext htrace
      simpa only [one_smul, he] using hc.scomp t ho
    change deriv C (t : ℂ) = field (glue b t)
    rw [htrace t]
    exact hh.unique (embedOrbit_deriv h t)
  have he := diff_eq_on_real_open (isOpen_strip d) (convex_strip d).isPreconnected
    hD hF (hmem 0) (fun t _ => hder t)
  intro z hz
  have hzEq : deriv C z = field (C z) := he hz
  rw [← hzEq]
  exact ((hC z hz).differentiableAt ((isOpen_strip d).mem_nhds hz)).hasDerivAt

end
end OMA.Mo264454
open Set Filter
open scoped Topology
namespace OMA.Mo264454
noncomputable section

abbrev State := ℂ × ℂ

def det (u v : State) : ℂ := u.1 * v.2 - u.2 * v.1

def columns (u v : State) : State →L[ℂ] State :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight u +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v

theorem columns_apply (u v w : State) : columns u v w = w.1 • u + w.2 • v := rfl

def coordinates (u v w : State) : State := (det w v / det u v, det u w / det u v)

theorem coordinates_columns (u v w : State) (hn : det u v ≠ 0) :
    coordinates u v (columns u v w) = w := by
  apply Prod.ext
  · change det (columns u v w) v / det u v = w.1
    rw [div_eq_iff hn, columns_apply]
    simp [det, smul_eq_mul]
    ring
  · change det u (columns u v w) / det u v = w.2
    rw [div_eq_iff hn, columns_apply]
    simp [det, smul_eq_mul]
    ring

theorem columns_coordinates (u v w : State) (hn : det u v ≠ 0) :
    columns u v (coordinates u v w) = w := by
  rw [columns_apply]
  apply Prod.ext
  · change (det w v / det u v) * u.1 + (det u w / det u v) * v.1 = w.1
    field_simp [hn]
    unfold det
    ring
  · change (det w v / det u v) * u.2 + (det u w / det u v) * v.2 = w.2
    field_simp [hn]
    unfold det
    ring

def columnsEquiv (u v : State) (hn : det u v ≠ 0) : State ≃L[ℂ] State :=
  ContinuousLinearEquiv.ofBijective (columns u v)
    (LinearMap.ker_eq_bot.mpr ((show Function.LeftInverse (coordinates u v) (columns u v) from
      fun w => coordinates_columns u v w hn).injective))
    (LinearMap.range_eq_top.mpr fun w => ⟨coordinates u v w, columns_coordinates u v w hn⟩)

theorem columnsEquiv_apply (u v w : State) (hn : det u v ≠ 0) :
    columnsEquiv u v hn w = columns u v w := rfl

/- Use complex phase and complex radial scale as local coordinates. -/
def tubeMap (C : ℂ → State) (q : State) : State := q.2 • C q.1

theorem tube_deriv {C : ℂ → State} {q : State}
    (h : HasDerivAt C (field (C q.1)) q.1) :
    HasFDerivAt (tubeMap C) (columns (q.2 • field (C q.1)) (C q.1)) q := by
  have ht := h.hasFDerivAt.comp q (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hs := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := q)
  have he : columns (q.2 • field (C q.1)) (C q.1) =
      q.2 • ((ContinuousLinearMap.toSpanSingleton ℂ (field (C q.1))).comp
        (ContinuousLinearMap.fst ℂ ℂ ℂ)) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (C q.1) := by
    apply ContinuousLinearMap.ext
    intro w
    change w.1 • (q.2 • field (C q.1)) + w.2 • C q.1 =
      q.2 • (w.1 • field (C q.1)) + w.2 • C q.1
    rw [smul_comm w.1 q.2]
  rw [he]
  exact hs.smul ht

theorem tube_strict_deriv {C : ℂ → State} {d : ℝ}
    (h : ∀ z ∈ strip d, HasDerivAt C (field (C z)) z) {q : State} (hq : q.1 ∈ strip d) :
    HasStrictFDerivAt (tubeMap C) (columns (q.2 • field (C q.1)) (C q.1)) q := by
  have hd : DifferentiableOn ℂ C (strip d) := fun z hz => (h z hz).differentiableAt.differentiableWithinAt
  have hc : ContDiffAt ℂ 1 C q.1 :=
    (hd.analyticOnNhd (isOpen_strip d) q.1 hq).contDiffAt
  have hct : ContDiffAt ℂ 1 (tubeMap C) q :=
    contDiffAt_snd.smul (hc.comp q contDiffAt_fst)
  rw [← (tube_deriv (h q.1 hq)).fderiv]
  exact hct.hasStrictFDerivAt one_ne_zero

def phaseCoeff (v : State) : ℂ := v.1 ^ 3 * v.2 / cross v.1 v.2

def radialCoeff (v : State) : ℂ := v.1 ^ 4 / cross v.1 v.2

def phaseVelocity (C : ℂ → State) (q : State) : ℂ :=
  1 - (q.2 - 1) * ((q.2 + 1) * phaseCoeff (C q.1))

def radialFactor (C : ℂ → State) (q : State) : ℂ :=
  -(q.2 * (q.2 + 1) * radialCoeff (C q.1))

def velocity (C : ℂ → State) (q : State) : State :=
  (phaseVelocity C q, radialFactor C q * (q.2 - 1))

theorem tube_det (C : ℂ → State) (q : State) :
    det (q.2 • field (C q.1)) (C q.1) = q.2 * cross (C q.1).1 (C q.1).2 := by
  simp [det, field, cross, smul_eq_mul]
  ring

theorem tube_velocity (C : ℂ → State) (q : State) (hq : cross (C q.1).1 (C q.1).2 ≠ 0) :
    columns (q.2 • field (C q.1)) (C q.1) (velocity C q) = field (tubeMap C q) := by
  apply Prod.ext
  · simp [columns_apply, velocity, phaseVelocity, radialFactor, phaseCoeff, radialCoeff, field,
      tubeMap, smul_eq_mul]
    field_simp [hq]
    unfold cross
    ring
  · simp [columns_apply, velocity, phaseVelocity, radialFactor, phaseCoeff, radialCoeff, field,
      tubeMap, smul_eq_mul]
    field_simp [hq]
    ring

theorem image_open_of_strict {H : State → State} {U : Set State} (ho : IsOpen U)
    (h : ∀ q ∈ U, ∃ d : State ≃L[ℂ] State, HasStrictFDerivAt H (d : State →L[ℂ] State) q) :
    IsOpen (H '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨d, hd⟩ := h q hq
  let e := hd.toOpenPartialHomeomorph H
  have hx : q ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hopen := e.isOpen_image_of_subset_source (e.open_source.inter ho) inter_subset_left
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨q, ⟨hx, hq⟩, rfl⟩) ?_
  exact image_mono inter_subset_right

theorem norm_deriv_mul {f : ℝ → ℂ} {t : ℝ} {k : ℂ}
    (hf : HasDerivAt f (k * f t) t) :
    HasDerivAt (fun a => ‖f a‖) (k.re * ‖f t‖) t := by
  let g := fun a : ℝ => Complex.exp (((a - t : ℝ) : ℂ) * k) * f t
  have harg : HasDerivAt (fun a : ℝ => ((a - t : ℝ) : ℂ) * k) k t := by
    have hd := (ContinuousLinearMap.toSpanSingleton ℝ k).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).sub_const t)
    simpa [Function.comp_def, Complex.real_smul] using hd
  have hg : HasDerivAt g (k * f t) t := by
    simpa only [g, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
      harg.cexp.mul_const (f t)
  have heq : g t = f t := by simp [g]
  have hl : (fun a => f a - g a) =o[𝓝 t] (fun a => a - t) := by
    have hh := hf.isLittleO.sub hg.isLittleO
    simpa only [heq, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] using hh
  have ha : (fun a => ‖f a‖ - ‖g a‖) =o[𝓝 t] (fun a => a - t) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    exact (hl.def hc).mono fun a ha => (abs_norm_sub_norm_le (f a) (g a)).trans ha
  have hn : HasDerivAt (fun a => ‖g a‖) (k.re * ‖f t‖) t := by
    have he : (fun a => ‖g a‖) = fun a => Real.exp ((a - t) * k.re) * ‖f t‖ := by
      funext a
      simp [g, norm_mul, Complex.norm_exp, Complex.mul_re]
    rw [he]
    simpa using (((hasDerivAt_id t).sub_const t).mul_const k.re).exp.mul_const ‖f t‖
  apply hasDerivAt_iff_isLittleO.mpr
  have hh := ha.add hn.isLittleO
  refine hh.congr_left ?_
  intro a
  rw [heq]
  ring

end
end OMA.Mo264454
open Set Filter
open scoped Topology
namespace OMA.Mo264454
noncomputable section

def barrier (G P : State → ℝ) (q : State) : ℝ := max (G q) (P q)

/- Lift each short trajectory segment by the local inverse supplied by the derivative. -/
theorem barrier_invariant
    {H V : State → State} {D : Set State} {G P : State → ℝ} {a T : ℝ}
    (ho : IsOpen D)
    (hcompact : IsCompact (H '' {q | barrier G P q ≤ a}))
    (hD : ∀ q, barrier G P q ≤ a → q ∈ D)
    (hlocal : ∀ q ∈ D, ∃ A : State ≃L[ℂ] State,
      HasStrictFDerivAt H (A : State →L[ℂ] State) q ∧ A (V q) = field (H q))
    (hdec : ∀ (g : ℝ → State) (t : ℝ), g t ∈ D → HasDerivAt g (V (g t)) t →
      ∃ u v : ℝ, HasDerivAt (G ∘ g) u t ∧ HasDerivAt (P ∘ g) v t ∧ u ≤ 0 ∧ v ≤ 0)
    {f : ℝ → State} (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (field (f t)) t)
    (hinit : f 0 ∈ H '' {q | barrier G P q ≤ a}) :
    ∀ t ∈ Icc 0 T, f t ∈ H '' {q | barrier G P q ≤ a} := by
  let W := H '' {q | barrier G P q ≤ a}
  let S := f ⁻¹' W
  have hfc : ContinuousOn f (Icc 0 T) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hclose : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hfc.preimage_isClosed_of_isClosed isClosed_Icc hcompact.isClosed
  apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclose hinit
  rintro t ⟨htK, ht0, htT⟩
  obtain ⟨q, hq, hqt⟩ : ∃ q, barrier G P q ≤ a ∧ H q = f t := htK
  obtain ⟨A, hA, _⟩ := hlocal q (hD q hq)
  let e := hA.toOpenPartialHomeomorph H
  have hsrc : q ∈ e.source := hA.mem_toOpenPartialHomeomorph_source
  have heq : e q = f t := hqt
  have htar : f t ∈ e.target := heq ▸ e.map_source hsrc
  let g := fun u => e.symm (f u)
  have hgt : g t = q := by
    change e.symm (f t) = q
    rw [← heq, e.left_inv hsrc]
  have hfcAt : ContinuousAt f t := (hf t ⟨ht0, htT.le⟩).continuousAt
  have hgcAt : ContinuousAt g t := (e.continuousAt_symm htar).comp hfcAt
  have hgood : ∀ᶠ u in 𝓝 t, f u ∈ e.target ∧ g u ∈ D ∧ u < T := by
    have h₁ := hfcAt.eventually (e.open_target.mem_nhds htar)
    have h₂ := hgcAt.eventually (ho.mem_nhds (show g t ∈ D from hgt ▸ hD q hq))
    exact h₁.and (h₂.and (Iio_mem_nhds htT))
  obtain ⟨b, hb, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hgood
  have hsub (u : ℝ) (hu : u ∈ Icc t (t + b/2)) : u ∈ Metric.ball t b := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2]
  have hdata (u : ℝ) (hu : u ∈ Icc t (t + b/2)) :
      ∃ v w : ℝ, HasDerivAt (G ∘ g) v u ∧ HasDerivAt (P ∘ g) w u ∧ v ≤ 0 ∧ w ≤ 0 := by
    obtain ⟨hfu, hgu, huT⟩ := hBall u (hsub u hu)
    obtain ⟨B, hB, hVel⟩ := hlocal (g u) hgu
    have hinv := e.hasFDerivAt_symm (f' := B) hfu hB.hasFDerivAt
    have hd := (hinv.restrictScalars ℝ).comp_hasDerivAt u
      (hf u ⟨ht0.trans hu.1, huT.le⟩)
    have hr : H (g u) = f u := e.right_inv hfu
    have hev : B.symm (field (f u)) = V (g u) := by
      rw [← hr, ← hVel, B.symm_apply_apply]
    change HasDerivAt g (B.symm (field (f u))) u at hd
    rw [hev] at hd
    exact hdec g u hgu hd
  have hmonoG : AntitoneOn (G ∘ g) (Icc t (t + b/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro u hu
      obtain ⟨v, w, hv, hw, h₁, h₂⟩ := hdata u hu
      exact hv.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨v, w, hv, hw, h₁, h₂⟩ := hdata u (interior_subset hu)
      exact hv.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨v, w, hv, hw, h₁, h₂⟩ := hdata u (interior_subset hu)
      rwa [hv.deriv]
  have hmonoP : AntitoneOn (P ∘ g) (Icc t (t + b/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro u hu
      obtain ⟨v, w, hv, hw, h₁, h₂⟩ := hdata u hu
      exact hw.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨v, w, hv, hw, h₁, h₂⟩ := hdata u (interior_subset hu)
      exact hw.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨v, w, hv, hw, h₁, h₂⟩ := hdata u (interior_subset hu)
      rwa [hw.deriv]
  have hnb : Set.Ioc t (t+b/2) ∈ 𝓝[>] t :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
  apply Filter.mem_of_superset hnb
  intro u hu
  have hu' : u ∈ Icc t (t + b/2) := ⟨hu.1.le, hu.2⟩
  have ht' : t ∈ Icc t (t + b/2) := ⟨le_rfl, by linarith⟩
  refine ⟨g u, ?_, e.right_inv (hBall u (hsub u hu')).1⟩
  change max (G (g u)) (P (g u)) ≤ a
  have hg := hmonoG ht' hu' hu.1.le
  have hp := hmonoP ht' hu' hu.1.le
  change G (g u) ≤ G (g t) at hg
  change P (g u) ≤ P (g t) at hp
  rw [hgt] at hg hp
  exact max_le (hg.trans ((le_max_left _ _).trans hq)) (hp.trans ((le_max_right _ _).trans hq))

end
end OMA.Mo264454
open Set Filter
open scoped Topology
namespace OMA.Mo264454
noncomputable section

theorem exists_periodic_le {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hc : Continuous f) (hper : Function.Periodic f p) :
    ∃ M, ∀ t, f t ≤ M := by
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.le) hc.continuousOn
  refine ⟨f c, fun t => ?_⟩
  obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ hp t
  rw [he]
  exact hm ⟨hs.1, hs.2.le⟩

theorem exists_periodic_pos_le {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hc : Continuous f) (hper : Function.Periodic f p) (hpos : ∀ t, 0 < f t) :
    ∃ m > 0, ∀ t, m ≤ f t := by
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp.le) hc.continuousOn
  refine ⟨f c, hpos c, fun t => ?_⟩
  obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ hp t
  rw [he]
  exact hm ⟨hs.1, hs.2.le⟩

/- Center the periodic contraction rate by its average and integrate the remainder. -/
theorem exists_weight {b : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hb : Continuous b) (hper : Function.Periodic b p)
    (havg : 0 < ∫ t in (0 : ℝ)..p, b t) :
    ∃ a > 0, ∃ w : ℝ → ℝ, Function.Periodic w p ∧ (∀ t, 0 < w t) ∧
      ∀ t, HasDerivAt w (w t * (b t - a)) t := by
  let a := (∫ t in (0 : ℝ)..p, b t) / p
  have ha : 0 < a := div_pos havg hp
  let bf := fun t => b t - a
  have hbc : Continuous bf := hb.sub continuous_const
  have hbf : Function.Periodic bf p := fun t => congrArg (· - a) (hper t)
  let F := fun t => ∫ u in (0 : ℝ)..t, bf u
  have hF t : HasDerivAt F (bf t) t :=
    intervalIntegral.integral_hasDerivAt_right (hbc.intervalIntegrable _ _)
      hbc.stronglyMeasurable.stronglyMeasurableAtFilter hbc.continuousAt
  have hint : ∫ u in (0 : ℝ)..p, bf u = 0 := by
    change ∫ u in (0 : ℝ)..p, (b u - a) = 0
    rw [intervalIntegral.integral_sub (hb.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    dsimp [a]
    field_simp [hp.ne'] <;> ring
  have hFp : Function.Periodic F p := by
    intro t
    have hmain : (∫ u in (0 : ℝ)..t, bf u) + (∫ u in t..(t+p), bf u) =
        ∫ u in (0 : ℝ)..(t+p), bf u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hbc.intervalIntegrable 0 t) (hbc.intervalIntegrable t (t + p))
    rw [hbf.intervalIntegral_add_eq t 0, zero_add, hint, add_zero] at hmain
    exact hmain.symm
  refine ⟨a, ha, fun t => Real.exp (F t), fun t => congrArg Real.exp (hFp t),
    fun _ => Real.exp_pos _, fun t => (hF t).exp⟩

def plusGauge (w : ℝ → ℝ) (M : ℝ) (q : State) : ℝ :=
  q.1.im + M * w q.1.re * ‖q.2 - 1‖

def minusGauge (w : ℝ → ℝ) (M : ℝ) (q : State) : ℝ :=
  -q.1.im + M * w q.1.re * ‖q.2 - 1‖

theorem gauge_barrier (w : ℝ → ℝ) (M : ℝ) (q : State) :
    barrier (plusGauge w M) (minusGauge w M) q =
      |q.1.im| + M * w q.1.re * ‖q.2 - 1‖ := by
  rw [barrier, plusGauge, minusGauge, max_add_add_right, ← abs_eq_max_neg]

def transverseRate (C : ℂ → State) (b : ℝ → ℝ) (a : ℝ) (q : State) : ℝ :=
  (b q.1.re - a) * (phaseVelocity C q).re + (radialFactor C q).re

def phaseFactor (C : ℂ → State) (q : State) : ℂ :=
  (q.2 + 1) * phaseCoeff (C q.1)

theorem phase_vel_bound (C : ℂ → State) (q : State) {D : ℝ}
    (hD : ‖phaseFactor C q‖ ≤ D) :
    |(phaseVelocity C q).im| ≤ D * ‖q.2 - 1‖ := by
  have he : (phaseVelocity C q).im = -((q.2 - 1) * phaseFactor C q).im := by
    simp [phaseVelocity, phaseFactor]
  rw [he, abs_neg]
  exact (Complex.abs_im_le_norm _).trans
    (by rw [norm_mul, mul_comm D]; exact mul_le_mul_of_nonneg_left hD (norm_nonneg _))

theorem gauge_deriv {C : ℂ → State} {b w : ℝ → ℝ} {a m M D : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hM : 0 < M) (hsize : D ≤ (M * m) * (a/2))
    (hwm : ∀ r, m ≤ w r) (hw : ∀ r, HasDerivAt w (w r * (b r - a)) r)
    (g : ℝ → State) (t : ℝ) (hrate : transverseRate C b a (g t) ≤ -(a/2))
    (hphase : ‖phaseFactor C (g t)‖ ≤ D)
    (hg : HasDerivAt g (velocity C (g t)) t) :
    ∃ u v : ℝ, HasDerivAt (plusGauge w M ∘ g) u t ∧
      HasDerivAt (minusGauge w M ∘ g) v t ∧ u ≤ 0 ∧ v ≤ 0 := by
  let q := g t
  have hfst := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hg
  have hsnd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hg
  have hr : HasDerivAt (fun s => (g s).1.re) (phaseVelocity C q).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfst
  have hi : HasDerivAt (fun s => (g s).1.im) (phaseVelocity C q).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hfst
  have hn : HasDerivAt (fun s => ‖(g s).2 - 1‖)
      ((radialFactor C q).re * ‖q.2 - 1‖) t :=
    norm_deriv_mul (hsnd.sub_const 1)
  have hwt := (hw q.1.re).scomp t hr
  have hx : HasDerivAt (fun s => M * w (g s).1.re * ‖(g s).2 - 1‖)
      (M * w q.1.re * ‖q.2 - 1‖ * transverseRate C b a q) t := by
    have hh := (hwt.const_mul M).mul hn
    have hh' : HasDerivAt (fun s => M * w (g s).1.re * ‖(g s).2 - 1‖)
        (M * ((phaseVelocity C q).re * (w q.1.re * (b q.1.re - a))) * ‖q.2 - 1‖ +
          M * w q.1.re * ((radialFactor C q).re * ‖q.2 - 1‖)) t := hh
    convert hh' using 1 <;> first | rfl | (unfold transverseRate; ring)
  have hbound := phase_vel_bound C q hphase
  have hnon : 0 ≤ M * w q.1.re * ‖q.2 - 1‖ :=
    mul_nonneg (mul_nonneg hM.le (hm.le.trans (hwm _))) (norm_nonneg _)
  have hterm : M * w q.1.re * ‖q.2 - 1‖ * transverseRate C b a q ≤ -(D * ‖q.2 - 1‖) := by
    calc
      _ ≤ M * w q.1.re * ‖q.2 - 1‖ * (-(a/2)) :=
        mul_le_mul_of_nonneg_left hrate hnon
      _ = -((M * w q.1.re * (a/2)) * ‖q.2 - 1‖) := by ring
      _ ≤ _ := by
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact hsize.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hwm _) hM.le) (by positivity))
  refine ⟨_, _, hi.add hx, hi.neg.add hx, ?_, ?_⟩
  · linarith [le_abs_self (phaseVelocity C q).im]
  · linarith [neg_le_abs (phaseVelocity C q).im]

end
end OMA.Mo264454
open Set Filter
open scoped Topology
namespace OMA.Mo264454
noncomputable section

theorem gauge_continuous {w : ℝ → ℝ} (hw : Continuous w) (M : ℝ) :
    Continuous (barrier (plusGauge w M) (minusGauge w M)) := by
  have he := funext (gauge_barrier w M)
  rw [he]
  fun_prop

theorem gauge_periodic {w : ℝ → ℝ} {p : ℝ} (hw : Function.Periodic w p) (M : ℝ) (s : ℂ) :
    Function.Periodic (fun z => barrier (plusGauge w M) (minusGauge w M) (z,s)) (p : ℂ) := by
  intro z
  change barrier (plusGauge w M) (minusGauge w M) (z + (p : ℂ), s) =
    barrier (plusGauge w M) (minusGauge w M) (z, s)
  rw [gauge_barrier, gauge_barrier]
  simp [Complex.add_re, Complex.add_im, hw z.re]

theorem gauge_controls {w : ℝ → ℝ} {M m δ : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hw : ∀ t, m ≤ w t) (q : State)
    (hq : barrier (plusGauge w M) (minusGauge w M) q ≤ min δ (M * m * δ) / 2)
    (hδ : 0 < δ) : |q.1.im| < δ ∧ dist q.2 1 < δ := by
  rw [gauge_barrier] at hq
  have hm' : 0 < M * m := mul_pos hM hm
  have hb : M * m * ‖q.2 - 1‖ ≤ M * w q.1.re * ‖q.2 - 1‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw _) hM.le) (norm_nonneg _)
  have hnn : 0 ≤ M * m * ‖q.2 - 1‖ := mul_nonneg hm'.le (norm_nonneg _)
  have h₁ := min_le_left δ (M * m * δ)
  have h₂ := min_le_right δ (M * m * δ)
  have hpos : 0 < M * m * δ := mul_pos hm' hδ
  have hnon : 0 ≤ M * w q.1.re * ‖q.2 - 1‖ := hnn.trans hb
  constructor
  · have ht := (le_add_of_nonneg_right (a := |q.1.im|) hnon).trans hq
    linarith only [ht, h₁, hδ]
  · rw [dist_eq_norm]
    by_contra! hlarge
    have hmul := mul_le_mul_of_nonneg_left hlarge hm'.le
    have hle := hb.trans ((le_add_of_nonneg_left (abs_nonneg q.1.im)).trans hq)
    linarith only [hmul, hle, h₂, hpos]

/- Periodicity reduces each closed sublevel to a compact set of representatives. -/
theorem compact_gauge_image {p m M δ : ℝ} (hp : 0 < p) (hm : 0 < m) (hM : 0 < M)
    (hδ : 0 < δ) {w : ℝ → ℝ} (hw : Continuous w) (hwp : Function.Periodic w p)
    (hwm : ∀ t, m ≤ w t)
    {H : State → State} (hHp : ∀ s, Function.Periodic (fun z => H (z,s)) (p : ℂ))
    (hH : ∀ q, |q.1.im| < δ → dist q.2 1 < δ → ContinuousAt H q)
    {a : ℝ} (ha : a ≤ min δ (M * m * δ) / 2) :
    IsCompact (H '' {q | barrier (plusGauge w M) (minusGauge w M) q ≤ a}) := by
  let Q := barrier (plusGauge w M) (minusGauge w M)
  let S : Set State := {q | Q q ≤ a} ∩
    (fun q : State => q.1.re) ⁻¹' Icc 0 p
  have hs : IsClosed S := (isClosed_le (gauge_continuous hw M) continuous_const).inter
    (isClosed_Icc.preimage (Complex.continuous_re.comp continuous_fst))
  have hsbound : Bornology.IsBounded S := by
    apply Bornology.IsBounded.subset
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := δ + p)).prod
        (Metric.isBounded_closedBall (x := (1 : ℂ)) (r := δ)))
    intro q hq
    obtain ⟨hi, hj⟩ := gauge_controls hM hm hwm q (hq.1.trans ha) hδ
    refine ⟨?_, hj.le⟩
    rw [Metric.mem_closedBall]
    have hd : dist (q.1.re : ℂ) 0 = q.1.re := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.2.1]
    calc
      dist q.1 0 ≤ dist q.1 (q.1.re : ℂ) + dist (q.1.re : ℂ) 0 := dist_triangle _ _ _
      _ ≤ δ + p := by rw [dist_re, hd]; exact add_le_add hi.le hq.2.2
  have hK := Metric.isCompact_of_isClosed_isBounded hs hsbound
  have hcont : ContinuousOn H S := by
    intro q hq
    obtain ⟨hi,hj⟩ := gauge_controls hM hm hwm q (hq.1.trans ha) hδ
    exact (hH q hi hj).continuousWithinAt
  have hEq : H '' S = H '' {q | Q q ≤ a} := by
    apply Subset.antisymm (image_mono inter_subset_left)
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨n, hn, _⟩ := phase_rep hp q.1
    let z := q.1 - n • (p : ℂ)
    have he : z + n • (p : ℂ) = q.1 := sub_add_cancel _ _
    have hlev := (gauge_periodic hwp M q.2).zsmul n z
    have hHn := (hHp q.2).zsmul n z
    change Q (z + n • (p : ℂ), q.2) = Q (z, q.2) at hlev
    change H (z + n • (p : ℂ), q.2) = H (z, q.2) at hHn
    rw [he] at hlev hHn
    refine ⟨(z, q.2), ⟨?_, hn⟩, hHn.symm⟩
    change Q (z, q.2) ≤ a
    rw [← hlev]
    exact hq
  rw [← hEq]
  exact hK.image_of_continuousOn hcont

end
end OMA.Mo264454
open Set Filter
open scoped Topology
namespace OMA.Mo264454
noncomputable section
open S_mo_264454

def goodRegion (C : ℂ → State) (d : ℝ) (b : ℝ → ℝ) (a D : ℝ) : Set State :=
  {q | q.1 ∈ strip d ∧ q.2 ≠ 0 ∧ cross (C q.1).1 (C q.1).2 ≠ 0 ∧
    transverseRate C b a q < -(a/2) ∧ ‖phaseFactor C q‖ < D}

theorem continuous_phase_radial {C : ℂ → State} {q : State}
    (hc : ContinuousAt C q.1) (hz : cross (C q.1).1 (C q.1).2 ≠ 0) :
    ContinuousAt (fun q : State => phaseCoeff (C q.1)) q ∧
      ContinuousAt (fun q : State => radialCoeff (C q.1)) q := by
  have hCq : ContinuousAt (fun q : State => C q.1) q := hc.comp continuousAt_fst
  have hv₁ := hCq.fst
  have hv₂ := hCq.snd
  have hden : ContinuousAt (fun q : State => cross (C q.1).1 (C q.1).2) q := by
    unfold cross
    fun_prop
  exact ⟨((hv₁.pow 3).mul hv₂).div hden hz, (hv₁.pow 4).div hden hz⟩

theorem goodRegion_open {C : ℂ → State} {d : ℝ} {b : ℝ → ℝ} {a D : ℝ}
    (hC : ∀ z ∈ strip d, ContinuousAt C z) (hb : Continuous b) :
    IsOpen (goodRegion C d b a D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  rcases hq with ⟨hstrip, hs, hcross, hrate, hphase⟩
  have hc := hC q.1 hstrip
  have hCq : ContinuousAt (fun q : State => C q.1) q := hc.comp continuousAt_fst
  have h₁ := hCq.fst
  have h₂ := hCq.snd
  have hden : ContinuousAt (fun q : State => cross (C q.1).1 (C q.1).2) q := by
    unfold cross
    fun_prop
  obtain ⟨hpc, hrc⟩ := continuous_phase_radial hc hcross
  have hpF : ContinuousAt (phaseFactor C) q :=
    (continuousAt_snd.add continuousAt_const).mul hpc
  have hpV : ContinuousAt (phaseVelocity C) q :=
    continuousAt_const.sub ((continuousAt_snd.sub continuousAt_const).mul hpF)
  have hrF : ContinuousAt (radialFactor C) q :=
    ((continuousAt_snd.mul (continuousAt_snd.add continuousAt_const)).mul hrc).neg
  have hbr : ContinuousAt (fun q : State => b q.1.re) q :=
    hb.continuousAt.comp (Complex.continuous_re.continuousAt.comp continuousAt_fst)
  have hcc : ContinuousAt (transverseRate C b a) q :=
    ((hbr.sub continuousAt_const).mul (Complex.continuous_re.continuousAt.comp hpV)).add
      (Complex.continuous_re.continuousAt.comp hrF)
  have hpp : ContinuousAt (fun q => ‖phaseFactor C q‖) q := hpF.norm
  have hS : ∀ᶠ r : State in 𝓝 q, r.1 ∈ strip d :=
    continuousAt_fst.eventually ((isOpen_strip d).mem_nhds hstrip)
  have hN : ∀ᶠ r : State in 𝓝 q, r.2 ≠ 0 :=
    continuousAt_snd.eventually (isOpen_ne.mem_nhds hs)
  have hZ : ∀ᶠ r : State in 𝓝 q, cross (C r.1).1 (C r.1).2 ≠ 0 :=
    hden.eventually (isOpen_ne.mem_nhds hcross)
  have hR : ∀ᶠ r : State in 𝓝 q, transverseRate C b a r < -(a/2) :=
    hcc.eventually (Iio_mem_nhds hrate)
  have hP : ∀ᶠ r : State in 𝓝 q, ‖phaseFactor C r‖ < D :=
    hpp.eventually (Iio_mem_nhds hphase)
  exact hS.and (hN.and (hZ.and (hR.and hP)))

theorem goodRegion_periodic {C : ℂ → State} {d p : ℝ} {b : ℝ → ℝ} {a D : ℝ}
    (hC : Function.Periodic C (p : ℂ)) (hb : Function.Periodic b p) (s : ℂ) :
    Function.Periodic (fun z : ℂ => (z,s) ∈ goodRegion C d b a D) (p : ℂ) := by
  intro z
  apply propext
  change (z + (p : ℂ), s) ∈ goodRegion C d b a D ↔
    (z, s) ∈ goodRegion C d b a D
  simp [goodRegion, strip, transverseRate, phaseVelocity, radialFactor, phaseFactor,
    Complex.add_re, Complex.add_im, hC z, hb z.re]

theorem trapping_neighborhood (x y : ℝ → ℝ) (p : ℝ) (hx : IsRealSolution x y) (hp : 0 < p)
    (hper : ∀ t, x (t+p) = x t ∧ y (t+p) = y t)
    (hn : ¬ ∀ t, x t = x 0 ∧ y t = y 0) :
    ∃ U : Set State, IsOpen U ∧ Bornology.IsBounded U ∧
      (∀ t, embedOrbit x y t ∈ U) ∧
      ∀ (f : ℝ → State) (T : ℝ), (∀ t ∈ Icc 0 T, HasDerivAt f (field (f t)) t) →
        f 0 ∈ U → ∀ t ∈ Icc 0 T, f t ∈ U := by
  obtain ⟨d,hd,C,hCp,hCt,hCd⟩ := periodic_holomorphic_extension hp hx hper
  have hReal (r : ℝ) : (r : ℂ) ∈ strip d := by simpa [strip] using hd
  have hCc (z : ℂ) (hz : z ∈ strip d) := (hCd z hz).continuousAt
  have hv := cross_pos hx hp hper hn
  have hcast (r : ℝ) : cross (C (r : ℂ)).1 (C (r : ℂ)).2 =
      ((cross (x r) (y r) : ℝ) : ℂ) := by
    rw [hCt r]
    simp only [embedOrbit, cross]
    push_cast
    rfl
  have hcross (r : ℝ) : cross (C (r : ℂ)).1 (C (r : ℂ)).2 ≠ 0 := by
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (hv r).ne'
  let b := fun r : ℝ => 2 * (radialCoeff (C (r : ℂ))).re
  have hbEq (r : ℝ) : b r = 2 * x r ^ 4 / cross (x r) (y r) := by
    have hnum : (C (r : ℂ)).1 ^ 4 = ((x r ^ 4 : ℝ) : ℂ) := by
      rw [hCt r]
      push_cast
      rfl
    change 2 * ((C (r : ℂ)).1 ^ 4 / cross (C (r : ℂ)).1 (C (r : ℂ)).2).re = _
    rw [hnum, hcast, ← Complex.ofReal_div, Complex.ofReal_re, mul_div_assoc]
  have hxb : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).1.continuousAt
  have hcb : Continuous (fun r => cross (x r) (y r)) :=
    continuous_iff_continuousAt.mpr fun t => (cross_deriv hx t).continuousAt
  have hbc : Continuous b := by
    rw [funext hbEq]
    exact ((continuous_const.mul (hxb.pow 4)).div hcb fun t => (hv t).ne')
  have hbp : Function.Periodic b p := by
    intro t
    simp only [hbEq, (hper t).1, (hper t).2]
  have hbAvg : 0 < ∫ t in (0 : ℝ)..p, b t := by
    rw [funext hbEq]
    exact cross_average_pos hx hp hper hn
  obtain ⟨a,ha,w,hwp,hwpos,hw⟩ := exists_weight hp hbc hbp hbAvg
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  obtain ⟨m,hm,hwm⟩ := exists_periodic_pos_le hp hwc hwp hwpos
  let f := fun r : ℝ => ‖phaseFactor C ((r : ℂ),1)‖
  have hfc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have hc0 : ContinuousAt (fun u : ℝ => ((u : ℂ), (1 : ℂ))) r :=
      Complex.continuous_ofReal.continuousAt.prodMk continuousAt_const
    obtain ⟨hpc, _⟩ :=
      continuous_phase_radial (q := ((r : ℂ),1)) (hCc _ (hReal r)) (hcross r)
    have hcc : ContinuousAt (fun q : State => phaseFactor C q) ((r : ℂ),1) :=
      (continuousAt_snd.add continuousAt_const).mul hpc
    exact (hcc.comp (f := fun u : ℝ => ((u : ℂ), (1 : ℂ))) hc0).norm
  have hfp : Function.Periodic f p := by
    intro r
    change ‖phaseFactor C ((↑(r+p) : ℂ),1)‖ = ‖phaseFactor C ((r : ℂ),1)‖
    simp only [phaseFactor, Complex.ofReal_add, hCp (r : ℂ)]
  obtain ⟨D₀,hD₀⟩ := exists_periodic_le hp hfc hfp
  let D := D₀ + 1
  have hD : 0 < D := by
    have hh : 0 ≤ D₀ := (norm_nonneg _).trans (hD₀ 0)
    dsimp [D]
    linarith
  let O := goodRegion C d b a D
  have hO := goodRegion_open (a := a) (D := D) hCc hbc
  have hOr (t : ℝ) : ((t : ℂ),1) ∈ O := by
    refine ⟨hReal t, one_ne_zero, hcross t, ?_, ?_⟩
    · have he : transverseRate C b a ((t : ℂ),1) = -a := by
        change (b ((t : ℂ)).re - a) * (phaseVelocity C ((t : ℂ),1)).re +
          (radialFactor C ((t : ℂ),1)).re = -a
        simp [phaseVelocity, radialFactor, b, Complex.mul_re] <;> ring
      rw [he]
      linarith
    · change f t < D
      dsimp [D]
      linarith [hD₀ t]
  obtain ⟨δ,hδ,hTube⟩ := periodic_open_tube hp hO
    (goodRegion_periodic (d := d) (a := a) (D := D) hCp hbp) hOr
  let M := (D + 1) / (m * (a/2))
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hMsize : D ≤ (M*m)*(a/2) := by
    have he : (M*m)*(a/2) = D+1 := by
      dsimp [M]
      field_simp [hm.ne', ha.ne'] <;> ring
    rw [he]
    linarith
  let η := min δ (M * m * δ) / 2
  have hη : 0 < η := half_pos (lt_min hδ (mul_pos (mul_pos hM hm) hδ))
  let G := plusGauge w M
  let P := minusGauge w M
  let H := tubeMap C
  let Q := barrier G P
  have hsmall (q : State) (hq : Q q ≤ η) : q ∈ O := by
    obtain ⟨hi,hs⟩ := gauge_controls hM hm hwm q hq hδ
    exact hTube q.1 q.2 hi hs
  have hlocal (q : State) (hq : q ∈ O) : ∃ A : State ≃L[ℂ] State,
      HasStrictFDerivAt H (A : State →L[ℂ] State) q ∧ A (velocity C q) = field (H q) := by
    rcases hq with ⟨hqs,hqn,hqc,_,_⟩
    have hdet : det (q.2 • field (C q.1)) (C q.1) ≠ 0 := by
      rw [tube_det]
      exact mul_ne_zero hqn hqc
    let A := columnsEquiv (q.2 • field (C q.1)) (C q.1) hdet
    exact ⟨A, tube_strict_deriv hCd hqs, tube_velocity C q hqc⟩
  have hdec (g : ℝ → State) (t : ℝ) (hq : g t ∈ O) (hg : HasDerivAt g (velocity C (g t)) t) :
      ∃ u v : ℝ, HasDerivAt (G ∘ g) u t ∧ HasDerivAt (P ∘ g) v t ∧ u ≤ 0 ∧ v ≤ 0 := by
    exact gauge_deriv ha hm hM hMsize hwm hw g t hq.2.2.2.1.le hq.2.2.2.2.le hg
  have hHp (s : ℂ) : Function.Periodic (fun z => H (z,s)) (p : ℂ) :=
    fun z => congrArg (s • ·) (hCp z)
  have hK (r : ℝ) (hr : r ≤ η) : IsCompact (H '' {q | Q q ≤ r}) := by
    refine compact_gauge_image hp hm hM hδ hwc hwp hwm hHp ?_ hr
    intro q hi hs
    have hh := hTube q.1 q.2 hi hs
    exact (tube_deriv (hCd q.1 hh.1)).continuousAt
  let U := H '' {q | Q q < η}
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · refine image_open_of_strict (isOpen_lt (gauge_continuous hwc M) continuous_const) ?_
    intro q hq
    obtain ⟨A,hA,_⟩ := hlocal q (hsmall q hq.le)
    exact ⟨A,hA⟩
  · refine (hK η le_rfl).isBounded.subset (image_mono ?_)
    intro r hr
    change Q r ≤ η
    exact (show Q r < η from hr).le
  · intro t
    refine ⟨((t : ℂ),1), ?_, ?_⟩
    · change barrier (plusGauge w M) (minusGauge w M) ((t : ℂ),1) < η
      rw [gauge_barrier]
      simpa using hη
    · change (1 : ℂ) • C (t : ℂ) = embedOrbit x y t
      rw [one_smul, hCt]
  · intro f T hf hf0 t ht
    obtain ⟨q,hq,hqf⟩ : ∃ q, Q q < η ∧ H q = f 0 := hf0
    have hinit : f 0 ∈ H '' {r | Q r ≤ Q q} := ⟨q, (show Q q ≤ Q q from le_rfl), hqf⟩
    have hstay := barrier_invariant hO (hK (Q q) hq.le)
      (fun r hr => hsmall r (hr.trans hq.le)) hlocal hdec hf hinit t ht
    refine image_mono ?_ hstay
    intro r hr
    change Q r < η
    exact lt_of_le_of_lt hr hq

end
end OMA.Mo264454

theorem OMA.solution : type_of% @OMA.S_mo_264454.main := by
  intro x y p hx hp hper hn
  obtain ⟨U, hU, hbounded, hcontains, hinv⟩ :=
    Mo264454.trapping_neighborhood x y p hx hp hper hn
  refine ⟨U, hU, hbounded, hcontains, ?_⟩
  intro z w T hz hstart
  apply hinv (fun t => (z t, w t)) T _ hstart
  intro t ht
  exact (hz t ht).1.prodMk (hz t ht).2
