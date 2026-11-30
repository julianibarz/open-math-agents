import OMAStatements.S_mo_336461
/- References:
Ali Taghavi, Non-existence of a parametrically compatible metric to a complete geodesible vector field, 2019, https://mathoverflow.net/questions/336461
Mathlib contributors, Picard–Lindelöf existence, 2026, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/PicardLindelof.html
Mathlib contributors, ODE uniqueness by Grönwall’s inequality, 2026, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/Gronwall.html
Global integral-curve proof pattern adapted from proofs/BrennanConjecture.brennan_universalSpectrumBounded.lean.
-/
import Mathlib

-- Problem: Non-existence of a parametrically compatible metric to a complete geodesible vector field on $\mathbb{R}^2\setminus\{p,q\}$
-- Upstream: formal-conjectures statements/mo-336461.lean:0 (declaration OMA.S_mo_336461.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_336461
open Set Filter
open scoped ContDiff Topology Manifold NNReal

namespace PuncturedHorizontal

def radiusSq (p x : ℝ × ℝ) : ℝ :=
  (x.1 - p.1)^2 + (x.2 - p.2)^2

noncomputable def weight (p x : ℝ × ℝ) : ℝ := radiusSq p x / (1 + radiusSq p x)

noncomputable def speed (p q x : ℝ × ℝ) : ℝ := weight p x * weight q x

noncomputable def horizontal (p q x : ℝ × ℝ) : ℝ × ℝ := (speed p q x, 0)

noncomputable def reciprocal (p q x : ℝ × ℝ) : ℝ :=
  (1 + (radiusSq p x)⁻¹) * (1 + (radiusSq q x)⁻¹)

lemma radius_nonneg (p x : ℝ × ℝ) : 0 ≤ radiusSq p x := by
  unfold radiusSq
  positivity

lemma radius_pos {p x : ℝ × ℝ} (hx : x ≠ p) : 0 < radiusSq p x := by
  rcases ne_or_eq x.1 p.1 with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  · have h₂ : x.2 ≠ p.2 := fun h₂ => hx (Prod.ext h h₂)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂))

lemma denom_pos (p x : ℝ × ℝ) : 0 < 1 + radiusSq p x :=
  by linarith [radius_nonneg p x]

lemma weight_nonneg (p x : ℝ × ℝ) : 0 ≤ weight p x :=
  div_nonneg (radius_nonneg p x) (denom_pos p x).le

lemma weight_le_one (p x : ℝ × ℝ) : weight p x ≤ 1 := by
  apply (div_le_iff₀ (denom_pos p x)).2
  linarith

lemma weight_pos {p x : ℝ × ℝ} (hx : x ≠ p) : 0 < weight p x :=
  div_pos (radius_pos hx) (denom_pos p x)

lemma speed_pos {p q x : ℝ × ℝ} (hx : x ∈ puncturedPlane p q) :
    0 < speed p q x :=
  mul_pos (weight_pos hx.1) (weight_pos hx.2)

lemma radius_smooth (p : ℝ × ℝ) : ContDiff ℝ ∞ (radiusSq p) := by
  unfold radiusSq
  fun_prop

lemma weight_smooth (p : ℝ × ℝ) : ContDiff ℝ ∞ (weight p) := by
  exact (radius_smooth p).div (contDiff_const.add (radius_smooth p))
    (fun x => (denom_pos p x).ne')

lemma speed_smooth (p q : ℝ × ℝ) : ContDiff ℝ ∞ (speed p q) :=
  (weight_smooth p).mul (weight_smooth q)

lemma punctured_open (p q : ℝ × ℝ) : IsOpen (puncturedPlane p q) := by
  change IsOpen (({p} : Set (ℝ × ℝ))ᶜ ∩ ({q} : Set (ℝ × ℝ))ᶜ)
  exact isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl

lemma reciprocal_eq {p q x : ℝ × ℝ} (hx : x ∈ puncturedPlane p q) :
    reciprocal p q x = (speed p q x)⁻¹ := by
  have hp := (radius_pos hx.1).ne'
  have hq := (radius_pos hx.2).ne'
  unfold reciprocal speed weight
  rw [mul_inv, inv_div, inv_div]
  field_simp
  ring

lemma dx_congr {M : Set (ℝ × ℝ)} (ho : IsOpen M) {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g M) {x : ℝ × ℝ} (hx : x ∈ M) : dx f x = dx g x := by
  have ho' : IsOpen ((fun s : ℝ => (s, x.2)) ⁻¹' M) := ho.preimage (by fun_prop)
  have he := ho'.mem_nhds (show x.1 ∈ (fun s : ℝ => (s, x.2)) ⁻¹' M from hx)
  have hev : (fun s : ℝ => f (s, x.2)) =ᶠ[𝓝 x.1] (fun s : ℝ => g (s, x.2)) :=
    Filter.mem_of_superset he (fun s hs => h hs)
  exact hev.deriv_eq

lemma dy_congr {M : Set (ℝ × ℝ)} (ho : IsOpen M) {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g M) {x : ℝ × ℝ} (hx : x ∈ M) : dy f x = dy g x := by
  have ho' : IsOpen ((fun s : ℝ => (x.1, s)) ⁻¹' M) := ho.preimage (by fun_prop)
  have he := ho'.mem_nhds (show x.2 ∈ (fun s : ℝ => (x.1, s)) ⁻¹' M from hx)
  have hev : (fun s : ℝ => f (x.1, s)) =ᶠ[𝓝 x.2] (fun s : ℝ => g (x.1, s)) :=
    Filter.mem_of_superset he (fun s hs => h hs)
  exact hev.deriv_eq

lemma dy_radius (p x : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ => radiusSq p (x.1, y)) (2 * (x.2 - p.2)) x.2 := by
  have h := (hasDerivAt_id x.2).sub_const p.2
  have h' := (hasDerivAt_const x.2 ((x.1 - p.1)^2)).add (h.pow 2)
  convert h' using 1 <;> first | rfl | simp

noncomputable def transverseTerm (p q x : ℝ × ℝ) : ℝ :=
  (2 * (x.2 - p.2) / (radiusSq p x)^2) * (1 + (radiusSq q x)⁻¹)

lemma dy_reciprocal {p q x : ℝ × ℝ} (hx : x ∈ puncturedPlane p q) :
    HasDerivAt (fun y : ℝ => reciprocal p q (x.1, y))
      (-transverseTerm p q x - transverseTerm q p x) x.2 := by
  have hp := (dy_radius p x).inv (radius_pos hx.1).ne'
  have hq := (dy_radius q x).inv (radius_pos hx.2).ne'
  convert (hp.const_add 1).mul (hq.const_add 1) using 1 <;> try rfl
  simp only [transverseTerm, Pi.inv_apply, Prod.eta]
  ring

noncomputable def metricCross (p q : ℝ × ℝ) (g : MetricField) (x : ℝ × ℝ) : ℝ :=
  -(g.g12 x * speed p q x)

-- The second Euler–Lagrange equation controls the derivative across each horizontal segment.
lemma cross_dx {p q : ℝ × ℝ} {g : MetricField}
    (hg : IsUnitSpeedGeodesicVF (puncturedPlane p q) g (horizontal p q))
    {x : ℝ × ℝ} (hx : x ∈ puncturedPlane p q) :
    dx (metricCross p q g) x = transverseTerm p q x + transverseTerm q p x := by
  have h11 : EqOn g.g11 (fun z => reciprocal p q z ^ 2) (puncturedPlane p q) := by
    intro z hz
    have hn := (speed_pos hz).ne'
    have he := (hg z hz).1
    simp [gEval, horizontal] at he
    change g.g11 z = reciprocal p q z ^ 2
    rw [reciprocal_eq hz]
    field_simp
    nlinarith only [he]
  have hdy := dy_congr (punctured_open p q) h11 hx
  have hder : deriv (fun y => reciprocal p q (x.1, y)^2) x.2 =
      2 * reciprocal p q x * (-transverseTerm p q x - transverseTerm q p x) := by
    change deriv ((fun y : ℝ => reciprocal p q (x.1, y)) ^ 2) x.2 = _
    simpa using ((dy_reciprocal hx).pow 2).deriv
  have he := (hg x hx).2.2
  change speed p q x * dx (fun z => g.g12 z * speed p q z + g.g22 z * 0) x +
    0 * dy (fun z => g.g12 z * speed p q z + g.g22 z * 0) x =
      (1 / 2 : ℝ) * (dy g.g11 x * (speed p q x)^2 +
        2 * dy g.g12 x * speed p q x * 0 + dy g.g22 x * 0^2) at he
  simp only [mul_zero, add_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  change dy g.g11 x = deriv (fun y : ℝ => reciprocal p q (x.1, y)^2) x.2 at hdy
  rw [hdy, hder, reciprocal_eq hx] at he
  have hn := (speed_pos hx).ne'
  have hd : dx (fun z => g.g12 z * speed p q z) x =
      -transverseTerm p q x - transverseTerm q p x := by
    apply mul_left_cancel₀ hn
    calc
      speed p q x * dx (fun z => g.g12 z * speed p q z) x = _ := he
      _ = _ := by field_simp
  change deriv (fun s : ℝ => g.g12 (s, x.2) * speed p q (s, x.2)) x.1 = _ at hd
  change deriv (-(fun s : ℝ => g.g12 (s, x.2) * speed p q (s, x.2))) x.1 = _
  rw [deriv.neg, hd]
  ring

def flat : MetricField := ⟨fun _ => 1, fun _ => 0, fun _ => 1⟩

lemma flat_metric (M : Set (ℝ × ℝ)) : IsRiemannianMetricOn M flat := by
  refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, ?_⟩
  intro x _ v hv
  have hv' : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! hc
    exact hv (Prod.ext hc.1 hc.2)
  rcases hv' with h | h
  · simpa [flat, gEval, pow_two] using
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg v.2)
  · simpa [flat, gEval, pow_two] using
      add_pos_of_nonneg_of_pos (sq_nonneg v.1) (sq_pos_of_ne_zero h)

lemma normalized (p q : ℝ × ℝ) :
    ∃ (g : MetricField) (lam : ℝ × ℝ → ℝ),
      IsRiemannianMetricOn (puncturedPlane p q) g ∧
      ContDiffOn ℝ ∞ lam (puncturedPlane p q) ∧
      (∀ x ∈ puncturedPlane p q, 0 < lam x) ∧
      IsUnitSpeedGeodesicVF (puncturedPlane p q) g
        (fun x => (lam x * (horizontal p q x).1, lam x * (horizontal p q x).2)) := by
  let lam : ℝ × ℝ → ℝ := fun x => (speed p q x)⁻¹
  refine ⟨flat, lam, flat_metric _, (speed_smooth p q).contDiffOn.inv
    (fun x hx => (speed_pos hx).ne'), fun x hx => inv_pos.mpr (speed_pos hx), ?_⟩
  let u : ℝ × ℝ → ℝ := fun x => lam x * speed p q x
  have hu : EqOn u (fun _ => 1) (puncturedPlane p q) := fun x hx =>
    inv_mul_cancel₀ (speed_pos hx).ne'
  change IsUnitSpeedGeodesicVF _ flat (fun x => (u x, lam x * 0))
  simp only [mul_zero]
  intro x hx
  have hcdx (c : ℝ) : dx (fun _ => c) x = 0 := by simp [dx]
  have hcdy (c : ℝ) : dy (fun _ => c) x = 0 := by simp [dy]
  have hdx : dx u x = 0 := (dx_congr (punctured_open p q) hu hx).trans (hcdx 1)
  have hdy : dy u x = 0 := (dy_congr (punctured_open p q) hu hx).trans (hcdy 1)
  have hux : u x = 1 := hu hx
  simp [flat, gEval, hux, hdx, hdy, hcdx, hcdy]

lemma dx_weight (p : ℝ × ℝ) (y x : ℝ) :
    HasDerivAt (fun u : ℝ => weight p (u, y))
      (2 * (x - p.1) / (1 + radiusSq p (x, y))^2) x := by
  have h : HasDerivAt (fun u : ℝ => radiusSq p (u, y)) (2 * (x - p.1)) x := by
    have hd := (((hasDerivAt_id x).sub_const p.1).pow 2).add
      (hasDerivAt_const x ((y - p.2)^2))
    convert hd using 1 <;> first | rfl | simp
  have hd := h.div (h.const_add 1) (denom_pos p (x, y)).ne'
  convert hd using 1 <;> try rfl
  ring

lemma dx_weight_bound (p : ℝ × ℝ) (y x : ℝ) :
    ‖deriv (fun u : ℝ => weight p (u, y)) x‖ ≤ 2 := by
  rw [(dx_weight p y x).deriv, Real.norm_eq_abs, abs_div,
    abs_of_pos (sq_pos_of_ne_zero (denom_pos p (x, y)).ne'), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero (denom_pos p (x, y)).ne')).2
  have ha : |x - p.1| ≤ 1 + (x - p.1)^2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x - p.1 + 1 / 2)],
      by nlinarith [sq_nonneg (x - p.1 - 1 / 2)]⟩
  have hb : 1 + (x - p.1)^2 ≤ (1 + radiusSq p (x, y))^2 := by
    have hc := sq_nonneg (radiusSq p (x, y))
    have hd := radius_nonneg p (x, y)
    have he : (x - p.1)^2 ≤ radiusSq p (x, y) := by
      simp only [radiusSq, le_add_iff_nonneg_right]
      exact sq_nonneg _
    nlinarith only [hc, hd, he]
  exact mul_le_mul_of_nonneg_left (ha.trans hb) (by norm_num)

lemma speed_slice_smooth (p q : ℝ × ℝ) (y : ℝ) :
    ContDiff ℝ ∞ (fun u : ℝ => speed p q (u, y)) :=
  (speed_smooth p q).comp (by fun_prop)

lemma speed_slice_lip (p q : ℝ × ℝ) (y : ℝ) :
    LipschitzWith 4 (fun u : ℝ => speed p q (u, y)) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((speed_slice_smooth p q y).differentiable (by simp))
  intro x
  change ‖deriv (fun u : ℝ => speed p q (u, y)) x‖ ≤ (4 : ℝ)
  let f : ℝ → ℝ := fun u => weight p (u, y)
  let g : ℝ → ℝ := fun u => weight q (u, y)
  have hf : HasDerivAt f (deriv f x) x := (dx_weight p y x).differentiableAt.hasDerivAt
  have hg : HasDerivAt g (deriv g x) x := (dx_weight q y x).differentiableAt.hasDerivAt
  change ‖deriv (f * g) x‖ ≤ (4 : ℝ)
  rw [(hf.mul hg).deriv]
  have hfx : ‖f x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p (x, y))]
    exact weight_le_one p (x, y)
  have hgx : ‖g x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg q (x, y))]
    exact weight_le_one q (x, y)
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ (2 : ℝ) * 1 + 1 * 2 :=
      add_le_add (mul_le_mul (dx_weight_bound p y x) hgx (norm_nonneg _) (by norm_num))
        (mul_le_mul hfx (dx_weight_bound q y x) (norm_nonneg _) (by norm_num))
    _ = 4 := by norm_num

-- The bounded speed gives the same local time interval at every starting point.
lemma scalar_flow (v : ℝ → ℝ) (hv : ContDiff ℝ 1 v) {K : ℝ≥0}
    (hl : LipschitzWith K v) (hb : ∀ x, ‖v x‖ ≤ 1) (x₀ : ℝ) :
    ∃ γ : ℝ → ℝ, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  have hm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
      (fun z => (⟨z, v z⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have he : ∀ z : ℝ, ∃ γ : ℝ → ℝ, γ 0 = z ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ v (Ioo (-1) 1) := by
    intro z
    have hi : IsPicardLindelof (fun _ : ℝ => v)
        (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) z 1 0 1 K := by
      refine ⟨fun _ _ => hl.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ w _ => hb w, ?_⟩
      norm_num
    obtain ⟨γ, hγ0, hγ⟩ := hi.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨γ, hγ0, fun t ht => ?_⟩
    exact ((hγ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  obtain ⟨γ, hγ0, hγ⟩ :=
    exists_isMIntegralCurve_of_isMIntegralCurveOn hm (by norm_num : (0 : ℝ) < 1) he x₀
  refine ⟨γ, hγ0, fun t => ?_⟩
  have ht : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hγ t)
  simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    using ht.hasDerivAt

lemma horizontal_complete (p q : ℝ × ℝ) :
    IsCompleteVFOn (puncturedPlane p q) (horizontal p q) := by
  refine ⟨(speed_smooth p q).contDiffOn.prodMk contDiffOn_const, ?_, ?_⟩
  · intro x hx h
    exact (speed_pos hx).ne' (congrArg Prod.fst h)
  · intro x hx
    let v : ℝ → ℝ := fun u => speed p q (u, x.2)
    have hLip : LipschitzWith 4 v := speed_slice_lip p q x.2
    have hv : ContDiff ℝ 1 v := (speed_slice_smooth p q x.2).of_le (by simp)
    have hb (u : ℝ) : ‖v u‖ ≤ 1 := by
      change ‖weight p (u, x.2) * weight q (u, x.2)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))]
      simpa using mul_le_mul (weight_le_one p (u, x.2)) (weight_le_one q (u, x.2))
        (weight_nonneg q (u, x.2)) (by norm_num : (0 : ℝ) ≤ 1)
    obtain ⟨γ, hγ0, hγ⟩ := scalar_flow v hv hLip hb x.1
    have avoid (a : ℝ × ℝ) (ha : a = p ∨ a = q) (hxa : x ≠ a) (t : ℝ) :
        (γ t, x.2) ≠ a := by
      intro e
      have hey := congrArg (fun z : ℝ × ℝ => z.2) e
      have hex := congrArg (fun z : ℝ × ℝ => z.1) e
      change x.2 = a.2 at hey
      change γ t = a.1 at hex
      have hzero : v a.1 = 0 := by
        change speed p q (a.1, x.2) = 0
        rw [hey, Prod.eta]
        rcases ha with rfl | rfl <;> simp [speed, weight, radiusSq]
      have hconst (s : ℝ) : HasDerivAt (fun _ : ℝ => a.1) (v a.1) s := by
        rw [hzero]
        exact hasDerivAt_const s a.1
      have heq : γ = (fun _ : ℝ => a.1) :=
        ODE_solution_unique_univ (t₀ := t) (v := fun _ => v) (s := fun _ => univ)
          (fun _ => hLip.lipschitzOnWith) (fun s => ⟨hγ s, mem_univ _⟩)
          (fun s => ⟨hconst s, mem_univ _⟩) hex
      have hxe : x.1 = a.1 := hγ0.symm.trans (congrFun heq 0)
      exact hxa (Prod.ext hxe hey)
    refine ⟨fun t => (γ t, x.2), Prod.ext hγ0 rfl,
      fun t => ⟨avoid p (Or.inl rfl) hx.1 t, avoid q (Or.inr rfl) hx.2 t⟩, ?_⟩
    intro t
    exact (hγ t).prodMk (hasDerivAt_const t x.2)

lemma transverse_nonneg (p q x : ℝ × ℝ) (hy : p.2 ≤ x.2) :
    0 ≤ transverseTerm p q x := by
  unfold transverseTerm
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy)) (sq_nonneg _))
    (add_nonneg (by norm_num) (inv_nonneg.mpr (radius_nonneg q x)))

-- The derivative grows at least as fast as the inverse cube of the height near a puncture.
lemma transverse_lower (p q : ℝ × ℝ) {t x : ℝ} (ht : 0 < t)
    (hx : x ∈ Ioo (p.1 - t) (p.1 + t)) :
    1 / (2 * t^3) ≤ transverseTerm p q (x, p.2 + t) := by
  have hab : (x - p.1)^2 ≤ t^2 := by
    have hl : 0 ≤ t - (x - p.1) := by linarith [hx.2]
    have hu : 0 ≤ t + (x - p.1) := by linarith [hx.1]
    nlinarith only [mul_nonneg hl hu]
  have hp : (x, p.2 + t) ≠ p := fun e => by
    have h := congrArg Prod.snd e
    change p.2 + t = p.2 at h
    linarith
  have hb : radiusSq p (x, p.2 + t) ≤ 2 * t^2 := by
    unfold radiusSq
    dsimp
    nlinarith only [hab]
  have hsq : radiusSq p (x, p.2 + t)^2 ≤ (2 * t^2)^2 := by
    gcongr
    exact radius_nonneg _ _
  have hnum : 1 / (2 * t^3) ≤ 2 * t / radiusSq p (x, p.2 + t)^2 := by
    apply (div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero (radius_pos hp).ne')).2
    nlinarith only [hsq]
  refine hnum.trans ?_
  have hsub : (p.2 + t) - p.2 = t := by ring
  unfold transverseTerm
  dsimp only
  rw [hsub]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
    (inv_nonneg.mpr (radius_nonneg q _)))

-- Compare the jump across a shrinking segment with the bounded jump between fixed vertical lines.
lemma incompatible_ordered (p q : ℝ × ℝ) (hpq : q.2 ≤ p.2) :
    ¬ ∃ g : MetricField, IsRiemannianMetricOn (puncturedPlane p q) g ∧
      IsUnitSpeedGeodesicVF (puncturedPlane p q) g (horizontal p q) := by
  rintro ⟨g, hm, hg⟩
  let f := metricCross p q g
  have hf : ContDiffOn ℝ ∞ f (puncturedPlane p q) :=
    (hm.2.1.mul (speed_smooth p q).contDiffOn).neg
  let a := min p.1 q.1 - 1
  let b := max p.1 q.1 + 1
  have ha₁ : a < p.1 := by dsimp [a]; linarith [min_le_left p.1 q.1]
  have ha₂ : a < q.1 := by dsimp [a]; linarith [min_le_right p.1 q.1]
  have hb₁ : p.1 < b := by dsimp [b]; linarith [le_max_left p.1 q.1]
  have hb₂ : q.1 < b := by dsimp [b]; linarith [le_max_right p.1 q.1]
  have hac : Continuous (fun t : ℝ => f (a, p.2 + t)) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun t =>
      ⟨fun e => ha₁.ne (congrArg Prod.fst e), fun e => ha₂.ne (congrArg Prod.fst e)⟩)
  have hbc : Continuous (fun t : ℝ => f (b, p.2 + t)) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun t =>
      ⟨fun e => hb₁.ne' (congrArg Prod.fst e), fun e => hb₂.ne' (congrArg Prod.fst e)⟩)
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (hbc.sub hac)).bddAbove
  let T := max K 0 + 2
  have hT : 1 < T := by dsimp [T]; linarith [le_max_right K 0]
  have hTpos : 0 < T := by linarith
  let t := T⁻¹
  have ht : 0 < t := inv_pos.mpr hTpos
  have ht₁ : t ≤ 1 := by
    change T⁻¹ ≤ 1
    rw [← one_div]
    exact (div_le_iff₀ hTpos).2 (by linarith)
  let F : ℝ → ℝ := fun x => f (x, p.2 + t)
  have hbound : F b - F a ≤ K := hK ⟨t, ⟨ht.le, ht₁⟩, rfl⟩
  have hmem (x : ℝ) : (x, p.2 + t) ∈ puncturedPlane p q :=
    ⟨fun e => (show p.2 + t ≠ p.2 by linarith) (congrArg Prod.snd e),
      fun e => (show p.2 + t ≠ q.2 by linarith) (congrArg Prod.snd e)⟩
  have hFc : ContDiff ℝ ∞ (f ∘ fun u : ℝ => (u, p.2 + t)) :=
    hf.comp_contDiff (by fun_prop) hmem
  have hfd : Differentiable ℝ F := hFc.differentiable (by simp)
  have hd (x : ℝ) : deriv F x =
      transverseTerm p q (x, p.2 + t) + transverseTerm q p (x, p.2 + t) :=
    cross_dx hg (hmem x)
  have hmon : Monotone F := monotone_of_deriv_nonneg hfd (fun x => by
    rw [hd]
    exact add_nonneg (transverse_nonneg _ _ _ (by dsimp; linarith))
      (transverse_nonneg _ _ _ (by dsimp; linarith)))
  have hleft : a ≤ p.1 - t := by dsimp [a]; linarith [min_le_left p.1 q.1]
  have hright : p.1 + t ≤ b := by dsimp [b]; linarith [le_max_left p.1 q.1]
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope F (show p.1 - t < p.1 + t by linarith)
    hfd.continuous.continuousOn hfd.differentiableOn
  have hbig : 1 / (2 * t^3) ≤ deriv F c := by
    rw [hd]
    exact (transverse_lower p q ht hc).trans (le_add_of_nonneg_right
      (transverse_nonneg _ _ _ (by dsimp; linarith)))
  rw [he] at hbig
  have hmul := (div_le_div_iff₀ (show 0 < 2 * t^3 by positivity)
    (show 0 < p.1 + t - (p.1 - t) by linarith)).mp hbig
  have hcentral : 1 ≤ (F (p.1 + t) - F (p.1 - t)) * t^2 := by
    apply le_of_mul_le_mul_left (a := 2 * t) _ (by positivity)
    nlinarith only [hmul]
  have hgap : F (p.1 + t) - F (p.1 - t) ≤ K := by
    linarith [hmon hleft, hmon hright]
  have hgap' := hcentral.trans (mul_le_mul_of_nonneg_right hgap (sq_nonneg t))
  have hcancel : T * t^2 = t := by
    dsimp [t]
    field_simp
  have hsmall : K * t^2 < 1 := calc
    _ < T * t^2 := mul_lt_mul_of_pos_right
      (by dsimp [T]; linarith [le_max_left K 0]) (sq_pos_of_ne_zero ht.ne')
    _ = t := hcancel
    _ ≤ 1 := ht₁
  exact (not_lt_of_ge hgap') hsmall

end PuncturedHorizontal

open PuncturedHorizontal

theorem OMA.solution : type_of% @OMA.S_mo_336461.main := by
  intro p q _
  dsimp only
  rcases le_total q.2 p.2 with h | h
  · exact ⟨horizontal p q, horizontal_complete p q, normalized p q, incompatible_ordered p q h⟩
  · have hs : puncturedPlane q p = puncturedPlane p q := by
      ext z
      exact and_comm
    rw [← hs]
    exact ⟨horizontal q p, horizontal_complete q p, normalized q p, incompatible_ordered q p h⟩
