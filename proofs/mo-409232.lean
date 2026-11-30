import OMAStatements.S_mo_409232

/- References:
Eduardo Longa, When are nodal lines on a sphere geodesics? (2021), https://mathoverflow.net/questions/409232/when-are-nodal-lines-on-a-sphere-geodesics
Mathlib contributors, Fourier series on AddCircle and Parseval’s identity (2026), https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/AddCircle.html
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

-- Problem: When are nodal lines on a sphere geodesics?
-- Upstream: formal-conjectures statements/mo-409232.lean:0 (declaration OMA.S_mo_409232.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace OMA.Nodal
open S_mo_409232
open scoped ContDiff Topology
open Filter Set

abbrev Vec3 := ℝ × ℝ × ℝ

noncomputable def chart (v : Vec3 → ℝ) (w : ℝ × ℝ) : ℝ := v (sphereParam w.1 w.2)

theorem param_smooth : ContDiff ℝ ∞ (fun w : ℝ × ℝ => sphereParam w.1 w.2) := by
  unfold sphereParam
  fun_prop

theorem chart_smooth {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (chart v) :=
  hv.comp param_smooth

theorem param_mem (θ φ : ℝ) : sphereParam θ φ ∈ S2 := by
  change (Real.sin θ * Real.cos φ)^2 + (Real.sin θ * Real.sin φ)^2 +
    Real.cos θ ^ 2 = 1
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

theorem radial_eq {v : Vec3 → ℝ} {p : Vec3} (hp : p ∈ S2) : radialExt v p = v p := by
  change p.1^2+p.2.1^2+p.2.2^2=1 at hp
  simp [radialExt, hp, show (p.1,p.2.1,p.2.2) = p from rfl]

theorem radial_smoothAt {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) {p : Vec3}
    (hp : p ∈ S2) : ContDiffAt ℝ ∞ (radialExt v) p := by
  change p.1^2+p.2.1^2+p.2.2^2=1 at hp
  have h := (show ContDiffAt ℝ ∞ (fun x : Vec3 => x.1^2+x.2.1^2+x.2.2^2) p by
    fun_prop).sqrt (by rw [hp]; norm_num)
  have hn : Real.sqrt (p.1^2+p.2.1^2+p.2.2^2) ≠ 0 := by rw [hp]; simp
  unfold radialExt
  exact ContDiffAt.comp (g := v) p hv.contDiffAt
    (((show ContDiffAt ℝ ∞ (fun x : Vec3 => x.1) p by fun_prop).div h hn).prodMk
      (((show ContDiffAt ℝ ∞ (fun x : Vec3 => x.2.1) p by fun_prop).div h hn).prodMk
        ((show ContDiffAt ℝ ∞ (fun x : Vec3 => x.2.2) p by fun_prop).div h hn)))

noncomputable def coordinate (v : Vec3 → ℝ) (p w : Vec3) : ℝ :=
  fderiv ℝ (radialExt v) p w

theorem coordinate_dx {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) {p : Vec3} (hp : p ∈ S2) :
    dx (radialExt v) p = coordinate v p (1,0,0) := by
  have h := (radial_smoothAt hv hp).differentiableAt (by simp)
  have hd : HasDerivAt (fun t : ℝ => (t,p.2.1,p.2.2)) ((1,0,0) : Vec3) p.1 := (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk
    (hasDerivAt_const p.1 p.2.2))
  have h' := h.hasFDerivAt.comp_hasDerivAt p.1 (l := radialExt v) hd
  exact h'.deriv

theorem coordinate_dy {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) {p : Vec3} (hp : p ∈ S2) :
    dy (radialExt v) p = coordinate v p (0,1,0) := by
  have h := (radial_smoothAt hv hp).differentiableAt (by simp)
  have hd : HasDerivAt (fun t : ℝ => (p.1,t,p.2.2)) ((0,1,0) : Vec3) p.2.1 := (hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk
    (hasDerivAt_const p.2.1 p.2.2))
  have h' := h.hasFDerivAt.comp_hasDerivAt p.2.1 (l := radialExt v) hd
  exact h'.deriv

theorem coordinate_dz {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) {p : Vec3} (hp : p ∈ S2) :
    dz (radialExt v) p = coordinate v p (0,0,1) := by
  have h := (radial_smoothAt hv hp).differentiableAt (by simp)
  have hd : HasDerivAt (fun t : ℝ => (p.1,p.2.1,t)) ((0,0,1) : Vec3) p.2.2 := (hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk
    (hasDerivAt_id p.2.2))
  have h' := h.hasFDerivAt.comp_hasDerivAt p.2.2 (l := radialExt v) hd
  exact h'.deriv

theorem coordinate_eval (v : Vec3 → ℝ) (p : Vec3) (a b c : ℝ) :
    coordinate v p (a,b,c) =
      a * coordinate v p (1,0,0) + b * coordinate v p (0,1,0) +
      c * coordinate v p (0,0,1) := by
  have hvec : (a,b,c) = a • ((1,0,0) : Vec3) + b • ((0,1,0) : Vec3) +
      c • ((0,0,1) : Vec3) := by ext <;> simp
  conv_lhs => rw [hvec]
  simp only [coordinate, map_add, map_smul, smul_eq_mul]

theorem coordinate_radial {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) {p : Vec3} (hp : p ∈ S2) :
    coordinate v p p = 0 := by
  have h := (radial_smoothAt hv hp).differentiableAt (by simp)
  have hscale : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have hp' : p.1^2+p.2.1^2+p.2.2^2=1 := hp
  have he : (fun t : ℝ => v p) =ᶠ[𝓝 (1:ℝ)] (fun t => radialExt v (t • p)) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    have hr : (t * p.1)^2 + (t * p.2.1)^2 + (t * p.2.2)^2 = t^2 := by
      linear_combination t^2 * hp'
    simp only [radialExt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hr, Real.sqrt_sq ht.le]
    rw [mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ ht.ne']
  have h₁ : HasDerivAt (fun t : ℝ => radialExt v (t • p)) (coordinate v p p) 1 := by
    have h' : HasFDerivAt (radialExt v) (fderiv ℝ (radialExt v) p) ((1 : ℝ) • p) := by
      simpa only [one_smul] using h.hasFDerivAt
    exact h'.comp_hasDerivAt 1 (l := radialExt v) hscale
  exact (h₁.congr_of_eventuallyEq he).unique (hasDerivAt_const 1 (v p))

theorem chartθ_deriv_coord {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) (θ φ : ℝ) :
    HasDerivAt (fun t => chart v (t,φ))
      (coordinate v (sphereParam θ φ)
        (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ)) θ := by
  have h := (radial_smoothAt hv (param_mem θ φ)).differentiableAt (by simp)
  have hs : HasDerivAt (fun t => sphereParam t φ)
      (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ) θ :=
    ((Real.hasDerivAt_sin θ).mul_const _).prodMk
      (((Real.hasDerivAt_sin θ).mul_const _).prodMk (Real.hasDerivAt_cos θ))
  exact (h.hasFDerivAt.comp_hasDerivAt θ (l := radialExt v) hs).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (radial_eq (v := v) (param_mem t φ)).symm)

theorem chartφ_deriv_coord {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) (θ φ : ℝ) :
    HasDerivAt (fun t => chart v (θ,t))
      (coordinate v (sphereParam θ φ)
        (Real.sin θ * (-Real.sin φ), Real.sin θ * Real.cos φ, 0)) φ := by
  have h := (radial_smoothAt hv (param_mem θ φ)).differentiableAt (by simp)
  have hs : HasDerivAt (fun t => sphereParam θ t)
      (Real.sin θ * (-Real.sin φ), Real.sin θ * Real.cos φ, 0) φ :=
    ((Real.hasDerivAt_cos φ).const_mul (Real.sin θ)).prodMk
      (((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)).prodMk (hasDerivAt_const φ (Real.cos θ)))
  exact (h.hasFDerivAt.comp_hasDerivAt φ (l := radialExt v) hs).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (radial_eq (v := v) (param_mem θ t)).symm)

noncomputable def chartθ (v : Vec3 → ℝ) (w : ℝ × ℝ) : ℝ := fderiv ℝ (chart v) w (1,0)
noncomputable def chartφ (v : Vec3 → ℝ) (w : ℝ × ℝ) : ℝ := fderiv ℝ (chart v) w (0,1)

theorem chartθ_smooth {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (chartθ v) :=
  ((chart_smooth hv).fderiv_right (by simp)).clm_apply contDiff_const

theorem chartφ_smooth {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (chartφ v) :=
  ((chart_smooth hv).fderiv_right (by simp)).clm_apply contDiff_const

theorem chartθ_deriv {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) (θ φ : ℝ) :
    HasDerivAt (fun t => chart v (t,φ)) (chartθ v (θ,φ)) θ := by
  have hd : HasDerivAt (fun t : ℝ => (t,φ)) ((1,0) : ℝ × ℝ) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ)
  exact ((chart_smooth hv).differentiable (by simp) (θ,φ)).hasFDerivAt.comp_hasDerivAt
    θ (l := chart v) hd

theorem chartφ_deriv {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) (θ φ : ℝ) :
    HasDerivAt (fun t => chart v (θ,t)) (chartφ v (θ,φ)) φ := by
  have hd : HasDerivAt (fun t : ℝ => (θ,t)) ((0,1) : ℝ × ℝ) φ :=
    (hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ)
  exact ((chart_smooth hv).differentiable (by simp) (θ,φ)).hasFDerivAt.comp_hasDerivAt
    φ (l := chart v) hd

/-- The spherical-coordinate energy identity, multiplied by the square of the sine
to avoid division at the poles. -/
theorem grad_formula {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) (θ φ : ℝ) :
    Real.sin θ ^ 2 * sphereGradSq v (sphereParam θ φ) =
      Real.sin θ ^ 2 * chartθ v (θ,φ) ^ 2 + chartφ v (θ,φ) ^ 2 := by
  let p := sphereParam θ φ
  let X := coordinate v p (1,0,0)
  let Y := coordinate v p (0,1,0)
  let Z := coordinate v p (0,0,1)
  let s := Real.sin θ
  let c := Real.cos θ
  let S := Real.sin φ
  let C := Real.cos φ
  let V := C*X+S*Y
  let W := -S*X+C*Y
  have hrad : s*V+c*Z=0 := by
    have hr := coordinate_radial hv (param_mem θ φ)
    change coordinate v p (s*C,s*S,c) = 0 at hr
    rw [coordinate_eval] at hr
    linear_combination hr
  have ht : chartθ v (θ,φ) = c*V-s*Z := by
    rw [(chartθ_deriv hv θ φ).unique (chartθ_deriv_coord hv θ φ), coordinate_eval]
    change c*C*X+c*S*Y+ -s*Z = c*V-s*Z
    ring
  have hf : chartφ v (θ,φ) = s*W := by
    rw [(chartφ_deriv hv θ φ).unique (chartφ_deriv_coord hv θ φ), coordinate_eval]
    change s * (-S)*X + s*C*Y+0*Z = s*W
    ring
  have h₁ : V^2 + W^2 = X^2+Y^2 := by
    dsimp [V,W]
    linear_combination (X^2+Y^2) * Real.sin_sq_add_cos_sq φ
  have h₂ : (c*V-s*Z)^2 = V^2+Z^2 := by
    have htrig : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq θ
    linear_combination (V^2+Z^2)*htrig - (s*V+c*Z)*hrad
  change s^2 * (dx (radialExt v) p ^ 2 + dy (radialExt v) p ^ 2 + dz (radialExt v) p ^ 2) = _
  rw [coordinate_dx hv (param_mem θ φ), coordinate_dy hv (param_mem θ φ),
    coordinate_dz hv (param_mem θ φ), ht, hf, h₂]
  change s^2*(X^2+Y^2+Z^2)=_
  linear_combination -s^2*h₁

theorem grad_continuous {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) :
    Continuous (fun w : ℝ × ℝ => sphereGradSq v (sphereParam w.1 w.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hAt : ContinuousAt (fun p : Vec3 => fderiv ℝ (radialExt v) p)
      (sphereParam w.1 w.2) := ((radial_smoothAt hv (param_mem w.1 w.2)).fderiv_right
        (m := 0) (by simp)).continuousAt
  have hcomp : ContinuousAt
      (fun w : ℝ × ℝ => fderiv ℝ (radialExt v) (sphereParam w.1 w.2)) w :=
    hAt.comp (f := fun w : ℝ × ℝ => sphereParam w.1 w.2) param_smooth.continuous.continuousAt
  have h (d : Vec3) : ContinuousAt (fun w : ℝ × ℝ => coordinate v (sphereParam w.1 w.2) d) w :=
    hcomp.clm_apply continuousAt_const
  have hEq (x : ℝ × ℝ) : sphereGradSq v (sphereParam x.1 x.2) =
      coordinate v (sphereParam x.1 x.2) (1,0,0)^2 +
      coordinate v (sphereParam x.1 x.2) (0,1,0)^2 +
      coordinate v (sphereParam x.1 x.2) (0,0,1)^2 := by
    simp only [sphereGradSq, coordinate_dx hv (param_mem x.1 x.2),
      coordinate_dy hv (param_mem x.1 x.2), coordinate_dz hv (param_mem x.1 x.2)]
  simp only [hEq]
  exact (((h _).pow 2).add ((h _).pow 2)).add ((h _).pow 2)

end OMA.Nodal

namespace OMA.Nodal
open S_mo_409232
open scoped ContDiff Topology
open Filter Set

/- The kernel profile has one zero at a nonzero height. The potential comes from
factoring its spherical Laplacian at that height. -/
noncomputable def latitude : ℝ := 1 / 100
noncomputable def denominator (z : ℝ) : ℝ := z ^ 2 + latitude * z + 3 - 5 * latitude ^ 2
noncomputable def potential (z : ℝ) : ℝ := 12 * z * (z + latitude) / denominator z
noncomputable def kernel (z : ℝ) : ℝ := z ^ 3 + (3 - 6 * latitude ^ 2) * z - latitude * (3 - 5 * latitude ^ 2)

theorem denominator_pos (z : ℝ) : 0 < denominator z := by
  unfold denominator latitude
  nlinarith [sq_nonneg (z + 1 / 200)]

theorem kernel_eq (z : ℝ) : kernel z = (z - latitude) * denominator z := by
  unfold kernel denominator
  ring

theorem potential_bound {z : ℝ} (hz₁ : -1 ≤ z) (hz₂ : z ≤ 1) :
    (1 - z ^ 2) * potential z ≤ 1 := by
  have hminus : 0 ≤ 1 - z := by linarith
  have hplus : 0 ≤ 1 + z := by linarith
  have hz : 0 ≤ 1 - z ^ 2 := by nlinarith only [mul_nonneg hminus hplus]
  have hbound : 0 ≤ (1 - z^2) * (1 - z) := mul_nonneg hz hminus
  have hbound' : (1 - z^2) * z ≤ 1 := by nlinarith only [hbound, sq_nonneg z]
  rw [potential, ← mul_div_assoc, div_le_iff₀ (denominator_pos z)]
  unfold denominator latitude
  nlinarith only [sq_nonneg (z^2 - 11/24), hz₁, hbound']

noncomputable def modelR (b t : ℝ) : ℝ := 1 + 2 * b * t + t ^ 2
noncomputable def modelZ (b z d t : ℝ) : ℝ := (z + d * t) * modelR b t ^ (-(1 / 2) : ℝ)
noncomputable def modelD (b z d t : ℝ) : ℝ :=
  d * modelR b t ^ (-(1 / 2) : ℝ) -
    (z + d * t) * (b + t) * modelR b t ^ (-(3 / 2) : ℝ)

theorem modelR_deriv (b t : ℝ) :
    HasDerivAt (modelR b) (2 * (b + t)) t := by
  convert! ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2*b))).add
      ((hasDerivAt_id t).pow 2) using 1
  simp [id]
  ring

theorem modelZ_deriv (b z d t : ℝ) (ht : 0 < modelR b t) :
    HasDerivAt (modelZ b z d) (modelD b z d t) t := by
  have hz : HasDerivAt (fun t : ℝ => z + d*t) d t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul d).const_add z)
  have hr := (modelR_deriv b t).rpow_const (p := (-(1/2) : ℝ)) (Or.inl ht.ne')
  convert! hz.fun_mul hr using 1
  have he : (-(1 / 2) : ℝ) - 1 = -(3 / 2) := by norm_num
  simp only [modelD, he]
  ring

theorem modelD_deriv_zero (b z d : ℝ) :
    HasDerivAt (modelD b z d) (-2*d*b-z+3*z*b^2) 0 := by
  have hz : HasDerivAt (fun t : ℝ => z + d*t) d 0 := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul d).const_add z)
  have hb : HasDerivAt (fun t : ℝ => b + t) 1 0 := by
    simpa only [id_eq] using ((hasDerivAt_id (0 : ℝ)).const_add b)
  have hpos : 0 < modelR b 0 := by norm_num [modelR]
  have h₁ := (modelR_deriv b 0).rpow_const (p := (-(1/2) : ℝ)) (Or.inl hpos.ne')
  have h₃ := (modelR_deriv b 0).rpow_const (p := (-(3/2) : ℝ)) (Or.inl hpos.ne')
  convert! (h₁.const_mul d).fun_sub ((hz.fun_mul hb).fun_mul h₃) using 1
  norm_num [modelR]
  ring

theorem model_derivatives {F F' F'' f : ℝ → ℝ} (a b z d : ℝ)
    (hF : ∀ w, HasDerivAt F (F' w) w) (hF' : ∀ w, HasDerivAt F' (F'' w) w)
    (hf : f =ᶠ[𝓝 a] fun t => F (modelZ b z d (t - a))) :
    deriv f a = F' z * (d-z*b) ∧
      deriv (deriv f) a = F'' z * (d-z*b)^2 + F' z * (-2*d*b-z+3*z*b^2) := by
  have ht : ∀ᶠ t in 𝓝 a, 0 < modelR b (t-a) := by
    have hc : Continuous (fun t => modelR b (t-a)) := by unfold modelR; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num [modelR]))
  have hnear : deriv f =ᶠ[𝓝 a] fun t => F' (modelZ b z d (t - a)) * modelD b z d (t-a) := by
    filter_upwards [hf.eventuallyEq_nhds, ht] with t heq hp
    have hZ := ((modelZ_deriv b z d (t-a) hp).comp t (h := fun x : ℝ => x-a) (show HasDerivAt (fun x : ℝ => x-a) 1 t from (hasDerivAt_id t).sub_const a))
    have h := (hF (modelZ b z d (t-a))).comp t hZ
    exact (h.congr_of_eventuallyEq heq).deriv.trans (by simp)
  have ha : modelZ b z d (a-a) = z := by simp [modelZ, modelR]
  have hd : modelD b z d (a-a) = d-z*b := by simp [modelD, modelR]
  refine ⟨?_, ?_⟩
  · have hh := hnear.eq_of_nhds
    change deriv f a = F' (modelZ b z d (a-a)) * modelD b z d (a-a) at hh
    rwa [ha, hd] at hh
  · have hp : 0 < modelR b (a-a) := by norm_num [modelR]
    have hu := (modelZ_deriv b z d (a-a) hp).comp a (h := fun x : ℝ => x-a) (show HasDerivAt (fun x : ℝ => x-a) 1 a from (hasDerivAt_id a).sub_const a)
    have hw := (hF' (modelZ b z d (a-a))).comp a hu
    have hv := (show HasDerivAt (modelD b z d) (-2*d*b-z+3*z*b^2) (a-a) by
      rw [sub_self]; exact modelD_deriv_zero b z d).comp a (h := fun x : ℝ => x-a) (show HasDerivAt (fun x : ℝ => x-a) 1 a from (hasDerivAt_id a).sub_const a)
    have hh := (hw.mul hv).congr_of_eventuallyEq hnear
    convert! hh.deriv using 1
    simp only [ha, hd, Function.comp_apply, mul_one]
    ring

theorem model_real (b z d t : ℝ) (ht : 0 < modelR b t) :
    modelZ b z d t = (z + d*t) / Real.sqrt (modelR b t) := by
  rw [modelZ, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

theorem zonal_derivatives {F F' F'' : ℝ → ℝ}
    (hF : ∀ w, HasDerivAt F (F' w) w) (hF' : ∀ w, HasDerivAt F' (F'' w) w)
    (p : ℝ × ℝ × ℝ) (hp : p ∈ S2) :
    sphereGradSq (fun p : ℝ × ℝ × ℝ => F p.2.2) p = (1-p.2.2^2) * F' p.2.2 ^ 2 ∧
    sphereLaplacian (fun p : ℝ × ℝ × ℝ => F p.2.2) p =
      (1-p.2.2^2) * F'' p.2.2 - 2*p.2.2 * F' p.2.2 := by
  obtain ⟨x,y,z⟩ := p
  change x^2 + y^2 + z^2 = 1 at hp
  let f := radialExt (fun p : ℝ × ℝ × ℝ => F p.2.2)
  have aux (b : ℝ) : ∀ᶠ t in 𝓝 b, 0 < modelR b (t-b) := by
    have hc : Continuous (fun t => modelR b (t-b)) := by unfold modelR; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num [modelR]))
  have hx := model_derivatives (f := fun t => f (t,y,z)) x x z 0 hF hF' (by
    filter_upwards [aux x] with t ht
    rw [model_real _ _ _ _ ht]
    change F (z / Real.sqrt (t^2+y^2+z^2)) = _
    have hr : modelR x (t-x) = t^2+y^2+z^2 := by
      unfold modelR
      linear_combination -hp
    rw [hr]
    congr 2
    ring)
  have hy := model_derivatives (f := fun t => f (x,t,z)) y y z 0 hF hF' (by
    filter_upwards [aux y] with t ht
    rw [model_real _ _ _ _ ht]
    change F (z / Real.sqrt (x^2+t^2+z^2)) = _
    have hr : modelR y (t-y) = x^2+t^2+z^2 := by
      unfold modelR
      linear_combination -hp
    rw [hr]
    congr 2
    ring)
  have hz := model_derivatives (f := fun t => f (x,y,t)) z z z 1 hF hF' (by
    filter_upwards [aux z] with t ht
    rw [model_real _ _ _ _ ht]
    change F (t / Real.sqrt (x^2+y^2+t^2)) = _
    have hr : modelR z (t-z) = x^2+y^2+t^2 := by
      unfold modelR
      linear_combination -hp
    rw [hr]
    congr 2
    ring)
  constructor
  · change deriv (fun t => f (t,y,z)) x ^ 2 + deriv (fun t => f (x,t,z)) y ^ 2 +
      deriv (fun t => f (x,y,t)) z ^ 2 = _
    rw [hx.1, hy.1, hz.1]
    linear_combination (F' z ^ 2 * z ^ 2) * hp
  · change deriv (deriv (fun t => f (t,y,z))) x + deriv (deriv (fun t => f (x,t,z))) y +
      deriv (deriv (fun t => f (x,y,t))) z = _
    rw [hx.2, hy.2, hz.2]
    linear_combination (F'' z * z ^ 2 + 3 * F' z * z) * hp

noncomputable def k₁ (z : ℝ) : ℝ := 3 * z^2 + 3 - 6 * latitude^2
noncomputable def k₂ (z : ℝ) : ℝ := 6 * z

theorem kernel_deriv (z : ℝ) : HasDerivAt kernel (k₁ z) z := by
  convert! (((hasDerivAt_id z).pow 3).add
    ((hasDerivAt_id z).const_mul (3 - 6 * latitude^2))).sub_const
    (latitude * (3 - 5 * latitude^2)) using 1
  simp [k₁, id]
  ring

theorem k₁_deriv (z : ℝ) : HasDerivAt k₁ (k₂ z) z := by
  convert! ((((hasDerivAt_id z).pow 2).const_mul 3).add_const 3).sub_const
     (6 * latitude^2) using 1
  simp [k₂, id]
  ring

theorem kernel_ode (z : ℝ) :
    (1-z^2) * k₂ z - 2*z * k₁ z + potential z * kernel z = 0 := by
  rw [kernel_eq]
  have hd := (denominator_pos z).ne'
  unfold potential k₁ k₂
  field_simp
  ring

theorem zonal_equation (p : ℝ × ℝ × ℝ) (hp : p ∈ S2) :
    sphereLaplacian (fun p : ℝ × ℝ × ℝ => kernel p.2.2) p +
      potential p.2.2 * kernel p.2.2 = 0 := by
  rw [(zonal_derivatives kernel_deriv k₁_deriv p hp).2]
  exact kernel_ode p.2.2

theorem zonal_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => potential p.2.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => kernel p.2.2) := by
  constructor
  · unfold potential
    exact ContDiff.div (by fun_prop) (by unfold denominator; fun_prop)
      (fun p => (denominator_pos p.2.2).ne')
  · unfold kernel
    fun_prop

theorem zonal_nonzero : ∃ p ∈ S2, (fun p : ℝ × ℝ × ℝ => kernel p.2.2) p ≠ 0 := by
  refine ⟨(0,0,1), by norm_num [S2], ?_⟩
  change kernel 1 ≠ 0
  rw [kernel_eq]
  exact mul_ne_zero (by norm_num [latitude]) (denominator_pos 1).ne'

theorem zonal_not_great : ¬ IsGreatCircle {p ∈ S2 | kernel p.2.2 = 0} := by
  rintro ⟨n, _, hn⟩
  let a := Real.sqrt (1-latitude^2)
  have ha : a^2 = 1-latitude^2 := Real.sq_sqrt (by norm_num [latitude])
  have hp : (a,0,latitude) ∈ {p ∈ S2 | kernel p.2.2 = 0} := by
    change (a^2 + 0^2 + latitude^2 = 1) ∧ kernel latitude = 0
    rw [kernel_eq, sub_self, zero_mul]
    exact ⟨by linarith, rfl⟩
  rw [hn] at hp
  have hm : (-a,0,-latitude) ∈ {p ∈ S2 | n.1*p.1+n.2.1*p.2.1+n.2.2*p.2.2=0} := by
    change ((-a)^2+0^2+(-latitude)^2=1) ∧
      n.1*(-a)+n.2.1*0+n.2.2*(-latitude)=0
    have h := hp.2
    change n.1*a+n.2.1*0+n.2.2*latitude=0 at h
    exact ⟨by simpa using (show a^2 + latitude^2 = 1 by linarith), by linear_combination -h⟩
  rw [← hn] at hm
  have h := hm.2
  change kernel (-latitude) = 0 at h
  rw [kernel_eq] at h
  exact (mul_ne_zero (by norm_num [latitude]) (denominator_pos _).ne') h

end OMA.Nodal

namespace OMA.Nodal
open MeasureTheory Set

theorem memLp_circle (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  obtain ⟨b, _, hb⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]))
    hf.norm.continuousOn
  have htop : MemLp f ⊤ (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    apply memLp_top_of_bound hf.aestronglyMeasurable ‖f b‖
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => hb (Ioc_subset_Icc_self ht)
  exact htop.mono_exponent le_top

/-- For a mean-zero function whose endpoint values agree, Parseval bounds its
squared integral by that of its derivative on a period of length 2π. -/
theorem angular_ineq {f g : ℝ → ℝ} (hg : Continuous g)
    (hderiv : ∀ x, HasDerivAt f (g x) x) (hend : f Real.pi = f (-Real.pi))
    (hmean : ∫ x in (-Real.pi)..Real.pi, f x = 0) :
    (∫ x in (-Real.pi)..Real.pi, f x ^ 2) ≤ ∫ x in (-Real.pi)..Real.pi, g x ^ 2 := by
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℂ := fun x => (f x : ℂ)
  let G : ℝ → ℂ := fun x => (g x : ℂ)
  have hF : Continuous F := Complex.continuous_ofReal.comp
    (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt)
  have hG : Continuous G := Complex.continuous_ofReal.comp hg
  have hD (x : ℝ) : HasDerivAt F (G x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x)
  have h₀ : fourierCoeffOn hab F 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, F, intervalIntegral.integral_ofReal, hmean,
      Complex.ofReal_zero, smul_zero]
  have hc (n : ℤ) : ‖fourierCoeffOn hab F n‖ ^ 2 ≤ ‖fourierCoeffOn hab G n‖ ^ 2 := by
    by_cases hn : n = 0
    · rw [hn, h₀, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
    have hh := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hD x) (hG.intervalIntegrable _ _)
    have he : F Real.pi - F (-Real.pi) = 0 := by simp [F, hend]
    rw [he, mul_zero, zero_sub] at hh
    have hp : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hcoef : fourierCoeffOn hab G n =
        Complex.I * (n : ℂ) * fourierCoeffOn hab F n := by
      field_simp at hh
      push_cast at hh
      apply (mul_left_cancel₀ (show (2 : ℂ) * Real.pi ≠ 0 by exact mul_ne_zero (by norm_num) hp))
      linear_combination -hh
    rw [hcoef, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hn₁ : 1 ≤ ‖(n : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have hnabs : (1 : ℤ) ≤ |n| := by
        rcases lt_or_gt_of_ne hn with h | h
        · rw [abs_of_neg h]
          omega
        · rw [abs_of_pos h]
          omega
      exact_mod_cast hnabs
    have hmul := mul_le_mul_of_nonneg_right hn₁ (norm_nonneg (fourierCoeffOn hab F n))
    nlinarith [mul_nonneg (show 0 ≤ ‖(n : ℂ)‖ *
        ‖fourierCoeffOn hab F n‖ - ‖fourierCoeffOn hab F n‖ by linarith)
      (show 0 ≤ ‖(n : ℂ)‖ * ‖fourierCoeffOn hab F n‖ +
        ‖fourierCoeffOn hab F n‖ by positivity)]
  have hsf := hasSum_sq_fourierCoeffOn hab (memLp_circle F hF)
  have hsg := hasSum_sq_fourierCoeffOn hab (memLp_circle G hG)
  have hh := Summable.tsum_le_tsum hc hsf.summable hsg.summable
  rw [hsf.tsum_eq, hsg.tsum_eq] at hh
  simp only [smul_eq_mul, F, G, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hh
  exact le_of_mul_le_mul_left hh (inv_pos.mpr (sub_pos.mpr hab))

end OMA.Nodal

namespace OMA.Nodal
open Set Filter MeasureTheory
open scoped Topology ContDiff

theorem continuous_slice_left {F : ℝ × ℝ → ℝ} (hF : Continuous F) (x : ℝ) :
    Continuous (fun y => F (x,y)) :=
  hF.comp (continuous_const.prodMk continuous_id)

theorem continuous_slice_right {F : ℝ × ℝ → ℝ} (hF : Continuous F) (y : ℝ) :
    Continuous (fun x => F (x,y)) :=
  hF.comp (continuous_id.prodMk continuous_const)

theorem compact_bound (F : ℝ × ℝ → ℝ) (hF : Continuous F) {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    ∃ B, ∀ t ∈ Icc (x-1) (x+1), ∀ y ∈ Ioc a b, ‖F (t,y)‖ ≤ B := by
  have hx : x ∈ Icc (x-1) (x+1) := ⟨by linarith, by linarith⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨p, _, hp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (show (Icc (x-1) (x+1) ×ˢ Icc a b).Nonempty from ⟨(x,a), hx, ha⟩) hF.norm.continuousOn
  exact ⟨‖F p‖, fun t ht y hy => hp (show (t,y) ∈ _ from ⟨ht,Ioc_subset_Icc_self hy⟩)⟩

theorem integral_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun x => ∫ y in a..b, F (x,y)) := by
  simp only [intervalIntegral.integral_of_le hab]
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨B, hB⟩ := compact_bound F hF hab x
  apply continuousAt_of_dominated (bound := fun _ : ℝ => B)
  · exact Eventually.of_forall fun t => (continuous_slice_left hF t).aestronglyMeasurable
  · have hx : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hx] with t ht
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun y hy => hB t ht y hy
  · exact integrable_const B
  · exact Eventually.of_forall fun y => (continuous_slice_right hF y).continuousAt

theorem integral_hasDeriv {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hder : ∀ t y, HasDerivAt (fun s => F (s,y)) (G (t,y)) t) {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    HasDerivAt (fun t => ∫ y in a..b, F (t,y)) (∫ y in a..b, G (x,y)) x := by
  simp only [intervalIntegral.integral_of_le hab]
  obtain ⟨B,hB⟩ := compact_bound G hG hab x
  have hx : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ : ℝ => B)
    (μ := volume.restrict (Ioc a b)) (F := fun t y => F (t,y))
    (F' := fun t y => G (t,y)) hx ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun t => (continuous_slice_left hF t).aestronglyMeasurable
  · have h := (continuous_slice_left hF x).continuousOn.integrableOn_compact (μ := volume)
      (K := Icc a b) isCompact_Icc
    exact h.mono_set Ioc_subset_Icc_self
  · exact (continuous_slice_left hG x).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun y hy t ht => hB t ht y hy
  · exact integrable_const B
  · exact Eventually.of_forall fun y t _ => hder t y

noncomputable def slopeAvg (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, f (a + y * (t - a))

noncomputable def slopeAvgDer (a : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, g (a + y * (t - a)) * y

theorem slopeAvg_diag (a : ℝ) (f : ℝ → ℝ) : slopeAvg a f a = f a := by
  simp [slopeAvg]

theorem slopeAvg_factor {f g : ℝ → ℝ} (hg : Continuous g)
    (hder : ∀ x, HasDerivAt f (g x) x) (a t : ℝ) :
    (t - a) * slopeAvg a g t = f t - f a := by
  have hd (y : ℝ) : HasDerivAt (fun y => a + y * (t-a)) (t-a) y := by
    simpa using (((hasDerivAt_id y).mul_const (t-a)).const_add a)
  have hc : Continuous (fun y => g (a + y * (t-a))) := hg.comp (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1)
    (fun y _ => (hder (a + y*(t-a))).comp y (hd y))
    ((hc.mul continuous_const).intervalIntegrable 0 1)
  simpa [slopeAvg, Function.comp_def, intervalIntegral.integral_mul_const, mul_comm] using h

theorem slopeAvg_cont {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (slopeAvg a f) := by
  exact integral_continuous (hf.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => a + p.2*(p.1-a)))) (by norm_num)

theorem slopeAvgDer_cont {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    Continuous (slopeAvgDer a g) := by
  exact integral_continuous ((hg.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => a + p.2*(p.1-a)))).mul continuous_snd) (by norm_num)

theorem slopeAvg_hasDeriv {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hderiv : ∀ x, HasDerivAt f (g x) x) (a x : ℝ) :
    HasDerivAt (slopeAvg a f) (slopeAvgDer a g x) x := by
  apply integral_hasDeriv (a := 0) (b := 1) (F := fun p => f (a+p.2*(p.1-a)))
    (G := fun p => g (a+p.2*(p.1-a)) * p.2)
    (hf.comp (by fun_prop)) ((hg.comp (by fun_prop)).mul continuous_snd)
    _ (by norm_num)
  intro t y
  have hd : HasDerivAt (fun s : ℝ => a + y*(s-a)) y t := by
    simpa using ((((hasDerivAt_id t).sub_const a).const_mul y).const_add a)
  exact (hderiv (a+y*(t-a))).comp t hd

end OMA.Nodal
namespace OMA.Nodal
open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- Divide the mean by the kernel profile across its simple zero. Integration of
the differentiated flux then leaves a nonnegative square. -/
theorem meridional_ineq {m m₁ m₂ K K₁ K₂ q : ℝ → ℝ} {a : ℝ}
    (hm₁c : Continuous m₁) (hm₂c : Continuous m₂)
    (hK₁c : Continuous K₁) (hK₂c : Continuous K₂) (hqc : Continuous q)
    (hmd : ∀ x, HasDerivAt m (m₁ x) x) (hm₁d : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hKd : ∀ x, HasDerivAt K (K₁ x) x) (hK₁d : ∀ x, HasDerivAt K₁ (K₂ x) x)
    (hma : m a = 0) (hKa : K a = 0) (hK₁a : K₁ a ≠ 0)
    (hzero : ∀ x ∈ Icc 0 Real.pi, K x = 0 → x = a)
    (hODE : ∀ x, Real.cos x * K₁ x + Real.sin x * K₂ x + Real.sin x * q x * K x = 0) :
    0 ≤ ∫ x in (0 : ℝ)..Real.pi, Real.sin x * (m₁ x ^ 2 - q x * m x ^ 2) := by
  let M := slopeAvg a m₁
  let B := slopeAvg a K₁
  let M₁ := slopeAvgDer a m₂
  let B₁ := slopeAvgDer a K₂
  let H := M / B
  let H₁ : ℝ → ℝ := fun x => (M₁ x * B x - M x * B₁ x) / B x ^ 2
  have hM (x : ℝ) : (x - a) * M x = m x := by
    rw [show (x-a) * M x = m x - m a from slopeAvg_factor hm₁c hmd a x, hma, sub_zero]
  have hB (x : ℝ) : (x - a) * B x = K x := by
    rw [show (x-a) * B x = K x - K a from slopeAvg_factor hK₁c hKd a x, hKa, sub_zero]
  have hBne (x : ℝ) (hx : x ∈ Icc 0 Real.pi) : B x ≠ 0 := by
    intro hz
    have h := hB x
    rw [hz, mul_zero] at h
    have he := hzero x hx h.symm
    subst x
    exact hK₁a ((slopeAvg_diag a K₁).symm.trans hz)
  have hMc : Continuous M := slopeAvg_cont hm₁c a
  have hBc : Continuous B := slopeAvg_cont hK₁c a
  have hM₁c : Continuous M₁ := slopeAvgDer_cont hm₂c a
  have hB₁c : Continuous B₁ := slopeAvgDer_cont hK₂c a
  have hHc : ContinuousOn H (Icc 0 Real.pi) := hMc.continuousOn.div hBc.continuousOn hBne
  have hH₁c : ContinuousOn H₁ (Icc 0 Real.pi) :=
    ((hM₁c.mul hBc).sub (hMc.mul hB₁c)).continuousOn.div (hBc.pow 2).continuousOn
      (fun x hx => pow_ne_zero 2 (hBne x hx))
  have hHder (x : ℝ) (hx : x ∈ Icc 0 Real.pi) : HasDerivAt H (H₁ x) x :=
    (slopeAvg_hasDeriv hm₁c hm₂c hm₁d a x).div (slopeAvg_hasDeriv hK₁c hK₂c hK₁d a x)
      (hBne x hx)
  have heq (x : ℝ) (hx : B x ≠ 0) : m x = K x * H x := by
    rw [← hM x, ← hB x, show H x = M x / B x from rfl]
    field_simp
  have hm₁ (x : ℝ) (hx : x ∈ Icc 0 Real.pi) : m₁ x = K₁ x * H x + K x * H₁ x := by
    have hn : ∀ᶠ t in 𝓝 x, B t ≠ 0 :=
      hBc.continuousAt.eventually (isOpen_ne.mem_nhds (hBne x hx))
    exact (hmd x).unique (((hKd x).fun_mul (hHder x hx)).congr_of_eventuallyEq
      (hn.mono fun t ht => heq t ht))
  let flux : ℝ → ℝ := fun x => Real.sin x * K x * K₁ x * H x ^ 2
  let E : ℝ → ℝ := fun x => Real.sin x * (m₁ x ^ 2 - q x * m x ^ 2)
  let R : ℝ → ℝ := fun x => Real.sin x * K x ^ 2 * H₁ x ^ 2
  have hab : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hKc : Continuous K := continuous_iff_continuousAt.mpr fun x => (hKd x).continuousAt
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun x => (hmd x).continuousAt
  have hiE : IntervalIntegrable E volume 0 Real.pi :=
    (Real.continuous_sin.mul ((hm₁c.pow 2).sub (hqc.mul (hmc.pow 2)))).intervalIntegrable _ _
  have hiR : IntervalIntegrable R volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (Real.continuous_sin.mul (hKc.pow 2)).continuousOn.mul (hH₁c.pow 2)
  have hd (x : ℝ) (hx : x ∈ Icc 0 Real.pi) : HasDerivAt flux (E x - R x) x := by
    have hh := (((Real.hasDerivAt_sin x).fun_mul (hKd x)).fun_mul (hK₁d x)).fun_mul
      ((hHder x hx).pow 2)
    convert! hh using 1
    dsimp [E,R]
    rw [hm₁ x hx, heq x (hBne x hx)]
    linear_combination -(K x * H x^2) * hODE x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := flux) (f' := fun x => E x - R x)
    (fun x hx => hd x (by simpa only [uIcc_of_le hab] using hx))
    (hiE.sub hiR)
  rw [intervalIntegral.integral_sub hiE hiR] at hftc
  simp only [flux, Real.sin_pi, Real.sin_zero, zero_mul, sub_self] at hftc
  have hpos : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, R x := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
      (sq_nonneg _)) (sq_nonneg _)
  change 0 ≤ ∫ x in (0 : ℝ)..Real.pi, E x
  linarith

end OMA.Nodal
namespace OMA.Nodal
open S_mo_409232 Set MeasureTheory
open scoped ContDiff

noncomputable def angleZero : ℝ := Real.arccos latitude
noncomputable def profile (θ : ℝ) : ℝ := kernel (Real.cos θ)
noncomputable def profile₁ (θ : ℝ) : ℝ := k₁ (Real.cos θ) * (-Real.sin θ)
noncomputable def profile₂ (θ : ℝ) : ℝ :=
  k₂ (Real.cos θ) * Real.sin θ ^ 2 - k₁ (Real.cos θ) * Real.cos θ
noncomputable def weight (θ : ℝ) : ℝ := potential (Real.cos θ)

theorem angleZero_pos : 0 < angleZero := Real.arccos_pos.mpr (by norm_num [latitude])
theorem angleZero_lt : angleZero < Real.pi :=
  Real.arccos_lt_pi.mpr (by norm_num [latitude])
theorem cos_angleZero : Real.cos angleZero = latitude :=
  Real.cos_arccos (by norm_num [latitude]) (by norm_num [latitude])

theorem profile_mem : angleZero ∈ Icc 0 Real.pi := ⟨angleZero_pos.le, angleZero_lt.le⟩

theorem profile_zero : profile angleZero = 0 := by
  rw [profile, cos_angleZero, kernel_eq, sub_self, zero_mul]

theorem profile₁_at_zero : profile₁ angleZero ≠ 0 := by
  rw [profile₁, cos_angleZero]
  exact mul_ne_zero (by norm_num [k₁, latitude])
    (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi angleZero_pos angleZero_lt).ne')

theorem profile_unique (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) (h : profile θ = 0) :
    θ = angleZero := by
  rw [profile, kernel_eq] at h
  apply Real.strictAntiOn_cos.injOn hθ profile_mem
  rw [cos_angleZero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (denominator_pos _).ne')

theorem profile_deriv (θ : ℝ) : HasDerivAt profile (profile₁ θ) θ :=
  (kernel_deriv (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)

theorem profile₁_deriv (θ : ℝ) : HasDerivAt profile₁ (profile₂ θ) θ := by
  have hc := (k₁_deriv (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  convert! hc.fun_mul (Real.hasDerivAt_sin θ).neg using 1
  simp only [profile₂, Function.comp_apply, Pi.neg_apply]
  ring

theorem profile_ode (θ : ℝ) :
    Real.cos θ * profile₁ θ + Real.sin θ * profile₂ θ +
      Real.sin θ * weight θ * profile θ = 0 := by
  unfold profile₁ profile₂ weight profile
  linear_combination Real.sin θ * kernel_ode (Real.cos θ) +
    Real.sin θ * k₂ (Real.cos θ) * Real.sin_sq_add_cos_sq θ

theorem profile₁_cont : Continuous profile₁ := by
  unfold profile₁ k₁
  fun_prop

theorem profile₂_cont : Continuous profile₂ := by
  unfold profile₂ k₁ k₂
  fun_prop

theorem weight_cont : Continuous weight :=
  zonal_smooth.1.continuous.comp (show Continuous (fun θ : ℝ => ((0,0,Real.cos θ) : Vec3)) by
    fun_prop)

theorem weight_bound (θ : ℝ) : Real.sin θ ^ 2 * weight θ ≤ 1 := by
  have ht : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [ht, weight]
  exact potential_bound (Real.neg_one_le_cos _) (Real.cos_le_one _)

noncomputable def denom₁ (z : ℝ) : ℝ := 2*z+latitude
theorem denom_deriv (z : ℝ) : HasDerivAt denominator (denom₁ z) z := by
  convert! (((hasDerivAt_id z).pow 2).fun_add ((hasDerivAt_id z).const_mul latitude)).add_const 3
      |>.sub_const (5*latitude^2) using 1
  simp [denom₁, id]

theorem denom₁_deriv (z : ℝ) : HasDerivAt denom₁ 2 z := by
  change HasDerivAt (fun w : ℝ => 2*w+latitude) 2 z
  simpa only [id_eq, mul_one] using (((hasDerivAt_id z).const_mul (2 : ℝ)).add_const latitude)

noncomputable def energyPoly (z : ℝ) : ℝ :=
  -16*z^4 - 28*latitude*z^3 + (-32 + 47*latitude^2)*z^2 +
    (-32*latitude + 60*latitude^3)*z + latitude^2

noncomputable def energyPrimitive (z : ℝ) : ℝ :=
  -(16/5)*z^5 - 7*latitude*z^4 + ((-32 + 47*latitude^2)/3)*z^3 +
    ((-32*latitude + 60*latitude^3)/2)*z^2 + latitude^2*z

theorem energyPrimitive_deriv (z : ℝ) :
    HasDerivAt energyPrimitive (energyPoly z) z := by
  have h₅ := ((hasDerivAt_id z).pow 5).const_mul (-(16/5) : ℝ)
  have h₄ := ((hasDerivAt_id z).pow 4).const_mul (7*latitude)
  have h₃ := ((hasDerivAt_id z).pow 3).const_mul ((-32+47*latitude^2)/3)
  have h₂ := ((hasDerivAt_id z).pow 2).const_mul ((-32*latitude+60*latitude^3)/2)
  have h₁ := (hasDerivAt_id z).const_mul (latitude^2)
  convert! (((h₅.fun_sub h₄).fun_add h₃).fun_add h₂).fun_add h₁ using 1
  unfold energyPoly
  simp only [id_eq]
  ring

theorem energy_poly (z : ℝ) :
    (1-z^2)*denom₁ z^2 - potential z * denominator z^2 = energyPoly z := by
  unfold energyPoly potential denom₁
  have hd := (denominator_pos z).ne'
  field_simp
  unfold denominator
  ring

theorem energy_negative :
    indexForm (fun p : Vec3 => potential p.2.2) (fun p : Vec3 => denominator p.2.2) < 0 := by
  have hcont : Continuous energyPoly := by unfold energyPoly; fun_prop
  have hterm (θ φ : ℝ) :
      sphereGradSq (fun p : Vec3 => denominator p.2.2) (sphereParam θ φ) -
        potential (Real.cos θ) * denominator (Real.cos θ)^2 = energyPoly (Real.cos θ) := by
    rw [(zonal_derivatives denom_deriv denom₁_deriv _ (param_mem θ φ)).1]
    exact energy_poly _
  unfold indexForm sphereIntegral
  have hinner (θ : ℝ) :
      (∫ φ in (-Real.pi)..Real.pi,
        sphereGradSq (fun p : Vec3 => denominator p.2.2) (sphereParam θ φ) -
          potential (sphereParam θ φ).2.2 * denominator (sphereParam θ φ).2.2^2) =
        (Real.pi - (-Real.pi)) * energyPoly (Real.cos θ) := by
    trans ∫ _ in (-Real.pi)..Real.pi, energyPoly (Real.cos θ)
    · exact intervalIntegral.integral_congr fun φ _ => hterm θ φ
    · simp
  simp only [hinner]
  have houter :
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * ((Real.pi - -Real.pi)*energyPoly (Real.cos θ))) =
        (Real.pi - -Real.pi)*(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ*energyPoly (Real.cos θ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [houter]
  apply mul_neg_of_pos_of_neg (by linarith [Real.pi_pos])
  have hsubst := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := Real.pi) (f := Real.cos) (f' := fun x => -Real.sin x)
    (fun θ _ => Real.hasDerivAt_cos θ) (Real.continuous_sin.neg.continuousOn) hcont
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (a := (-1 : ℝ)) (b := (1 : ℝ))] at hsubst
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at hsubst
  have he : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ*energyPoly (Real.cos θ)) =
      ∫ z in (-1 : ℝ)..1, energyPoly z := by
    simpa only [mul_comm] using neg_injective hsubst
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => energyPrimitive_deriv z)
    (hcont.intervalIntegrable _ _)]
  norm_num [energyPrimitive, latitude]

end OMA.Nodal
namespace OMA.Nodal
open S_mo_409232 Set MeasureTheory
open scoped ContDiff

noncomputable def periodLength : ℝ := Real.pi - (-Real.pi)

theorem period_pos : 0 < periodLength := by
  unfold periodLength
  linarith [Real.pi_pos]

theorem angular_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

noncomputable def angularMean (f : ℝ → ℝ) : ℝ :=
  periodLength⁻¹ * ∫ φ in (-Real.pi)..Real.pi, f φ

theorem integral_eq_mean (f : ℝ → ℝ) :
    (∫ φ in (-Real.pi)..Real.pi, f φ) = periodLength * angularMean f := by
  rw [angularMean, ← mul_assoc, mul_inv_cancel₀ period_pos.ne', one_mul]

theorem integral_constant (c : ℝ) :
    (∫ _ in (-Real.pi)..Real.pi, c) = periodLength * c := by
  simp [periodLength]

theorem centered_zero {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ φ in (-Real.pi)..Real.pi, f φ - angularMean f) = 0 := by
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const,
    integral_constant, ← integral_eq_mean, sub_self]

theorem centered_squares {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ φ in (-Real.pi)..Real.pi, f φ ^ 2) =
      periodLength * angularMean f ^ 2 +
        ∫ φ in (-Real.pi)..Real.pi, (f φ - angularMean f)^2 := by
  let m := angularMean f
  have hi (φ : ℝ) : (f φ - m)^2 = f φ^2 + ((-2*m)*f φ) + m^2 := by ring
  change (∫ φ in (-Real.pi)..Real.pi, f φ ^ 2) =
    periodLength * m ^ 2 + ∫ φ in (-Real.pi)..Real.pi, (f φ - m)^2
  simp only [hi]
  have i₁ : IntervalIntegrable (fun x => f x^2) volume (-Real.pi) Real.pi :=
    (hf.pow 2).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun x => (-2*m)*f x) volume (-Real.pi) Real.pi :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have i₁₂ : IntervalIntegrable (fun x => f x^2 + (-2*m)*f x) volume (-Real.pi) Real.pi :=
    i₁.add i₂
  rw [intervalIntegral.integral_add i₁₂ intervalIntegrable_const,
    intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_const_mul, integral_constant]
  change _ = _ + (_ + (-2*m) * (∫ φ in (-Real.pi)..Real.pi, f φ) + _)
  rw [integral_eq_mean f]
  change _ = _ + (_ + (-2*m) * (periodLength * m) + _)
  ring

noncomputable def partialθ (f : ℝ × ℝ → ℝ) (w : ℝ × ℝ) :=
  fderiv ℝ f w (1,0)

theorem partialθ_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialθ f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem partialθ_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (θ φ : ℝ) :
    HasDerivAt (fun t => f (t,φ)) (partialθ f (θ,φ)) θ := by
  have hd : HasDerivAt (fun t : ℝ => (t,φ)) ((1,0) : ℝ × ℝ) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ)
  exact (hf.differentiable (by simp) (θ,φ)).hasFDerivAt.comp_hasDerivAt θ (l := f) hd

noncomputable def latAverage (f : ℝ × ℝ → ℝ) (θ : ℝ) :=
  angularMean (fun φ => f (θ,φ))

theorem latAverage_cont {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (latAverage f) :=
  continuous_const.mul (integral_continuous hf angular_le)

theorem latAverage_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (θ : ℝ) :
    HasDerivAt (latAverage f) (latAverage (partialθ f) θ) θ :=
  (integral_hasDeriv hf.continuous (partialθ_smooth hf).continuous
    (partialθ_deriv hf) angular_le θ).const_mul _

theorem chart_periodic_end (v : Vec3 → ℝ) (θ : ℝ) :
    chart v (θ,Real.pi) = chart v (θ,-Real.pi) := by
  simp [chart, sphereParam]

/-- The angular energy controls the zero-mean part of the potential energy.
The meridional energy controls the squared derivative of the mean. -/
theorem inner_ineq {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) :
    periodLength * ((latAverage (partialθ (chart v)) θ)^2 -
      weight θ * (latAverage (chart v) θ)^2) ≤
      ∫ φ in (-Real.pi)..Real.pi,
        sphereGradSq v (sphereParam θ φ) - weight θ * chart v (θ,φ)^2 := by
  let A : ℝ → ℝ := fun φ => chartθ v (θ,φ)
  let B : ℝ → ℝ := fun φ => chartφ v (θ,φ)
  let f : ℝ → ℝ := fun φ => chart v (θ,φ)
  let m := angularMean f
  let n := angularMean A
  let r := Real.sin θ ^ 2
  let c := weight θ
  let E : ℝ → ℝ := fun φ => sphereGradSq v (sphereParam θ φ) - c * f φ ^ 2
  let osc := ∫ φ in (-Real.pi)..Real.pi, (f φ - m)^2
  have hA : Continuous A := continuous_slice_left (chartθ_smooth hv).continuous θ
  have hB : Continuous B := continuous_slice_left (chartφ_smooth hv).continuous θ
  have hf : Continuous f := continuous_slice_left (chart_smooth hv).continuous θ
  have rp : 0 < r := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have ho : 0 ≤ osc := intervalIntegral.integral_nonneg_of_forall angular_le
    (fun _ => sq_nonneg _)
  have hj : periodLength * n ^ 2 ≤ ∫ φ in (-Real.pi)..Real.pi, A φ^2 := by
    rw [centered_squares hA]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall angular_le
      (fun _ => sq_nonneg _))
  have hW : osc ≤ ∫ φ in (-Real.pi)..Real.pi, B φ^2 := by
    apply angular_ineq hB
    · intro φ
      exact (chartφ_deriv hv θ φ).sub_const m
    · exact congrArg (fun x : ℝ => x - m) (chart_periodic_end v θ)
    · exact centered_zero hf
  have hW' : (r*c)*osc ≤ ∫ φ in (-Real.pi)..Real.pi, B φ^2 := by
    have h := mul_le_mul_of_nonneg_right (weight_bound θ) ho
    exact (by simpa only [one_mul] using h : r*c*osc ≤ osc).trans hW
  have hsum : r * (∫ φ in (-Real.pi)..Real.pi, E φ) =
      r*(∫ φ in (-Real.pi)..Real.pi, A φ^2) + (∫ φ in (-Real.pi)..Real.pi, B φ^2) -
        (r*c)*(∫ φ in (-Real.pi)..Real.pi, f φ^2) := by
    have hA₂ : IntervalIntegrable (fun t => r * A t^2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hA.pow 2)).intervalIntegrable _ _
    have hB₂ : IntervalIntegrable (fun t => B t^2) volume (-Real.pi) Real.pi :=
      (hB.pow 2).intervalIntegrable _ _
    have hf₂ : IntervalIntegrable (fun t => (r*c) * f t^2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable _ _
    have hAB : IntervalIntegrable (fun t => r * A t^2 + B t^2) volume (-Real.pi) Real.pi :=
      hA₂.add hB₂
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hA₂ hB₂, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hAB hf₂]
    apply intervalIntegral.integral_congr
    intro φ _
    dsimp only [E]
    rw [mul_sub]
    change r * sphereGradSq v (sphereParam θ φ) - r*(c*f φ^2) =
      r*A φ^2 + B φ^2 - r*c*f φ^2
    rw [grad_formula hv θ φ]
    ring
  change periodLength * (n^2 - c*m^2) ≤ ∫ φ in (-Real.pi)..Real.pi, E φ
  apply le_of_mul_le_mul_left _ rp
  rw [hsum, centered_squares hf]
  change r*(periodLength*(n^2-c*m^2)) ≤
    r*(∫ φ in (-Real.pi)..Real.pi, A φ^2) + (∫ φ in (-Real.pi)..Real.pi, B φ^2) -
      r*c*(periodLength*m^2 + osc)
  have hj' := mul_le_mul_of_nonneg_left hj rp.le
  nlinarith only [hj', hW']

theorem energy_nonneg {v : Vec3 → ℝ} (hv : ContDiff ℝ ∞ v)
    (hzero : latAverage (chart v) angleZero = 0) :
    0 ≤ indexForm (fun p : Vec3 => potential p.2.2) v := by
  let f := chart v
  let f₁ := partialθ f
  let f₂ := partialθ f₁
  let m := latAverage f
  let m₁ := latAverage f₁
  let m₂ := latAverage f₂
  have hf : ContDiff ℝ ∞ f := chart_smooth hv
  have hf₁ : ContDiff ℝ ∞ f₁ := partialθ_smooth hf
  have hf₂ : ContDiff ℝ ∞ f₂ := partialθ_smooth hf₁
  have hm : Continuous m := latAverage_cont hf.continuous
  have hm₁ : Continuous m₁ := latAverage_cont hf₁.continuous
  have hm₂ : Continuous m₂ := latAverage_cont hf₂.continuous
  have hg := meridional_ineq hm₁ hm₂ profile₁_cont profile₂_cont weight_cont
    (latAverage_deriv hf) (latAverage_deriv hf₁) profile_deriv profile₁_deriv
    hzero profile_zero profile₁_at_zero profile_unique profile_ode
  let E : ℝ × ℝ → ℝ := fun w => sphereGradSq v (sphereParam w.1 w.2) -
    weight w.1 * (f w)^2
  have hEc : Continuous E :=
    (grad_continuous hv).sub ((weight_cont.comp continuous_fst).mul (hf.continuous.pow 2))
  unfold indexForm sphereIntegral
  change 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * ∫ φ in (-Real.pi)..Real.pi, E (θ,φ)
  let G : ℝ → ℝ := fun θ => Real.sin θ * (periodLength * (m₁ θ^2-weight θ*m θ^2))
  have hi₁ : IntervalIntegrable G volume 0 Real.pi :=
    (Real.continuous_sin.mul (continuous_const.mul ((hm₁.pow 2).sub
      (weight_cont.mul (hm.pow 2))))).intervalIntegrable (μ := volume) _ _
  have hi₂ := (Real.continuous_sin.mul (integral_continuous hEc angular_le)).intervalIntegrable (μ := volume)
    0 Real.pi
  have hc := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hi₁ hi₂
    (fun θ hθ => mul_le_mul_of_nonneg_left (inner_ineq hv hθ)
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  have hG : (∫ θ in (0 : ℝ)..Real.pi, G θ) =
      periodLength * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (m₁ θ^2-weight θ*m θ^2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by unfold G; ring
  rw [hG] at hc
  exact (mul_nonneg period_pos.le hg).trans hc

theorem latAverage_linear (v w : Vec3 → ℝ) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (a b θ : ℝ) :
    latAverage (chart (fun p => a * v p + b * w p)) θ =
      a * latAverage (chart v) θ + b * latAverage (chart w) θ := by
  let V : ℝ → ℝ := fun φ => chart v (θ,φ)
  let W : ℝ → ℝ := fun φ => chart w (θ,φ)
  have hv' : IntervalIntegrable (fun φ => a*V φ) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (continuous_slice_left (chart_smooth hv).continuous θ)).intervalIntegrable _ _
  have hw' : IntervalIntegrable (fun φ => b*W φ) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (continuous_slice_left (chart_smooth hw).continuous θ)).intervalIntegrable _ _
  change periodLength⁻¹ * (∫ φ in (-Real.pi)..Real.pi, a*V φ + b*W φ) =
    a*(periodLength⁻¹ * (∫ φ in (-Real.pi)..Real.pi, V φ)) +
      b*(periodLength⁻¹ * (∫ φ in (-Real.pi)..Real.pi, W φ))
  rw [intervalIntegral.integral_add hv' hw', intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem index_one : HasMorseIndexOne (fun p : Vec3 => potential p.2.2) := by
  constructor
  · refine ⟨fun p => denominator p.2.2, ?_, energy_negative⟩
    unfold denominator
    fun_prop
  · intro v w hv hw
    let x := latAverage (chart v) angleZero
    let y := latAverage (chart w) angleZero
    have hwitness (a b : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) (hab : a*x+b*y=0) :
        ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          0 ≤ indexForm (fun p : Vec3 => potential p.2.2) (fun p => a*v p + b*w p) := by
      refine ⟨a,b,hn,energy_nonneg (by fun_prop) ?_⟩
      rw [latAverage_linear v w hv hw a b angleZero]
      exact hab
    by_cases hx : x = 0
    · exact hwitness 1 0 (Or.inl one_ne_zero) (by simp [hx])
    · exact hwitness y (-x) (Or.inr (neg_ne_zero.mpr hx)) (by ring)

end OMA.Nodal

open OMA.S_mo_409232 OMA.Nodal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409232.main) := by
  intro h
  exact zonal_not_great (h (fun p => potential p.2.2) (fun p => kernel p.2.2)
    zonal_smooth.1 zonal_smooth.2 zonal_nonzero zonal_equation index_one)
