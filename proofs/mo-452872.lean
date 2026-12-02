import OMAStatements.S_mo_452872
/- References:
hamath, Regularity of solutions to an integral ODE (2023), https://mathoverflow.net/questions/452872
Francisco Cirelli, Pablo Groisman, Ruojun Huang, and Hernán Vivas, Scaling Limit of the Kuramoto
Model on Random Geometric Graphs (2025), section 2, https://arxiv.org/abs/2402.15311
-/

-- Problem mo-452872
-- Credit: @julianibarz

open MeasureTheory Set
open scoped ContDiff

namespace OMA.Kuramoto

open OMA.S_mo_452872

private noncomputable def translate {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : Torus d) : C(Torus d, E) →L[ℝ] C(Torus d, E) :=
  ContinuousMap.compCLM ℝ E ⟨fun x => z + x, continuous_const.add continuous_id⟩

private lemma translate_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z x : Torus d) (v : C(Torus d, E)) :
    translate z v x = v (z + x) := rfl

private lemma continuous_translate {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : C(Torus d, E)) : Continuous (fun z => translate z v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact v.continuous.comp (continuous_fst.add continuous_snd)

private lemma translate_integrable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure (Torus d)) [IsFiniteMeasure μ] (v : C(Torus d, E)) :
    Integrable (fun z => translate z v) μ :=
  (continuous_translate v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def convolution {d : ℕ} (μ : Measure (Torus d)) [IsFiniteMeasure μ] :
    C(Torus d, ℂ) →L[ℝ] C(Torus d, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ z, translate z v ∂μ
      map_add' := fun v w => by
        simpa only [map_add] using integral_add (translate_integrable μ v) (translate_integrable μ w)
      map_smul' := fun r v => by simp only [map_smul, integral_smul, RingHom.id_apply] }
    (μ.real univ) fun v => by
      change ‖∫ z, translate z v ∂μ‖ ≤ _
      rw [mul_comm]
      apply norm_integral_le_of_norm_le_const
      exact Filter.Eventually.of_forall fun z =>
        (ContinuousMap.norm_le _ (norm_nonneg v)).2 fun x => v.norm_coe_le_norm (z + x)

private lemma convolution_apply {d : ℕ} (μ : Measure (Torus d)) [IsFiniteMeasure μ]
    (v : C(Torus d, ℂ)) (x : Torus d) :
    convolution μ v x = ∫ z, v (z + x) ∂μ := by
  change ContinuousMap.evalCLM ℝ x (∫ z, translate z v ∂μ) = _
  exact ((ContinuousMap.evalCLM ℝ x).integral_comp_comm (translate_integrable μ v)).symm

private noncomputable def phase {d : ℕ} (v : C(Torus d, ℝ)) : C(Torus d, ℂ) :=
  NormedSpace.exp
    (ContinuousLinearMap.compLeftContinuous ℝ (Torus d) Complex.ofRealCLM v *
      ContinuousMap.const (Torus d) Complex.I)

private lemma phase_apply {d : ℕ} (v : C(Torus d, ℝ)) (x : Torus d) :
    phase v x = Complex.exp ((v x : ℂ) * Complex.I) := by
  unfold phase
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (continuous_eval_const x) _

private lemma phase_smooth {d : ℕ} : ContDiff ℝ ∞ (phase (d := d)) := by
  have he : ContDiff ℝ ∞ (NormedSpace.exp : C(Torus d, ℂ) → C(Torus d, ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  unfold phase
  apply he.comp
  exact (ContinuousLinearMap.contDiff _).mul contDiff_const

private noncomputable def field {d : ℕ} (μ : Measure (Torus d)) [IsFiniteMeasure μ]
    (c : ℝ) (v : C(Torus d, ℝ)) : C(Torus d, ℝ) :=
  c • ContinuousLinearMap.compLeftContinuous ℝ (Torus d) Complex.imCLM
    (convolution μ (phase v) * phase (-v))

private lemma field_smooth {d : ℕ} (μ : Measure (Torus d)) [IsFiniteMeasure μ] (c : ℝ) :
    ContDiff ℝ ∞ (field μ c) := by
  unfold field
  have hs := ((convolution μ).contDiff.comp phase_smooth).mul (phase_smooth.comp contDiff_id.neg)
  exact ((ContinuousLinearMap.compLeftContinuous ℝ (Torus d) Complex.imCLM).contDiff.comp
    hs).const_smul c

private lemma field_apply {d : ℕ} (μ : Measure (Torus d)) [IsFiniteMeasure μ]
    (c : ℝ) (v : C(Torus d, ℝ)) (x : Torus d) :
    field μ c v x = c * ∫ z, Real.sin (v (z + x) - v x) ∂μ := by
  change c * ((convolution μ (phase v) x * phase (-v) x).im) = _
  rw [convolution_apply, ← integral_mul_const]
  let g : Torus d → ℂ := fun z => phase v (z + x) * phase (-v) x
  have hg : Integrable g μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact ((phase v).continuous.comp (continuous_id.add continuous_const)).mul continuous_const
  change c * Complex.imCLM (∫ z, g z ∂μ) = _
  rw [← Complex.imCLM.integral_comp_comm hg]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  change (phase v (z + x) * phase (-v) x).im = _
  rw [phase_apply, phase_apply, ← Complex.exp_add]
  rw [show ((v (z + x) : ℂ) * Complex.I + (((-v) x : ℝ) : ℂ) * Complex.I) =
      (((v (z + x) - v x : ℝ) : ℂ) * Complex.I) by simp [sub_eq_add_neg, add_mul]]
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

private lemma field_equivariant {d : ℕ} (μ : Measure (Torus d)) [IsFiniteMeasure μ]
    (c : ℝ) (z : Torus d) (v : C(Torus d, ℝ)) :
    field μ c (translate z v) = translate z (field μ c v) := by
  ext x
  simp only [field_apply, translate_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  rw [add_left_comm z y x]

private lemma sin_bound (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    Real.lipschitzWith_sin.dist_le_mul a b

private lemma field_lip {d : ℕ} (μ : Measure (Torus d)) [IsFiniteMeasure μ] (c : ℝ) :
    LipschitzWith ⟨|c| * (2 * μ.real univ), by positivity⟩ (field μ c) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  simp only [dist_eq_norm]
  change ‖field μ c v - field μ c w‖ ≤ |c| * (2 * μ.real univ) * ‖v - w‖
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  simp only [ContinuousMap.sub_apply, field_apply, ← mul_sub, Real.norm_eq_abs, abs_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  have hint (f : C(Torus d, ℝ)) : Integrable (fun z => Real.sin (f (z + x) - f x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact Real.continuous_sin.comp ((f.continuous.comp (continuous_id.add continuous_const)).sub
      continuous_const)
  rw [← Real.norm_eq_abs, ← integral_sub (hint v) (hint w)]
  rw [show 2 * μ.real univ * ‖v - w‖ = (‖v - w‖ + ‖v - w‖) * μ.real univ by ring]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [] with z
  rw [Real.norm_eq_abs]
  apply (sin_bound _ _).trans
  rw [show v (z + x) - v x - (w (z + x) - w x) =
    (v (z + x) - w (z + x)) - (v x - w x) by ring]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero, zero_sub, abs_neg]
  exact add_le_add ((v - w).norm_coe_le_norm (z + x)) ((v - w).norm_coe_le_norm x)


open OMA.S_mo_452872


private lemma ball_translate {d : ℕ} (ε : ℝ) (x : Torus d) :
    (fun z => z + x) ⁻¹' interactionBall d ε x = interactionBall d ε 0 := by
  ext z
  change (∑ i, dist (z i + x i) (x i) ^ 2) ≤ ε ^ 2 ↔
    (∑ i, dist (z i) 0 ^ 2) ≤ ε ^ 2
  simp only [show ∀ a b : AddCircle (1 : ℝ), dist (a + b) b = dist a 0 by
    intro a b
    simpa only [zero_add] using dist_add_right a 0 b]

private noncomputable def spaceEmbedding (d : ℕ) : C(Torus d, ℝ) →L[ℝ] State d :=
  ContinuousMap.toLp 1 volume ℝ

private lemma field_agrees {d : ℕ} (ε σ : ℝ) (v : C(Torus d, ℝ)) :
    ∀ᵐ x ∂(volume : Measure (Torus d)),
      spaceEmbedding d (field (volume.restrict (interactionBall d ε 0))
        ((σ * ε ^ (d + 2))⁻¹) v) x = interaction d ε σ (spaceEmbedding d v) x := by
  let c := (σ * ε ^ (d + 2))⁻¹
  let μ : Measure (Torus d) := volume
  let bv := field (μ.restrict (interactionBall d ε 0)) c v
  have hv : ∀ᵐ x ∂μ, spaceEmbedding d v x = v x := ContinuousMap.coeFn_toLp μ v
  have hb : ∀ᵐ x ∂μ, spaceEmbedding d bv x = bv x := ContinuousMap.coeFn_toLp μ bv
  filter_upwards [hv, hb] with x hx hbx
  change spaceEmbedding d bv x = c * ∫ y in interactionBall d ε x,
    Real.sin (spaceEmbedding d v y - spaceEmbedding d v x) ∂μ
  rw [hbx, hx, show bv x = c * ∫ z in interactionBall d ε 0,
    Real.sin (v (z + x) - v x) ∂μ from field_apply _ _ _ _]
  congr 1
  have hpres := measurePreserving_add_right μ x
  have hset := hpres.setIntegral_preimage_emb (MeasurableEquiv.addRight x).measurableEmbedding
    (fun y => Real.sin (v y - v x)) (interactionBall d ε x)
  change (∫ z in (fun z => z + x) ⁻¹' interactionBall d ε x,
    Real.sin (v (z + x) - v x) ∂μ) = _ at hset
  rw [ball_translate] at hset
  rw [hset]
  exact integral_congr_ae ((ae_restrict_of_ae hv).mono fun y hy => by simpa only using congrArg (fun r => Real.sin (r - v x)) hy.symm)

private lemma integral_sin_integrable {d : ℕ} (u : State d) (a : ℝ) :
    Integrable (fun y => Real.sin (u y - a)) (volume : Measure (Torus d)) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact Real.continuous_sin.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable u).sub aestronglyMeasurable_const)
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _

private lemma l1_distance_integral {d : ℕ} (u v : State d) :
    (∫ y, ‖u y - v y‖ ∂(volume : Measure (Torus d))) = ‖u - v‖ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub u v).mono fun y hy => by
    change (u - v) y = u y - v y at hy
    exact (congrArg norm hy).symm)

private lemma interaction_bound {d : ℕ} (ε σ : ℝ) (u v : State d) (x : Torus d) :
    ‖interaction d ε σ u x - interaction d ε σ v x‖ ≤
      |(σ * ε ^ (d + 2))⁻¹| *
        (‖u - v‖ + (volume : Measure (Torus d)).real univ * ‖u x - v x‖) := by
  let μ : Measure (Torus d) := volume
  let s := interactionBall d ε x
  let c := (σ * ε ^ (d + 2))⁻¹
  let g : Torus d → ℝ := fun y => Real.sin (u y - u x) - Real.sin (v y - v x)
  let b : Torus d → ℝ := fun y => ‖u y - v y‖ + ‖u x - v x‖
  have hug : Integrable (fun y => Real.sin (u y - u x)) μ := integral_sin_integrable u _
  have hvg : Integrable (fun y => Real.sin (v y - v x)) μ := integral_sin_integrable v _
  have hi : Integrable (fun y => ‖u y - v y‖) μ :=
    ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).norm
  have hb : Integrable b μ := hi.add (integrable_const _)
  have hg : Integrable (fun y => ‖g y‖) μ := (hug.sub hvg).norm
  have hpoint (y : Torus d) : ‖g y‖ ≤ b y := by
    change ‖Real.sin (u y - u x) - Real.sin (v y - v x)‖ ≤ _
    simp only [b, Real.norm_eq_abs]
    apply (sin_bound _ _).trans
    rw [show u y - u x - (v y - v x) = (u y - v y) - (u x - v x) by ring]
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (u y - v y) 0 (u x - v x)
  change ‖c * (∫ y in s, Real.sin (u y - u x) ∂μ) -
    c * (∫ y in s, Real.sin (v y - v x) ∂μ)‖ ≤ _
  rw [← mul_sub, ← integral_sub hug.integrableOn hvg.integrableOn, norm_mul, Real.norm_eq_abs c]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    ‖∫ y in s, g y ∂μ‖ ≤ ∫ y in s, ‖g y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in s, b y ∂μ :=
      integral_mono_ae hg.integrableOn hb.integrableOn (Filter.Eventually.of_forall hpoint)
    _ ≤ ∫ y, b y ∂μ := by
      rw [← Measure.restrict_univ (μ := μ)]
      simpa only [Measure.restrict_univ] using
        setIntegral_mono_set (t := univ) (by simpa only [integrableOn_univ] using hb)
          (Filter.Eventually.of_forall fun y => add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Filter.Eventually.of_forall fun y _ => mem_univ y)
    _ = _ := by
      rw [show b = fun y => ‖u y - v y‖ + ‖u x - v x‖ from rfl,
        integral_add hi (integrable_const _), integral_const, l1_distance_integral u v] <;> rfl

private lemma derivative_bound {d : ℕ} (ε σ : ℝ) (u v u' v' : State d)
    (hu : ∀ᵐ x ∂(volume : Measure (Torus d)), u' x = interaction d ε σ u x)
    (hv : ∀ᵐ x ∂(volume : Measure (Torus d)), v' x = interaction d ε σ v x) :
    ‖u' - v'‖ ≤ |(σ * ε ^ (d + 2))⁻¹| *
      (2 * (volume : Measure (Torus d)).real univ) * ‖u - v‖ := by
  let μ : Measure (Torus d) := volume
  let c := |(σ * ε ^ (d + 2))⁻¹|
  let M := μ.real univ
  have hi : Integrable (fun y => ‖u y - v y‖) μ :=
    ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).norm
  rw [L1.norm_eq_integral_norm (u' - v')]
  calc
    (∫ x, ‖(u' - v') x‖ ∂μ) ≤ ∫ x, c * (‖u - v‖ + M * ‖u x - v x‖) ∂μ := by
      apply integral_mono_ae (L1.integrable_coeFn (u' - v')).norm
        (((integrable_const _).add (hi.const_mul M)).const_mul c)
      filter_upwards [Lp.coeFn_sub u' v', hu, hv] with x hx hux hvx
      change (u' - v') x = u' x - v' x at hx
      rw [hx, hux, hvx]
      apply interaction_bound
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul M),
        integral_const, integral_const_mul]
      rw [l1_distance_integral u v]
      change c * (M * ‖u - v‖ + M * ‖u - v‖) = c * (2 * M) * ‖u - v‖
      ring
section ContinuousFunctions

variable {X E F P : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private noncomputable def constPath (X : Type) [TopologicalSpace X] [CompactSpace X]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] C(X, E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const X
      map_add' := fun a b => by ext x; rfl
      map_smul' := fun a b => by ext x; rfl } 1 fun a => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg a)).2 fun _ => le_rfl

private noncomputable def pointwiseValue (A : C(X, E →L[ℝ] F)) (u : C(X, E)) : C(X, F) :=
  ⟨fun x => A x (u x), A.continuous.clm_apply u.continuous⟩

private lemma pointwiseValue_bound (A : C(X, E →L[ℝ] F)) (u : C(X, E)) :
    ‖pointwiseValue A u‖ ≤ ‖A‖ * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2
  intro x
  change ‖A x (u x)‖ ≤ _
  exact ((A x).le_opNorm (u x)).trans
    (mul_le_mul (A.norm_coe_le_norm x) (u.norm_coe_le_norm x)
      (norm_nonneg (u x)) (norm_nonneg A))

private noncomputable def pointwiseApply (A : C(X, E →L[ℝ] F)) :
    C(X, E) →L[ℝ] C(X, F) :=
  LinearMap.mkContinuous
    { toFun := pointwiseValue A
      map_add' := fun u v => by ext x; exact map_add (A x) (u x) (v x)
      map_smul' := fun a u => by ext x; exact map_smul (A x) a (u x) } ‖A‖
    (pointwiseValue_bound A)

private noncomputable def liftOperators :
    C(X, E →L[ℝ] F) →L[ℝ] C(X, E) →L[ℝ] C(X, F) := by
  let L : C(X, E →L[ℝ] F) →ₗ[ℝ] C(X, E) →L[ℝ] C(X, F) :=
    { toFun := pointwiseApply
      map_add' := fun A B => ContinuousLinearMap.ext fun u => ContinuousMap.ext fun x => rfl
      map_smul' := fun a A => ContinuousLinearMap.ext fun u => ContinuousMap.ext fun x => rfl }
  refine LinearMap.mkContinuous (E := C(X, E →L[ℝ] F))
    (F := (C(X, E) →L[ℝ] C(X, F))) L 1 fun A => ?_
  change ‖pointwiseApply A‖ ≤ 1 * ‖A‖
  rw [one_mul]
  exact (pointwiseApply A).opNorm_le_bound (norm_nonneg A) (pointwiseValue_bound A)

private lemma hasFDerivAt_of_evaluations {f : P → C(X, F)}
    {D : P → P →L[ℝ] C(X, F)} {p : P} (hD : ContinuousAt D p)
    (h : ∀ q x, HasFDerivAt (fun r => f r x) ((ContinuousMap.evalCLM ℝ x).comp (D q)) q) :
    HasFDerivAt f (D p) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hD.eventually (Metric.ball_mem_nhds (D p) hc))
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  let g : P → F := fun s => f s x - D p s x
  let G : P → P →L[ℝ] F := fun s => (ContinuousMap.evalCLM ℝ x).comp (D s - D p)
  have hg (s : P) : HasFDerivAt g (G s) s := by
    convert (h s x).sub (((ContinuousMap.evalCLM ℝ x).comp (D p)).hasFDerivAt (x := s)) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      rfl
  have hG : ∀ s ∈ Metric.ball p r, ‖G s‖ ≤ c := by
    intro s hs
    apply (G s).opNorm_le_bound hc.le
    intro v
    exact ((D s - D p) v).norm_coe_le_norm x |>.trans
      (((D s - D p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (by simpa [Metric.mem_ball, dist_eq_norm] using
          (hball s hs).le) (norm_nonneg v)))
  have hle := (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun s _ => (hg s).hasFDerivWithinAt) hG (Metric.mem_ball_self hr) hq
  have heq : (f q - f p - D p (q - p)) x = g q - g p := by
    simp only [g, ContinuousMap.sub_apply, map_sub]
    abel
  rwa [heq]

private lemma postcomp_smooth_nat (f : C(E, F)) (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞ω) f) :
    ContDiff ℝ (n : ℕ∞ω) (f.comp : C(X, E) → C(X, F)) := by
  induction n generalizing F with
  | zero =>
    simpa using (contDiff_zero.mpr (ContinuousMap.continuous_postcomp f) :
      ContDiff ℝ 0 (f.comp : C(X, E) → C(X, F)))
  | succ n ih =>
    simp only [Nat.cast_succ, contDiff_succ_iff_fderiv] at hf ⊢
    let df : C(E, E →L[ℝ] F) := ⟨fderiv ℝ f, hf.2.2.continuous⟩
    let D : C(X, E) → C(X, E) →L[ℝ] C(X, F) := fun v => liftOperators (df.comp v)
    have hd (v : C(X, E)) : HasFDerivAt f.comp (D v) v := by
      apply hasFDerivAt_of_evaluations
        ((liftOperators.continuous.comp (ContinuousMap.continuous_postcomp df)).continuousAt)
      intro u x
      convert (hf.1 (u x)).hasFDerivAt.comp u ((ContinuousMap.evalCLM ℝ x).hasFDerivAt) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        rfl
    refine ⟨fun v => (hd v).differentiableAt, by simp, ?_⟩
    have heq : fderiv ℝ (f.comp : C(X, E) → C(X, F)) = D :=
      funext fun v => (hd v).fderiv
    rw [heq]
    exact liftOperators.contDiff.comp (ih df hf.2.2)

private lemma postcomp_smooth (f : C(E, F)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (f.comp : C(X, E) → C(X, F)) :=
  contDiff_infty.mpr fun n => postcomp_smooth_nat f n (contDiff_infty.mp hf n)

end ContinuousFunctions


open OMA.S_mo_452872

private abbrev Cover (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def project {d : ℕ} (z : Cover d) : Torus d := fun i => (z i : AddCircle (1 : ℝ))

private lemma project_add {d : ℕ} (z w : Cover d) :
    project (z + w) = project z + project w := by
  funext i
  exact AddCircle.coe_add 1 (z i) (w i)

private lemma project_open {d : ℕ} : IsOpenQuotientMap (project (d := d)) := by
  let q : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hq : IsOpenQuotientMap q := QuotientAddGroup.isOpenQuotientMap_mk
  have hp : IsOpenQuotientMap (Pi.map (fun _ : Fin d => q)) :=
    ⟨Function.Surjective.piMap (fun _ => hq.surjective),
      continuous_pi_iff.mpr fun i => hq.continuous.comp (continuous_apply i),
      IsOpenMap.piMap (fun _ => hq.isOpenMap) (Filter.Eventually.of_forall fun _ => hq.surjective)⟩
  exact hp.comp (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isOpenQuotientMap

section SpatialTranslations

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def orbit (v : C(Torus d, E)) (z : Cover d) : C(Torus d, E) :=
  translate (project z) v

private lemma orbit_smooth_nat (n : ℕ) (v : C(Torus d, E))
    (hv : ContDiff ℝ (n : ℕ∞ω) (fun z => v (project z))) :
    ContDiff ℝ (n : ℕ∞ω) (orbit v) := by
  induction n generalizing E with
  | zero =>
    have h : Continuous (orbit v) := (continuous_translate v).comp project_open.continuous
    simpa using (contDiff_zero.mpr h : ContDiff ℝ 0 (orbit v))
  | succ n ih =>
    let f : Cover d → E := fun z => v (project z)
    change ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) f at hv
    simp only [Nat.cast_succ, contDiff_succ_iff_fderiv] at hv ⊢
    let df := fderiv ℝ f
    have hdf (a b : Cover d) (hab : project a = project b) : df a = df b := by
      have hshift (z : Cover d) : HasFDerivAt (fun y : Cover d => f (y + z)) (df z) 0 := by
        have ha : HasFDerivAt (fun y : Cover d => y + z) (ContinuousLinearMap.id ℝ _) 0 :=
          (hasFDerivAt_id (0 : Cover d)).add_const z
        have hb : HasFDerivAt f (df z) (0 + z) := by
          simpa only [zero_add] using (hv.1 z).hasFDerivAt
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
          hb.comp (0 : Cover d) ha
      apply (hshift a).unique
      apply (hshift b).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun y => by
        change v (project (y + a)) = v (project (y + b))
        rw [project_add, project_add, hab]
    obtain ⟨pick, hpick⟩ := (project_open (d := d)).surjective.hasRightInverse
    have hfactor (z : Cover d) : df (pick (project z)) = df z :=
      hdf _ _ (hpick (project z))
    let dv : C(Torus d, Cover d →L[ℝ] E) :=
      ⟨df ∘ pick, project_open.isQuotientMap.continuous_iff.mpr (by
        simpa only [Function.comp_def, hfactor] using hv.2.2.continuous)⟩
    have hdv (z : Cover d) : dv (project z) = df z := hfactor z
    let post : C(Torus d, Cover d →L[ℝ] E) →L[ℝ] Cover d →L[ℝ] C(Torus d, E) :=
      ((constPath (Torus d) (Cover d)).precomp (C(Torus d, E))).comp liftOperators
    let D (z : Cover d) := post (orbit dv z)
    have hdv_smooth : ContDiff ℝ (n : ℕ∞ω) (fun z => dv (project z)) := by
      simpa only [hdv] using hv.2.2
    have hp : ContDiff ℝ (n : ℕ∞ω) (post : C(Torus d, Cover d →L[ℝ] E) → _) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(Torus d, Cover d →L[ℝ] E))
        (F := (Cover d →L[ℝ] C(Torus d, E))) post
    have hD : ContDiff ℝ (n : ℕ∞ω) D := hp.comp (ih dv hdv_smooth)
    have h (z : Cover d) : HasFDerivAt (orbit v) (D z) z := by
      apply hasFDerivAt_of_evaluations hD.continuous.continuousAt
      intro y x
      have hs : HasFDerivAt (fun w : Cover d => w + pick x) (ContinuousLinearMap.id ℝ _) y :=
        (hasFDerivAt_id y).add_const _
      have hc := (hv.1 (y + pick x)).hasFDerivAt.comp y hs
      have he : ((ContinuousMap.evalCLM ℝ x).comp (D y)) = df (y + pick x) := by
        apply ContinuousLinearMap.ext
        intro h
        change (dv (project y + x)) h = (df (y + pick x)) h
        have hp := hpick x
        calc
          _ = (dv (project (y + pick x))) h := by rw [project_add, hp]
          _ = _ := by rw [hdv]
      rw [he]
      simp only [ContinuousLinearMap.comp_id] at hc
      exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        change v (project w + x) = v (project (w + pick x))
        rw [project_add, hpick])
    refine ⟨fun z => (h z).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (orbit v) = D from funext fun z => (h z).fderiv]
    exact hD

private lemma orbit_smooth (v : C(Torus d, E))
    (hv : ContDiff ℝ ∞ (fun z => v (project z))) : ContDiff ℝ ∞ (orbit v) :=
  contDiff_infty.mpr fun n => orbit_smooth_nat n v (contDiff_infty.mp hv n)

end SpatialTranslations

section TimeEvolution

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma smooth_fixed_points [CompleteSpace B] (J : B → B) (hJ : ContDiff ℝ ∞ J)
    {K : NNReal} (hK : K < 1) (hLip : LipschitzWith K J) :
    ∃ S : B → B, ContDiff ℝ ∞ S ∧ ∀ x, S x = x + J (S x) := by
  let T (x : B) (p : B) := x + J p
  have hc (x : B) : ContractingWith K (T x) := by
    refine ⟨hK, lipschitzWith_iff_norm_sub_le.mpr fun v w => ?_⟩
    simpa only [T, add_sub_add_left_eq_sub] using lipschitzWith_iff_norm_sub_le.mp hLip v w
  let S (x : B) := (hc x).fixedPoint (T x)
  have hS (x : B) : T x (S x) = S x := (hc x).fixedPoint_isFixedPt
  refine ⟨S, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x => (hS x).symm⟩
  let G : B → B := fun p => p - J p
  have hG : ContDiff ℝ ∞ G := contDiff_id.sub hJ
  have hx : G (S x) = x := by
    change S x - J (S x) = x
    exact sub_eq_iff_eq_add.mpr (hS x).symm
  let A := fderiv ℝ J (S x)
  have hA : HasFDerivAt J A (S x) := (hJ.differentiable (by simp) (S x)).hasFDerivAt
  have hAn : ‖A‖ < 1 := hA.le_of_lipschitz hLip |>.trans_lt (by exact_mod_cast hK)
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one hAn
  let e : B ≃L[ℝ] B := ContinuousLinearEquiv.ofUnit U
  have hd : HasFDerivAt G (e : B →L[ℝ] B) (S x) := by
    change HasFDerivAt G (↑U : B →L[ℝ] B) (S x)
    rw [hU]
    exact (hasFDerivAt_id (S x)).sub hA
  have hstrict : HasStrictFDerivAt G (e : B →L[ℝ] B) (S x) := by
    simpa only [hd.fderiv] using
      (hG.contDiffAt (x := S x)).hasStrictFDerivAt (by simp)
  have hinv : ContDiffAt ℝ ∞ (hstrict.localInverse G e (S x)) (G (S x)) :=
    hG.contDiffAt.to_localInverse hd (by simp)
  rw [hx] at hinv
  apply hinv.congr_of_eventuallyEq
  have hright := hstrict.eventually_right_inverse
  rw [hx] at hright
  filter_upwards [hright] with y hy
  apply (hc y).fixedPoint_unique' (hS y)
  exact (sub_eq_iff_eq_add.mp hy).symm

private lemma short_interval_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b L : ℝ} (ab : a ≤ b) (hL : 0 ≤ L) (hsmall : L * (b - a) < 1)
    {v w : ℝ → E} (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hinit : v a = w a)
    (hd : ∀ t ∈ Icc a b, ∃ v' w' : E, HasDerivWithinAt v v' (Icc a b) t ∧
      HasDerivWithinAt w w' (Icc a b) t ∧ ‖v' - w'‖ ≤ L * ‖v t - w t‖) :
    EqOn v w (Icc a b) := by
  classical
  let g : ℝ → ℝ := fun t => ‖v t - w t‖
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, le_rfl, ab⟩ ((hv.sub hw).norm : ContinuousOn g (Icc a b))
  have hsup : ∀ t ∈ Icc a b, g t ≤ g m := isMaxOn_iff.mp hmax
  let D (t : ℝ) : E := if h : t ∈ Icc a b then
    (Classical.choose (hd t h)) - (Classical.choose (Classical.choose_spec (hd t h))) else 0
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (v - w) (D t) (Icc a b) t ∧ ‖D t‖ ≤ L * g m := by
    have h := Classical.choose_spec (Classical.choose_spec (hd t ht))
    rw [show D t = _ from dif_pos ht]
    exact ⟨h.1.sub h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_left (hsup t ht) hL)⟩
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hder t ht).1) (fun t ht => (hder t ht).2) ⟨le_rfl, ab⟩ hm
  have hle : g m ≤ (L * (b - a)) * g m := by
    have hma : 0 ≤ m - a := sub_nonneg.mpr hm.1
    simp only [Pi.sub_apply, hinit, sub_self, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg hma] at hmv
    change g m ≤ L * g m * (m - a) at hmv
    calc
      _ ≤ L * g m * (m - a) := hmv
      _ ≤ L * g m * (b - a) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hm.2 a) (mul_nonneg hL (norm_nonneg _))
      _ = _ := by ring
  have hz : g m = 0 := by
    by_contra hn
    have hg : 0 < g m := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hlt := mul_lt_mul_of_pos_right hsmall hg
    rw [one_mul] at hlt
    exact (not_lt_of_ge hle) hlt
  intro t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hsup t ht).trans (le_of_eq hz)))

private lemma extended_integral_norm {a b : ℝ} (ab : a ≤ b) (p : C(Icc a b, B))
    (t : Icc a b) : ‖∫ s in a..t.1, IccExtend ab p s‖ ≤ (b - a) * ‖p‖ := by
  calc
    _ ≤ ‖p‖ * |t.1 - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
        p.norm_coe_le_norm (projIcc a b ab s)
    _ = ‖p‖ * (t.1 - a) := by rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
    _ ≤ ‖p‖ * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) (norm_nonneg p)
    _ = _ := mul_comm _ _

private noncomputable def pathIntegral {a b : ℝ} (ab : a ≤ b) :
    C(Icc a b, B) →L[ℝ] C(Icc a b, B) := by
  let ext (p : C(Icc a b, B)) := IccExtend ab p
  have he (p : C(Icc a b, B)) : Continuous (ext p) :=
    p.continuous.comp continuous_projIcc
  let L : C(Icc a b, B) →ₗ[ℝ] C(Icc a b, B) :=
    { toFun := fun p => ⟨fun t => ∫ s in a..t.1, ext p s,
        (intervalIntegral.continuous_primitive (he p).intervalIntegrable a).comp continuous_subtype_val⟩
      map_add' := fun p q => by
        ext t
        exact intervalIntegral.integral_add ((he p).intervalIntegrable a t)
          ((he q).intervalIntegrable a t)
      map_smul' := fun r p => by
        ext t
        exact intervalIntegral.integral_smul r (ext p) }
  refine L.mkContinuous (b - a) fun p => ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr ab) (norm_nonneg p))).2
  intro t
  change ‖∫ s in a..t.1, ext p s‖ ≤ _
  exact extended_integral_norm ab p t

private lemma pathIntegral_apply {a b : ℝ} (ab : a ≤ b) (p : C(Icc a b, B)) (t : Icc a b) :
    pathIntegral ab p t = ∫ s in a..t.1, IccExtend ab p s := rfl

private lemma pathIntegral_bound {a b : ℝ} (ab : a ≤ b) (p : C(Icc a b, B)) :
    ‖pathIntegral ab p‖ ≤ (b - a) * ‖p‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr ab) (norm_nonneg p))).2
  intro t
  rw [pathIntegral_apply]
  exact extended_integral_norm ab p t

private lemma smooth_paths [CompleteSpace B] {a b : ℝ} (ab : a ≤ b) (F : C(B, B))
    (hF : ContDiff ℝ ∞ F) {K : NNReal} (hK : (K : ℝ) * (b - a) < 1)
    (hLip : LipschitzWith K F) :
    ∃ S : B → C(Icc a b, B), ContDiff ℝ ∞ S ∧
      ∀ x, IccExtend ab (S x) a = x ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt (IccExtend ab (S x)) (F (IccExtend ab (S x) t)) (Icc a b) t := by
  let J (p : C(Icc a b, B)) := pathIntegral ab (F.comp p)
  let k : NNReal := ⟨(b - a) * (K : ℝ), mul_nonneg (sub_nonneg.mpr ab) K.coe_nonneg⟩
  have hk : k < 1 := by
    change (b - a) * (K : ℝ) < (1 : ℝ)
    simpa only [mul_comm] using hK
  have hJ : LipschitzWith k J := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro p q
    change ‖pathIntegral ab (F.comp p) - pathIntegral ab (F.comp q)‖ ≤ _
    rw [← map_sub]
    apply (pathIntegral_bound ab _).trans
    rw [show (k : ℝ) = (b - a) * (K : ℝ) from rfl, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ab)
    refine (ContinuousMap.norm_le _ (mul_nonneg K.coe_nonneg (norm_nonneg _))).2 fun t => ?_
    exact (lipschitzWith_iff_norm_sub_le.mp hLip (p t) (q t)).trans
      (mul_le_mul_of_nonneg_left ((p - q).norm_coe_le_norm t) K.coe_nonneg)
  obtain ⟨W, hW, hw⟩ := smooth_fixed_points J
    ((pathIntegral ab).contDiff.comp (postcomp_smooth F hF)) hk hJ
  let S (x : B) := W (constPath (Icc a b) B x)
  refine ⟨S, hW.comp (constPath (Icc a b) B).contDiff, fun x => ?_⟩
  let f := IccExtend ab (F.comp (S x))
  have hcont : Continuous f := (F.comp (S x)).continuous.comp continuous_projIcc
  have heq (t : ℝ) (ht : t ∈ Icc a b) :
      IccExtend ab (S x) t = x + ∫ s in a..t, f s := by
    rw [IccExtend_of_mem ab _ ht]
    exact congrArg (fun p : C(Icc a b, B) => p ⟨t, ht⟩) (hw (constPath (Icc a b) B x))
  refine ⟨by simpa using heq a ⟨le_rfl, ab⟩, fun t ht => ?_⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a t)
    (hcont.stronglyMeasurableAtFilter volume _) hcont.continuousAt
  have hdf : f t = F (IccExtend ab (S x) t) := rfl
  rw [hdf] at hd
  exact (hd.const_add x).hasDerivWithinAt.congr heq (heq t ht)

end TimeEvolution

open OMA.S_mo_452872

private noncomputable def speedBound (d : ℕ) (ε σ : ℝ) : NNReal :=
  ⟨|(σ * ε ^ (d + 2))⁻¹| * (2 * (volume : Measure (Torus d)).real univ), by positivity⟩

private lemma preserve_on_short_interval {d : ℕ} (ε σ : ℝ) (u : ℝ → State d)
    (hu : IsSolution d ε σ u) {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b)
    (hshort : (speedBound d ε σ : ℝ) * (b - a) < 1)
    (hini : HasSmoothRepresentative d (u a)) :
    HasSmoothRepresentative d (u b) := by
  let B := C(Torus d, ℝ)
  let m : Measure (Torus d) := volume
  let μ := m.restrict (interactionBall d ε 0)
  let c := (σ * ε ^ (d + 2))⁻¹
  let K := speedBound d ε σ
  have hF : ContDiff ℝ ∞ (field μ c) := field_smooth μ c
  let F : C(B, B) := ⟨field μ c, hF.continuous⟩
  have hμ : μ.real univ ≤ m.real univ := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self (s :=
      interactionBall d ε 0) _)
  have hLip : LipschitzWith K F := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro v w
    apply (lipschitzWith_iff_norm_sub_le.mp (field_lip μ c) v w).trans
    change |c| * (2 * μ.real univ) * ‖v - w‖ ≤ |c| * (2 * m.real univ) * ‖v - w‖
    gcongr
  obtain ⟨S, hS, hsol⟩ := smooth_paths ab F hF hshort hLip
  let w (v : B) := IccExtend ab (S v)
  have hw (v : B) : Continuous (w v) := (S v).continuous.comp continuous_projIcc
  obtain ⟨v, hvSmooth, hvEq⟩ := hini
  have hinit : u a = spaceEmbedding d v := by
    apply Lp.ext
    have he : ∀ᵐ x ∂m, spaceEmbedding d v x = v x := ContinuousMap.coeFn_toLp m v
    filter_upwards [hvEq, he] with x hx hxe
    exact hx.symm.trans hxe.symm
  have hui : Icc a b ⊆ Ici 0 := fun _ h => ha.trans h.1
  have hmatch : EqOn u (fun t => spaceEmbedding d (w v t)) (Icc a b) := by
    apply short_interval_unique ab K.coe_nonneg hshort (hu.1.mono hui)
      ((spaceEmbedding d).continuous.comp (hw v)).continuousOn
    · change u a = spaceEmbedding d (w v a)
      rw [show w v a = v from (hsol v).1]
      exact hinit
    · intro t ht
      obtain ⟨u', hdu, heu⟩ := hu.2 t (hui ht)
      refine ⟨u', spaceEmbedding d (F (w v t)), hdu.mono hui,
        (spaceEmbedding d).hasFDerivAt.comp_hasDerivWithinAt t ((hsol v).2 t ht), ?_⟩
      exact derivative_bound ε σ _ _ _ _ heu (field_agrees ε σ (w v t))
  have htranslate (z : Torus d) :
      EqOn (w (translate z v)) (fun t => translate z (w v t)) (Icc a b) := by
    apply short_interval_unique ab K.coe_nonneg hshort (hw _).continuousOn
      ((translate z).continuous.comp (hw v)).continuousOn
    · change w (translate z v) a = translate z (w v a)
      rw [show w (translate z v) a = translate z v from (hsol _).1,
        show w v a = v from (hsol v).1]
    · intro t ht
      refine ⟨F (w (translate z v) t), translate z (F (w v t)), (hsol _).2 t ht,
        (translate z).hasFDerivAt.comp_hasDerivWithinAt t ((hsol v).2 t ht), ?_⟩
      change ‖field μ c (w (translate z v) t) - translate z (field μ c (w v t))‖ ≤
        (K : ℝ) * ‖w (translate z v) t - translate z (w v t)‖
      rw [← field_equivariant μ c z (w v t)]
      exact lipschitzWith_iff_norm_sub_le.mp hLip _ _
  have hb : b ∈ Icc a b := ⟨ab, le_rfl⟩
  refine ⟨w v b, ?_, ?_⟩
  · have htime : ContDiff ℝ ∞ (fun p : B => w p b) := by
      have h := (ContinuousMap.evalCLM ℝ (⟨b, hb⟩ : Icc a b)).contDiff.comp hS
      change ContDiff ℝ ∞ (fun p : B => S p ⟨b, hb⟩) at h
      simpa only [w, IccExtend_of_mem ab _ hb] using h
    have h := (ContinuousMap.evalCLM ℝ (0 : Torus d)).contDiff.comp
      (htime.comp (orbit_smooth v hvSmooth))
    change ContDiff ℝ ∞ (fun z : Cover d => w v b (project z))
    convert h using 1
    funext z
    change w v b (project z) = w (translate (project z) v) b 0
    rw [htranslate (project z) hb, translate_apply, add_zero]
  · rw [hmatch hb]
    exact (ContinuousMap.coeFn_toLp m (w v b)).symm

private lemma preserve_all_times (d : ℕ) (ε σ : ℝ) (u : ℝ → State d)
    (hu : IsSolution d ε σ u) (hini : HasSmoothRepresentative d (u 0)) (t : ℝ)
    (ht : 0 ≤ t) : HasSmoothRepresentative d (u t) := by
  let L := (speedBound d ε σ : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (L * t)
  let N := n + 1
  have hN : 0 < (N : ℝ) := by
    change 0 < ((n + 1 : ℕ) : ℝ)
    positivity
  let δ := t / (N : ℝ)
  have hδ : 0 ≤ δ := div_nonneg ht hN.le
  have hsmall : L * δ < 1 := by
    change L * (t / (N : ℝ)) < 1
    rw [← mul_div_assoc, div_lt_iff₀ hN, one_mul]
    exact hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  have step (j : ℕ) : HasSmoothRepresentative d (u ((j : ℝ) * δ)) := by
    induction j with
    | zero => simpa using hini
    | succ j ih =>
      have hdiff : ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ := by
        push_cast
        ring
      have ha : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
      have hab : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by
        apply sub_nonneg.mp
        rwa [hdiff]
      apply preserve_on_short_interval ε σ u hu ha hab _ ih
      rw [hdiff]
      exact hsmall
  have hend : (N : ℝ) * δ = t := by
    change (N : ℝ) * (t / (N : ℝ)) = t
    rw [mul_comm, div_mul_cancel₀ _ hN.ne']
  simpa only [hend] using step N

end OMA.Kuramoto

theorem OMA.solution : type_of% @OMA.S_mo_452872.main := by
  intro d _ ε σ _ _ u hu h0 t ht
  exact OMA.Kuramoto.preserve_all_times d ε σ u hu h0 t ht
