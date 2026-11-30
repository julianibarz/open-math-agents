import OMAStatements.S_mo_449903
/- References:
Matt Rosenzweig, Log Sobolev inequality for log concave perturbations of uniform measure, 2023, https://mathoverflow.net/questions/449903
Michel Ledoux, The Concentration of Measure Phenomenon, 2001, https://doi.org/10.1090/surv/089
-/

-- Problem: Log Sobolev inequality for log concave perturbations of uniform measure
-- Upstream: formal-conjectures statements/mo-449903.lean:0 (declaration OMA.S_mo_449903.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set Filter
open scoped Topology

namespace Mo449903

open OMA.S_mo_449903

noncomputable def phi (a : ℝ) : ℝ := a * Real.log a

noncomputable def ent {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (g : A → ℝ) : ℝ :=
  (∫ x, phi (g x) ∂μ) - phi (∫ x, g x ∂μ)

lemma continuous_phi : Continuous phi := Real.continuous_mul_log

lemma kl_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * (Real.log a - Real.log b) - a + b := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', inv_div] at h
  have h' := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at h'
  linarith

lemma integral_const_prob {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (a : ℝ) : (∫ _ : A, a ∂μ) = a := by simp

lemma _root_.Continuous.mo449903_integrable {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {g : A → ℝ} (hg : Continuous g) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x (mem_univ _))

lemma continuous_average {A B : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [CompactSpace A] [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] (ν : Measure B) [IsFiniteMeasure ν]
    {g : A × B → ℝ} (hg : Continuous g) :
    Continuous (fun a => ∫ b, g (a,b) ∂ν) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun a' =>
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun a' => Eventually.of_forall fun b => hC (a',b) (mem_univ _)
  · exact integrable_const _
  · exact Eventually.of_forall fun b =>
      (hg.comp (continuous_id.prodMk continuous_const)).continuousAt

section Product

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A]
    [CompactSpace B] [FirstCountableTopology A] [FirstCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [OpensMeasurableSpace A] [OpensMeasurableSpace B]
    [OpensMeasurableSpace (A × B)]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma ent_prod_le {g : A × B → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε)
    (hgε : ∀ z, ε ≤ g z) :
    ent (μ.prod ν) g ≤ (∫ x, ent ν (fun y => g (x,y)) ∂μ) +
      ∫ y, ent μ (fun x => g (x,y)) ∂ν := by
  let G := fun x => ∫ y, g (x,y) ∂ν
  let H := fun y => ∫ x, g (x,y) ∂μ
  let m := ∫ z, g z ∂(μ.prod ν)
  let P := ∫ z, phi (g z) ∂(μ.prod ν)
  have hG : Continuous G := continuous_average ν hg
  have hH : Continuous H := continuous_average μ (hg.comp continuous_swap)
  have hGpos (x : A) : 0 < G x := hε.trans_le (by
    rw [← integral_const_prob ν ε]
    exact integral_mono (integrable_const _) (hg.comp
      (continuous_const.prodMk continuous_id)).mo449903_integrable (fun y => hgε (x,y)))
  have hHpos (y : B) : 0 < H y := hε.trans_le (by
    rw [← integral_const_prob μ ε]
    exact integral_mono (integrable_const _) (hg.comp
      (continuous_id.prodMk continuous_const)).mo449903_integrable (fun x => hgε (x,y)))
  have hmpos : 0 < m := hε.trans_le (by
    rw [← integral_const_prob (μ.prod ν) ε]
    exact integral_mono (integrable_const _) hg.mo449903_integrable hgε)
  have hGm : (∫ x, G x ∂μ) = m := (integral_prod g hg.mo449903_integrable).symm
  have hHm : (∫ y, H y ∂ν) = m := by
    rw [← hGm]
    exact (integral_integral_swap (f := fun x y => g (x,y)) hg.mo449903_integrable).symm
  have hlogG : Continuous (fun x => Real.log (G x)) :=
    hG.log (fun x => (hGpos x).ne')
  have hlogH : Continuous (fun y => Real.log (H y)) :=
    hH.log (fun y => (hHpos y).ne')
  have hP1 : (∫ x, ∫ y, phi (g (x,y)) ∂ν ∂μ) = P :=
    (integral_prod _ (continuous_phi.comp hg).mo449903_integrable).symm
  have hP2 : (∫ y, ∫ x, phi (g (x,y)) ∂μ ∂ν) = P := by
    rw [← hP1]
    exact (integral_integral_swap (f := fun x y => phi (g (x,y)))
      (continuous_phi.comp hg).mo449903_integrable).symm
  have hleft : (∫ z, g z * Real.log (G z.1) ∂(μ.prod ν)) = ∫ x, phi (G x) ∂μ := by
    rw [integral_prod (fun z => g z * Real.log (G z.1))
      (hg.mul (hlogG.comp continuous_fst)).mo449903_integrable]
    congr 1
    funext x
    simp only [integral_mul_const, phi, G]
  have hright : (∫ z, g z * Real.log (H z.2) ∂(μ.prod ν)) = ∫ y, phi (H y) ∂ν := by
    have hi : Integrable (fun z => g z * Real.log (H z.2)) (μ.prod ν) :=
      (hg.mul (hlogH.comp continuous_snd)).mo449903_integrable
    rw [integral_prod _ hi, integral_integral_swap hi]
    congr 1
    funext y
    simp only [integral_mul_const, phi, H]
  have hproduct : (∫ z, G z.1 * (H z.2 / m) ∂(μ.prod ν)) = m := by
    rw [integral_prod (fun z => G z.1 * (H z.2 / m)) ((hG.comp continuous_fst).mul
      ((hH.comp continuous_snd).div_const m)).mo449903_integrable]
    simp only [integral_const_mul, integral_div, hHm, div_self hmpos.ne', mul_one, hGm]
  have hs : ∀ z : A × B, 0 ≤ phi (g z) - g z * Real.log (G z.1) -
      g z * Real.log (H z.2) + g z * Real.log m - g z + G z.1 * (H z.2 / m) := by
    intro z
    have h := kl_nonneg (hε.trans_le (hgε z)) (mul_pos (hGpos z.1)
      (div_pos (hHpos z.2) hmpos))
    rw [Real.log_mul (hGpos z.1).ne' (div_pos (hHpos z.2) hmpos).ne',
      Real.log_div (hHpos z.2).ne' hmpos.ne'] at h
    unfold phi
    linarith only [h]
  have h1 : Integrable (fun z => phi (g z)) (μ.prod ν) :=
    (continuous_phi.comp hg).mo449903_integrable
  have h2 : Integrable (fun z => g z * Real.log (G z.1)) (μ.prod ν) :=
    (hg.mul (hlogG.comp continuous_fst)).mo449903_integrable
  have h3 : Integrable (fun z => g z * Real.log (H z.2)) (μ.prod ν) :=
    (hg.mul (hlogH.comp continuous_snd)).mo449903_integrable
  have h4 : Integrable (fun z => g z * Real.log m) (μ.prod ν) :=
    (hg.mul_const (Real.log m)).mo449903_integrable
  have h5 := hg.mo449903_integrable (μ := μ.prod ν)
  have h6 : Integrable (fun z => G z.1 * (H z.2 / m)) (μ.prod ν) :=
    ((hG.comp continuous_fst).mul ((hH.comp continuous_snd).div_const m)).mo449903_integrable
  have hi := integral_nonneg (μ := μ.prod ν) (f := fun z =>
    phi (g z) - g z * Real.log (G z.1) - g z * Real.log (H z.2) +
      g z * Real.log m - g z + G z.1 * (H z.2 / m)) hs
  erw [integral_add ((((h1.sub h2).sub h3).add h4).sub h5) h6,
    integral_sub (((h1.sub h2).sub h3).add h4) h5,
    integral_add ((h1.sub h2).sub h3) h4,
    integral_sub (h1.sub h2) h3, integral_sub h1 h2, hleft, hright,
    integral_mul_const, hproduct] at hi
  change 0 ≤ P - _ - _ + m * Real.log m - m + m at hi
  unfold ent
  change P - phi m ≤ (∫ x, (∫ y, phi (g (x,y)) ∂ν) - phi (G x) ∂μ) +
    ∫ y, (∫ x, phi (g (x,y)) ∂μ) - phi (H y) ∂ν
  erw [integral_sub (continuous_average ν (continuous_phi.comp hg)).mo449903_integrable
    (continuous_phi.comp hG).mo449903_integrable,
    integral_sub (continuous_average μ ((continuous_phi.comp hg).comp continuous_swap)).mo449903_integrable
    (continuous_phi.comp hH).mo449903_integrable, hP1, hP2]
  change P - phi m ≤ (P - (∫ x, phi (G x) ∂μ)) + (P - (∫ y, phi (H y) ∂ν))
  change 0 ≤ P - (∫ x, phi (G x) ∂μ) - (∫ y, phi (H y) ∂ν) + phi m - m + m at hi
  linarith only [hi]

end Product

/- One-dimensional entropy and derivative bounds. -/

noncomputable def intVol : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure intVol := ⟨by simp [intVol, Real.volume_Icc]⟩

lemma int_integrable {h : ℝ → ℝ} (hh : Continuous h) : Integrable h intVol :=
  hh.continuousOn.integrableOn_compact isCompact_Icc

lemma osc_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (f a - f b)^2 ≤ ∫ t, (deriv f t)^2 ∂intVol := by
  have hd : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hab' (u v : ℝ) (h₀ : 0 ≤ u) (h₁ : v ≤ 1) (huv : u ≤ v) :
      (f v - f u)^2 ≤ ∫ t, (deriv f t)^2 ∂intVol := by
    let d := f v - f u
    have hftc : (∫ t in u..v, deriv f t) = d :=
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hf.differentiable (by norm_num) t)
        (hd.intervalIntegrable u v)
    have hnon := intervalIntegral.integral_nonneg (μ := volume) huv
      (f := fun t => (deriv f t)^2 - (2*d)*deriv f t + d^2)
      (fun t _ => by nlinarith only [sq_nonneg (deriv f t - d)])
    have hc1 : IntervalIntegrable (fun t => (deriv f t)^2) volume u v :=
      (hd.pow 2).intervalIntegrable u v
    have hc2 := (hd.const_mul (2*d)).intervalIntegrable (μ := volume) u v
    rw [intervalIntegral.integral_add (hc1.sub hc2) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul, hftc,
      intervalIntegral.integral_const, smul_eq_mul] at hnon
    have hlen : (v-u)*d^2 ≤ d^2 := mul_le_of_le_one_left (sq_nonneg d) (by linarith)
    have hmono : (∫ t in u..v, (deriv f t)^2) ≤ ∫ t in (0:ℝ)..1, (deriv f t)^2 :=
      intervalIntegral.integral_mono_interval h₀ huv h₁
        (Eventually.of_forall fun t => sq_nonneg (deriv f t))
        ((hd.pow 2).intervalIntegrable _ _)
    have heq : (∫ t, (deriv f t)^2 ∂intVol) =
        ∫ t in (0:ℝ)..1, (deriv f t)^2 := by
      rw [intVol, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    rw [heq]
    change d^2 ≤ _
    linarith only [hnon, hlen, hmono]
  rcases le_total a b with hab | hba
  · rw [← neg_sub, neg_sq]
    exact hab' a b ha.1 hb.2 hab
  · exact hab' b a hb.1 ha.2 hba

lemma kl_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    phi a - a * Real.log b - a + b ≤ (a-b)^2 / b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h ha.le
  unfold phi
  have he : a * (a/b - 1) - a + b = (a-b)^2 / b := by
    field_simp
    ring
  linarith only [h', he]

lemma ent_interval {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    ent intVol (fun t => (f t)^2 + ε) ≤ 4 * ∫ t, (deriv f t)^2 ∂intVol := by
  let g := fun t => (f t)^2 + ε
  let m := ∫ t, g t ∂intVol
  let D := ∫ t, (deriv f t)^2 ∂intVol
  have hg : Continuous g := (hf.continuous.pow 2).add continuous_const
  have hgpos (t : ℝ) : 0 < g t := by dsimp [g]; positivity
  have hm : 0 < m := by
    apply hε.trans_le
    rw [← integral_const_prob intVol ε]
    exact integral_mono (integrable_const _) (int_integrable hg)
      (fun t => le_add_of_nonneg_left (sq_nonneg _))
  let I := Icc (0:ℝ) 1
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  obtain ⟨a, ha, hamin⟩ := isCompact_Icc.exists_isMinOn hI hg.continuousOn
  obtain ⟨b, hb, hbmax⟩ := isCompact_Icc.exists_isMaxOn hI hg.continuousOn
  have hin : ∀ᵐ t ∂intVol, t ∈ I := ae_restrict_mem measurableSet_Icc
  have hma : g a ≤ m := by
    rw [← integral_const_prob intVol (g a)]
    exact integral_mono_ae (integrable_const _) (int_integrable hg)
      (hin.mono fun t ht => hamin ht)
  have hmb : m ≤ g b := by
    rw [← integral_const_prob intVol (g b)]
    exact integral_mono_ae (int_integrable hg) (integrable_const _)
      (hin.mono fun t ht => hbmax ht)
  have himg : (g '' I).OrdConnected :=
    (isPreconnected_Icc.image g hg.continuousOn).ordConnected
  obtain ⟨r, hr, hrm⟩ := himg.out (mem_image_of_mem g ha) (mem_image_of_mem g hb) ⟨hma,hmb⟩
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hpoint (t : ℝ) (ht : t ∈ I) :
      phi (g t) - g t * Real.log m - g t + m ≤ (2*D/m) * (g t + m) := by
    refine (kl_upper (hgpos t) hm).trans ?_
    apply (div_le_iff₀ hm).mpr
    have he : (g t - m)^2 = (f t - f r)^2 * (f t + f r)^2 := by
      rw [← hrm]
      dsimp [g]
      ring
    have hosc : (f t - f r)^2 ≤ D := osc_bound hf ht hr
    have hsq : (f t + f r)^2 ≤ 2*(g t+m) := by
      rw [← hrm]
      dsimp [g]
      nlinarith only [sq_nonneg (f t - f r), hε]
    have hmul := mul_le_mul hosc hsq (sq_nonneg _) hD
    rw [he]
    convert hmul using 1
    field_simp
  have hL := integral_mono_ae
    (int_integrable ((((continuous_phi.comp hg).sub (hg.mul_const _)).sub hg).add
      continuous_const))
    (int_integrable ((hg.add continuous_const).const_mul (2*D/m)))
    (hin.mono hpoint)
  erw [integral_add (((int_integrable (continuous_phi.comp hg)).sub
      ((int_integrable hg).mul_const _)).sub (int_integrable hg)) (integrable_const _),
    integral_sub ((int_integrable (continuous_phi.comp hg)).sub
      ((int_integrable hg).mul_const _)) (int_integrable hg),
    integral_sub (int_integrable (continuous_phi.comp hg)) ((int_integrable hg).mul_const _),
    integral_mul_const, integral_const_mul, integral_add (int_integrable hg) (integrable_const _),
    integral_const_prob intVol] at hL
  change (∫ t, phi (g t) ∂intVol) - m * Real.log m - m + m ≤ (2*D/m)*(m+m) at hL
  change (∫ t, phi (g t) ∂intVol) - m * Real.log m ≤ 4*D
  have he : (2*D/m)*(m+m) = 4*D := by field_simp; ring
  linarith only [hL, he]

/- Tensorization on finite cubes. -/

abbrev UnitI := Icc (0 : ℝ) 1

instance : CompactSpace UnitI := isCompact_iff_compactSpace.mp isCompact_Icc

noncomputable def unitVol : Measure UnitI := Measure.comap Subtype.val volume

lemma unitVol_map : Measure.map Subtype.val unitVol = intVol := by
  rw [unitVol, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
    Subtype.range_coe]
  rfl

instance : IsProbabilityMeasure unitVol := ⟨by
  have h := congrArg (fun μ : Measure ℝ => μ univ) unitVol_map
  simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using h⟩

abbrev Cube (n : ℕ) := Fin n → UnitI

noncomputable def cubeVol (n : ℕ) : Measure (Cube n) := Measure.pi fun _ => unitVol

instance (n : ℕ) : IsProbabilityMeasure (cubeVol n) := by
  unfold cubeVol
  infer_instance

def coords {n : ℕ} (x : Cube n) : Fin n → ℝ := fun i => (x i).val

lemma continuous_coords {n : ℕ} : Continuous (@coords n) :=
  continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _)

lemma integral_unit (f : ℝ → ℝ) : (∫ t : UnitI, f t.val ∂unitVol) = ∫ t, f t ∂intVol := by
  rw [← unitVol_map, (MeasurableEmbedding.subtype_coe measurableSet_Icc).integral_map]

noncomputable def headCLM (n : ℕ) : ℝ →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.single ℝ (fun _ => ℝ) 0

noncomputable def tailCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun i => ContinuousLinearMap.proj i))

lemma head_apply (n : ℕ) (t : ℝ) :
    headCLM n t = Fin.cons t 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [headCLM]
  · simp [headCLM, Pi.single_eq_of_ne, Fin.succ_ne_zero]

lemma tail_apply (n : ℕ) (x : Fin n → ℝ) :
    tailCLM n x = Fin.cons 0 x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [tailCLM]
  · simp [tailCLM]

lemma head_add_tail {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    headCLM n t + tailCLM n x = Fin.cons t x := by
  rw [head_apply, tail_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma tail_single {n : ℕ} (i : Fin n) :
    tailCLM n (Pi.single i 1) = Pi.single i.succ (1:ℝ) := by
  rw [tail_apply]
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fin.succ_ne_zero]
  · simp [Pi.single_apply]

noncomputable def coordDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

lemma continuous_coordDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin n) : Continuous (coordDeriv f i) := by
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
    (hf.continuous_fderiv (by norm_num))

lemma head_slice {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Fin n → ℝ) :
    ContDiff ℝ 1 (fun t => f (Fin.cons t x)) ∧
      ∀ t, deriv (fun s => f (Fin.cons s x)) t = coordDeriv f 0 (Fin.cons t x) := by
  simp_rw [← head_add_tail]
  constructor
  · exact hf.comp ((headCLM n).contDiff.add contDiff_const)
  · intro t
    have hh := (headCLM n).hasDerivAt (x := t) |>.add_const (tailCLM n x)
    exact ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hh).deriv

lemma tail_slice {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (t : ℝ) :
    ContDiff ℝ 1 (fun x => f (Fin.cons t x)) ∧
      ∀ i x, coordDeriv (fun y => f (Fin.cons t y)) i x =
        coordDeriv f i.succ (Fin.cons t x) := by
  simp_rw [← head_add_tail]
  constructor
  · exact hf.comp (contDiff_const.add (tailCLM n).contDiff)
  · intro i x
    have hh := (tailCLM n).hasFDerivAt (x := x) |>.const_add (headCLM n t)
    have hc := ((hf.differentiable (by norm_num) _).hasFDerivAt.comp x hh).fderiv
    change fderiv ℝ (fun y => f (headCLM n t + tailCLM n y)) x (Pi.single i 1) = _
    erw [hc]
    simp [coordDeriv, tail_single]

lemma cube_split (n : ℕ) : MeasurePreserving
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => UnitI) 0).symm
    (unitVol.prod (cubeVol n)) (cubeVol (n+1)) :=
  (measurePreserving_piFinSuccAbove (fun _ => unitVol) (0 : Fin (n+1))).symm

lemma cube_split_apply {n : ℕ} (t : UnitI) (x : Cube n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => UnitI) 0).symm (t,x) =
      Fin.cons t x := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv]

lemma continuous_fin_cons {T : Type*} [TopologicalSpace T] {n : ℕ} :
    Continuous (fun z : T × (Fin n → T) => Fin.cons (α := fun _ : Fin (n+1) => T) z.1 z.2) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using (continuous_fst : Continuous (fun z : T × (Fin n → T) => z.1))
  · change Continuous (fun z : T × (Fin n → T) => z.2 i)
    exact (continuous_apply i).comp
      (continuous_snd : Continuous (fun z : T × (Fin n → T) => z.2))

lemma cube_prod_integral {n : ℕ} {g : Cube (n+1) → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂cubeVol (n+1)) = ∫ t, ∫ x, g (Fin.cons t x) ∂cubeVol n ∂unitVol := by
  have hs : (fun z : UnitI × Cube n => Fin.cons z.1 z.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => UnitI) 0).symm := by
    funext z
    exact (cube_split_apply z.1 z.2).symm
  rw [← (cube_split n).integral_comp' g]
  change (∫ z : UnitI × Cube n, (g ∘ _) z ∂_) = _
  rw [← hs]
  exact integral_prod _ (hg.comp continuous_fin_cons).mo449903_integrable

lemma coords_cons {n : ℕ} (t : UnitI) (x : Cube n) :
    coords (Fin.cons t x) = Fin.cons t.val (coords x) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [coords]

lemma cube_prod_ent {n : ℕ} {g : Cube (n+1) → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (hgε : ∀ z, ε ≤ g z) :
    ent (cubeVol (n+1)) g ≤ (∫ t, ent (cubeVol n) (fun x => g (Fin.cons t x)) ∂unitVol) +
      ∫ x, ent unitVol (fun t => g (Fin.cons t x)) ∂cubeVol n := by
  let h := fun z : UnitI × Cube n => g (Fin.cons z.1 z.2)
  have hh : Continuous h := hg.comp continuous_fin_cons
  have hmap (k : Cube (n+1) → ℝ) :
      (∫ z : UnitI × Cube n, k (Fin.cons z.1 z.2) ∂(unitVol.prod (cubeVol n))) =
        ∫ x, k x ∂cubeVol (n+1) := by
    have he := (cube_split n).integral_comp' k
    rw [← he]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => congrArg k (cube_split_apply z.1 z.2).symm
  have hent : ent (unitVol.prod (cubeVol n)) h = ent (cubeVol (n+1)) g := by
    unfold ent
    change (∫ z : UnitI × Cube n, phi (g (Fin.cons z.1 z.2)) ∂_) -
      phi (∫ z : UnitI × Cube n, g (Fin.cons z.1 z.2) ∂_) = _
    rw [hmap (fun z => phi (g z)), hmap g]
  rw [← hent]
  exact ent_prod_le unitVol (cubeVol n) hh hε (fun z => hgε _)

lemma cube_entropy_pos (n : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {ε : ℝ} (hε : 0 < ε) :
    ent (cubeVol n) (fun x => (f (coords x))^2 + ε) ≤
      4 * ∫ x, (∑ i : Fin n, (coordDeriv f i (coords x))^2) ∂cubeVol n := by
  induction n with
  | zero =>
    let x0 : Cube 0 := fun i => Fin.elim0 i
    have he (x : Cube 0) : x = x0 := Subsingleton.elim _ _
    have hconst : (fun x : Cube 0 => (f (coords x))^2 + ε) =
        fun _ => (f (coords x0))^2 + ε := by funext x; rw [he x]
    rw [hconst]
    simp [ent]
  | succ n ih =>
    let g := fun x : Cube (n+1) => (f (coords x))^2 + ε
    have hg : Continuous g := ((hf.continuous.comp continuous_coords).pow 2).add continuous_const
    have h := cube_prod_ent hg hε (fun z => le_add_of_nonneg_left (sq_nonneg _))
    simp only [g, coords_cons] at h
    let D := fun (i : Fin (n+1)) (z : UnitI × Cube n) =>
      (coordDeriv f i (coords (Fin.cons z.1 z.2)))^2
    have hD (i : Fin (n+1)) : Continuous (D i) :=
      (((continuous_coordDeriv hf i).comp continuous_coords).comp continuous_fin_cons).pow 2
    have hsum : Continuous (fun z => ∑ i : Fin n, D i.succ z) :=
      continuous_finsetSum _ fun i _ => hD i.succ
    have hl (t : UnitI) :
        ent (cubeVol n) (fun x => (f (Fin.cons t.val (coords x)))^2 + ε) ≤
          4 * ∫ x, (∑ i : Fin n, D i.succ (t,x)) ∂cubeVol n := by
      have ht := tail_slice hf t.val
      simpa only [ht.2, D, coords_cons] using ih ht.1
    have hr (x : Cube n) :
        ent unitVol (fun t => (f (Fin.cons t.val (coords x)))^2 + ε) ≤
          4 * ∫ t, D 0 (t,x) ∂unitVol := by
      have hx := head_slice hf (coords x)
      have hh := ent_interval hx.1 hε
      simp only [hx.2] at hh
      let a := fun t : ℝ => (f (Fin.cons t (coords x)))^2 + ε
      let b := fun t : ℝ => (coordDeriv f 0 (Fin.cons t (coords x)))^2
      change ent intVol a ≤ 4 * ∫ t, b t ∂intVol at hh
      change ent unitVol (fun t => a t.val) ≤ 4 * ∫ t, D 0 (t,x) ∂unitVol
      simp only [D, coords_cons]
      change ent unitVol (fun t => a t.val) ≤ 4 * ∫ t : UnitI, b t.val ∂unitVol
      unfold ent at hh ⊢
      rw [integral_unit (fun t => phi (a t)), integral_unit a, integral_unit b]
      exact hh
    have hleft : Continuous (fun t : UnitI => ent (cubeVol n) (fun x : Cube n =>
        (f (Fin.cons t.val (coords x)))^2 + ε)) := by
      simp only [ent, ← coords_cons]
      exact (continuous_average (cubeVol n) ((continuous_phi.comp hg).comp
        continuous_fin_cons)).sub (continuous_phi.comp (continuous_average (cubeVol n)
        (hg.comp continuous_fin_cons)))
    have hright : Continuous (fun x : Cube n => ent unitVol (fun t : UnitI =>
        (f (Fin.cons t.val (coords x)))^2 + ε)) := by
      simp only [ent, ← coords_cons]
      exact (continuous_average unitVol (((continuous_phi.comp hg).comp
        continuous_fin_cons).comp continuous_swap)).sub (continuous_phi.comp
        (continuous_average unitVol ((hg.comp continuous_fin_cons).comp continuous_swap)))
    have h₁ := integral_mono (μ := unitVol) hleft.mo449903_integrable
      ((continuous_average (cubeVol n) hsum).const_mul 4).mo449903_integrable hl
    have h₂ := integral_mono (μ := cubeVol n) hright.mo449903_integrable
      (((continuous_average unitVol ((hD 0).comp continuous_swap)).const_mul 4).mo449903_integrable) hr
    have hswap : (∫ x, ∫ t, D 0 (t,x) ∂unitVol ∂cubeVol n) =
        ∫ t, ∫ x, D 0 (t,x) ∂cubeVol n ∂unitVol :=
      (integral_integral_swap (f := fun t x => D 0 (t,x)) (hD 0).mo449903_integrable).symm
    simp only [integral_const_mul] at h₁ h₂
    change (∫ x, ent unitVol (fun t => (f (Fin.cons t.val (coords x)))^2 + ε) ∂cubeVol n) ≤
      4 * ∫ x, ∫ t, D 0 (t,x) ∂unitVol ∂cubeVol n at h₂
    rw [hswap] at h₂
    have henergy : (∫ x : Cube (n+1), ∑ i : Fin (n+1),
        (coordDeriv f i (coords x))^2 ∂cubeVol (n+1)) =
        (∫ t, ∫ x, D 0 (t,x) ∂cubeVol n ∂unitVol) +
          ∫ t, ∫ x, (∑ i : Fin n, D i.succ (t,x)) ∂cubeVol n ∂unitVol := by
      erw [cube_prod_integral (continuous_finsetSum _ fun i _ =>
        ((continuous_coordDeriv hf i).comp continuous_coords).pow 2)]
      simp_rw [Fin.sum_univ_succ]
      have hinner (t : UnitI) :
          (∫ x, D 0 (t,x) + (∑ i : Fin n, D i.succ (t,x)) ∂cubeVol n) =
            (∫ x, D 0 (t,x) ∂cubeVol n) + (∫ x, ∑ i : Fin n, D i.succ (t,x) ∂cubeVol n) :=
        integral_add ((hD 0).comp (continuous_const.prodMk continuous_id)).mo449903_integrable
          (hsum.comp (continuous_const.prodMk continuous_id)).mo449903_integrable
      change (∫ t, ∫ x, D 0 (t,x) + (∑ i : Fin n, D i.succ (t,x)) ∂cubeVol n ∂unitVol) = _
      simp_rw [hinner]
      exact integral_add (continuous_average (cubeVol n) (hD 0)).mo449903_integrable
        (continuous_average (cubeVol n) hsum).mo449903_integrable
    rw [henergy]
    linarith only [h,h₁,h₂]

lemma cube_entropy (n : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    ent (cubeVol n) (fun x => (f (coords x))^2) ≤
      4 * ∫ x, (∑ i : Fin n, (coordDeriv f i (coords x))^2) ∂cubeVol n := by
  let p := fun z : UnitI × Cube n => (f (coords z.2))^2 + z.1.val
  let zeroI : UnitI := ⟨0, by simp⟩
  let ε := fun k : ℕ => ((1/2:ℝ)^k)
  let e := fun k => (⟨ε k, ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩ : UnitI)
  have he : Tendsto e atTop (𝓝 zeroI) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hp : Continuous p := (((hf.continuous.comp continuous_coords).comp
    continuous_snd).pow 2).add (continuous_subtype_val.comp continuous_fst)
  have hfun : Continuous (fun t : UnitI => ent (cubeVol n) (fun x => p (t,x))) :=
    (continuous_average (cubeVol n) (continuous_phi.comp hp)).sub
      (continuous_phi.comp (continuous_average (cubeVol n) hp))
  have hlim := (hfun.tendsto zeroI).comp he
  have hlim' : Tendsto (fun k => ent (cubeVol n) (fun x => (f (coords x))^2 + ε k))
      atTop (𝓝 (ent (cubeVol n) (fun x => (f (coords x))^2))) := by
    simpa only [Function.comp_def, p, zeroI, add_zero] using hlim
  apply le_of_tendsto hlim'
  exact Eventually.of_forall fun k => cube_entropy_pos n hf (by dsimp [ε]; positivity)

/- Pushforward to the Euclidean cube. -/

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def toPi (n : ℕ) : E n ≃L[ℝ] (Fin n → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

def box (n : ℕ) (I : Set ℝ) : Set (Fin n → ℝ) := univ.pi (fun _ => I)

lemma mem_box {n : ℕ} {I : Set ℝ} {x : Fin n → ℝ} : x ∈ box n I ↔ ∀ i, x i ∈ I := by
  simp [box]

lemma box_measurable (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (box n I) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => hI)

lemma box_compact (n : ℕ) {I : Set ℝ} (hI : IsCompact I) :
    IsCompact (box n I) := isCompact_univ_pi fun _ => hI

noncomputable def openCube (n : ℕ) : Set (E n) :=
  toPi n ⁻¹' box n (Ioo 0 1)

noncomputable def closedCube (n : ℕ) : Set (E n) :=
  toPi n ⁻¹' box n (Icc 0 1)

lemma openCube_open (n : ℕ) : IsOpen (openCube n) :=
  (isOpen_set_pi (Set.toFinite _) fun _ _ => isOpen_Ioo).preimage (toPi n).continuous

lemma openCube_convex (n : ℕ) : Convex ℝ (openCube n) :=
  (convex_pi fun _ _ => convex_Ioo _ _).linear_preimage (toPi n).toLinearEquiv.toLinearMap

lemma closedCube_compact (n : ℕ) : IsCompact (closedCube n) :=
  (toPi n).toHomeomorph.isCompact_preimage.mpr (box_compact n isCompact_Icc)

lemma openCube_subset (n : ℕ) : openCube n ⊆ closedCube n := by
  intro x hx
  change toPi n x ∈ box n (Icc 0 1)
  change toPi n x ∈ box n (Ioo 0 1) at hx
  exact mem_box.mpr fun i => Ioo_subset_Icc_self (mem_box.mp hx i)

lemma openCube_nonempty (n : ℕ) : (openCube n).Nonempty := by
  refine ⟨(toPi n).symm (fun _ => 1/2), ?_⟩
  change toPi n ((toPi n).symm (fun _ => 1/2)) ∈ box n (Ioo 0 1)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact mem_box.mpr fun _ => by norm_num

lemma restrict_box (n : ℕ) {I : Set ℝ} (_hI : MeasurableSet I) :
    (volume : Measure (Fin n → ℝ)).restrict (box n I) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict I) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.restrict_apply (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  change volume (univ.pi s ∩ univ.pi (fun _ => I)) = _
  rw [← pi_inter_distrib, volume_pi_pi]
  congr 1
  funext i
  rw [Measure.restrict_apply (hs i)]

lemma openCube_volume (n : ℕ) : volume (openCube n) = 1 := by
  change volume (WithLp.ofLp ⁻¹' box n (Ioo 0 1)) = 1
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (box_measurable n measurableSet_Ioo).nullMeasurableSet]
  unfold box
  rw [volume_pi_pi]
  simp [Real.volume_Ioo]

lemma unif_openCube (n : ℕ) : unifMeasure (openCube n) = volume.restrict (openCube n) := by
  rw [unifMeasure, openCube_volume]
  simp

lemma embed_uniform (n : ℕ) : MeasurePreserving (fun x : Cube n => (toPi n).symm (coords x))
    (cubeVol n) (unifMeasure (openCube n)) := by
  have hcoord : MeasurePreserving (@coords n) (cubeVol n) (Measure.pi fun _ : Fin n => intVol) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_subtype_coe, unitVol_map⟩
  have hrestr : MeasurePreserving (toPi n) (volume.restrict (openCube n))
      ((volume : Measure (Fin n → ℝ)).restrict (box n (Ioo 0 1))) :=
    (PiLp.volume_preserving_ofLp (Fin n)).restrict_preimage (box_measurable n measurableSet_Ioo)
  have ht : MeasurePreserving (toPi n).symm
      ((volume : Measure (Fin n → ℝ)).restrict (box n (Ioo 0 1))) (volume.restrict (openCube n)) :=
    MeasurePreserving.symm (toPi n).toHomeomorph.toMeasurableEquiv hrestr
  rw [unif_openCube]
  have hv : (volume : Measure (Fin n → ℝ)).restrict (box n (Ioo 0 1)) =
        Measure.pi (fun _ : Fin n => intVol) := by
    rw [restrict_box n measurableSet_Ioo]
    simp only [intVol, restrict_Ioo_eq_restrict_Icc]
  rw [hv] at ht
  exact ht.comp hcoord

lemma uniform_lsi (n : ℕ) : SatisfiesLSI (unifMeasure (openCube n)) 4 := by
  intro f hf
  let F := fun x : Fin n → ℝ => f ((toPi n).symm x)
  have hF : ContDiff ℝ 1 F := hf.comp (toPi n).symm.contDiff
  have hD (x : Fin n → ℝ) (i : Fin n) :
      coordDeriv F i x = fderiv ℝ f ((toPi n).symm x) (WithLp.toLp 2 (Pi.single i 1)) := by
    unfold coordDeriv F
    have h := ((hf.differentiable (by norm_num) ((toPi n).symm x)).hasFDerivAt.comp x
      (toPi n).symm.toContinuousLinearMap.hasFDerivAt).fderiv
    erw [h]
    rfl
  have hmap (g : E n → ℝ) (hg : Continuous g) :
      (∫ u, g u ∂unifMeasure (openCube n)) =
        ∫ x : Cube n, g ((toPi n).symm (coords x)) ∂cubeVol n := by
    rw [← (embed_uniform n).map_eq]
    exact integral_map (embed_uniform n).measurable.aemeasurable hg.aestronglyMeasurable
  have henergy : Continuous (fun u : E n => ∑ i : Fin n,
      (fderiv ℝ f u (WithLp.toLp 2 (Pi.single i 1)))^2) := by
    apply continuous_finsetSum
    intro i _
    exact (((ContinuousLinearMap.apply ℝ ℝ _).continuous).comp
      (hf.continuous_fderiv (by norm_num))).pow 2
  unfold entropy
  change (∫ u, phi ((f u)^2) ∂unifMeasure (openCube n)) -
    phi (∫ u, (f u)^2 ∂unifMeasure (openCube n)) ≤ _
  rw [hmap (fun u => phi ((f u)^2)) (continuous_phi.comp (hf.continuous.pow 2)),
    hmap (fun u => (f u)^2) (hf.continuous.pow 2), hmap _ henergy]
  simpa only [hD, ent, F] using cube_entropy n hF

lemma uniform_integrable {n : ℕ} {g : E n → ℝ} (hg : Continuous g) :
    Integrable g (unifMeasure (openCube n)) := by
  rw [unif_openCube]
  exact (hg.continuousOn.integrableOn_compact (closedCube_compact n)).mono_set (openCube_subset n)

/- A convex penalty vanishing on a diagonal tube. -/

abbrev J := Icc (1/4 : ℝ) (3/4)
abbrev K := Icc (-1/8 : ℝ) (1/8)

noncomputable def shear (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × (Fin n → ℝ)) where
  toFun p := (p.1, fun i => p.1 + p.2 i)
  invFun p := (p.1, fun i => p.2 i - p.1)
  left_inv p := by ext i <;> simp
  right_inv p := by ext i <;> simp
  measurable_toFun := by
    change Measurable (fun p : ℝ × (Fin n → ℝ) => (p.1, fun i => p.1 + p.2 i))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × (Fin n → ℝ) => (p.1, fun i => p.2 i - p.1))
    fun_prop

lemma shear_mp (n : ℕ) : MeasurePreserving (shear n)
    ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
    ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun t z => (fun _ : Fin n => t) + z)
    (by change Measurable (fun p : ℝ × (Fin n → ℝ) => (fun _ : Fin n => p.1) + p.2); fun_prop)
    (Eventually.of_forall fun t => (measurePreserving_add_left volume (fun _ : Fin n => t)).map_eq)

noncomputable def tubeMap (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ E (n+1) :=
  (shear n).trans ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.trans
    (toPi (n+1)).symm.toHomeomorph.toMeasurableEquiv)

lemma tubeMap_coords {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    toPi (n+1) (tubeMap n p) = Fin.cons p.1 (fun i => p.1 + p.2 i) := by
  simp [tubeMap, shear, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
    Fin.consEquiv]

lemma tubeMap_mp (n : ℕ) : MeasurePreserving (tubeMap n)
    ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume := by
  exact (PiLp.volume_preserving_toLp (Fin (n+1))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.comp (shear_mp n))

noncomputable def tube (n : ℕ) : Set (E (n+1)) := (tubeMap n).symm ⁻¹' (J ×ˢ box n K)

lemma tube_measurable (n : ℕ) : MeasurableSet (tube n) :=
  (measurableSet_Icc.prod (box_measurable n measurableSet_Icc)).preimage (tubeMap n).symm.measurable

lemma tube_subset (n : ℕ) : tube n ⊆ openCube (n+1) := by
  intro x hx
  let p := (tubeMap n).symm x
  have hp : p ∈ J ×ˢ box n K := hx
  have he : tubeMap n p = x := (tubeMap n).apply_symm_apply x
  change toPi (n+1) x ∈ box (n+1) (Ioo 0 1)
  rw [← he, tubeMap_coords, mem_box]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    have ht : p.1 ∈ J := hp.1
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [Fin.cons_succ]
    have ht : p.1 ∈ J := hp.1
    have hz : p.2 j ∈ K := mem_box.mp hp.2 j
    exact ⟨by linarith [ht.1,hz.1], by linarith [ht.2,hz.2]⟩

noncomputable def jVol : Measure ℝ := volume.restrict J

noncomputable def kVol (n : ℕ) : Measure (Fin n → ℝ) := volume.restrict (box n K)

noncomputable def tubeVol (n : ℕ) : Measure (E (n+1)) :=
  (unifMeasure (openCube (n+1))).restrict (tube n)

lemma tubeVol_eq (n : ℕ) : tubeVol n = volume.restrict (tube n) := by
  rw [tubeVol, unif_openCube, Measure.restrict_restrict_of_subset (tube_subset n)]

lemma tubeMap_restrict_mp (n : ℕ) : MeasurePreserving (tubeMap n)
    (jVol.prod (kVol n)) (tubeVol n) := by
  have h := (tubeMap_mp n).restrict_preimage (tube_measurable n)
  have hs : tubeMap n ⁻¹' tube n = J ×ˢ box n K := by
    ext p
    simp [tube]
  rw [hs, ← Measure.prod_restrict] at h
  rw [tubeVol_eq]
  exact h

lemma jVol_mass : jVol univ = (2 : ENNReal)⁻¹ := by
  norm_num [jVol, Real.volume_Icc, ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos]

lemma kVol_mass (n : ℕ) : kVol n univ = ((4 : ENNReal)⁻¹)^n := by
  simp only [kVol, Measure.restrict_apply_univ, box, volume_pi_pi, Real.volume_Icc,
    Finset.prod_const]
  norm_num [ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos]

instance : IsFiniteMeasure jVol := ⟨by rw [jVol_mass]; norm_num⟩

instance (n : ℕ) : IsFiniteMeasure (kVol n) := ⟨by
  rw [kVol_mass]
  exact ENNReal.pow_lt_top (by norm_num)⟩

lemma tubeVol_mass (n : ℕ) : tubeVol n univ =
    (2 : ENNReal)⁻¹ * ((4 : ENNReal)⁻¹)^n := by
  rw [← (tubeMap_restrict_mp n).map_eq, Measure.map_apply (tubeMap n).measurable
    MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, jVol_mass, kVol_mass]

lemma tubeVol_real_mass (n : ℕ) : (tubeVol n).real univ =
    (1/2 : ℝ) * ((1/4 : ℝ)^n) := by
  rw [Measure.real, tubeVol_mass, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_inv]
  simp [one_div]

noncomputable def evalCLM {n : ℕ} (i : Fin n) : E n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (toPi n).toContinuousLinearMap

lemma evalCLM_apply {n : ℕ} (i : Fin n) (x : E n) : evalCLM i x = toPi n x i := rfl

noncomputable def penalty {n : ℕ} (l : E n →L[ℝ] ℝ) (a b : ℝ) (x : E n) : ℝ :=
  max (max (a - l x) (l x - b)) 0

lemma penalty_nonneg {n : ℕ} (l : E n →L[ℝ] ℝ) (a b : ℝ) (x : E n) :
    0 ≤ penalty l a b x := le_max_right _ _

lemma penalty_eq_zero {n : ℕ} (l : E n →L[ℝ] ℝ) (a b : ℝ) (x : E n) :
    penalty l a b x = 0 ↔ l x ∈ Icc a b := by
  unfold penalty
  rw [max_eq_right_iff, max_le_iff, sub_nonpos, sub_nonpos]
  rfl

lemma penalty_continuous {n : ℕ} (l : E n →L[ℝ] ℝ) (a b : ℝ) :
    Continuous (penalty l a b) :=
  ((continuous_const.sub l.continuous).max (l.continuous.sub continuous_const)).max continuous_const

lemma penalty_convex {n : ℕ} (l : E n →L[ℝ] ℝ) (a b : ℝ) :
    ConvexOn ℝ univ (penalty l a b) := by
  have h₁ := (convexOn_const a (convex_univ : Convex ℝ (univ : Set (E n)))).add
    ((-l).toLinearMap.convexOn (convex_univ : Convex ℝ (univ : Set (E n))))
  have h₂ := (l.toLinearMap.convexOn (convex_univ : Convex ℝ (univ : Set (E n)))).add
    (convexOn_const (-b) (convex_univ : Convex ℝ (univ : Set (E n))))
  have h := (h₁.sup h₂).sup (convexOn_const (0:ℝ) (convex_univ : Convex ℝ (univ : Set (E n))))
  have h' : ConvexOn ℝ univ (fun x : E n => max (max (a + -l x) (l x + -b)) 0) := h
  unfold penalty
  simp only [sub_eq_add_neg]
  exact h'

noncomputable def tubePenalty (n : ℕ) (x : E (n+1)) : ℝ :=
  penalty (evalCLM 0) (1/4) (3/4) x +
    ∑ i : Fin n, penalty (evalCLM i.succ - evalCLM 0) (-1/8) (1/8) x

lemma tubePenalty_nonneg (n : ℕ) (x : E (n+1)) : 0 ≤ tubePenalty n x :=
  add_nonneg (penalty_nonneg _ _ _ _) (Finset.sum_nonneg fun _ _ => penalty_nonneg _ _ _ _)

lemma tubePenalty_continuous (n : ℕ) : Continuous (tubePenalty n) :=
  (penalty_continuous _ _ _).add (continuous_finsetSum _ fun _ _ => penalty_continuous _ _ _)

lemma tubePenalty_convex (n : ℕ) : ConvexOn ℝ univ (tubePenalty n) := by
  have hsum (s : Finset (Fin n)) : ConvexOn ℝ univ (fun x : E (n+1) =>
      ∑ i ∈ s, penalty (evalCLM i.succ - evalCLM 0) (-1/8) (1/8) x) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (convexOn_const (0:ℝ) (convex_univ : Convex ℝ (univ : Set (E (n+1)))))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (penalty_convex (evalCLM i.succ - evalCLM 0) (-1/8) (1/8)).add ih
  exact (penalty_convex (evalCLM 0) (1/4) (3/4)).add (hsum Finset.univ)

lemma tubePenalty_zero (n : ℕ) (x : E (n+1)) : tubePenalty n x = 0 ↔ x ∈ tube n := by
  let p := (tubeMap n).symm x
  have he : tubeMap n p = x := (tubeMap n).apply_symm_apply x
  have ht : evalCLM 0 x = p.1 := by
    rw [evalCLM_apply, ← he, tubeMap_coords, Fin.cons_zero]
  have hz (i : Fin n) : ((evalCLM i.succ - evalCLM 0 : E (n+1) →L[ℝ] ℝ)) x = p.2 i := by
    change evalCLM i.succ x - evalCLM 0 x = _
    rw [ht, evalCLM_apply, ← he, tubeMap_coords, Fin.cons_succ]
    ring
  change tubePenalty n x = 0 ↔ p ∈ J ×ˢ box n K
  unfold tubePenalty
  rw [add_eq_zero_iff_of_nonneg (penalty_nonneg _ _ _ _)
    (Finset.sum_nonneg fun _ _ => penalty_nonneg _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => penalty_nonneg _ _ _ _), penalty_eq_zero, ht]
  simp only [Finset.mem_univ, true_implies, penalty_eq_zero, hz, mem_prod, mem_box]

/- Convergence to uniform measure on the tube. -/

noncomputable def tilt (n k : ℕ) (x : E (n+1)) : ℝ := (k:ℝ) * tubePenalty n x

lemma tilt_continuous (n k : ℕ) : Continuous (tilt n k) :=
  (tubePenalty_continuous n).const_mul _

lemma tilt_convex (n k : ℕ) : ConvexOn ℝ (openCube (n+1)) (tilt n k) :=
  ((tubePenalty_convex n).smul (Nat.cast_nonneg k)).subset (subset_univ _)
    (openCube_convex (n+1))

noncomputable def weight (n k : ℕ) (x : E (n+1)) : ℝ := Real.exp (-tilt n k x)

lemma weight_continuous (n k : ℕ) : Continuous (weight n k) :=
  Real.continuous_exp.comp (tilt_continuous n k).neg

lemma weight_pos (n k : ℕ) (x : E (n+1)) : 0 < weight n k x := Real.exp_pos _

lemma weight_le_one (n k : ℕ) (x : E (n+1)) : weight n k x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg k) (tubePenalty_nonneg n x))

noncomputable def normalizer (n k : ℕ) : ℝ :=
  ∫ x, weight n k x ∂unifMeasure (openCube (n+1))

lemma normalizer_pos (n k : ℕ) : 0 < normalizer n k := by
  unfold normalizer
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (weight_pos n k x).le)
    (uniform_integrable (weight_continuous n k))]
  have hs : Function.support (weight n k) = univ := by
    ext x
    simp [Function.mem_support, (weight_pos n k x).ne']
  rw [hs, unif_openCube, Measure.restrict_apply_univ, openCube_volume]
  exact zero_lt_one

lemma tilt_integral (n k : ℕ) (g : E (n+1) → ℝ) :
    (∫ x, g x ∂logConcaveMeasure (openCube (n+1)) (tilt n k)) =
      (∫ x, weight n k x * g x ∂unifMeasure (openCube (n+1))) / normalizer n k := by
  change (∫ x, g x ∂(unifMeasure (openCube (n+1))).withDensity
    (fun x => ENNReal.ofReal (weight n k x / normalizer n k))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (((weight_continuous n k).div_const _).measurable.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (weight_pos n k x).le (normalizer_pos n k).le),
      smul_eq_mul, div_mul_eq_mul_div]

lemma weight_integral_limit (n : ℕ) {g : E (n+1) → ℝ} (hg : Continuous g) :
    Tendsto (fun k => ∫ x, weight n k x * g x ∂unifMeasure (openCube (n+1)))
      atTop (𝓝 (∫ x, g x ∂tubeVol n)) := by
  have hlim (x : E (n+1)) : Tendsto (fun k => weight n k x * g x) atTop
      (𝓝 ((tube n).indicator g x)) := by
    by_cases hx : x ∈ tube n
    · simp [weight, tilt, (tubePenalty_zero n x).mpr hx, hx]
    · have hp : 0 < tubePenalty n x :=
        lt_of_le_of_ne (tubePenalty_nonneg n x) (fun h => hx ((tubePenalty_zero n x).mp h.symm))
      have hmul : Tendsto (fun k : ℕ => (k:ℝ) * tubePenalty n x) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hp
      have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
      have hs := he.mul (tendsto_const_nhds (x := g x))
      simpa only [weight, tilt, Function.comp_def, zero_mul, indicator_of_notMem hx] using hs
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := unifMeasure (openCube (n+1))) (fun x => ‖g x‖)
    (Eventually.of_forall fun k => ((weight_continuous n k).mul hg).aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x => by
      change ‖weight n k x * g x‖ ≤ ‖g x‖
      rw [norm_mul, Real.norm_of_nonneg (weight_pos n k x).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one n k x))
    (uniform_integrable hg.norm) (Eventually.of_forall hlim)
  simpa only [integral_indicator (tube_measurable n), tubeVol, Pi.mul_apply] using hi

noncomputable def targetVol (n : ℕ) : Measure (E (n+1)) :=
  (tubeVol n univ)⁻¹ • tubeVol n

lemma tubeVol_ne_zero (n : ℕ) : tubeVol n univ ≠ 0 := by
  rw [tubeVol_mass]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

lemma tubeVol_ne_top (n : ℕ) : tubeVol n univ ≠ ⊤ := by
  rw [tubeVol_mass]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))

instance (n : ℕ) : IsProbabilityMeasure (targetVol n) := ⟨by
  rw [targetVol, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (tubeVol_ne_zero n) (tubeVol_ne_top n)]⟩

lemma target_integral (n : ℕ) (g : E (n+1) → ℝ) :
    (∫ x, g x ∂targetVol n) =
      (∫ x, g x ∂tubeVol n) / (tubeVol n).real univ := by
  rw [targetVol, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  exact mul_comm _ _

lemma tilt_integral_limit (n : ℕ) {g : E (n+1) → ℝ} (hg : Continuous g) :
    Tendsto (fun k => ∫ x, g x ∂logConcaveMeasure (openCube (n+1)) (tilt n k))
      atTop (𝓝 (∫ x, g x ∂targetVol n)) := by
  have hn : Tendsto (normalizer n) atTop (𝓝 ((tubeVol n).real univ)) := by
    change Tendsto (fun k => ∫ x, weight n k x ∂unifMeasure (openCube (n+1)))
      atTop (𝓝 ((tubeVol n).real univ))
    simpa only [mul_one, integral_const, smul_eq_mul] using
      (weight_integral_limit n (continuous_const : Continuous (fun _ : E (n+1) => (1:ℝ))))
  have hpos : 0 < (tubeVol n).real univ := by rw [tubeVol_real_mass]; positivity
  simp_rw [tilt_integral, target_integral]
  exact (weight_integral_limit n hg).div hn hpos.ne'

lemma target_integrable {n : ℕ} {g : E (n+1) → ℝ} (hg : Continuous g) :
    Integrable g (targetVol n) := by
  rw [targetVol]
  have hi : Integrable g (tubeVol n) := (uniform_integrable hg).restrict
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr (tubeVol_ne_zero n))

lemma target_ae_tube (n : ℕ) : ∀ᵐ x ∂targetVol n, x ∈ tube n := by
  have h : ∀ᵐ x ∂tubeVol n, x ∈ tube n := ae_restrict_mem (tube_measurable n)
  rw [ae_iff] at h ⊢
  rw [targetVol, Measure.smul_apply, h, smul_zero]

/- The coordinate mean has too much entropy on the tube. -/

noncomputable def averageCLM (n : ℕ) : E n →L[ℝ] ℝ :=
  ((n:ℝ)⁻¹) • ∑ i : Fin n, evalCLM i

lemma average_eq (n : ℕ) (x : E n) :
    averageCLM n x = ((∑ i : Fin n, toPi n x i) / (n:ℝ)) := by
  simp [averageCLM, evalCLM_apply, div_eq_inv_mul]

lemma average_pos (n : ℕ) (x : E (n+1)) (hx : x ∈ openCube (n+1)) :
    0 < averageCLM (n+1) x := by
  rw [average_eq]
  apply div_pos _ (by positivity)
  exact Finset.sum_pos (fun i _ => (mem_box.mp hx i).1) Finset.univ_nonempty

lemma average_tube (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    averageCLM (n+1) (tubeMap n p) =
      p.1 + (∑ i : Fin n, p.2 i) / ((n:ℝ)+1) := by
  rw [average_eq, tubeMap_coords, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma average_basis (n : ℕ) (i : Fin n) :
    averageCLM n (WithLp.toLp 2 (Pi.single i 1)) = (n:ℝ)⁻¹ := by
  rw [average_eq]
  change (∑ j : Fin n, Pi.single i (1:ℝ) j) / (n:ℝ) = _
  simp [Pi.single_apply]

lemma average_energy (n : ℕ) (x : E (n+1)) :
    (∑ i : Fin (n+1),
      (fderiv ℝ (averageCLM (n+1)) x (WithLp.toLp 2 (Pi.single i 1)))^2) =
      ((n:ℝ)+1)⁻¹ := by
  rw [(averageCLM (n+1)).hasFDerivAt.fderiv]
  simp only [average_basis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

lemma integral_shift_square (b : ℝ) :
    (1/96:ℝ) ≤ ∫ t, (t+b)^2 ∂jVol := by
  change (1/96:ℝ) ≤ ∫ t in J, (t+b)^2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (1:ℝ)/4 ≤ 3/4)]
  have h := intervalIntegral.integral_comp_add_right (a := (1:ℝ)/4) (b := 3/4)
    (fun x : ℝ => x^2) b
  change (∫ t in (1:ℝ)/4..3/4, (t+b)^2) =
    (∫ t in (1:ℝ)/4+b..3/4+b, t^2) at h
  rw [h, integral_pow]
  norm_num
  nlinarith only [sq_nonneg (b+1/2)]

lemma compact_prod_integrable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [OpensMeasurableSpace (A × B)] [T2Space (A × B)]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    [IsFiniteMeasureOnCompacts (μ.prod ν)] {S : Set A} {T : Set B}
    (hS : IsCompact S) (hT : IsCompact T) {g : A × B → ℝ} (hg : Continuous g) :
    Integrable g ((μ.restrict S).prod (ν.restrict T)) := by
  rw [Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (hS.prod hT)

lemma target_square_lower (n : ℕ) (b : ℝ) :
    (1/48:ℝ) ≤ ∫ x, (averageCLM (n+1) x - b)^2 ∂targetVol n := by
  rw [target_integral]
  have hmass : 0 < (tubeVol n).real univ := by rw [tubeVol_real_mass]; positivity
  apply (le_div_iff₀ hmass).mpr
  rw [← (tubeMap_restrict_mp n).integral_comp' (fun x => (averageCLM (n+1) x - b)^2)]
  let g := fun p : ℝ × (Fin n → ℝ) =>
    (p.1 + ((∑ i : Fin n, p.2 i) / ((n:ℝ)+1) - b))^2
  have he (p : ℝ × (Fin n → ℝ)) :
      (averageCLM (n+1) (tubeMap n p) - b)^2 = g p := by
    rw [average_tube]
    unfold g
    ring
  simp_rw [he]
  have hc : Continuous g := by
    unfold g
    exact (continuous_fst.add (((continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_snd).div_const _).sub continuous_const)).pow 2
  have hi : Integrable g (jVol.prod (kVol n)) :=
    compact_prod_integrable isCompact_Icc (box_compact n isCompact_Icc) hc
  rw [integral_prod g hi, integral_integral_swap (f := fun t z => g (t,z)) hi]
  have hlo := integral_mono (integrable_const (1/96:ℝ)) hi.integral_prod_right
    (fun z => integral_shift_square ((∑ i : Fin n, z i) / ((n:ℝ)+1) - b))
  have hm : (kVol n).real univ = (1/4:ℝ)^n := by
    rw [Measure.real, kVol_mass, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp [one_div]
  simp only [integral_const, smul_eq_mul, hm] at hlo
  rw [tubeVol_real_mass, show (1/48:ℝ) * ((1/2) * (1/4)^n) = (1/4)^n * (1/96) by ring]
  exact hlo

lemma kl_ge_square {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (r-s)^2 ≤ phi (r^2) - r^2 * Real.log (s^2) - r^2 + s^2 := by
  have h := mul_nonneg (show 0 ≤ 2*r by positivity) (kl_nonneg hr hs)
  unfold phi
  rw [Real.log_pow, Real.log_pow]
  push_cast
  nlinarith only [h]

lemma target_entropy_lower (n : ℕ) :
    (1/48:ℝ) ≤ entropy (targetVol n) (fun x => (averageCLM (n+1) x)^2) := by
  let f := averageCLM (n+1)
  let m := ∫ x, (f x)^2 ∂targetVol n
  have hf : Continuous f := f.continuous
  have hm : 0 < m := by
    have h := target_square_lower n 0
    simp only [sub_zero] at h
    exact (by norm_num : (0:ℝ) < 1/48).trans_le h
  let r := Real.sqrt m
  have hr : 0 < r := Real.sqrt_pos.2 hm
  have hrsq : r^2 = m := Real.sq_sqrt hm.le
  have hpoint : ∀ᵐ x ∂targetVol n, (f x - r)^2 ≤
      phi ((f x)^2) - (f x)^2 * Real.log m - (f x)^2 + m := by
    filter_upwards [target_ae_tube n] with x hx
    have h := kl_ge_square (average_pos n x (tube_subset n hx)) hr
    rw [hrsq] at h
    exact h
  have h₁ : Integrable (fun x => phi ((f x)^2)) (targetVol n) :=
    target_integrable (continuous_phi.comp (hf.pow 2))
  have h₂ : Integrable (fun x => (f x)^2 * Real.log m) (targetVol n) :=
    target_integrable ((hf.pow 2).mul_const _)
  have h₃ : Integrable (fun x => (f x)^2) (targetVol n) := target_integrable (hf.pow 2)
  have hi := integral_mono_ae (target_integrable ((hf.sub continuous_const).pow 2))
    (((h₁.sub h₂).sub h₃).add (integrable_const m)) hpoint
  erw [integral_add ((h₁.sub h₂).sub h₃) (integrable_const m),
    integral_sub (h₁.sub h₂) h₃, integral_sub h₁ h₂,
    integral_mul_const, integral_const_prob] at hi
  change (∫ x, (f x-r)^2 ∂targetVol n) ≤
    (∫ x, phi ((f x)^2) ∂targetVol n) - m * Real.log m - m + m at hi
  rw [sub_add_cancel] at hi
  exact (target_square_lower n r).trans hi

end Mo449903

open Mo449903 MeasureTheory OMA.S_mo_449903 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449903.main) := by
  intro h
  let n : ℕ := 255
  let f := averageCLM (n+1)
  let L := ((n:ℝ)+1)⁻¹
  let μ := fun k => logConcaveMeasure (openCube (n+1)) (tilt n k)
  have hf : ContDiff ℝ 1 f := f.contDiff
  have hls (k : ℕ) : entropy (μ k) (fun x => (f x)^2) ≤
      4 * ∫ _ : E (n+1), L ∂μ k := by
    have hi := h (n+1) (openCube (n+1)) (by omega)
      (openCube_open (n+1)) (openCube_convex (n+1))
      ((closedCube_compact (n+1)).isBounded.subset (openCube_subset (n+1)))
      (openCube_nonempty (n+1)) (tilt n k) (tilt_convex n k)
      (tilt_continuous n k).continuousOn 4 (by norm_num) (uniform_lsi (n+1)) f hf
    simpa only [f, average_energy, L, μ] using hi
  have hL := tilt_integral_limit n (continuous_const : Continuous (fun _ : E (n+1) => L))
  have hmean := tilt_integral_limit n (hf.continuous.pow 2)
  have hlog := tilt_integral_limit n (continuous_phi.comp (hf.continuous.pow 2))
  have hent : Tendsto (fun k => entropy (μ k) (fun x => (f x)^2)) atTop
      (nhds (entropy (targetVol n) (fun x => (f x)^2))) :=
    hlog.sub ((continuous_phi.tendsto _).comp hmean)
  have hi := le_of_tendsto_of_tendsto hent (hL.const_mul 4) (Eventually.of_forall hls)
  rw [integral_const_prob] at hi
  have hl := (target_entropy_lower n).trans hi
  norm_num [L, n] at hl
