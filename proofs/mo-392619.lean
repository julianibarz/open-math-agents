import OMAStatements.S_mo_392619
/- References:
Ali, Gap between consecutive Dirichlet eigenvalues (2021), https://mathoverflow.net/questions/392619
-/

-- Problem: Gap between consecutive Dirichlet eigenvalues
-- Upstream: formal-conjectures statements/mo-392619.lean:0 (declaration OMA.S_mo_392619.main)

open Set MeasureTheory OMA.S_mo_392619
open scoped ContDiff ENNReal

namespace HornCoordinates

def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

lemma pt_coords (p : Plane) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

def e (i : Fin 2) : Plane := PiLp.single 2 i 1

lemma norm_e (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

lemma pt_decomp (x y : ℝ) : pt x y = x • e 0 + y • e 1 := by
  ext i
  fin_cases i
  · change x = (x • e 0 + y • e 1 : Plane).ofLp 0
    simp [e, PiLp.add_apply, PiLp.smul_apply]
  · change y = (x • e 0 + y • e 1 : Plane).ofLp 1
    simp [e, PiLp.add_apply, PiLp.smul_apply]

lemma pt_norm_sq (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
  simp only [pt_zero, pt_one, Real.norm_eq_abs, sq_abs]

lemma clm_coord_norm_sq (T : Plane →L[ℝ] ℝ) :
    ‖T‖ ^ 2 = T (e 0) ^ 2 + T (e 1) ^ 2 := by
  let a := T (e 0)
  let b := T (e 1)
  have hab : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hpt (x y : ℝ) : T (pt x y) = a * x + b * y := by
    rw [pt_decomp, map_add, map_smul, map_smul]
    change x * a + y * b = _
    ring
  change ‖T‖ ^ 2 = a ^ 2 + b ^ 2
  apply le_antisymm
  · have hbound : ‖T‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
      apply T.opNorm_le_bound (Real.sqrt_nonneg _)
      intro p
      rw [← pt_coords p, hpt]
      have hsq : ‖a * p 0 + b * p 1‖ ^ 2 ≤
          (Real.sqrt (a ^ 2 + b ^ 2) * ‖pt (p 0) (p 1)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hab, pt_norm_sq, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (a * p 1 - b * p 0)]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hsq := pow_le_pow_left₀ (norm_nonneg T) hbound 2
    rwa [Real.sq_sqrt hab] at hsq
  · have h := T.le_opNorm (pt a b)
    rw [hpt, ← pow_two, ← pow_two, Real.norm_of_nonneg hab] at h
    have hs := pow_le_pow_left₀ hab h 2
    rw [mul_pow, pt_norm_sq] at hs
    rcases eq_or_lt_of_le hab with heq | hpos
    · rw [← heq]
      positivity
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hs) hpos

lemma pt_measurePreserving :
    MeasurePreserving (fun z : ℝ × ℝ => pt z.1 z.2)
      ((volume : Measure ℝ).prod volume) (volume : Measure Plane) := by
  let f := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hf : MeasurePreserving f (volume : Measure (Fin 2 → ℝ))
      ((volume : Measure ℝ).prod volume) := by
    rw [volume_pi]
    exact measurePreserving_piFinTwo _
  have hp (z : ℝ × ℝ) : pt z.1 z.2 = WithLp.toLp 2 (f.symm z) := by
    ext i
    fin_cases i <;> rfl
  simp_rw [hp]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (hf.symm f)

end HornCoordinates

open Set Filter OMA.S_mo_392619
open scoped NNReal Topology

namespace HornGeometry

def domain (w : ℝ → ℝ) : Set Plane := {p | |p 1| < w (p 0)}

lemma coord_continuous (i : Fin 2) : Continuous fun p : Plane => p i :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

lemma domain_open {w : ℝ → ℝ} (hw : Continuous w) : IsOpen (domain w) :=
  isOpen_lt (coord_continuous 1).abs (hw.comp (coord_continuous 0))

lemma domain_connected {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    IsConnected (domain w) := by
  let f (z : ℝ × ℝ) : Plane := WithLp.toLp 2 ![z.1, z.2 * w z.1]
  have h0 (z : ℝ × ℝ) : f z 0 = z.1 := rfl
  have h1 (z : ℝ × ℝ) : f z 1 = z.2 * w z.1 := rfl
  have hf : Continuous f := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.mul (hw.comp continuous_fst)
  have heq : f '' ((univ : Set ℝ) ×ˢ Ioo (-1 : ℝ) 1) = domain w := by
    ext p
    constructor
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩
      change |f z 1| < w (f z 0)
      rw [h0, h1, abs_mul, abs_of_pos (hpos z.1)]
      have hz' : |z.2| < 1 := abs_lt.mpr hz
      nlinarith [mul_lt_mul_of_pos_right hz' (hpos z.1)]
    · intro hp
      change |p 1| < w (p 0) at hp
      refine ⟨(p 0, p 1 / w (p 0)), ⟨mem_univ _, ?_⟩, ?_⟩
      · change -(1 : ℝ) < p 1 / w (p 0) ∧ p 1 / w (p 0) < 1
        rw [lt_div_iff₀ (hpos _), div_lt_iff₀ (hpos _), neg_one_mul, one_mul]
        exact abs_lt.mp hp
      · ext i
        fin_cases i
        · rfl
        · exact div_mul_cancel₀ _ (hpos _).ne'
  rw [← heq]
  exact (isConnected_univ.prod (isConnected_Ioo (by norm_num))).image f hf.continuousOn

lemma domain_lipschitz {w : ℝ → ℝ} {L : ℝ≥0} (hw : LipschitzWith L w)
    (hpos : ∀ x, 0 < w x) : HasLipschitzBoundary (domain w) := by
  intro p hp
  have hclosed : IsClosed {q : Plane | |q 1| ≤ w (q 0)} :=
    isClosed_le (coord_continuous 1).abs (hw.continuous.comp (coord_continuous 0))
  have hsubset : domain w ⊆ {q : Plane | |q 1| ≤ w (q 0)} := by
    intro q hq
    exact le_of_lt (show |q 1| < w (q 0) from hq)
  have hle : |p 1| ≤ w (p 0) :=
    closure_minimal hsubset hclosed (frontier_subset_closure hp)
  have hnot : p ∉ domain w := by
    rw [frontier, (domain_open hw.continuous).interior_eq] at hp
    exact hp.2
  have heq : |p 1| = w (p 0) := le_antisymm hle (le_of_not_gt hnot)
  by_cases h : 0 ≤ p 1
  · have hp' : 0 < p 1 := by simpa [abs_of_nonneg h, ← heq] using hpos (p 0)
    have hnhds : ∀ᶠ q : Plane in 𝓝 p, 0 < q 1 :=
      (isOpen_lt continuous_const (coord_continuous 1)).mem_nhds hp'
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine ⟨r, AffineIsometryEquiv.refl ℝ Plane, L, w, hr, hw, ?_⟩
    intro q hq
    change |q 1| < w (q 0) ↔ q 1 < w (q 0)
    rw [abs_of_pos (hball hq)]
  · have hp' : p 1 < 0 := lt_of_not_ge h
    have hnhds : ∀ᶠ q : Plane in 𝓝 p, q 1 < 0 :=
      (isOpen_lt (coord_continuous 1) continuous_const).mem_nhds hp'
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine ⟨r, (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv, L, fun x => w (-x),
      hr, ?_, ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      have hdist : dist (-x) (-y) = dist x y := by
        rw [Real.dist_eq, Real.dist_eq, show -x - -y = -(x-y) by ring, abs_neg]
      simpa only [hdist] using hw.dist_le_mul (-x) (-y)
    · intro q hq
      change |q 1| < w (q 0) ↔ -(q 1) < w (-(-(q 0)))
      rw [neg_neg, abs_of_neg (hball hq)]

end HornGeometry

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace HornLine

lemma integral_sq_le {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hmg : MemLp (fun x => |g x|) (ENNReal.ofReal (2 : ℝ)) μ := by
    apply hg.abs.memLp_of_hasCompactSupport
    exact hc.norm
  have hm1 : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ :=
    memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall fun _ => zero_le_one)
    hmg hm1
  have he : ∫ _ in Ioc a b, (1 : ℝ) = b - a := by
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  simp only [mul_one, Real.rpow_two, one_pow, sq_abs, ← Real.sqrt_eq_rpow] at h
  change (∫ t in Ioc a b, |g t|) ≤
    Real.sqrt (∫ t in Ioc a b, g t ^ 2) * Real.sqrt (∫ _ in Ioc a b, (1 : ℝ)) at h
  rw [he] at h
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have h' := (norm_integral_le_integral_norm (μ := μ) g).trans (by
    simpa only [Real.norm_eq_abs] using h)
  rw [Real.norm_eq_abs] at h'
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr hab), mul_comm] at hsq
  exact hsq

lemma oscillation {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (g x - g y) ^ 2 ≤ (b - a) * ∫ t in a..b, (deriv g t) ^ 2 := by
  have hder := hg.continuous_deriv (by simp)
  have hcomp := hc.deriv
  have hd (x y : ℝ) (hya : a ≤ y) (hyx : y ≤ x) (hxb : x ≤ b) :
      (g x - g y) ^ 2 ≤ (b - a) * ∫ t in a..b, (deriv g t) ^ 2 := by
    have hlen : x - y ≤ b - a := by linarith
    have hfi := (hder.pow 2).intervalIntegrable (μ := volume) a b
    have hmono := intervalIntegral.integral_mono_interval hya hyx hxb
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hfi
    have hpos := intervalIntegral.integral_nonneg (μ := volume) hyx
      (fun t _ => sq_nonneg (deriv g t))
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hg.differentiable (by simp) t) (hder.intervalIntegrable y x)
    have hsq := integral_sq_le hder hcomp hyx
    rw [hftc] at hsq
    exact hsq.trans (mul_le_mul hlen hmono hpos (by linarith))
  rcases le_total y x with h | h
  · exact hd x y hy.1 h hx.2
  · rw [show g x - g y = -(g y - g x) by ring, neg_sq]
    exact hd y x hx.1 h hy.2

noncomputable def mass (g : ℝ → ℝ) : ℝ := ∫ t, g t ^ 2

noncomputable def energy (g : ℝ → ℝ) : ℝ := ∫ t, deriv g t ^ 2

def test (h : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo (-h) h

lemma integral_sq_pos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {g : X → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hn : g ≠ 0) :
    0 < ∫ x, (g x) ^ 2 ∂μ := by
  have hcon : Continuous (fun x => g x ^ 2) := hg.pow 2
  have hcomp : HasCompactSupport (fun x => g x ^ 2) :=
    hc.mono' (fun x hx => subset_tsupport g (by
      intro hzero
      exact hx (by change g x ^ 2 = 0; rw [hzero]; norm_num)))
  have hi := hcon.integrable_of_hasCompactSupport (μ := μ) hcomp
  apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
  intro hzero
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi).1 hzero.symm
  have heq := (Continuous.ae_eq_iff_eq μ hcon continuous_const).1 hz
  apply hn
  funext x
  have hz : g x ^ 2 = 0 := congrFun heq x
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 hz

lemma energy_mass_coarse {h : ℝ} {g : ℝ → ℝ} (hh : 0 < h) (hg : test h g) :
    mass g ≤ (2 * h) ^ 2 * energy g := by
  have hvanish (t : ℝ) (ht : t ∉ Ioc (-h) h) : g t = 0 := by
    by_contra hne
    exact ht ⟨(hg.2.2 (subset_tsupport _ hne)).1, (hg.2.2 (subset_tsupport _ hne)).2.le⟩
  have hleft : g (-h) = 0 := hvanish _ (by simp)
  have hord : -h ≤ h := by linarith
  have hcap (t : ℝ) (ht : t ∈ Icc (-h) h) :
      g t ^ 2 ≤ (h - (-h)) * ∫ z in (-h)..h, (deriv g z) ^ 2 := by
    have ht' := oscillation hg.1 hg.2.1 ht (left_mem_Icc.mpr hord)
    rwa [hleft, sub_zero] at ht'
  have hm := intervalIntegral.integral_mono_on hord (hg.1.continuous.pow 2 |>.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable (μ := volume) _ _) hcap
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hmass : (∫ t in (-h)..h, g t ^ 2) = mass g := by
    rw [intervalIntegral.integral_of_le hord]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [hvanish t ht]
  change (∫ t in (-h)..h, g t ^ 2) ≤ _ at hm
  rw [hmass] at hm
  have he := integral_mono_measure
    (Measure.restrict_le_self (s := Ioc (-h) h))
    (Filter.Eventually.of_forall fun _ => sq_nonneg (deriv g _))
    ((hg.1.continuous_deriv (by simp)).pow 2 |>.integrable_of_hasCompactSupport (μ := volume)
      (hg.2.1.deriv.mono' (fun t ht => subset_tsupport _ (by
        intro hz
        exact ht (by change deriv g t ^ 2 = 0; simp [hz])))))
  rw [intervalIntegral.integral_of_le hord] at hm
  have hh' : (0 : ℝ) ≤ (h - -h) * (h - -h) := by positivity
  calc
    mass g ≤ (h - -h) * ((h - -h) * ∫ t in Ioc (-h) h, deriv g t ^ 2) := hm
    _ = ((h - -h) * (h - -h)) * ∫ t in Ioc (-h) h, deriv g t ^ 2 := by ring
    _ ≤ ((h - -h) * (h - -h)) * energy g := mul_le_mul_of_nonneg_left he hh'
    _ = (2 * h) ^ 2 * energy g := by ring

end HornLine

namespace HornLine

noncomputable def scale (g : ℝ → ℝ) (c : ℝ) : ℝ → ℝ := fun t => g (t * c)

lemma scale_test {g : ℝ → ℝ} {h c : ℝ} (hg : test h g) (hc : 0 < c) :
    test (h / c) (scale g c) := by
  let f := Homeomorph.mulRight₀ c hc.ne'
  refine ⟨hg.1.comp (contDiff_id.mul contDiff_const), hg.2.1.comp_homeomorph f, ?_⟩
  change tsupport (g ∘ f) ⊆ _
  rw [tsupport_comp_eq_preimage]
  intro t ht
  have hz := hg.2.2 ht
  change -h < t * c ∧ t * c < h at hz
  exact ⟨by rw [← neg_div, div_lt_iff₀ hc]; exact hz.1, (lt_div_iff₀ hc).2 hz.2⟩

lemma scale_nonzero {g : ℝ → ℝ} (hg : g ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    scale g c ≠ 0 := by
  intro he
  apply hg
  funext t
  have ht := congrFun he (t / c)
  change g (t / c * c) = 0 at ht
  rwa [div_mul_cancel₀ _ hc] at ht

lemma scale_mass (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    mass (scale g c) = c⁻¹ * mass g := by
  unfold mass scale
  rw [Measure.integral_comp_mul_right (fun t => g t ^ 2), abs_of_pos (inv_pos.mpr hc), smul_eq_mul]

lemma scale_energy {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} (hc : 0 < c) :
    energy (scale g c) = c * energy g := by
  have hd (t : ℝ) : deriv (scale g c) t = deriv g (t * c) * c := by
    have h1 := (hg.differentiable (by simp) (t * c)).hasDerivAt
    have h2 := ((hasDerivAt_id t).mul_const c)
    change deriv (fun x => g (x * c)) t = _
    simpa only [Function.comp_def, id_eq, one_mul] using (h1.comp t h2).deriv
  unfold energy
  simp_rw [hd, mul_pow, mul_comm _ (c ^ 2)]
  rw [integral_const_mul, Measure.integral_comp_mul_right (fun t => deriv g t ^ 2),
    abs_of_pos (inv_pos.mpr hc), smul_eq_mul]
  field_simp

noncomputable def values : Set ℝ :=
  (fun g => energy g / mass g) '' {g | test 1 g ∧ g ≠ 0}

noncomputable def ground : ℝ := sInf values

lemma values_nonempty : values.Nonempty := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  refine ⟨_, b, ⟨⟨b.contDiff, b.hasCompactSupport, ?_⟩, ?_⟩, rfl⟩
  · rw [b.tsupport_eq]
    intro x hx
    have hx' : |x| ≤ (1 / 2 : ℝ) := by simpa [Metric.mem_closedBall, Real.dist_eq, b] using hx
    exact abs_lt.mp (lt_of_le_of_lt hx' (by norm_num))
  · intro h
    have h0 : b (0 : ℝ) = 1 := b.one_of_mem_closedBall (by simp [b])
    rw [congrFun h 0] at h0
    norm_num at h0

lemma values_lower : ∀ t ∈ values, (1 / 4 : ℝ) ≤ t := by
  rintro _ ⟨g, ⟨hg, hn⟩, rfl⟩
  have hm : 0 < mass g := integral_sq_pos hg.1.continuous hg.2.1 hn
  apply (le_div_iff₀ hm).2
  have h := energy_mass_coarse (by norm_num : (0 : ℝ) < 1) hg
  norm_num at h
  linarith

lemma ground_pos : 0 < ground := (by norm_num : (0 : ℝ) < 1 / 4).trans_le
  (le_csInf values_nonempty values_lower)

lemma ground_lower {g : ℝ → ℝ} (hg : test 1 g) :
    ground * mass g ≤ energy g := by
  by_cases h : g = 0
  · simp [h, mass, energy]
  · have hm : 0 < mass g := integral_sq_pos hg.1.continuous hg.2.1 h
    apply (le_div_iff₀ hm).mp
    exact csInf_le ⟨1 / 4, values_lower⟩ ⟨g, ⟨hg, h⟩, rfl⟩

lemma ground_approx {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, test 1 g ∧ g ≠ 0 ∧ energy g ≤ (ground + δ) * mass g := by
  obtain ⟨_, ⟨g, ⟨hg, hn⟩, rfl⟩, h⟩ :=
    exists_lt_of_csInf_lt values_nonempty (lt_add_of_pos_right ground hδ)
  exact ⟨g, hg, hn, (div_le_iff₀ (integral_sq_pos hg.1.continuous hg.2.1 hn)).mp h.le⟩

lemma ground_scaled_lower {g : ℝ → ℝ} {h : ℝ} (hg : test h g) (hh : 0 < h) :
    ground * h⁻¹ ^ 2 * mass g ≤ energy g := by
  have htest : test 1 (scale g h) := by simpa [hh.ne'] using scale_test hg hh
  have hlow := ground_lower htest
  rw [scale_energy hg.1 hh, scale_mass g hh] at hlow
  have hlo := (div_le_iff₀ hh).2 (by simpa only [mul_comm (energy g) h] using hlow :
    ground * (h⁻¹ * mass g) ≤ energy g * h)
  calc
    ground * h⁻¹ ^ 2 * mass g = ground * (h⁻¹ * mass g) / h := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ energy g := hlo

end HornLine

open Set MeasureTheory OMA.S_mo_392619
open scoped ContDiff ENNReal

namespace HornForms

noncomputable def mass (u : Plane → ℝ) : ℝ := ∫ p, u p ^ 2

noncomputable def energy (u : Plane → ℝ) : ℝ := ∫ p, ‖fderiv ℝ u p‖ ^ 2

lemma toLp_norm_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {u : X → E} (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have he : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  have hm : 0 ≤ ∫ p, ‖u p‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [he, ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hm]
  simp only [Real.rpow_two]

variable {Ω : Set Plane} {V : Submodule ℝ (Plane → ℝ)}

noncomputable def massMap (h : ∀ u ∈ V, IsSmoothTest Ω u) : V →ₗ[ℝ] Lp ℝ 2 (volume : Measure Plane) where
  toFun u := ((h u u.2).1.continuous.memLp_of_hasCompactSupport (h u u.2).2.1).toLp u.1
  map_add' u v := by
    exact MemLp.toLp_add _ _
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((h (r • u) (r • u).2).1.continuous.memLp_of_hasCompactSupport
        (h (r • u) (r • u).2).2.1 : MemLp ((r • u : V) : Plane → ℝ) 2 volume),
      MemLp.coeFn_toLp ((h u u.2).1.continuous.memLp_of_hasCompactSupport (h u u.2).2.1 :
        MemLp (u : Plane → ℝ) 2 volume), Lp.coeFn_smul r
          (((h u u.2).1.continuous.memLp_of_hasCompactSupport (h u u.2).2.1 :
            MemLp (u : Plane → ℝ) 2 volume).toLp u.1)] with p h1 h2 h3
    exact h1.trans ((congrArg (r • ·) h2).symm.trans h3.symm)

noncomputable def energyMap (h : ∀ u ∈ V, IsSmoothTest Ω u) :
    V →ₗ[ℝ] Lp (Plane →L[ℝ] ℝ) 2 (volume : Measure Plane) where
  toFun u := ((h u u.2).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
     ((h u u.2).2.1.fderiv ℝ) |>.toLp (fderiv ℝ u.1)
  map_add' u v := by
    let hu : MemLp (fderiv ℝ u.1) 2 volume :=
      ((h u u.2).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((h u u.2).2.1.fderiv ℝ)
    let hv : MemLp (fderiv ℝ v.1) 2 volume :=
      ((h v v.2).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((h v v.2).2.1.fderiv ℝ)
    have heq : fderiv ℝ (u + v : V).1 = fderiv ℝ u.1 + fderiv ℝ v.1 := by
      funext p
      exact fderiv_add ((h u u.2).1.differentiable (by simp) p)
        ((h v v.2).1.differentiable (by simp) p)
    exact (by simpa only [heq] using MemLp.toLp_add hu hv)
  map_smul' r u := by
    have heq : fderiv ℝ (r • u : V).1 = r • fderiv ℝ u.1 := by
      funext p
      exact fderiv_const_smul ((h u u.2).1.differentiable (by simp) p) r
    let hu : MemLp (fderiv ℝ u.1) 2 volume :=
      ((h u u.2).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((h u u.2).2.1.fderiv ℝ)
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
      (((h (r • u) (r • u).2).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
        ((h (r • u) (r • u).2).2.1.fderiv ℝ) : MemLp (fderiv ℝ (r • u : V).1) 2 volume),
      MemLp.coeFn_toLp hu, Lp.coeFn_smul r (hu.toLp _)] with p h1 h2 h3
    exact h1.trans ((congrFun heq p).trans (h3.trans (congrArg (r • ·) h2)).symm)

lemma mass_eq_norm_sq (h : ∀ u ∈ V, IsSmoothTest Ω u) (u : V) :
    mass u = ‖massMap h u‖ ^ 2 := by
  unfold mass massMap
  rw [LinearMap.coe_mk, AddHom.coe_mk, toLp_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]

lemma energy_eq_norm_sq (h : ∀ u ∈ V, IsSmoothTest Ω u) (u : V) :
    energy u = ‖energyMap h u‖ ^ 2 := by
  unfold energy energyMap
  rw [LinearMap.coe_mk, AddHom.coe_mk, toLp_norm_sq]

lemma massMap_injective (h : ∀ u ∈ V, IsSmoothTest Ω u) :
    Function.Injective (massMap h) := by
  intro u v huv
  apply Subtype.ext
  apply (Continuous.ae_eq_iff_eq volume (h u u.2).1.continuous (h v v.2).1.continuous).1
  have hu : (↑↑(massMap h u) : Plane → ℝ) =ᵐ[volume] u.1 :=
    MemLp.coeFn_toLp ((h u u.2).1.continuous.memLp_of_hasCompactSupport (h u u.2).2.1)
  have hv : (↑↑(massMap h v) : Plane → ℝ) =ᵐ[volume] v.1 :=
    MemLp.coeFn_toLp ((h v v.2).1.continuous.memLp_of_hasCompactSupport (h v v.2).2.1)
  rw [huv] at hu
  exact hu.symm.trans hv

lemma finite_quotient_bound (k : ℕ) (hdim : Module.finrank ℝ V = k + 1)
    (h : ∀ u ∈ V, IsSmoothTest Ω u) :
    BddAbove (rayleighQuotient '' {u ∈ (V : Set (Plane → ℝ)) | u ≠ 0}) := by
  let _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let m := massMap h
  let D := energyMap h
  let f := LinearEquiv.ofInjective m (massMap_injective h)
  let _ : FiniteDimensional ℝ m.range := m.finiteDimensional_range
  let T := LinearMap.toContinuousLinearMap (D.comp f.symm.toLinearMap)
  refine ⟨‖T‖ ^ 2, ?_⟩
  rintro _ ⟨u, ⟨hu, hn⟩, rfl⟩
  let v : V := ⟨u, hu⟩
  have hmv : m v ≠ 0 := by
    intro hv
    have hv0 : m v = m 0 := hv.trans m.map_zero.symm
    exact hn (congrArg Subtype.val (massMap_injective h hv0))
  have hnorm : ‖D v‖ ≤ ‖T‖ * ‖m v‖ := by
    have hT : T (f v) = D v := by
      change D (f.symm (f v)) = D v
      rw [LinearEquiv.symm_apply_apply]
    have hv := T.le_opNorm (f v)
    rw [hT] at hv
    exact hv
  change energy v / mass v ≤ _
  rw [energy_eq_norm_sq h, mass_eq_norm_sq h]
  change ‖D v‖ ^ 2 / ‖m v‖ ^ 2 ≤ _
  apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hmv))).2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm _

end HornForms

open Set MeasureTheory

namespace HornCell

noncomputable abbrev area : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

def rectangle (a b c d : ℝ) : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioc c d

lemma area_restrict_le (a b c d : ℝ) :
    ((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) ≤ area :=
  Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self

lemma integral_one (a b : ℝ) (hab : a ≤ b) :
    (∫ _ in Ioc a b, (1 : ℝ)) = b - a := by
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul, mul_one]

lemma cell_poincare {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (u X Y : ℝ × ℝ → ℝ)
    (hu : Integrable u area) (hu2 : Integrable (fun z => u z ^ 2) area)
    (hX : Integrable X area) (hY : Integrable Y area)
    (hmean : ∫ z in rectangle a b c d, u z ∂area = 0)
    (hoscX : ∀ p ∈ rectangle a b c d, ∀ q ∈ rectangle a b c d,
      (u p - u (q.1, p.2)) ^ 2 ≤ (b - a) * ∫ x in Ioc a b, X (x, p.2))
    (hoscY : ∀ p ∈ rectangle a b c d, ∀ q ∈ rectangle a b c d,
      (u (q.1, p.2) - u q) ^ 2 ≤ (d - c) * ∫ y in Ioc c d, Y (q.1, y)) :
    (∫ z in rectangle a b c d, u z ^ 2 ∂area) ≤
      2 * (b - a) ^ 2 * (∫ z in rectangle a b c d, X z ∂area) +
      2 * (d - c) ^ 2 * (∫ z in rectangle a b c d, Y z ∂area) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := (volume : Measure ℝ).restrict (Ioc c d)
  let ρ := μ.prod ν
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  let A := b - a
  let B := d - c
  have hA : 0 < A := sub_pos.mpr hab
  have hB : 0 < B := sub_pos.mpr hcd
  have hAB : 0 < A * B := mul_pos hA hB
  have hρ : ρ = area.restrict (rectangle a b c d) := Measure.prod_restrict _ _
  have hμ : (∫ _ : ℝ, (1 : ℝ) ∂μ) = A := integral_one a b hab.le
  have hν : (∫ _ : ℝ, (1 : ℝ) ∂ν) = B := integral_one c d hcd.le
  have hρone : (∫ _ : ℝ × ℝ, (1 : ℝ) ∂ρ) = A * B := by
    simpa only [one_mul, hμ, hν] using
      (integral_prod_mul (μ := μ) (ν := ν) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)))
  have hρle : ρ ≤ area := area_restrict_le a b c d
  have hu' := hu.mono_measure hρle
  have hu2' := hu2.mono_measure hρle
  have hX' := hX.mono_measure hρle
  have hY' := hY.mono_measure hρle
  have hm : ∫ z, u z ∂ρ = 0 := by rw [hρ]; exact hmean
  let sx := fun y => ∫ x, X (x, y) ∂μ
  let sy := fun x => ∫ y, Y (x, y) ∂ν
  let EX := ∫ z, X z ∂ρ
  let EY := ∫ z, Y z ∂ρ
  have hsx : Integrable sx ν := hX'.integral_prod_right
  have hsy : Integrable sy μ := hY'.integral_prod_left
  have hiX : (∫ z : ℝ × ℝ, sx z.2 ∂ρ) = A * EX := by
    have h := integral_prod_mul (μ := μ) (ν := ν) (fun _ => (1 : ℝ)) sx
    have he : (∫ y, sx y ∂ν) = EX := (integral_prod_symm X hX').symm
    simpa only [one_mul, hμ, he] using h
  have hiY : (∫ z : ℝ × ℝ, sy z.1 ∂ρ) = EY * B := by
    have h := integral_prod_mul (μ := μ) (ν := ν) sy (fun _ => (1 : ℝ))
    have he : (∫ x, sy x ∂μ) = EY := (integral_prod Y hY').symm
    simpa only [mul_one, hν, he] using h
  have hmem : ∀ᵐ z ∂ρ, z ∈ rectangle a b c d := by
    rw [hρ]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hpoint (p : ℝ × ℝ) (hp : p ∈ rectangle a b c d) :
      A * B * u p ^ 2 ≤ (2 * (A * B) * A) * sx p.2 + (2 * B ^ 2) * EY := by
    have hdif : (fun q => (u p - u q) ^ 2) =
        fun q => (u p ^ 2 * 1 - (2 * u p) * u q) + u q ^ 2 := by
      funext q
      ring
    have hi : Integrable (fun q => (u p - u q) ^ 2) ρ := by
      rw [hdif]
      exact (((integrable_const (1 : ℝ)).const_mul (u p ^ 2)).sub
        (hu'.const_mul (2 * u p))).add hu2'
    have hk : (∫ q, (u p - u q) ^ 2 ∂ρ) =
        A * B * u p ^ 2 + ∫ q, u q ^ 2 ∂ρ := by
      rw [hdif, integral_add, integral_sub, integral_const_mul, integral_const_mul, hm, hρone]
      · ring
      · exact (integrable_const (1 : ℝ)).const_mul _
      · exact hu'.const_mul _
      · exact ((integrable_const (1 : ℝ)).const_mul _).sub (hu'.const_mul _)
      · exact hu2'
    have hi' : Integrable (fun q : ℝ × ℝ => (2 * A * sx p.2) * 1 + (2 * B) * sy q.1) ρ :=
      ((integrable_const _).const_mul _).add ((hsy.comp_fst ν).const_mul _)
    have hh : ∀ᵐ q ∂ρ, (u p - u q) ^ 2 ≤ (2 * A * sx p.2) * 1 + (2 * B) * sy q.1 := by
      filter_upwards [hmem] with q hq
      have h1 := hoscX p hp q hq
      have h2 := hoscY p hp q hq
      change (u p - u (q.1, p.2)) ^ 2 ≤ A * sx p.2 at h1
      change (u (q.1, p.2) - u q) ^ 2 ≤ B * sy q.1 at h2
      nlinarith [sq_nonneg (u p - 2 * u (q.1, p.2) + u q)]
    have hf := integral_mono_ae hi hi' hh
    rw [hk, integral_add ((integrable_const _).const_mul _) ((hsy.comp_fst ν).const_mul _),
      integral_const_mul, integral_const_mul, hρone, hiY] at hf
    have hpos : 0 ≤ ∫ q, u q ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
    calc
      A * B * u p ^ 2 ≤ A * B * u p ^ 2 + ∫ q, u q ^ 2 ∂ρ := by linarith
      _ ≤ (2 * A * sx p.2) * (A * B) + (2 * B) * (EY * B) := hf
      _ = _ := by ring
  have hF : ∀ᵐ z : ℝ × ℝ ∂ρ,
      A * B * u z ^ 2 ≤ (2 * (A * B) * A) * sx z.2 + ((2 * B ^ 2) * EY) * 1 := by
    filter_upwards [hmem] with z hz
    simpa only [mul_one] using hpoint z hz
  have H := integral_mono_ae (hu2'.const_mul (A * B))
    (((hsx.comp_snd μ).const_mul (2 * (A * B) * A)).add
      ((integrable_const (1 : ℝ)).const_mul ((2 * B ^ 2) * EY))) hF
  change (∫ z, A * B * u z ^ 2 ∂ρ) ≤
    (∫ z : ℝ × ℝ, (2 * (A * B) * A) * sx z.2 + ((2 * B ^ 2) * EY) * 1 ∂ρ) at H
  rw [integral_const_mul, integral_add ((hsx.comp_snd μ).const_mul _)
    ((integrable_const (1 : ℝ)).const_mul _), integral_const_mul, integral_const_mul, hiX, hρone] at H
  have hres : A * B * (∫ z, u z ^ 2 ∂ρ) ≤
      A * B * (2 * A ^ 2 * EX + 2 * B ^ 2 * EY) := by
    convert H using 1
    ring
  have f := le_of_mul_le_mul_left hres hAB
  simpa only [EX, EY, hρ, A, B] using f

end HornCell

open Set MeasureTheory
open scoped BigOperators

namespace HornMesh

noncomputable def edge (a b : ℝ) (N j : ℕ) : ℝ := a + ((b - a) / N) * j

lemma edge_zero (a b : ℝ) (N : ℕ) : edge a b N 0 = a := by simp [edge]

lemma edge_end (a b : ℝ) {N : ℕ} (hN : 0 < N) : edge a b N N = b := by
  rw [edge, div_mul_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
  ring

lemma edge_step (a b : ℝ) (N j : ℕ) :
    edge a b N (j + 1) - edge a b N j = (b - a) / N := by
  simp only [edge, Nat.cast_add, Nat.cast_one]
  ring

lemma edge_strict {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    StrictMono (edge a b N) := by
  intro i j hij
  unfold edge
  apply add_lt_add_right
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) (div_pos (sub_pos.mpr hab) (by positivity))

noncomputable def segment (a b : ℝ) {N : ℕ} (j : Fin N) : Set ℝ :=
  Ioc (edge a b N j) (edge a b N (j + 1))

lemma segment_mem {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) {x : ℝ} :
    x ∈ Ioc a b ↔ ∃ j : Fin N, x ∈ segment a b j := by
  classical
  constructor
  · intro hx
    have hNpos : x ≤ edge a b N N := by rw [edge_end a b hN]; exact hx.2
    have hEx : ∃ j, x ≤ edge a b N j := ⟨N, hNpos⟩
    have hi := Nat.find_spec hEx
    have hN' := Nat.find_min' hEx hNpos
    have hne : Nat.find hEx ≠ 0 := by
      intro hh
      rw [hh, edge_zero] at hi
      exact (not_le_of_gt hx.1) hi
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hjN : j < N := by omega
    refine ⟨⟨j, hjN⟩, ?_, ?_⟩
    · exact lt_of_not_ge (Nat.find_min hEx (by omega : j < Nat.find hEx))
    · simpa only [hj, Nat.succ_eq_add_one] using hi
  · rintro ⟨i, hi⟩
    have hmono := (edge_strict hab hN).monotone
    have h1 := hmono (Nat.zero_le i.val)
    have h2 := hmono i.isLt
    rw [edge_zero] at h1
    rw [edge_end _ _ hN] at h2
    exact ⟨h1.trans_lt hi.1, hi.2.trans h2⟩

lemma segments_disjoint {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    Pairwise (fun i j : Fin N => Disjoint (segment a b i) (segment a b j)) := by
  intro i j hne
  obtain h | h := lt_or_gt_of_ne hne
  · have hh := (edge_strict hab hN).monotone (Nat.succ_le_of_lt h)
    exact Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (hh.trans (le_max_right _ _)))
  · have hh := (edge_strict hab hN).monotone (Nat.succ_le_of_lt h)
    exact Ioc_disjoint_Ioc.mpr ((min_le_right _ _).trans (hh.trans (le_max_left _ _)))

noncomputable def cell (a b c d : ℝ) {N : ℕ} (i : Fin N × Fin N) : Set (ℝ × ℝ) :=
  segment a b i.1 ×ˢ segment c d i.2

lemma cells_union {a b c d : ℝ} {N : ℕ} (hab : a < b) (hcd : c < d) (hN : 0 < N) :
    ⋃ i : Fin N × Fin N, cell a b c d i = Ioc a b ×ˢ Ioc c d := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact ⟨(segment_mem hab hN).2 ⟨i.1, hi.1⟩, (segment_mem hcd hN).2 ⟨i.2, hi.2⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := (segment_mem hab hN).1 hx
    obtain ⟨j, hj⟩ := (segment_mem hcd hN).1 hy
    exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩

lemma cells_disjoint {a b c d : ℝ} {N : ℕ} (hab : a < b) (hcd : c < d) (hN : 0 < N) :
    Pairwise (fun i j : Fin N × Fin N => Disjoint (cell a b c d i) (cell a b c d j)) := by
  intro i j hne
  apply disjoint_left.2
  intro z hi hj
  by_cases h : i.1 = j.1
  · have h' : i.2 ≠ j.2 := fun h2 => hne (Prod.ext h h2)
    exact disjoint_left.mp (segments_disjoint hcd hN h') hi.2 hj.2
  · exact disjoint_left.mp (segments_disjoint hab hN h) hi.1 hj.1

lemma integral_cells {a b c d : ℝ} {N : ℕ} (hab : a < b) (hcd : c < d) (hN : 0 < N)
    {f : ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ)} (hf : Integrable f μ) :
    (∫ z in Ioc a b ×ˢ Ioc c d, f z ∂μ) =
      ∑ i : Fin N × Fin N, ∫ z in cell a b c d i, f z ∂μ := by
  classical
  rw [← cells_union hab hcd hN]
  simpa using
    (integral_biUnion_finset (μ := μ) (f := f) (Finset.univ : Finset (Fin N × Fin N))
      (s := cell a b c d) (fun i _ => measurableSet_Ioc.prod measurableSet_Ioc)
      (fun i _ j _ hne => cells_disjoint hab hcd hN hne) (fun _ _ => hf.integrableOn))

end HornMesh

open Set Filter OMA.S_mo_392619
namespace HornCounting

lemma counting_bounds {u : ℕ → ℝ} {a B : ℝ} (ha : 0 < a)
    (h0 : ∀ k, 0 ≤ u k)
    (h : ∀ n : ℕ, ∃ m : ℕ,
      (∀ k ≥ m, a * (n + 1) ≤ u k) ∧ (∀ k ≤ m, u k ≤ a * (n + 1) + B)) :
    Tendsto u atTop atTop ∧ ∀ k, u (k + 1) - u k ≤ a + B := by
  constructor
  · rw [tendsto_atTop_atTop]
    intro b
    let n := ⌈b / a⌉₊
    obtain ⟨m, hlo, _⟩ := h n
    refine ⟨m, fun k hk => ?_⟩
    have hn : b ≤ a * n := by
      have hz := (div_le_iff₀ ha).mp (Nat.le_ceil (b / a))
      rwa [mul_comm] at hz
    have hf := hlo k hk
    rw [mul_add, mul_one] at hf
    linarith
  · intro k
    let n := ⌊u k / a⌋₊
    have hx : 0 ≤ u k / a := div_nonneg (h0 k) ha.le
    have hle : a * (n : ℝ) ≤ u k := by
      have hz := (le_div_iff₀ ha).mp (Nat.floor_le hx)
      rwa [mul_comm] at hz
    have hlt : u k < a * ((n : ℝ) + 1) := by
      have hz := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (u k / a))
      rwa [mul_comm] at hz
    obtain ⟨m, hlo, hhi⟩ := h n
    have hm : k + 1 ≤ m := by
      by_contra! hn
      exact (not_lt_of_ge (hlo k (by omega))) hlt
    have hf := hhi (k + 1) hm
    rw [mul_add, mul_one] at hf
    linarith

lemma variational_nonnegative (Ω : Set Plane) (k : ℕ) :
    0 ≤ dirichletEigenvalue Ω k := by
  apply Real.sInf_nonneg
  rintro _ ⟨V, _, _, rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨u, _, rfl⟩
  exact div_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)

lemma variational_upper {Ω : Set Plane} {k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (V : Submodule ℝ (Plane → ℝ)) (hdim : Module.finrank ℝ V = k + 1)
    (hsmooth : ∀ u ∈ V, IsSmoothTest Ω u)
    (htrial : ∀ u ∈ V, u ≠ 0 → rayleighQuotient u ≤ T) :
    dirichletEigenvalue Ω k ≤ T := by
  refine le_trans (csInf_le (a := sSup (rayleighQuotient '' {u ∈ (V : Set (Plane → ℝ)) | u ≠ 0}))
    ?_ ⟨V, hdim, hsmooth, rfl⟩) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨W, _, _, rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨u, _, rfl⟩
    exact div_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  · apply Real.sSup_le _ hT
    rintro _ ⟨u, ⟨hu, hn⟩, rfl⟩
    exact htrial u hu hn

lemma variational_lower {Ω : Set Plane} {k : ℕ} {T : ℝ}
    (hE : ∃ V : Submodule ℝ (Plane → ℝ), Module.finrank ℝ V = k + 1 ∧
      ∀ u ∈ V, IsSmoothTest Ω u)
    (htrial : ∀ (V : Submodule ℝ (Plane → ℝ)), Module.finrank ℝ V = k + 1 →
      (∀ u ∈ V, IsSmoothTest Ω u) →
      BddAbove (rayleighQuotient '' {u ∈ (V : Set (Plane → ℝ)) | u ≠ 0}) ∧
        ∃ u ∈ V, u ≠ 0 ∧ T ≤ rayleighQuotient u) :
    T ≤ dirichletEigenvalue Ω k := by
  obtain ⟨W, hdim, hsmooth⟩ := hE
  unfold dirichletEigenvalue
  apply le_csInf
  · exact ⟨_, W, hdim, hsmooth, rfl⟩
  · rintro _ ⟨V, hV, hsm, rfl⟩
    obtain ⟨hb, u, hu, hn, hlow⟩ := htrial V hV hsm
    exact hlow.trans (le_csSup hb ⟨u, ⟨hu, hn⟩, rfl⟩)

end HornCounting

open Set
open scoped NNReal

namespace StaircaseWidth

noncomputable def height (n : ℕ) : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹

lemma sqrt_pos (n : ℕ) : 0 < Real.sqrt ((n : ℝ) + 1) :=
  Real.sqrt_pos.2 (by positivity)

lemma height_pos (n : ℕ) : 0 < height n := inv_pos.mpr (sqrt_pos n)

lemma height_antitone : Antitone height := by
  intro m n hmn
  exact (inv_le_inv₀ (sqrt_pos n) (sqrt_pos m)).2
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hmn))

lemma height_le_one (n : ℕ) : height n ≤ 1 := by
  simpa [height] using height_antitone (Nat.zero_le n)

lemma height_value (n : ℕ) : (height n)⁻¹ ^ 2 = (n : ℝ) + 1 := by
  simp only [height, inv_inv]
  exact Real.sq_sqrt (by positivity)

noncomputable def step (L : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max (height n) (min 1 (L n - |x|))

lemma height_le_step (L : ℕ → ℝ) (n : ℕ) (x : ℝ) : height n ≤ step L n x :=
  le_max_left _ _

lemma step_le_one (L : ℕ → ℝ) (n : ℕ) (x : ℝ) : step L n x ≤ 1 :=
  max_le (height_le_one n) (min_le_left _ _)

lemma step_of_far {L : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : L n ≤ |x|) :
    step L n x = height n := by
  unfold step
  exact max_eq_left ((min_le_right _ _).trans ((sub_nonpos.mpr hx).trans (height_pos n).le))

lemma step_of_close {L : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : |x| + 1 ≤ L n) :
    step L n x = 1 := by
  rw [step, min_eq_left (by linarith), max_eq_right (height_le_one n)]

lemma step_lipschitz (L : ℕ → ℝ) (n : ℕ) : LipschitzWith 1 (step L n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (LipschitzWith.const (α := ℝ) (height n)).max
    ((LipschitzWith.const (α := ℝ) (1 : ℝ)).min
      ((LipschitzWith.const (α := ℝ) (L n)).sub (LipschitzWith.dist_right (0 : ℝ))))
  simpa [step, Real.dist_eq, abs_sub_comm (0 : ℝ)] using h.dist_le_mul x y

noncomputable def width (L : ℕ → ℝ) (x : ℝ) : ℝ := sInf (range fun n => step L n x)

lemma width_le_step (L : ℕ → ℝ) (n : ℕ) (x : ℝ) : width L x ≤ step L n x :=
  csInf_le ⟨0, by
    rintro _ ⟨j, rfl⟩
    exact (height_pos j).le.trans (height_le_step L j x)⟩ (mem_range_self _)

lemma le_width {L : ℕ → ℝ} {x C : ℝ} (h : ∀ n : ℕ, C ≤ step L n x) :
    C ≤ width L x :=
  le_csInf (range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact h j)

lemma width_le_one (L : ℕ → ℝ) (x : ℝ) : width L x ≤ 1 :=
  (width_le_step L 0 x).trans (step_le_one L 0 x)

lemma width_le_height {L : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : L n ≤ |x|) :
    width L x ≤ height n :=
  (width_le_step L n x).trans_eq (step_of_far hx)

lemma width_lipschitz (L : ℕ → ℝ) : LipschitzWith 1 (width L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have auxiliary (a b : ℝ) : width L a - |a - b| ≤ width L b := by
    apply le_width
    intro n
    have h := (step_lipschitz L n).dist_le_mul a b
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    linarith [(abs_sub_le_iff.mp h).1, width_le_step L n a]
  constructor
  · linarith [auxiliary x y]
  · rw [abs_sub_comm]
    linarith [auxiliary y x]

lemma width_pos {L : ℕ → ℝ} (hmono : Monotone L) (hL : ∀ x : ℝ, ∃ n, x ≤ L n) (x : ℝ) :
    0 < width L x := by
  obtain ⟨k, hk⟩ := hL (|x| + 1)
  apply (height_pos k).trans_le
  apply le_width
  intro n
  rcases le_total n k with h | h
  · exact (height_antitone h).trans (height_le_step L n x)
  · rw [step_of_close (hk.trans (hmono h))]
    exact height_le_one k

lemma width_plateau {L : ℕ → ℝ} (hmono : Monotone L) {n : ℕ} {x : ℝ}
    (hl : L n ≤ |x|) (hr : |x| + 1 ≤ L (n + 1)) :
    width L x = height n := by
  apply le_antisymm (width_le_height hl)
  apply le_width
  intro m
  by_cases hm : m ≤ n
  · exact (height_antitone hm).trans (height_le_step L m x)
  · rw [step_of_close (hr.trans (hmono (by omega)))]
    exact height_le_one n

end StaircaseWidth

open Set MeasureTheory OMA.S_mo_392619
open scoped ContDiff

namespace HornSlice

open HornCoordinates

noncomputable abbrev area : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

lemma pt_contDiff : ContDiff ℝ ∞ (fun z : ℝ × ℝ => pt z.1 z.2) := by
  simp_rw [pt_decomp]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

lemma pt_embedding : MeasurableEmbedding (fun z : ℝ × ℝ => pt z.1 z.2) := by
  apply pt_contDiff.continuous.measurableEmbedding
  intro p q h
  exact Prod.ext (congrArg (fun r : Plane => r 0) h) (congrArg (fun r : Plane => r 1) h)

lemma pt_integral (f : Plane → ℝ) : (∫ z : ℝ × ℝ, f (pt z.1 z.2) ∂area) = ∫ p, f p :=
  pt_measurePreserving.integral_comp pt_embedding f

lemma horizontal_smooth {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (y : ℝ) :
    ContDiff ℝ ∞ fun x => u (pt x y) :=
  hu.comp (pt_contDiff.comp (contDiff_id.prodMk contDiff_const))

lemma vertical_smooth {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (x : ℝ) :
    ContDiff ℝ ∞ fun y => u (pt x y) :=
  hu.comp (pt_contDiff.comp (contDiff_const.prodMk contDiff_id))

lemma horizontal_compact {u : Plane → ℝ} (hu : HasCompactSupport u) (y : ℝ) :
    HasCompactSupport fun x => u (pt x y) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hu.image (HornGeometry.coord_continuous 0))
  intro x hx
  exact ⟨pt x y, subset_tsupport u hx, rfl⟩

lemma vertical_compact {u : Plane → ℝ} (hu : HasCompactSupport u) (x : ℝ) :
    HasCompactSupport fun y => u (pt x y) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hu.image (HornGeometry.coord_continuous 1))
  intro y hy
  exact ⟨pt x y, subset_tsupport u hy, rfl⟩

noncomputable def derivCoord (i : Fin 2) (u : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ u p (e i)

lemma horizontal_deriv {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    deriv (fun t => u (pt t y)) x = derivCoord 0 u (pt x y) := by
  have h : HasDerivAt (fun t => pt t y) (e 0) x := by
    simpa only [pt_decomp, id_eq, one_smul] using
      (((hasDerivAt_id x).smul_const (e 0)).add_const (y • e 1))
  exact ((hu.differentiable (by simp) (pt x y)).hasFDerivAt.comp_hasDerivAt x h).deriv

lemma vertical_deriv {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    deriv (fun t => u (pt x t)) y = derivCoord 1 u (pt x y) := by
  have h : HasDerivAt (fun t => pt x t) (e 1) y := by
    simpa only [pt_decomp, id_eq, one_smul] using
      (((hasDerivAt_id y).smul_const (e 1)).const_add (x • e 0))
  exact ((hu.differentiable (by simp) (pt x y)).hasFDerivAt.comp_hasDerivAt y h).deriv

lemma pow_compact {X : Type*} [TopologicalSpace X] {u : X → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x => u x ^ 2) := by
  apply hu.mono'
  intro x hx
  apply subset_tsupport
  intro hn
  exact hx (by change u x ^ 2 = 0; simp [hn])

lemma derivCoord_continuous (i : Fin 2) {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (derivCoord i u) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

lemma derivCoord_compact (i : Fin 2) {u : Plane → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (derivCoord i u) := by
  apply (hu.fderiv ℝ).mono'
  intro x hx
  apply subset_tsupport
  intro hx0
  exact hx (by simp [derivCoord, hx0])

lemma integrable_comp_pt {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun z : ℝ × ℝ => f (pt z.1 z.2)) area :=
  (pt_measurePreserving.integrable_comp hf.aestronglyMeasurable).2
    (hf.integrable_of_hasCompactSupport hc)

lemma vertical_test {w : ℝ → ℝ} {u : Plane → ℝ} (hu : IsSmoothTest (HornGeometry.domain w) u)
    {x h : ℝ} (hw : w x ≤ h) : HornLine.test h (fun t => u (pt x t)) := by
  have hcont := (pt_contDiff.comp (contDiff_const.prodMk contDiff_id) :
    ContDiff ℝ ∞ (fun t : ℝ => pt x t)).continuous
  refine ⟨vertical_smooth hu.1 x, vertical_compact hu.2.1 x, ?_⟩
  intro t ht
  have ht' : pt x t ∈ tsupport u :=
    tsupport_comp_subset_preimage u hcont ht
  have hdom := hu.2.2 ht'
  change |t| < w x at hdom
  exact abs_lt.mp (hdom.trans_le hw)

end HornSlice

open Set MeasureTheory OMA.S_mo_392619
open scoped ContDiff BigOperators

namespace HornLower

open HornCoordinates HornSlice HornMesh

noncomputable def onProduct (u : Plane → ℝ) : ℝ × ℝ → ℝ := fun z => u (pt z.1 z.2)

noncomputable def partialSq (i : Fin 2) (u : Plane → ℝ) (z : ℝ × ℝ) : ℝ :=
  derivCoord i u (pt z.1 z.2) ^ 2

lemma int_onProduct {Ω : Set Plane} {u : Plane → ℝ} (hu : IsSmoothTest Ω u) :
    Integrable (onProduct u) area :=
  integrable_comp_pt hu.1.continuous hu.2.1

lemma int_onProduct_sq {Ω : Set Plane} {u : Plane → ℝ} (hu : IsSmoothTest Ω u) :
    Integrable (fun z => onProduct u z ^ 2) area :=
  integrable_comp_pt (hu.1.continuous.pow 2) (pow_compact hu.2.1)

lemma int_partialSq {Ω : Set Plane} {u : Plane → ℝ} (hu : IsSmoothTest Ω u) (i : Fin 2) :
    Integrable (partialSq i u) area :=
  integrable_comp_pt ((derivCoord_continuous i hu.1).pow 2) (pow_compact (derivCoord_compact i hu.2.1))

lemma energy_product {Ω : Set Plane} {u : Plane → ℝ} (_hu : IsSmoothTest Ω u) :
    HornForms.energy u = (∫ z, partialSq 0 u z + partialSq 1 u z ∂area) := by
  unfold HornForms.energy
  rw [← pt_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => clm_coord_norm_sq _

lemma mesh_poincare {Ω : Set Plane} {u : Plane → ℝ} (hu : IsSmoothTest Ω u)
    {a b c d T : ℝ} (hab : a < b) (hcd : c < d) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (hx : T * (2 * ((b - a) / N) ^ 2) ≤ 1) (hy : T * (2 * ((d - c) / N) ^ 2) ≤ 1)
    (hmean : ∀ i : Fin N × Fin N, ∫ z in cell a b c d i, onProduct u z ∂area = 0) :
    T * (∫ z in Ioc a b ×ˢ Ioc c d, onProduct u z ^ 2 ∂area) ≤
      ∫ z in Ioc a b ×ˢ Ioc c d, partialSq 0 u z + partialSq 1 u z ∂area := by
  have hsum : Integrable (fun z => partialSq 0 u z + partialSq 1 u z) area :=
    (int_partialSq hu 0).add (int_partialSq hu 1)
  rw [integral_cells hab hcd hN (int_onProduct_sq hu),
    integral_cells hab hcd hN hsum,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  let a' := edge a b N i.1
  let b' := edge a b N (i.1 + 1)
  let c' := edge c d N i.2
  let d' := edge c d N (i.2 + 1)
  have hab' : a' < b' := edge_strict hab hN (Nat.lt_succ_self _)
  have hcd' : c' < d' := edge_strict hcd hN (Nat.lt_succ_self _)
  have hxosc (p : ℝ × ℝ) (hp : p ∈ HornCell.rectangle a' b' c' d')
      (q : ℝ × ℝ) (hq : q ∈ HornCell.rectangle a' b' c' d') :
      (onProduct u p - onProduct u (q.1, p.2)) ^ 2 ≤
        (b' - a') * ∫ x in Ioc a' b', partialSq 0 u (x, p.2) := by
    have H := HornLine.oscillation (horizontal_smooth hu.1 p.2) (horizontal_compact hu.2.1 p.2)
      (Ioc_subset_Icc_self hp.1) (Ioc_subset_Icc_self hq.1)
    simpa only [intervalIntegral.integral_of_le hab'.le, horizontal_deriv hu.1,
      onProduct, partialSq] using H
  have hyosc (p : ℝ × ℝ) (hp : p ∈ HornCell.rectangle a' b' c' d')
      (q : ℝ × ℝ) (hq : q ∈ HornCell.rectangle a' b' c' d') :
      (onProduct u (q.1, p.2) - onProduct u q) ^ 2 ≤
        (d' - c') * ∫ y in Ioc c' d', partialSq 1 u (q.1, y) := by
    have H := HornLine.oscillation (vertical_smooth hu.1 q.1) (vertical_compact hu.2.1 q.1)
      (Ioc_subset_Icc_self hp.2) (Ioc_subset_Icc_self hq.2)
    simpa only [intervalIntegral.integral_of_le hcd'.le, vertical_deriv hu.1,
      onProduct, partialSq] using H
  have h := HornCell.cell_poincare hab' hcd' (onProduct u) (partialSq 0 u) (partialSq 1 u)
    (int_onProduct hu) (int_onProduct_sq hu) (int_partialSq hu 0) (int_partialSq hu 1)
    (hmean i) hxosc hyosc
  have hs1 : b' - a' = (b - a) / N := edge_step .. 
  have hs2 : d' - c' = (d - c) / N := edge_step ..
  rw [hs1, hs2] at h
  have ht := mul_le_mul_of_nonneg_left h hT.le
  change T * (∫ z in cell a b c d i, onProduct u z ^ 2 ∂area) ≤ _ at ht
  refine ht.trans ?_
  rw [integral_add (int_partialSq hu 0).integrableOn (int_partialSq hu 1).integrableOn, mul_add]
  apply add_le_add
  · rw [← mul_assoc]
    exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hx
  · rw [← mul_assoc]
    exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hy

lemma mesh_rank {Ω : Set Plane} {a b c d : ℝ} {N k : ℕ}
    (V : Submodule ℝ (Plane → ℝ)) (hV : Module.finrank ℝ V = k + 1)
    (hv : ∀ u ∈ V, IsSmoothTest Ω u) (hk : N * N ≤ k) :
    ∃ u ∈ V, u ≠ 0 ∧ ∀ i : Fin N × Fin N, ∫ z in cell a b c d i, onProduct u z ∂area = 0 := by
  let S : V →ₗ[ℝ] ((Fin N × Fin N) → ℝ) := {
    toFun u i := ∫ z in cell a b c d i, onProduct (u : Plane → ℝ) z ∂area
    map_add' u v := by
      funext i
      exact integral_add (int_onProduct (hv u u.2)).integrableOn
        (int_onProduct (hv v v.2)).integrableOn
    map_smul' c u := by
      funext i
      exact integral_const_mul c (onProduct (u : Plane → ℝ)) }
  have hni : ¬ Function.Injective S := by
    intro hinj
    have hh := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hV, Module.finrank_fintype_fun_eq_card] at hh
    simp only [Fintype.card_prod, Fintype.card_fin] at hh
    omega
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨x, y, hxy, hne⟩ := hni
  let u := x - y
  have hmem : S u = 0 := by simp [u, hxy]
  have hne : u ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨u, u.2, fun h => hne (Subtype.ext h), ?_⟩
  intro i
  exact congrFun hmem i

lemma mesh_size (R T : ℝ) (hR : 0 < R) (hT : 0 < T) :
    ∃ N : ℕ, 0 < N ∧ T * (2 * (((R - (-R)) / N) ^ 2)) ≤ 1 ∧
      T * (2 * (((1 - (-1 : ℝ)) / N) ^ 2)) ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R - (-R)) (1 - (-1 : ℝ)) * (T + 2))
  have hN' : (0 : ℝ) < N := lt_trans (mul_pos (lt_of_lt_of_le (by norm_num)
    (le_max_right (R - (-R)) (1 - (-1 : ℝ)))) (by positivity)) hN
  have bound (l : ℝ) (hl : 0 ≤ l) (hm : l ≤ max (R - (-R)) (1 - (-1 : ℝ))) :
      T * (2 * (l / N) ^ 2) ≤ 1 := by
    have h1 : l / N ≤ (T + 2)⁻¹ := by
      rw [← one_div]
      apply (div_le_div_iff₀ hN' (by positivity : 0 < T + 2)).2
      simpa only [one_mul] using
        ((mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ T + 2)).trans hN.le)
    have h2 := pow_le_pow_left₀ (div_nonneg hl hN'.le) h1 2
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) hT.le)
    rw [← mul_assoc, inv_pow, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg T]
  refine ⟨N, by exact_mod_cast hN', ?_, ?_⟩
  · exact bound _ (by linarith) (le_max_left _ _)
  · exact bound _ (by norm_num) (le_max_right _ _)

end HornLower

open Set MeasureTheory OMA.S_mo_392619

namespace HornTail

open HornCoordinates HornSlice HornLower

lemma support_vanish {w : ℝ → ℝ} {u : Plane → ℝ} (hu : IsSmoothTest (HornGeometry.domain w) u)
    {p : Plane} (hp : p ∉ HornGeometry.domain w) : u p = 0 := by
  by_contra hn
  exact hp (hu.2.2 (subset_tsupport u hn))

lemma deriv_vanish {w : ℝ → ℝ} {u : Plane → ℝ} (hu : IsSmoothTest (HornGeometry.domain w) u)
    {p : Plane} (hp : p ∉ HornGeometry.domain w) : fderiv ℝ u p = 0 := by
  by_contra hn
  exact hp (hu.2.2 (tsupport_fderiv_subset ℝ (subset_tsupport _ hn)))

lemma slab_integral (f : ℝ × ℝ → ℝ) (S : Set ℝ) (hf : Integrable f area)
    (hvanish : ∀ x y, y ∉ Ioc (-1 : ℝ) 1 → f (x, y) = 0) :
    (∫ z in S ×ˢ (univ : Set ℝ), f z ∂area) =
      ∫ z in S ×ˢ Ioc (-1 : ℝ) 1, f z ∂area := by
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [integral_prod f (hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)),
      integral_prod f (hf.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hvanish x)).symm

lemma tail_control {w : ℝ → ℝ} {u : Plane → ℝ} (hu : IsSmoothTest (HornGeometry.domain w) u)
    {S : Set ℝ} (hS : MeasurableSet S) {h : ℝ} (hh : 0 < h) (hw : ∀ x ∈ S, w x ≤ h) :
    (HornLine.ground * h⁻¹ ^ 2) * (∫ z in S ×ˢ (univ : Set ℝ), onProduct u z ^ 2 ∂area) ≤
      ∫ z in S ×ˢ (univ : Set ℝ), partialSq 1 u z ∂area := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  let μ := (volume : Measure ℝ).restrict S
  have hm : Integrable (fun z => onProduct u z ^ 2) (μ.prod volume) :=
    (int_onProduct_sq hu).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have he : Integrable (partialSq 1 u) (μ.prod volume) :=
    (int_partialSq hu 1).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_prod _ hm, integral_prod _ he, ← integral_const_mul]
  apply integral_mono_ae (hm.integral_prod_left.const_mul _) he.integral_prod_left
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hS] with x hx
  have htest := vertical_test hu (hw x hx)
  have ht := HornLine.ground_scaled_lower htest hh
  simpa only [HornLine.mass, HornLine.energy, onProduct, partialSq, vertical_deriv hu.1] using ht

lemma global_control {w : ℝ → ℝ} {u : Plane → ℝ} (hu : IsSmoothTest (HornGeometry.domain w) u)
    {R h : ℝ} (hh : 0 < h) (hW : ∀ x, w x ≤ 1)
    (htail : ∀ x, R ≤ |x| → w x ≤ h)
    (hcore : (HornLine.ground * h⁻¹ ^ 2) *
      (∫ z in Ioc (-R) R ×ˢ Ioc (-1 : ℝ) 1, onProduct u z ^ 2 ∂area) ≤
        ∫ z in Ioc (-R) R ×ˢ Ioc (-1 : ℝ) 1, partialSq 0 u z + partialSq 1 u z ∂area) :
    (HornLine.ground * h⁻¹ ^ 2) * HornForms.mass u ≤ HornForms.energy u := by
  let S := Ioc (-R) R
  let A := S ×ˢ (univ : Set ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hAc : Aᶜ = Sᶜ ×ˢ (univ : Set ℝ) := by
    ext z
    simp [A, S]
  have h0 (x y : ℝ) (hy : y ∉ Ioc (-1 : ℝ) 1) :
      pt x y ∉ HornGeometry.domain w := by
    intro hn
    change |y| < w x at hn
    exact hy (Ioo_subset_Ioc_self (abs_lt.1 (hn.trans_le (hW x))))
  have hc1 := slab_integral (fun z => onProduct u z ^ 2) S (int_onProduct_sq hu)
    (fun x y hy => by change u (pt x y) ^ 2 = 0; simp [support_vanish hu (h0 x y hy)])
  have hInt : Integrable (fun z => partialSq 0 u z + partialSq 1 u z) area :=
    (int_partialSq hu 0).add (int_partialSq hu 1)
  have hc2 := slab_integral _ S hInt (fun x y hy => by simp [partialSq, derivCoord, deriv_vanish hu (h0 x y hy)])
  rw [← hc1, ← hc2] at hcore
  have htail' : ∀ x ∈ Sᶜ, w x ≤ h := by
    intro x hx
    apply htail
    by_contra! hz
    have h' := abs_lt.1 hz
    exact hx ⟨h'.1, h'.2.le⟩
  have ht := tail_control hu measurableSet_Ioc.compl hh htail'
  rw [← hAc] at ht
  have ht' : (∫ z in Aᶜ, partialSq 1 u z ∂area) ≤
      ∫ z in Aᶜ, partialSq 0 u z + partialSq 1 u z ∂area := by
    apply integral_mono (int_partialSq hu 1).integrableOn hInt.integrableOn
    intro z
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsum := add_le_add hcore (ht.trans ht')
  change (HornLine.ground * h⁻¹ ^ 2) *
      (∫ z in A, onProduct u z ^ 2 ∂area) +
      (HornLine.ground * h⁻¹ ^ 2) * (∫ z in Aᶜ, onProduct u z ^ 2 ∂area) ≤ _ at hsum
  rw [← mul_add, integral_add_compl hA (int_onProduct_sq hu), integral_add_compl hA hInt,
    ← energy_product hu] at hsum
  change (HornLine.ground * h⁻¹ ^ 2) * (∫ z : ℝ × ℝ, (fun p => u p ^ 2) (pt z.1 z.2) ∂area) ≤ _ at hsum
  rw [pt_integral (fun p => u p ^ 2)] at hsum
  exact hsum

end HornTail

open Set MeasureTheory OMA.S_mo_392619
open scoped ContDiff

namespace HornProduct

open HornCoordinates HornSlice

def tensor (f g : ℝ → ℝ) (p : Plane) : ℝ := f (p 0) * g (p 1)

lemma tensor_smooth {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (tensor f g) :=
  (hf.comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff).mul
    (hg.comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff)

lemma tensor_support {f g : ℝ → ℝ} :
    tsupport (tensor f g) ⊆ {p | p 0 ∈ tsupport f ∧ p 1 ∈ tsupport g} := by
  apply closure_minimal
  · intro p hp
    refine ⟨subset_tsupport f ?_, subset_tsupport g ?_⟩
    · intro h
      exact hp (by simp [tensor, h])
    · intro h
      exact hp (by simp [tensor, h])
  · exact ((isClosed_tsupport f).preimage (HornGeometry.coord_continuous 0)).inter
      ((isClosed_tsupport g).preimage (HornGeometry.coord_continuous 1))

lemma tensor_compact {f g : ℝ → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (tensor f g) := by
  apply IsCompact.of_isClosed_subset ((hf.prod hg).image pt_contDiff.continuous) (isClosed_tsupport _)
  intro p hp
  exact ⟨(p 0, p 1), tensor_support hp, pt_coords p⟩

lemma tensor_test {f g w : ℝ → ℝ} {h : ℝ}
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) (hg : HornLine.test h g)
    (hw : ∀ x ∈ tsupport f, h ≤ w x) :
    IsSmoothTest (HornGeometry.domain w) (tensor f g) := by
  refine ⟨tensor_smooth hf hg.1, tensor_compact hcf hg.2.1, ?_⟩
  intro p hp
  have hp' := tensor_support hp
  exact (abs_lt.mpr (hg.2.2 hp'.2)).trans_le (hw _ hp'.1)

lemma tensor_nonzero {f g : ℝ → ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    tensor f g ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hh
    exact hf (funext hh)
  obtain ⟨y, hy⟩ : ∃ y, g y ≠ 0 := by
    by_contra! hh
    exact hg (funext hh)
  intro hh
  exact mul_ne_zero hx hy (congrFun hh (pt x y))

lemma tensor_mass (f g : ℝ → ℝ) :
    HornForms.mass (tensor f g) = HornLine.mass f * HornLine.mass g := by
  rw [HornForms.mass, ← pt_integral]
  simp only [tensor, pt_zero, pt_one, mul_pow]
  exact integral_prod_mul (μ := volume) (ν := volume) (fun x => f x ^ 2) (fun y => g y ^ 2)

lemma tensor_energy {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    HornForms.energy (tensor f g) = HornLine.energy f * HornLine.mass g +
      HornLine.mass f * HornLine.energy g := by
  let u := tensor f g
  have hu : IsSmoothTest univ u := ⟨tensor_smooth hf hg, tensor_compact hcf hcg, subset_univ _⟩
  rw [HornLower.energy_product hu, integral_add (HornLower.int_partialSq hu 0) (HornLower.int_partialSq hu 1)]
  have hx (z : ℝ × ℝ) : HornLower.partialSq 0 u z = deriv f z.1 ^ 2 * g z.2 ^ 2 := by
    unfold HornLower.partialSq
    rw [← horizontal_deriv hu.1]
    have hd : deriv (fun x => u (pt x z.2)) z.1 = deriv f z.1 * g z.2 := by
      simpa only [u, tensor, pt_zero, pt_one] using
        (((hf.differentiable (by simp) z.1).hasDerivAt).mul_const (g z.2)).deriv
    rw [hd, mul_pow]
  have hy (z : ℝ × ℝ) : HornLower.partialSq 1 u z = f z.1 ^ 2 * deriv g z.2 ^ 2 := by
    unfold HornLower.partialSq
    rw [← vertical_deriv hu.1]
    have hd : deriv (fun y => u (pt z.1 y)) z.2 = f z.1 * deriv g z.2 := by
      simpa only [u, tensor, pt_zero, pt_one] using
        (((hg.differentiable (by simp) z.2).hasDerivAt).const_mul (f z.1)).deriv
    rw [hd, mul_pow]
  simp_rw [hx, hy]
  exact congrArg₂ (· + ·)
    (integral_prod_mul (μ := volume) (ν := volume) (fun x => deriv f x ^ 2) (fun y => g y ^ 2))
    (integral_prod_mul (μ := volume) (ν := volume) (fun x => f x ^ 2) (fun y => deriv g y ^ 2))

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma bump_nonzero : (bump : ℝ → ℝ) ≠ 0 := by
  intro h
  have h1 : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  rw [congrFun h 0] at h1
  norm_num at h1

noncomputable def bumpShift (x : ℝ) (t : ℝ) : ℝ := bump (t - x)

lemma bumpShift_smooth (x : ℝ) : ContDiff ℝ ∞ (bumpShift x) :=
  bump.contDiff.comp (contDiff_id.sub contDiff_const)

lemma bumpShift_support (x : ℝ) : tsupport (bumpShift x) ⊆ Metric.closedBall x (1/4) := by
  let h := Homeomorph.addRight (-x)
  have he : bumpShift x = bump ∘ h := by ext t; simp [h, bumpShift, sub_eq_add_neg]
  rw [he, tsupport_comp_eq_preimage, bump.tsupport_eq]
  intro y hy
  simpa [h, Metric.mem_closedBall, Real.dist_eq, ← sub_eq_add_neg, bump] using hy

lemma bumpShift_compact (x : ℝ) : HasCompactSupport (bumpShift x) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (bumpShift_support x)

lemma bumpShift_nonzero (x : ℝ) : bumpShift x ≠ 0 := by
  intro h
  have hx : bumpShift x x = 1 := by
    simp only [bumpShift, sub_self]
    exact bump.one_of_mem_closedBall (by simp [bump])
  rw [congrFun h x] at hx
  norm_num at hx

lemma bumpShift_mass (x : ℝ) : HornLine.mass (bumpShift x) = HornLine.mass bump := by
  simpa only [HornLine.mass, bumpShift, sub_eq_add_neg] using
    (integral_add_right_eq_self (μ := volume) (fun t => bump t ^ 2) (-x))

lemma bumpShift_energy (x : ℝ) : HornLine.energy (bumpShift x) = HornLine.energy bump := by
  have hd (t : ℝ) : deriv (bumpShift x) t = deriv (bump : ℝ → ℝ) (t - x) := by
    have hb : Differentiable ℝ (bump : ℝ → ℝ) := (bump.contDiff (n := ⊤)).differentiable (by simp)
    have h := ((hb (t - x)).hasDerivAt).comp t ((hasDerivAt_id t).sub_const x)
    change deriv (fun y => bump (y - x)) t = _
    simpa only [Function.comp_def, id_eq, mul_one] using h.deriv
  unfold HornLine.energy
  simp_rw [hd, sub_eq_add_neg]
  exact integral_add_right_eq_self (μ := volume) (fun t => deriv (bump : ℝ → ℝ) t ^ 2) (-x)

noncomputable def bumpCost : ℝ := HornLine.energy bump / HornLine.mass bump

lemma bumpCost_nonneg : 0 ≤ bumpCost :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

lemma trial_energy {n : ℕ} {h : ℝ} (hh : 0 < h) (hn : h⁻¹ ^ 2 = (n : ℝ) + 1) :
    ∃ g : ℝ → ℝ, HornLine.test h g ∧ g ≠ 0 ∧
      ∀ x, HornForms.energy (tensor (bumpShift x) g) ≤
        (HornLine.ground * ((n : ℝ) + 1) + (bumpCost + 1)) *
          HornForms.mass (tensor (bumpShift x) g) := by
  let c : ℝ := h⁻¹
  have hc : 0 < c := inv_pos.mpr hh
  obtain ⟨v, hv, hvne, hvbound⟩ := HornLine.ground_approx (δ := ((n : ℝ) + 1)⁻¹) (by positivity)
  let g := HornLine.scale v c
  have hg : HornLine.test h g := by
    simpa only [c, div_inv_eq_mul, one_mul] using HornLine.scale_test hv hc
  refine ⟨g, hg, HornLine.scale_nonzero hvne hc.ne', ?_⟩
  intro x
  have hc2 : c ^ 2 = (n : ℝ) + 1 := hn
  have hmc : 0 < HornLine.mass (bump : ℝ → ℝ) :=
    HornLine.integral_sq_pos (bump.contDiff (n := ⊤)).continuous bump.hasCompactSupport bump_nonzero
  have hmv : 0 ≤ HornLine.mass v := integral_nonneg fun _ => sq_nonneg _
  have hfac : ((n : ℝ) + 1)⁻¹ * (c * HornLine.mass v) = c⁻¹ * HornLine.mass v := by
    rw [← hc2]
    field_simp
  have hfac2 : c * HornLine.mass v = ((n : ℝ) + 1) * (c⁻¹ * HornLine.mass v) := by
    rw [← hc2]
    field_simp
  rw [tensor_energy (bumpShift_smooth x) hg.1 (bumpShift_compact x) hg.2.1,
    tensor_mass, bumpShift_energy, bumpShift_mass, HornLine.scale_energy hv.1 hc, HornLine.scale_mass v hc]
  have he : HornLine.energy (bump : ℝ → ℝ) = bumpCost * HornLine.mass bump := by
    exact (div_mul_cancel₀ _ hmc.ne').symm
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hvbound hc.le
  have hh' := mul_le_mul_of_nonneg_left hh hmc.le
  calc
    _ ≤ (bumpCost * HornLine.mass bump) * (c⁻¹ * HornLine.mass v) +
        HornLine.mass bump * (c * ((HornLine.ground + ((n : ℝ) + 1)⁻¹) * HornLine.mass v)) :=
      add_le_add_right hh' _
    _ = _ := by
      rw [show c * ((HornLine.ground + ((n : ℝ) + 1)⁻¹) * HornLine.mass v) =
        HornLine.ground * (c * HornLine.mass v) + ((n : ℝ) + 1)⁻¹ * (c * HornLine.mass v) by ring,
        hfac, hfac2]
      ring

end HornProduct

open Set MeasureTheory OMA.S_mo_392619
open scoped ContDiff BigOperators

namespace HornDisjoint

open HornForms HornSlice

lemma vanish {u : Plane → ℝ} {p : Plane} (hp : p ∉ tsupport u) : u p = 0 := by
  by_contra! hn
  exact hp (subset_tsupport u hn)

lemma fderiv_vanish {u : Plane → ℝ} {p : Plane} (hp : p ∉ tsupport u) : fderiv ℝ u p = 0 := by
  by_contra! hn
  exact hp (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))

lemma sq_norm_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (v : ι → E)
    (h : ∀ {i j : ι}, i ≠ j → v i ≠ 0 → v j = 0) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  by_cases hh : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := hh
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => h hj.symm hi),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by simp [h hj.symm hi])]
  · push Not at hh
    simp [hh]

noncomputable def coeffMap {ι : Type*} [Fintype ι] (f : ι → Plane → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun c p := ∑ i, c i * f i p
  map_add' x y := by
    funext p
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext p
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma coeff_apply {ι : Type*} [Fintype ι] (f : ι → Plane → ℝ) (c : ι → ℝ) (p : Plane) :
    coeffMap f c p = ∑ i, c i * f i p := rfl

lemma coeff_injective {ι : Type*} [Fintype ι] (f : ι → Plane → ℝ)
    (hne : ∀ i, f i ≠ 0) (hdis : Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) :
    Function.Injective (coeffMap f) := by
  intro a b hab
  funext i
  obtain ⟨p, hp⟩ : ∃ p, f i p ≠ 0 := by
    by_contra! hh
    exact hne i (funext hh)
  have h (c : ι → ℝ) : coeffMap f c p = c i * f i p := by
    rw [coeff_apply]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hj
    have hv : p ∉ tsupport (f j) := fun hj' =>
      disjoint_left.mp (hdis hj.symm) (subset_tsupport _ hp) hj'
    simp [vanish hv]
  have hp' := congrFun hab p
  rw [h a, h b] at hp'
  exact mul_right_cancel₀ hp hp'

lemma coeff_smooth {ι : Type*} [Fintype ι] {Ω : Set Plane} {f : ι → Plane → ℝ}
    (h : ∀ i, IsSmoothTest Ω (f i)) (c : ι → ℝ) :
    IsSmoothTest Ω (coeffMap f c) := by
  have hs : tsupport (coeffMap f c) ⊆ ⋃ i, tsupport (f i) := by
    apply closure_minimal
    · intro p hp
      by_contra hn
      have hs : ∀ i, p ∉ tsupport (f i) := fun i hi => hn (mem_iUnion.mpr ⟨i, hi⟩)
      exact hp (by simp [coeff_apply, fun i => vanish (hs i)])
    · exact isClosed_iUnion_of_finite fun _ => isClosed_tsupport _
  refine ⟨ContDiff.sum (fun i _ => contDiff_const.mul (h i).1),
    (isCompact_iUnion fun i => (h i).2.1).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact (h i).2.2 hi

lemma coeff_deriv {ι : Type*} [Fintype ι] {Ω : Set Plane} {f : ι → Plane → ℝ}
    (h : ∀ i, IsSmoothTest Ω (f i)) (c : ι → ℝ) (p : Plane) :
    fderiv ℝ (coeffMap f c) p = ∑ i, c i • fderiv ℝ (f i) p := by
  change fderiv ℝ (fun x => ∑ i, c i * f i x) p = _
  have hh (i : ι) : DifferentiableAt ℝ (fun q => c i * f i q) p :=
    (differentiableAt_const _).mul ((h i).1.differentiable (by simp) p)
  rw [fderiv_fun_sum (A := fun i q => c i * f i q) (fun i _ => hh i)]
  apply Finset.sum_congr rfl
  intro i _
  exact fderiv_const_smul ((h i).1.differentiable (by simp) p) (c i)

lemma coeff_mass {ι : Type*} [Fintype ι] {Ω : Set Plane} {f : ι → Plane → ℝ}
    (h : ∀ i, IsSmoothTest Ω (f i))
    (hdis : Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) (c : ι → ℝ) :
    mass (coeffMap f c) = ∑ i, (c i) ^ 2 * mass (f i) := by
  have hd (p : Plane) : (coeffMap f c p) ^ 2 = ∑ i, c i ^ 2 * f i p ^ 2 := by
    have he := sq_norm_sum (fun i => c i * f i p) (fun {i j} hij hi => by
      have hpi : p ∈ tsupport (f i) := subset_tsupport _ fun hn => hi (by simp [hn])
      have hpj : p ∉ tsupport (f j) := fun hj => disjoint_left.mp (hdis hij) hpi hj
      simp [vanish hpj])
    simpa only [coeff_apply, Real.norm_eq_abs, sq_abs, mul_pow] using he
  have hi (i : ι) : Integrable (fun p : Plane => f i p ^ 2) volume :=
    ((h i).1.continuous.pow 2).integrable_of_hasCompactSupport (pow_compact (h i).2.1)
  unfold mass
  simp_rw [hd]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  exact Finset.sum_congr rfl (fun i _ => integral_const_mul (c i ^ 2) _)

lemma coeff_energy {ι : Type*} [Fintype ι] {Ω : Set Plane} {f : ι → Plane → ℝ}
    (h : ∀ i, IsSmoothTest Ω (f i))
    (hdis : Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) (c : ι → ℝ) :
    energy (coeffMap f c) = ∑ i, (c i) ^ 2 * energy (f i) := by
  have hd (p : Plane) : ‖fderiv ℝ (coeffMap f c) p‖ ^ 2 =
      ∑ i, c i ^ 2 * ‖fderiv ℝ (f i) p‖ ^ 2 := by
    rw [coeff_deriv h]
    have he := sq_norm_sum (fun i => c i • fderiv ℝ (f i) p) (fun {i j} hij hi => by
      have hpi : p ∈ tsupport (f i) := by
        by_contra hn
        exact hi (by simp [fderiv_vanish hn])
      have hpj : p ∉ tsupport (f j) := fun hj => disjoint_left.mp (hdis hij) hpi hj
      simp [fderiv_vanish hpj])
    simpa only [norm_smul, Real.norm_eq_abs, sq_abs, mul_pow] using he
  have hi (i : ι) : Integrable (fun p : Plane => ‖fderiv ℝ (f i) p‖ ^ 2) volume :=
    (((h i).1.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (pow_compact ((h i).2.1.fderiv ℝ).norm)
  unfold energy
  simp_rw [hd]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  exact Finset.sum_congr rfl (fun i _ => integral_const_mul (c i ^ 2) _)

lemma trial_space {Ω : Set Plane} {k : ℕ} {T : ℝ} (f : Fin (k + 1) → Plane → ℝ)
    (hs : ∀ i, IsSmoothTest Ω (f i)) (hn : ∀ i, f i ≠ 0)
    (hd : Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j)))
    (ht : ∀ i, energy (f i) ≤ T * mass (f i)) :
    ∃ V : Submodule ℝ (Plane → ℝ), Module.finrank ℝ V = k + 1 ∧
      (∀ u ∈ V, IsSmoothTest Ω u) ∧ ∀ u ∈ V, u ≠ 0 → rayleighQuotient u ≤ T := by
  let V := (coeffMap f).range
  have hdim : Module.finrank ℝ V = k + 1 := by
    rw [LinearMap.finrank_range_of_inj (coeff_injective f hn hd),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨V, hdim, ?_, ?_⟩
  · rintro u ⟨c, rfl⟩
    exact coeff_smooth hs c
  · rintro u ⟨c, rfl⟩ hu
    have hS := coeff_smooth hs c
    have hm : 0 < mass (coeffMap f c) := HornLine.integral_sq_pos hS.1.continuous hS.2.1 hu
    change energy (coeffMap f c) / mass (coeffMap f c) ≤ T
    apply (div_le_iff₀ hm).2
    rw [coeff_energy hs hd, coeff_mass hs hd, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg _)

end HornDisjoint

open Set Filter OMA.S_mo_392619

namespace HornCounterexample

open HornLine HornForms HornProduct HornCounting HornLower

noncomputable def target (n : ℕ) : ℝ := ground * ((n : ℝ) + 1)

lemma target_pos (n : ℕ) : 0 < target n := mul_pos ground_pos (by positivity)

noncomputable def grid (n r : ℕ) : ℕ :=
  Classical.choose (mesh_size ((r : ℝ) + 1) (target n) (by positivity) (target_pos n))

lemma grid_spec (n r : ℕ) :
    0 < grid n r ∧
      target n * (2 * (((r : ℝ) + 1 - (-((r : ℝ) + 1))) / grid n r) ^ 2) ≤ 1 ∧
      target n * (2 * (((1 - (-1 : ℝ)) / grid n r) ^ 2)) ≤ 1 :=
  Classical.choose_spec (mesh_size ((r : ℝ) + 1) (target n) (by positivity) (target_pos n))

noncomputable def cut : ℕ → ℕ
  | 0 => 0
  | n + 1 => cut n + (grid n (cut n) * grid n (cut n) + n) + 3

noncomputable def R (n : ℕ) : ℝ := (cut n : ℝ) + 1

noncomputable def count (n : ℕ) : ℕ := grid n (cut n) * grid n (cut n) + n

lemma R_succ (n : ℕ) : R (n + 1) = R n + count n + 3 := by
  change ((cut n + (grid n (cut n) * grid n (cut n) + n) + 3 : ℕ) : ℝ) + 1 = _
  push_cast
  unfold R count
  push_cast
  ring

lemma R_pos (n : ℕ) : 0 < R n := by unfold R; positivity

lemma le_count (n : ℕ) : n ≤ count n := by unfold count; omega

lemma R_mono : Monotone R :=
  monotone_nat_of_le_succ fun n => by rw [R_succ]; linarith [Nat.cast_nonneg (α := ℝ) (count n)]

lemma R_large : ∀ x : ℝ, ∃ n, x ≤ R n := by
  have h (n : ℕ) : (n : ℝ) ≤ R n := by
    induction n with
    | zero => simpa using (R_pos 0).le
    | succ n hn =>
      rw [R_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) (count n)]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, hn.le.trans (h n)⟩

noncomputable def Ω : Set Plane := HornGeometry.domain (StaircaseWidth.width R)

lemma centers_disjoint {k : ℕ} {n : ℕ} (i j : Fin (k + 1)) (h : i ≠ j) :
    Disjoint (Metric.closedBall (R n + (i.val : ℝ) + 1) (1/4))
      (Metric.closedBall (R n + (j.val : ℝ) + 1) (1/4)) := by
  apply Metric.closedBall_disjoint_closedBall
  rw [Real.dist_eq]
  have h' : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne h' with hij | hji
  · have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    have h₁ : (1 / 4 + 1 / 4 : ℝ) <
        (R n + (j.val : ℝ) + 1) - (R n + (i.val : ℝ) + 1) := by linarith
    rw [abs_sub_comm]
    exact h₁.trans_le (le_abs_self _)
  · have hcast : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hji
    have h₁ : (1 / 4 + 1 / 4 : ℝ) <
        (R n + (i.val : ℝ) + 1) - (R n + (j.val : ℝ) + 1) := by linarith
    exact h₁.trans_le (le_abs_self _)

lemma upper_trial (n k : ℕ) (hk : k ≤ count n) :
    ∃ V : Submodule ℝ (Plane → ℝ), Module.finrank ℝ V = k + 1 ∧
      (∀ u ∈ V, IsSmoothTest Ω u) ∧
      ∀ u ∈ V, u ≠ 0 → rayleighQuotient u ≤ target n + (bumpCost + 1) := by
  let h := StaircaseWidth.height n
  obtain ⟨g, hg, hgne, hgenergy⟩ := trial_energy (StaircaseWidth.height_pos n)
    (StaircaseWidth.height_value n)
  let loc (i : Fin (k + 1)) := R n + (i.val : ℝ) + 1
  let f (i : Fin (k + 1)) := tensor (bumpShift (loc i)) g
  have hsupport (i : Fin (k + 1)) : ∀ x ∈ tsupport (bumpShift (loc i)),
      h ≤ StaircaseWidth.width R x := by
    intro x hx
    have hc := bumpShift_support (loc i) hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hc
    have hi : (i.val : ℝ) ≤ count n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt).trans hk
    have hx0 : (0 : ℝ) ≤ x := by
      have hloc : loc i = R n + (i.val : ℝ) + 1 := rfl
      linarith [hc.1, hloc, R_pos n, Nat.cast_nonneg (α := ℝ) i.val]
    have hl : R n ≤ |x| := by
      rw [abs_of_nonneg hx0]
      linarith [hc.1, show loc i = _ from rfl, Nat.cast_nonneg (α := ℝ) i.val]
    have hr : |x| + 1 ≤ R (n + 1) := by
      rw [abs_of_nonneg hx0, R_succ]
      linarith [hc.2, show loc i = _ from rfl]
    exact (StaircaseWidth.width_plateau R_mono hl hr).ge
  have hdis : Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j)) := by
    intro i j hij
    apply disjoint_left.2
    intro p hp hq
    have hi := bumpShift_support (loc i) (tensor_support hp).1
    have hj := bumpShift_support (loc j) (tensor_support hq).1
    exact disjoint_left.mp (centers_disjoint (n := n) i j hij) hi hj
  exact HornDisjoint.trial_space f
    (fun i => tensor_test (bumpShift_smooth _) (bumpShift_compact _) hg (hsupport i))
    (fun i => tensor_nonzero (bumpShift_nonzero _) hgne) hdis (fun i => hgenergy (loc i))

lemma lower_bound (n k : ℕ) (hk : count n ≤ k) :
    target n ≤ dirichletEigenvalue Ω k := by
  apply variational_lower
  · obtain ⟨V, hV, hs, _⟩ := upper_trial k k (le_count k)
    exact ⟨V, hV, hs⟩
  intro V hV hsmooth
  let N := grid n (cut n)
  have hN : 0 < N := (grid_spec n (cut n)).1
  have hi : N * N ≤ k := (Nat.le_add_right (N * N) n).trans hk
  obtain ⟨u, hu, hne, hmean⟩ := mesh_rank (a := -R n) (b := R n) (c := -1) (d := 1) V hV hsmooth hi
  have hs := hsmooth u hu
  refine ⟨finite_quotient_bound k hV hsmooth, u, hu, hne, ?_⟩
  have hcore := mesh_poincare hs (by linarith [R_pos n] : -R n < R n) (by norm_num : (-1 : ℝ) < 1)
    (target_pos n) hN (grid_spec n (cut n)).2.1 (grid_spec n (cut n)).2.2 hmean
  have he : ground * (StaircaseWidth.height n)⁻¹ ^ 2 = target n := by
    rw [StaircaseWidth.height_value, target]
  have hglobal := HornTail.global_control hs (R := R n) (StaircaseWidth.height_pos n)
    (StaircaseWidth.width_le_one R) (fun _ hx => StaircaseWidth.width_le_height hx) (he ▸ hcore)
  rw [he] at hglobal
  change target n ≤ energy u / mass u
  exact (le_div_iff₀ (HornLine.integral_sq_pos hs.1.continuous hs.2.1 hne)).2 hglobal

lemma upper_bound (n k : ℕ) (hk : k ≤ count n) :
    dirichletEigenvalue Ω k ≤ target n + (bumpCost + 1) := by
  obtain ⟨V, hV, hs, ht⟩ := upper_trial n k hk
  have hB : 0 ≤ target n + (bumpCost + 1) := by linarith [target_pos n, bumpCost_nonneg]
  exact variational_upper hB V hV hs ht

end HornCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392619.main) := by
  intro h
  open HornCounterexample in
  have H := HornCounting.counting_bounds (a := HornLine.ground) (B := HornProduct.bumpCost + 1)
    (u := dirichletEigenvalue Ω) HornLine.ground_pos (HornCounting.variational_nonnegative Ω)
    (fun n => ⟨count n, fun k hk => lower_bound n k hk, fun k hk => upper_bound n k hk⟩)
  obtain ⟨hdiv, hgap⟩ := H
  let w := StaircaseWidth.width HornCounterexample.R
  have hw : LipschitzWith 1 w := StaircaseWidth.width_lipschitz _
  have hpos := StaircaseWidth.width_pos HornCounterexample.R_mono HornCounterexample.R_large
  have hN : 0 < HornLine.ground + (HornProduct.bumpCost + 1) := by
    linarith [HornLine.ground_pos, HornProduct.bumpCost_nonneg]
  obtain ⟨k, hk⟩ := h (HornGeometry.domain w) (HornGeometry.domain_open hw.continuous)
    (HornGeometry.domain_connected hw.continuous hpos) (HornGeometry.domain_lipschitz hw hpos) hdiv _ hN
  exact (not_lt_of_ge (hgap k)) hk
