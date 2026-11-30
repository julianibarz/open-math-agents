import OMAStatements.S_mo_484945

/- References:
Castoro Moro, Convolution with a weakly singular kernel, 2024, https://mathoverflow.net/questions/484945
Julià Cufí, Augusto C. Ponce, and Joan Verdera, The precise representative for the gradient of the Riesz potential of a finite measure, 2020 preprint, https://mat.uab.cat/dpt/Publ/prep/p01_20.pdf (corner-quarters Cantor set).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Mo484945
abbrev Plane := OMA.S_mo_484945.Space 1
abbrev Corner := Fin 2 → Bool
abbrev Address := ℕ → Corner
noncomputable section

-- An address labels one of the four corner squares at each step.
def scale (n : ℕ) : ℝ := (1 / 4) ^ n

def bit (b : Bool) : ℝ := if b then 1 else 0

def digit (w : Address) (k : ℕ) (i : Fin 2) : ℝ := 3 * scale (k + 1) * bit (w k i)

def start (w : Address) (n : ℕ) (i : Fin 2) : ℝ :=
  ∑ k ∈ Finset.range n, digit w k i

def point (w : Address) : Plane :=
  WithLp.toLp 2 (fun i => ∑' k, digit w k i)

def box (w : Address) (n : ℕ) : Set Plane :=
  {p | ∀ i, start w n i ≤ p i ∧ p i ≤ start w n i + scale n}

def agree (w v : Address) (n : ℕ) : Prop := ∀ k < n, w k = v k

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma scale_succ (n : ℕ) : scale (n+1) = scale n / 4 := by
  unfold scale; rw [pow_succ]; ring

lemma scale_anti : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro n
  rw [scale_succ]
  linarith [scale_pos n]

lemma scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma digit_nonneg (w : Address) (n : ℕ) (i : Fin 2) : 0 ≤ digit w n i := by
  cases h : w n i <;> simp [digit, bit, h, (scale_pos _).le]

lemma digit_le (w : Address) (n : ℕ) (i : Fin 2) :
    digit w n i ≤ scale n - scale (n+1) := by
  rw [scale_succ]
  cases h : w n i <;> simp [digit, bit, h, scale_succ] <;> linarith [scale_pos n]

lemma digit_summable (w : Address) (i : Fin 2) : Summable (fun n => digit w n i) := by
  apply Summable.of_nonneg_of_le (digit_nonneg w · i) (fun n => ?_)
      ((summable_geometric_of_norm_lt_one (show ‖(1 / 4 : ℝ)‖ < 1 by norm_num)).mul_left 1)
  have hd := digit_le w n i
  have hs := scale_pos (n+1)
  simpa [scale] using hd.trans (sub_le_self _ hs.le)

lemma point_mem (w : Address) (n : ℕ) : point w ∈ box w n := by
  intro i
  have hs := digit_summable w i
  have hs' := hs.comp_injective (show Function.Injective (fun k : ℕ => k+n) from
    fun _ _ h => Nat.add_right_cancel h)
  have h0 : 0 ≤ ∑' k : ℕ, digit w (k+n) i := tsum_nonneg (fun k => digit_nonneg w _ i)
  have hbound (m : ℕ) :
      (∑ k ∈ Finset.range m, digit w (k+n) i) ≤ scale n - scale (m+n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have heq : m+1+n = m+n+1 := by omega
      rw [heq]
      linarith [digit_le w (m+n) i]
  have h1 : (∑' k : ℕ, digit w (k+n) i) ≤ scale n :=
    le_of_tendsto hs'.hasSum.tendsto_sum_nat
      (.of_forall fun m => (hbound m).trans (sub_le_self _ (scale_pos _).le))
  change start w n i ≤ (∑' k : ℕ, digit w k i) ∧
    (∑' k : ℕ, digit w k i) ≤ start w n i + scale n
  rw [← hs.sum_add_tsum_nat_add n]
  exact ⟨by dsimp [start]; linarith, by dsimp [start]; linarith⟩

lemma start_succ (w : Address) (n : ℕ) (i : Fin 2) :
    start w (n+1) i = start w n i + digit w n i := Finset.sum_range_succ _ _

lemma box_mono (w : Address) : Antitone (box w) := by
  apply antitone_nat_of_succ_le
  intro n p hp i
  obtain ⟨hl, hr⟩ := hp i
  rw [start_succ] at hl hr
  exact ⟨by linarith [digit_nonneg w n i], by linarith [digit_le w n i]⟩

lemma start_eq {w v : Address} {n : ℕ} (h : agree w v n) (i : Fin 2) :
    start w n i = start v n i := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [digit, digit, h k (Finset.mem_range.mp hk)]

lemma box_eq {w v : Address} {n : ℕ} (h : agree w v n) : box w n = box v n := by
  ext p
  change (∀ i, start w n i ≤ p i ∧ p i ≤ start w n i + scale n) ↔ _
  simp only [start_eq h]
  rfl

lemma agree_mono {w v : Address} {m n : ℕ} (hmn : m ≤ n)
    (h : agree w v n) : agree w v m :=
  fun k hk => h k (hk.trans_le hmn)

lemma norm_sq (p q : Plane) :
    ‖p - q‖ ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma coord_le (p q : Plane) (i : Fin 2) : |p i - q i| ≤ ‖p-q‖ := by
  change |(p-q).ofLp i| ≤ ‖p-q‖
  exact (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le (p-q) i))

lemma same_box_dist {w : Address} {n : ℕ} {x y : Plane}
    (hx : x ∈ box w n) (hy : y ∈ box w n) :
    ‖y-x‖ ≤ (3/2) * scale n := by
  have hcoord (i : Fin 2) : |y i - x i| ≤ scale n := by
    rw [abs_le]
    obtain ⟨hx1,hx2⟩ := hx i
    obtain ⟨hy1,hy2⟩ := hy i
    exact ⟨by linarith, by linarith⟩
  have hsq (i : Fin 2) : (y i - x i)^2 ≤ (scale n)^2 := by
    rw [← sq_abs (y i - x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  have h := norm_sq y x
  by_contra! h'
  have hp := scale_pos n
  nlinarith [hsq 0, hsq 1, mul_pos (sub_pos.mpr h') (by positivity : 0 < ‖y-x‖ + (3/2) * scale n),
    sq_nonneg (scale n)]

lemma first_diff_dist {w v : Address} {n : ℕ} {x y : Plane}
    (h : agree w v n) (hd : w n ≠ v n)
    (hx : x ∈ box w (n+1)) (hy : y ∈ box v (n+1)) :
    scale n / 2 ≤ ‖y-x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, w n i ≠ v n i := by
    by_contra! hn
    exact hd (funext hn)
  obtain ⟨hx1,hx2⟩ := hx i
  obtain ⟨hy1,hy2⟩ := hy i
  rw [start_succ] at hx1 hx2 hy1 hy2
  rw [← start_eq h i] at hy1 hy2
  have hge := coord_le y x i
  cases hw : w n i <;> cases hv : v n i <;> simp [hw, hv] at hi
  · simp [digit, bit, hw, hv, scale_succ] at hx1 hx2 hy1 hy2
    exact (show scale n / 2 ≤ y i - x i by linarith).trans ((le_abs_self _).trans hge)
  · simp [digit, bit, hw, hv, scale_succ] at hx1 hx2 hy1 hy2
    exact (show scale n / 2 ≤ -(y i - x i) by linarith).trans ((neg_le_abs _).trans hge)

lemma trunc_equiv {w v : Address} {n N : ℕ} (hn : n ≤ N)
    {y : Plane} (hy : y ∈ box v N) :
    (3/2) * scale n < ‖y-point w‖ ↔ ¬agree w v n := by
  classical
  constructor
  · intro hr hp
    exact (not_lt_of_ge (same_box_dist (point_mem w n)
      (box_eq hp ▸ box_mono v hn hy))) hr
  · intro hp
    have hex : ∃ k, k < n ∧ w k ≠ v k := by
      by_contra! hh
      exact hp (fun k hk => hh k hk)
    let k := Nat.find hex
    have hk : k < n ∧ w k ≠ v k := Nat.find_spec hex
    have heq : agree w v k := by
      intro j hj
      by_contra hn'
      exact (Nat.find_min hex hj) ⟨hj.trans hk.1, hn'⟩
    have hq := scale_anti (show k+1 ≤ n by omega)
    rw [scale_succ] at hq
    have hdist := first_diff_dist heq hk.2 (point_mem w (k+1))
      (box_mono v (by omega : k+1 ≤ N) hy)
    linarith [scale_pos k]


open ProbabilityTheory

def cornerLaw : Measure Corner := (PMF.uniformOfFintype Corner).toMeasure

instance : IsProbabilityMeasure cornerLaw := inferInstanceAs
  (IsProbabilityMeasure (PMF.uniformOfFintype Corner).toMeasure)

def addressLaw : Measure Address := Measure.infinitePi (fun _ : ℕ => cornerLaw)

instance : IsProbabilityMeasure addressLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => cornerLaw)))

lemma corner_mass (c : Corner) : cornerLaw {c} = (4 : ℝ≥0∞)⁻¹ := by
  rw [cornerLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  simp

def cylinder (w : Address) (s : Finset ℕ) : Set Address :=
  (s : Set ℕ).pi (fun k => {w k})

lemma mem_cylinder {w v : Address} {s : Finset ℕ} :
    v ∈ cylinder w s ↔ ∀ k ∈ s, v k = w k := by
  simp [cylinder, Set.mem_pi]

lemma cylinder_measurable (w : Address) (s : Finset ℕ) :
    MeasurableSet (cylinder w s) := by
  apply MeasurableSet.pi (Finset.countable_toSet _)
  intro i _
  exact measurableSet_singleton _

lemma cylinder_mass (w : Address) (s : Finset ℕ) :
    addressLaw (cylinder w s) = ((4 : ℝ≥0∞)⁻¹) ^ s.card := by
  rw [addressLaw, cylinder, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [corner_mass]

lemma cylinder_range (w : Address) (n : ℕ) :
    cylinder w (Finset.range n) = {v | agree w v n} := by
  ext v
  rw [mem_cylinder]
  simp only [Finset.mem_range, mem_ofPred_eq, agree]
  exact ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩

def zeroAddress : Address := fun _ _ => false

-- Disjoint blocks have independent all-zero events.
def zeroRun (B L m : ℕ) : Set Address :=
  cylinder zeroAddress (Finset.Ico (B+m*L) (B+(m+1)*L))

lemma zeroRun_mass (B L m : ℕ) :
    addressLaw (zeroRun B L m) = ((4 : ℝ≥0∞)⁻¹) ^ L := by
  rw [zeroRun, cylinder_mass, Nat.card_Ico]
  congr 1
  rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]

lemma zeroRun_indep (B L : ℕ) : iIndepSet (zeroRun B L) addressLaw := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun m => cylinder_measurable _ _)).2
  intro s
  change addressLaw (⋂ i ∈ s, zeroRun B L i) = ∏ i ∈ s, addressLaw (zeroRun B L i)
  let I (m : ℕ) := Finset.Ico (B+m*L) (B+(m+1)*L)
  have heq : (⋂ i ∈ s, zeroRun B L i) = cylinder zeroAddress (s.biUnion I) := by
    ext w
    simp only [mem_iInter, mem_cylinder, Finset.mem_biUnion]
    constructor
    · intro h k hk
      obtain ⟨i,hi,hki⟩ := hk
      exact (mem_cylinder.mp (h i hi)) k hki
    · intro h i hi
      exact mem_cylinder.mpr (fun k hk => h k ⟨i,hi,hk⟩)
  have hd : (↑s : Set ℕ).PairwiseDisjoint I := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro k hka hkb
    change k ∈ Finset.Ico _ _ at hka hkb
    rw [Finset.mem_Ico] at hka hkb
    rcases lt_or_gt_of_ne hab with h | h
    · have := Nat.mul_le_mul_right L (show a+1 ≤ b by omega)
      omega
    · have := Nat.mul_le_mul_right L (show b+1 ≤ a by omega)
      omega
  rw [heq, cylinder_mass, Finset.card_biUnion hd, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact (cylinder_mass _ _).symm

def runSet (B L N : ℕ) : Set Address :=
  ⋃ n : ℕ, ⋃ (_ : B ≤ n) (_ : n+L ≤ N),
    cylinder zeroAddress (Finset.Ico n (n+L))

lemma runSet_measurable (B L N : ℕ) : MeasurableSet (runSet B L N) := by
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => cylinder_measurable _ _

lemma mem_runSet_iff {B L N : ℕ} {w : Address} :
    w ∈ runSet B L N ↔
      ∃ n, B ≤ n ∧ n+L ≤ N ∧ ∀ i, n ≤ i → i < n+L → w i = zeroAddress i := by
  simp [runSet, mem_cylinder, Finset.mem_Ico, and_imp, and_left_comm]

lemma good_depth_exists (B L : ℕ) : ∃ N, (1/2 : ℝ≥0∞) < addressLaw (runSet B L N) := by
  have hm : ∀ m, MeasurableSet (zeroRun B L m) := fun _ => cylinder_measurable _ _
  have hs : (∑' m, addressLaw (zeroRun B L m)) = ⊤ := by
    simp_rw [zeroRun_mass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)
  have hlim := measure_limsup_eq_one hm (zeroRun_indep B L) hs
  have hsubset : limsup (zeroRun B L) atTop ⊆ ⋃ N, runSet B L N := by
    intro w hw
    have hex : ∃ m, w ∈ zeroRun B L m := by
      rw [Filter.mem_limsup_iff_frequently_mem] at hw
      exact hw.exists
    obtain ⟨m,hm'⟩ := hex
    refine Set.mem_iUnion.mpr ⟨B+(m+1)*L, mem_runSet_iff.mpr ⟨B+m*L, by omega, ?_, ?_⟩⟩
    · rw [Nat.succ_mul]; omega
    · intro i hi hlt
      apply mem_cylinder.mp hm' i
      rw [Finset.mem_Ico, Nat.succ_mul]
      exact ⟨hi, by omega⟩
  have hm' : Monotone (runSet B L) := by
    intro N M hNM w hw
    obtain ⟨n,hn,hn',hr⟩ := mem_runSet_iff.mp hw
    exact mem_runSet_iff.mpr ⟨n,hn,hn'.trans hNM,hr⟩
  have hmass := (measure_mono (μ := addressLaw) hsubset)
  rw [hlim, hm'.measure_iUnion] at hmass
  exact lt_iSup_iff.mp ((by norm_num : (1/2 : ℝ≥0∞) < 1).trans_le hmass)

-- These radii cross the gap between the diameter of a child and the spacing of siblings.
def radius (n : ℕ) : ℝ := (3/2) * scale n

lemma radius_pos (n : ℕ) : 0 < radius n := mul_pos (by norm_num) (scale_pos n)

lemma radius_anti : Antitone radius := by
  intro n m hnm
  exact mul_le_mul_of_nonneg_left (scale_anti hnm) (by norm_num)

lemma radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  change Tendsto (fun n => (3/2 : ℝ) * scale n) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_const_nhds (x := (3/2 : ℝ))).mul scale_tendsto

def outer (x : Plane) (n : ℕ) : Set Plane := {y | radius n < ‖y-x‖}

lemma outer_measurable (x : Plane) (n : ℕ) : MeasurableSet (outer x n) := by
  exact measurableSet_lt measurable_const (by fun_prop)

def kernel (x y : Plane) : ℝ := (y 0-x 0) / ‖y-x‖^2

lemma kernel_measurable (x : Plane) : Measurable (kernel x) := by
  have h0 : Continuous (fun y : Plane => y 0) := PiLp.continuous_apply 2 _ 0
  unfold kernel
  fun_prop

def cutKernel (x : Plane) (n : ℕ) : Plane → ℝ :=
  (outer x n).indicator (kernel x)

def ringKernel (x : Plane) (n : ℕ) : Plane → ℝ :=
  (outer x (n+1) \ outer x n).indicator (kernel x)

lemma cut_measurable (x : Plane) (n : ℕ) : Measurable (cutKernel x n) :=
  (kernel_measurable x).indicator (outer_measurable x n)

lemma ring_measurable (x : Plane) (n : ℕ) : Measurable (ringKernel x n) :=
  (kernel_measurable x).indicator ((outer_measurable x _).diff (outer_measurable x _))

lemma ring_eq_sub (x y : Plane) (n : ℕ) :
    ringKernel x n y = cutKernel x (n+1) y - cutKernel x n y := by
  by_cases h : y ∈ outer x (n+1)
  · by_cases h' : y ∈ outer x n <;> simp [ringKernel, cutKernel, h, h']
  · have h' : y ∉ outer x n := by
      intro hz
      exact h ((radius_anti (Nat.le_succ n)).trans_lt hz)
    simp [ringKernel, cutKernel, h, h']

lemma kernel_bound (x y : Plane) {r : ℝ} (hr : 0 < r) (hy : r < ‖y-x‖) :
    ‖kernel x y‖ ≤ 1 / r := by
  have hp := hr.trans hy
  rw [Real.norm_eq_abs, kernel, abs_div, abs_of_nonneg (sq_nonneg ‖y-x‖)]
  calc
    _ ≤ ‖y-x‖ / ‖y-x‖^2 := div_le_div_of_nonneg_right (coord_le y x 0) (sq_nonneg _)
    _ = 1 / ‖y-x‖ := by field_simp
    _ ≤ 1 / r := one_div_le_one_div_of_le hr hy.le

lemma cut_bound (x y : Plane) (n : ℕ) : ‖cutKernel x n y‖ ≤ 1 / radius n := by
  by_cases hy : y ∈ outer x n
  · rw [cutKernel, indicator_of_mem hy]
    exact kernel_bound x y (radius_pos n) hy
  · rw [cutKernel, indicator_of_notMem hy, norm_zero]
    exact one_div_nonneg.mpr (radius_pos n).le

lemma ring_bound (x y : Plane) (n : ℕ) : ‖ringKernel x n y‖ ≤ 1 / radius (n+1) := by
  by_cases hy : y ∈ outer x (n+1) \ outer x n
  · rw [ringKernel, indicator_of_mem hy]
    exact kernel_bound x y (radius_pos _) hy.1
  · rw [ringKernel, indicator_of_notMem hy, norm_zero]
    exact one_div_nonneg.mpr (radius_pos (n+1)).le

lemma cut_integrable (μ : Measure Plane) [IsFiniteMeasure μ] (x : Plane) (n : ℕ) :
    Integrable (cutKernel x n) μ :=
  Integrable.of_bound (cut_measurable x n).aestronglyMeasurable _ (.of_forall fun y => cut_bound x y n)

lemma ring_integrable (μ : Measure Plane) [IsFiniteMeasure μ] (x : Plane) (n : ℕ) :
    Integrable (ringKernel x n) μ :=
  Integrable.of_bound (ring_measurable x n).aestronglyMeasurable _ (.of_forall fun y => ring_bound x y n)

def centerBox : Set Plane := {z | ∀ i, (3/8 : ℝ) ≤ z i ∧ z i ≤ 5/8}

def origin (w : Address) (n : ℕ) : Plane := WithLp.toLp 2 (start w n)

def sample (w : Address) (n : ℕ) (z : Plane) : Plane := origin w n + scale n • z

lemma sample_coord (w : Address) (n : ℕ) (z : Plane) (i : Fin 2) :
    sample w n z i = start w n i + scale n * z i := rfl

lemma sample_mem (w : Address) (n : ℕ) {z : Plane} (hz : z ∈ centerBox) :
    sample w n z ∈ box w n := by
  intro i
  rw [sample_coord]
  obtain ⟨hl,hr⟩ := hz i
  exact ⟨by nlinarith [mul_nonneg (scale_pos n).le (show 0 ≤ z i by linarith)],
    by nlinarith [mul_nonneg (scale_pos n).le (show 0 ≤ 1-z i by linarith)]⟩

lemma sample_away (w v : Address) (N n : ℕ) {z : Plane} (hz : z ∈ centerBox)
    (hn : N+2 ≤ n) : sample v N z ∈ outer (point w) n := by
  have hr := radius_anti hn
  by_cases hag : agree w v N
  · have hstart := start_eq hag 0
    obtain ⟨hx1,hx2⟩ := point_mem w (N+1) 0
    obtain ⟨hz1,hz2⟩ := hz 0
    simp only [start_succ, digit, scale_succ] at hx1 hx2
    rw [hstart] at hx1 hx2
    have hdist := coord_le (sample v N z) (point w) 0
    rw [sample_coord] at hdist
    have hlow : scale N / 8 ≤ ‖sample v N z - point w‖ := by
      cases hw : w N 0
      · simp [hw, bit] at hx1 hx2
        apply le_trans _ ((le_abs_self _).trans hdist)
        nlinarith [mul_nonneg (scale_pos N).le (sub_nonneg.mpr hz1)]
      · simp [hw, bit] at hx1 hx2
        apply le_trans _ ((neg_le_abs _).trans hdist)
        nlinarith [mul_nonneg (scale_pos N).le (sub_nonneg.mpr hz2)]
    change radius n < ‖sample v N z - point w‖
    unfold radius at hr ⊢
    rw [show N+2=N+1+1 by omega, scale_succ, scale_succ] at hr
    linarith [scale_pos N]
  · have hy := (trunc_equiv le_rfl (sample_mem v N hz)).2 hag
    exact (radius_anti (by omega : N ≤ n)).trans_lt hy

lemma old_sample_zero (w v : Address) (N n : ℕ) {z : Plane} (hz : z ∈ centerBox)
    (hn : N+2 ≤ n) : ringKernel (point w) n (sample v N z) = 0 := by
  apply indicator_of_notMem
  exact fun h => h.2 (sample_away w v N n hz hn)

lemma digit_measurable (n : ℕ) (i : Fin 2) : Measurable (fun w => digit w n i) :=
  (measurable_of_countable (fun c : Corner => (3 * scale (n+1)) * bit (c i))).comp
    (measurable_pi_apply n)

lemma point_measurable : Measurable point := by
  apply (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
  apply measurable_pi_lambda
  intro i
  exact Measurable.tsum (fun n => digit_measurable n i)

lemma origin_measurable (n : ℕ) : Measurable (fun w => origin w n) := by
  apply (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
  apply measurable_pi_lambda
  intro i
  exact Finset.measurable_fun_sum _ (fun k _ => digit_measurable k i)

lemma sample_measurable (n : ℕ) : Measurable (fun p : Address × Plane => sample p.1 n p.2) :=
  ((origin_measurable n).comp measurable_fst).add
    (show Measurable (fun p : Address × Plane => scale n • p.2) by fun_prop)

def targetLaw : Measure Plane := addressLaw.map point

instance : IsProbabilityMeasure targetLaw :=
  Measure.isProbabilityMeasure_map point_measurable.aemeasurable

-- A small set can meet only one cylinder at the level just before its mass bound.
lemma target_mass_bound {s : Set Plane} (hm : MeasurableSet s) (hs : Metric.ediam s ≠ ⊤) :
    targetLaw s ≤ 2 * Metric.ediam s := by
  classical
  by_contra! h
  have ht : targetLaw s ≤ 1 := (measure_mono (Set.subset_univ s)).trans_eq (by simp)
  have htop : targetLaw s ≠ ⊤ := ne_top_of_le_ne_top (by simp) ht
  have hpd : 2 * (Metric.ediam s).toReal < (targetLaw s).toReal := by
    have h' := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by simp) hs) htop).mpr h
    simpa [ENNReal.toReal_mul] using h'
  have hp : 0 < (targetLaw s).toReal :=
    lt_of_le_of_lt (by positivity) hpd
  have hex : ∃ n, scale n < (targetLaw s).toReal :=
    (scale_tendsto.eventually (gt_mem_nhds hp)).exists
  have hmin : scale (Nat.find hex) < (targetLaw s).toReal := Nat.find_spec hex
  have hneq : Nat.find hex ≠ 0 := by
    intro hz
    rw [hz, scale, pow_zero] at hmin
    exact (not_lt_of_ge (by simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) ht)) hmin
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n+1 := ⟨Nat.find hex-1, by omega⟩
  have hn' : (targetLaw s).toReal ≤ scale n := by
    apply le_of_not_gt
    exact Nat.find_min hex (by omega)
  have hexw : ∃ w, point w ∈ s := by
    by_contra! he
    have heq : point ⁻¹' s = ∅ := by ext w; simp [he w]
    have : targetLaw s = 0 := by rw [targetLaw, Measure.map_apply point_measurable hm, heq, measure_empty]
    simp [this] at hp
  obtain ⟨w, hw⟩ := hexw
  have hsub : point ⁻¹' s ⊆ cylinder w (Finset.range (n+1)) := by
    intro v hv
    rw [cylinder_range]
    intro k hk
    by_contra hd
    have hfirst : ∃ j, j < n+1 ∧ w j ≠ v j := ⟨k,hk,hd⟩
    let j := Nat.find hfirst
    have hj := Nat.find_spec hfirst
    have ha : agree w v j := by
      intro i hi
      by_contra hne
      exact Nat.find_min hfirst hi ⟨by omega, hne⟩
    have hlow := first_diff_dist ha hj.2 (point_mem w (j+1)) (point_mem v (j+1))
    have hle := scale_anti (show j ≤ n by unfold j; omega)
    have hed := Metric.edist_le_ediam_of_mem (show point v ∈ s from hv) hw
    have hef := ENNReal.toReal_mono hs hed
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm] at hef
    linarith
  have hpre := measure_mono (μ := addressLaw) hsub
  rw [← Measure.map_apply point_measurable hm, ← targetLaw, cylinder_mass, Finset.card_range] at hpre
  have hreal := ENNReal.toReal_mono (by simp : ((4 : ℝ≥0∞)⁻¹) ^ (n+1) ≠ ⊤) hpre
  have htord : (targetLaw s).toReal ≤ scale (n+1) := by
    simpa [ENNReal.toReal_pow, ENNReal.toReal_inv, scale, one_div] using hreal
  rw [hn] at hmin
  exact (not_lt_of_ge htord) hmin

lemma target_domination : ((2 : ℝ≥0∞)⁻¹) • targetLaw ≤ Measure.hausdorffMeasure 1 := by
  apply Measure.le_hausdorffMeasure _ _ 1 (by simp)
  intro s hs
  have hdiam : Metric.ediam (closure s) = Metric.ediam s := Metric.ediam_closure s
  have htop : Metric.ediam (closure s) ≠ ⊤ := by rw [hdiam]; exact ne_top_of_le_ne_top (by simp) hs
  have hb := (measure_mono (μ := targetLaw) subset_closure).trans
    (target_mass_bound isClosed_closure.measurableSet htop)
  rw [hdiam] at hb
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.rpow_one]
  exact (mul_le_mul_right hb _).trans_eq (by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul])

lemma target_ac : targetLaw ≪ Measure.hausdorffMeasure 1 := by
  intro s hs
  have h := (Measure.le_iff'.mp target_domination s).trans_eq hs
  rw [Measure.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp (le_zero_iff.mp h)).resolve_left (by norm_num)

lemma center_eq : centerBox =
    WithLp.ofLp ⁻¹' (Set.univ.pi (fun _ : Fin 2 => Icc (3/8 : ℝ) (5/8))) := by
  ext z
  change (∀ i, _ ≤ z i ∧ z i ≤ _) ↔ z.ofLp ∈ Set.univ.pi _
  rw [Set.mem_pi]
  simp only [Set.mem_univ, true_implies, Set.mem_Icc]

lemma center_measurable : MeasurableSet centerBox := by
  rw [center_eq]
  exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).preimage
    (WithLp.measurable_ofLp 2 (Fin 2 → ℝ))

lemma center_volume : (volume : Measure Plane) centerBox = (1/16 : ℝ≥0∞) := by
  rw [center_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).nullMeasurableSet,
    volume_pi, Measure.pi_pi, Fin.prod_univ_two, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  rw [show (5 / 8 - 3 / 8 : ℝ) * (5 / 8 - 3 / 8) = 1 / 16 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

def centerLaw : Measure Plane := (16 : ℝ≥0∞) • volume.restrict centerBox

instance : IsProbabilityMeasure centerLaw where
  measure_univ := by
    rw [centerLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, center_volume]
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

lemma ae_center : ∀ᵐ z ∂centerLaw, z ∈ centerBox := by
  rw [centerLaw]
  exact (ae_restrict_mem center_measurable).filter_mono
    (Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.rfl) _).ae_le

-- Spread the mass of each depth-n square in its central gap, away from deeper squares.
def sourceLaw (n : ℕ) : Measure Plane :=
  (addressLaw.prod centerLaw).map (fun p => sample p.1 n p.2)

instance (n : ℕ) : IsProbabilityMeasure (sourceLaw n) :=
  Measure.isProbabilityMeasure_map (sample_measurable n).aemeasurable

lemma homothety_ac (a : Plane) (r : ℝ) (hr : 0 < r) :
    (volume : Measure Plane).map (fun z => a + r • z) ≪ volume := by
  change Measure.map ((fun y : Plane => a + y) ∘ (fun z : Plane => r • z)) volume ≪ volume
  have h₁ : Measurable (fun z : Plane => r • z) := by fun_prop
  have h₂ : Measurable (fun y : Plane => a+y) := by fun_prop
  rw [← Measure.map_map h₂ h₁, Measure.map_addHaar_smul _ hr.ne',
    Measure.map_smul, map_add_left_eq_self]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

lemma source_ac (n : ℕ) : sourceLaw n ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hzero
  rw [sourceLaw, Measure.map_apply (sample_measurable n) hs,
    Measure.prod_apply (hs.preimage (sample_measurable n))]
  have hpre (w : Address) : centerLaw ((fun z => sample w n z) ⁻¹' s) = 0 := by
    have hm : Measurable (fun z => sample w n z) := by unfold sample; fun_prop
    have h := homothety_ac (origin w n) (scale n) (scale_pos n) (s := s) hzero
    change (volume : Measure Plane).map (fun z => sample w n z) s = 0 at h
    rw [Measure.map_apply hm hs] at h
    rw [centerLaw, Measure.smul_apply, smul_eq_mul,
      le_zero_iff.mp ((Measure.le_iff'.mp (Measure.restrict_le_self (s := centerBox)) _).trans_eq h), mul_zero]
  simp only [Set.preimage_preimage, hpre, lintegral_zero]

lemma agree_succ (w v : Address) (n : ℕ) :
    agree w v (n+1) ↔ agree w v n ∧ w n = v n := by
  constructor
  · intro h
    exact ⟨agree_mono (Nat.le_succ n) h, h n (by omega)⟩
  · rintro ⟨h,he⟩ k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact h k hlt
    · exact he

def nextCylinder (w : Address) (n : ℕ) (c : Corner) : Set Address :=
  cylinder (Function.update w n c) (Finset.range (n+1))

lemma mem_nextCylinder {w v : Address} {n : ℕ} {c : Corner} :
    v ∈ nextCylinder w n c ↔ agree w v n ∧ v n = c := by
  rw [nextCylinder, cylinder_range]
  change agree _ _ _ ↔ _
  rw [agree_succ]
  constructor
  · rintro ⟨ha,hc⟩
    exact ⟨fun k hk => by simpa [Function.update_of_ne (Nat.ne_of_lt hk)] using ha k hk,
      by simpa using hc.symm⟩
  · rintro ⟨ha,hc⟩
    exact ⟨fun k hk => by simpa [Function.update_of_ne (Nat.ne_of_lt hk)] using ha k hk,
      by simpa using hc.symm⟩

def rightCorner : Corner := ![true, false]
def upCorner : Corner := ![false, true]

lemma corner_cases (c : Corner) (hneq : c ≠ fun _ => false) (hc : c 0 = false) :
    c = upCorner := by
  have huv : c 1 = true := by
    cases h : c 1
    · exfalso
      apply hneq
      funext i
      fin_cases i <;> assumption
    · rfl
  funext i
  fin_cases i
  · exact hc
  · exact huv

lemma ring_membership (w v : Address) {n N : ℕ} (hN : n+1 ≤ N)
    {y : Plane} (hy : y ∈ box v N) :
    y ∈ outer (point w) (n+1) \ outer (point w) n ↔
      agree w v n ∧ w n ≠ v n := by
  change (radius (n+1) < ‖y - point w‖ ∧ ¬radius n < ‖y - point w‖) ↔ _
  rw [radius, radius, trunc_equiv hN hy, trunc_equiv (by omega : n ≤ N) hy, agree_succ]
  tauto

lemma box_sq_le {w : Address} {n : ℕ} {x y : Plane}
    (hx : x ∈ box w n) (hy : y ∈ box w n) :
    ‖y-x‖^2 ≤ 2 * scale n ^ 2 := by
  have hh (i : Fin 2) : |y i - x i| ≤ scale n := by
    rw [abs_le]
    obtain ⟨hl, hr⟩ := hx i
    obtain ⟨hl', hr'⟩ := hy i
    exact ⟨by linarith, by linarith⟩
  have hsq (i : Fin 2) : (y i - x i)^2 ≤ scale n^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh i) 2
  rw [norm_sq]
  linarith [hsq 0, hsq 1]

-- Two zero digits put the target near the left edge. The lower bound from a right
-- sibling outweighs the possible negative contribution from the upper left sibling.
lemma kernel_right (w v : Address) {n N : ℕ} {y : Plane}
    (hN : n+1 ≤ N) (hy : y ∈ box v N) (ha : agree w v n)
    (hw : w n = zeroAddress n) (hw' : w (n+1) = zeroAddress (n+1)) (hv : v n 0 = true) :
    (5/16) / scale n ≤ kernel (point w) y := by
  have hy' := box_mono v hN hy
  have hdist : scale n / 2 ≤ ‖y - point w‖ := first_diff_dist ha
    (by intro he; have he' := congrFun (hw.symm.trans he) 0; simp [zeroAddress,hv] at he')
    (point_mem w (n+1)) hy'
  have hden : 0 < ‖y-point w‖^2 := by
    have hn : 0 < ‖y-point w‖ := (half_pos (scale_pos n)).trans_le hdist
    positivity
  have hsq := box_sq_le (point_mem w n) (box_eq ha ▸ box_mono v (by omega : n ≤ N) hy)
  have hx := (point_mem w (n+2) 0).2
  have hy0 := (hy' 0).1
  rw [show n+2=n+1+1 by omega, start_succ, start_succ] at hx
  simp [digit, hw, hw', zeroAddress, bit, scale_succ] at hx
  rw [start_succ, ← start_eq ha 0] at hy0
  simp [digit, hv, bit, scale_succ] at hy0
  apply (le_div_iff₀ hden).mpr
  have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (5/16)/scale n from div_nonneg (by norm_num) (scale_pos n).le)
  have he : (5/16)/scale n * (2 * scale n^2) = 5/8 * scale n := by
    field_simp [(scale_pos n).ne']; ring
  rw [he] at hm
  linarith [scale_pos n]

lemma kernel_left (w v : Address) {n N : ℕ} {y : Plane}
    (hN : n+1 ≤ N) (hy : y ∈ box v N) (ha : agree w v n)
    (hw : w n = zeroAddress n) (hw' : w (n+1) = zeroAddress (n+1)) (hd : w n ≠ v n) :
    -(1/4) / scale n ≤ kernel (point w) y := by
  have hy' := box_mono v hN hy
  have hdist := first_diff_dist ha hd (point_mem w (n+1)) hy'
  have hn : 0 < ‖y-point w‖ := (half_pos (scale_pos n)).trans_le hdist
  have hden : 0 < ‖y-point w‖^2 := by positivity
  have hsq := pow_le_pow_left₀ (half_pos (scale_pos n)).le hdist 2
  have hx := (point_mem w (n+2) 0).2
  have hy0 := ((box_mono v (by omega : n ≤ N) hy) 0).1
  rw [show n+2=n+1+1 by omega, start_succ, start_succ] at hx
  simp [digit, hw, hw', zeroAddress, bit, scale_succ] at hx
  rw [← start_eq ha 0] at hy0
  apply (le_div_iff₀ hden).mpr
  have hm := mul_le_mul_of_nonpos_left hsq
    (show -(1/4)/scale n ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (scale_pos n).le)
  have he : -(1/4)/scale n * (scale n/2)^2 = - (scale n / 16) := by
    field_simp [(scale_pos n).ne']; ring
  rw [he] at hm
  linarith

lemma ring_point_bound (w v : Address) {n N : ℕ} {y : Plane}
    (hN : n+1 ≤ N) (hy : y ∈ box v N)
    (hw : w n = zeroAddress n) (hw' : w (n+1) = zeroAddress (n+1)) :
    (nextCylinder w n rightCorner).indicator (fun _ => (5/16)/scale n) v +
      (nextCylinder w n upCorner).indicator (fun _ => -(1/4)/scale n) v
      ≤ ringKernel (point w) n y := by
  by_cases hR : v ∈ nextCylinder w n rightCorner
  · obtain ⟨ha,hv⟩ := mem_nextCylinder.mp hR
    have hfalse : v ∉ nextCylinder w n upCorner := by
      intro h
      have h' := congrFun (hv.symm.trans (mem_nextCylinder.mp h).2) 0
      contradiction
    have hd : w n ≠ v n := by
      intro he
      have h' := congrFun (hw.symm.trans (he.trans hv)) 0
      contradiction
    rw [indicator_of_mem hR, indicator_of_notMem hfalse, add_zero, ringKernel,
      indicator_of_mem ((ring_membership w v hN hy).mpr ⟨ha,hd⟩)]
    exact kernel_right w v hN hy ha hw hw' (by rw [hv]; rfl)
  · by_cases hU : v ∈ nextCylinder w n upCorner
    · obtain ⟨ha,hv⟩ := mem_nextCylinder.mp hU
      have hd : w n ≠ v n := by
        intro he
        have h' := congrFun (hw.symm.trans (he.trans hv)) 1
        contradiction
      rw [indicator_of_notMem hR, indicator_of_mem hU, zero_add, ringKernel,
        indicator_of_mem ((ring_membership w v hN hy).mpr ⟨ha,hd⟩)]
      exact kernel_left w v hN hy ha hw hw' hd
    · rw [indicator_of_notMem hR, indicator_of_notMem hU, add_zero]
      by_cases h : y ∈ outer (point w) (n+1) \ outer (point w) n
      · obtain ⟨ha, hd⟩ := (ring_membership w v hN hy).mp h
        have hbit : v n 0 = true := by
          cases hv : v n 0
          · exact (hU (mem_nextCylinder.mpr
              ⟨ha,corner_cases (v n) (fun he => hd (hw.trans he.symm)) hv⟩)).elim
          · rfl
        rw [ringKernel, indicator_of_mem h]
        exact (div_nonneg (by norm_num : (0:ℝ) ≤ 5/16) (scale_pos n).le).trans
          (kernel_right w v hN hy ha hw hw' hbit)
      · rw [ringKernel, indicator_of_notMem h]

lemma ae_center_prod : ∀ᵐ p ∂addressLaw.prod centerLaw, p.2 ∈ centerBox :=
  (Measure.ae_prod_iff_ae_ae (center_measurable.preimage measurable_snd)).2
    (.of_forall fun _ => ae_center)

lemma source_ring_integral (w : Address) (n N : ℕ) :
    (∫ y, ringKernel (point w) n y ∂sourceLaw N) =
      ∫ p, ringKernel (point w) n (sample p.1 N p.2) ∂addressLaw.prod centerLaw := by
  rw [sourceLaw, integral_map (sample_measurable N).aemeasurable (ring_measurable _ _).aestronglyMeasurable]

lemma source_earlier_zero (w : Address) {n N : ℕ} (hn : N+2 ≤ n) :
    (∫ y, ringKernel (point w) n y ∂sourceLaw N) = 0 := by
  rw [source_ring_integral]
  calc
    _ = ∫ _ : Address × Plane, (0 : ℝ) ∂addressLaw.prod centerLaw :=
      integral_congr_ae (ae_center_prod.mono fun p hp => old_sample_zero w p.1 N n hp hn)
    _ = 0 := integral_zero _ _

lemma nextCylinder_mass (w : Address) (n : ℕ) (c : Corner) :
    (addressLaw (nextCylinder w n c)).toReal = scale (n+1) := by
  rw [nextCylinder, cylinder_mass, Finset.card_range]
  simp [ENNReal.toReal_pow, ENNReal.toReal_inv, scale, one_div]

lemma source_later_bound (w : Address) {n N : ℕ} (hN : n+1 ≤ N)
    (hw : w n = zeroAddress n) (hw' : w (n+1) = zeroAddress (n+1)) :
    (1/64 : ℝ) ≤ ∫ y, ringKernel (point w) n y ∂sourceLaw N := by
  rw [source_ring_integral]
  let R := nextCylinder w n rightCorner ×ˢ (univ : Set Plane)
  let U := nextCylinder w n upCorner ×ˢ (univ : Set Plane)
  have hR : MeasurableSet R := (cylinder_measurable _ _).prod MeasurableSet.univ
  have hU : MeasurableSet U := (cylinder_measurable _ _).prod MeasurableSet.univ
  let a : ℝ := (5/16)/scale n
  let b : ℝ := -(1/4)/scale n
  have hRi : Integrable (R.indicator fun _ => a) (addressLaw.prod centerLaw) :=
    (integrable_const a).indicator hR
  have hUi : Integrable (U.indicator fun _ => b) (addressLaw.prod centerLaw) :=
    (integrable_const b).indicator hU
  have hint : Integrable (fun (p : Address × Plane) => ringKernel (point w) n (sample p.1 N p.2))
      (addressLaw.prod centerLaw) :=
    Integrable.of_bound ((ring_measurable _ _).comp (sample_measurable N)).aestronglyMeasurable
      _ (.of_forall fun p => ring_bound (point w) (sample p.1 N p.2) n)
  have hm := integral_mono_ae (hRi.add hUi) hint (ae_center_prod.mono (fun p hp => by
    have h := ring_point_bound w p.1 hN (sample_mem p.1 N hp) hw hw'
    change R.indicator (fun _ => a) p + U.indicator (fun _ => b) p ≤ _
    by_cases hpR : p.1 ∈ nextCylinder w n rightCorner <;>
      by_cases hpU : p.1 ∈ nextCylinder w n upCorner <;>
      simpa [a, b, R, U, Set.indicator, hpR, hpU] using h))
  change (∫ p, R.indicator (fun _ => a) p + U.indicator (fun _ => b) p
    ∂addressLaw.prod centerLaw) ≤ _ at hm
  rw [integral_add hRi hUi, integral_indicator_const _ hR, integral_indicator_const _ hU] at hm
  simp only [measureReal_def, R, U, Measure.prod_prod, measure_univ, mul_one,
    nextCylinder_mass, smul_eq_mul] at hm
  have he : scale (n+1)*a + scale (n+1)*b = (1/64 : ℝ) := by
    rw [scale_succ]
    dsimp [a,b]
    field_simp [(scale_pos n).ne']
    ring
  simpa only [he] using hm

def weight (k : ℕ) : ℝ := (1/2)^k

lemma weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity

lemma weight_summable : Summable weight :=
  summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)

def runLength (k : ℕ) : ℕ := 64 * 2^k + 1

-- Leave enough room between selected depths for an all-zero run with probability
-- greater than one half.
def level : ℕ → ℕ
  | 0 => 0
  | k+1 => Classical.choose (good_depth_exists (level k + 2) (runLength k))

def testSet (k : ℕ) : Set Address := runSet (level k+2) (runLength k) (level (k+1))

lemma testSet_large (k : ℕ) : (1/2 : ℝ≥0∞) < addressLaw (testSet k) := by
  unfold testSet
  rw [level]
  exact Classical.choose_spec (good_depth_exists _ _)

lemma level_step (k : ℕ) : level k + 2 ≤ level (k+1) := by
  have hn : (testSet k).Nonempty := by
    by_contra! h
    simpa [h] using testSet_large k
  obtain ⟨w,hw⟩ := hn
  obtain ⟨n,hn,hn',_⟩ := mem_runSet_iff.mp hw
  omega

lemma level_mono : Monotone level :=
  monotone_nat_of_le_succ (fun k => (Nat.le_add_right _ _).trans (level_step k))

lemma index_le_level (k : ℕ) : k ≤ level k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := level_step k
    omega

def component (k : ℕ) : Measure Plane :=
  ENNReal.ofReal (weight k) • sourceLaw (level (k+1))

-- Earlier components vanish on the selected annuli. Each later component gives a
-- positive contribution, so the component at the selected depth already suffices.
def inputLaw : Measure Plane := Measure.sum component

instance : IsFiniteMeasure inputLaw where
  measure_univ_lt_top := by
    rw [inputLaw, Measure.sum_apply _ MeasurableSet.univ]
    simp only [component, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (weight_pos k).le) weight_summable]
    exact ENNReal.ofReal_lt_top

lemma input_ac : inputLaw ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [inputLaw, Measure.sum_apply _ hs]
  simp [component, source_ac _ hz]

lemma input_ring_integral (w : Address) (n : ℕ) :
    (∫ y, ringKernel (point w) n y ∂inputLaw) =
      ∑' k, weight k * (∫ y, ringKernel (point w) n y ∂sourceLaw (level (k+1))) := by
  have hi := ring_integrable inputLaw (point w) n
  change Integrable _ (Measure.sum component) at hi
  rw [inputLaw, integral_sum_measure hi]
  congr 1
  funext k
  simp [component, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (weight_pos k).le]

lemma source_ring_summable (w : Address) (n : ℕ) :
    Summable (fun k => weight k * (∫ y, ringKernel (point w) n y ∂sourceLaw (level (k+1)))) := by
  apply Summable.of_norm_bounded (weight_summable.mul_right (1 / radius (n+1)))
  intro k
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (weight_pos k)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos k).le
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const
    (μ := sourceLaw (level (k+1))) (.of_forall fun y => ring_bound (point w) y n)

lemma input_ring_bound (w : Address) {k n : ℕ}
    (hstart : level k+2 ≤ n) (hend : n+1 ≤ level (k+1))
    (hw : w n = zeroAddress n) (hw' : w (n+1) = zeroAddress (n+1)) :
    weight k / 64 ≤ ∫ y, ringKernel (point w) n y ∂inputLaw := by
  rw [input_ring_integral]
  have hin (j : ℕ) :
      0 ≤ weight j * (∫ y, ringKernel (point w) n y ∂sourceLaw (level (j+1))) := by
    by_cases hj : j < k
    · have hstep := level_mono (show j+1 ≤ k by omega)
      rw [source_earlier_zero w (show level (j+1)+2 ≤ n by omega), mul_zero]
    · have hb := source_later_bound w
        (hend.trans (level_mono (show k+1 ≤ j+1 by omega))) hw hw'
      exact mul_nonneg (weight_pos j).le (by linarith)
  calc
    _ = weight k * (1/64) := by ring
    _ ≤ weight k * (∫ y, ringKernel (point w) n y ∂sourceLaw (level (k+1))) :=
      mul_le_mul_of_nonneg_left (source_later_bound w hend hw hw') (weight_pos k).le
    _ ≤ _ := (source_ring_summable w n).le_tsum k (fun i _ => hin i)

def density (y : Plane) : ℝ := (inputLaw.rnDeriv volume y).toReal

lemma density_integrable : Integrable density := Measure.integrable_toReal_rnDeriv

def truncAt (w : Address) (n : ℕ) : ℝ :=
  OMA.S_mo_484945.truncated 0 density (point w) (radius n)

lemma truncAt_integral (w : Address) (n : ℕ) :
    truncAt w n = ∫ y, cutKernel (point w) n y ∂inputLaw := by
  change (∫ y in outer (point w) n, density y *
    (y 0 - point w 0) / ‖point w - y‖^2) = _
  rw [← integral_indicator (outer_measurable _ _), ← integral_rnDeriv_smul input_ac]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ outer (point w) n
  · rw [indicator_of_mem hy]
    change _ = density y * cutKernel (point w) n y
    rw [cutKernel, indicator_of_mem hy, kernel, norm_sub_rev (point w) y, mul_div_assoc]
  · rw [indicator_of_notMem hy]
    change 0 = density y * cutKernel (point w) n y
    rw [cutKernel, indicator_of_notMem hy, mul_zero]

lemma truncAt_difference (w : Address) (n : ℕ) :
    truncAt w (n+1) - truncAt w n = ∫ y, ringKernel (point w) n y ∂inputLaw := by
  rw [truncAt_integral, truncAt_integral,
    ← integral_sub (cut_integrable _ _ _) (cut_integrable _ _ _)]
  exact integral_congr_ae (.of_forall fun y => (ring_eq_sub (point w) y n).symm)

lemma run_gain (w : Address) {k : ℕ} (hw : w ∈ testSet k) :
    ∃ a b : ℕ, level k + 2 ≤ a ∧ a ≤ b ∧ 1 ≤ truncAt w b - truncAt w a := by
  obtain ⟨a,ha,hend,hr⟩ := mem_runSet_iff.mp hw
  let L := 64 * 2^k
  have hL : a + (L+1) ≤ level (k+1) := hend
  have hsum (m : ℕ) (hm : m ≤ L) :
      (m:ℝ) * (weight k / 64) ≤ truncAt w (a+m) - truncAt w a := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hne : a+(m+1) = a+m+1 := by omega
      have h := input_ring_bound w (show level k+2 ≤ a+m by omega)
        (show a+m+1 ≤ level (k+1) by omega)
        (hr (a+m) (by omega) (show a+m < a+L+1 by omega))
        (hr (a+m+1) (by omega) (show a+m+1 < a+L+1 by omega))
      rw [← truncAt_difference] at h
      have h' := ih (by omega)
      rw [Nat.cast_succ, add_mul, one_mul, hne]
      linarith
  refine ⟨a, a+L, ha, by omega, ?_⟩
  have he : (L:ℝ) * (weight k / 64) = 1 := by
    dsimp [L, weight]
    rw [Nat.cast_mul, Nat.cast_pow, div_pow]
    norm_num
    field_simp
  exact he ▸ hsum L le_rfl

def tails (m : ℕ) : Set Address := ⋃ k : ℕ, ⋃ (_ : m ≤ k), testSet k

lemma tails_measurable (m : ℕ) : MeasurableSet (tails m) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => runSet_measurable _ _ _

lemma tails_anti : Antitone tails := by
  intro n m hnm w hw
  simp only [tails, Set.mem_iUnion] at hw ⊢
  obtain ⟨k,hk,hw'⟩ := hw
  exact ⟨k,hnm.trans hk,hw'⟩

lemma infinitely_many_large : (1/2 : ℝ≥0∞) ≤ addressLaw (⋂ m, tails m) := by
  rw [tails_anti.measure_iInter (fun m => (tails_measurable m).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  apply le_iInf
  intro m
  exact (testSet_large m).le.trans (measure_mono (by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨le_rfl, hw⟩⟩))

lemma no_limit_on_runs (w : Address) (hw : w ∈ ⋂ m, tails m) (l : ℝ) :
    ¬ Tendsto (OMA.S_mo_484945.truncated 0 density (point w))
      (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  intro ht
  have hr : Tendsto radius atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_tendsto, .of_forall radius_pos⟩
  have hconv : Tendsto (truncAt w) atTop (𝓝 l) := ht.comp hr
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hconv.eventually (Metric.ball_mem_nhds l (by norm_num : 0 < (1/2:ℝ))))
  have hgood := Set.mem_iInter.mp hw M
  simp only [tails, Set.mem_iUnion] at hgood
  obtain ⟨k,hk,hgood⟩ := hgood
  obtain ⟨a,b,ha,hab,hgain⟩ := run_gain w hgood
  have haM : M ≤ a := by have hl := index_le_level k; omega
  have hbM : M ≤ b := haM.trans hab
  have hca := hM a haM
  have hcb := hM b hbM
  change dist (truncAt w a) l < _ at hca
  change dist (truncAt w b) l < _ at hcb
  rw [Real.dist_eq] at hca hcb
  linarith [neg_abs_le (truncAt w a - l), le_abs_self (truncAt w b - l)]

lemma density_bad :
    ¬ (∀ᵐ x ∂Measure.hausdorffMeasure (1:ℝ),
      ∃ l : ℝ, Tendsto (OMA.S_mo_484945.truncated 0 density x)
        (𝓝[>] (0 : ℝ)) (𝓝 l)) := by
  intro h
  have hh := ae_of_ae_map point_measurable.aemeasurable (target_ac.ae_le h)
  rw [ae_iff] at hh
  have hz : addressLaw (⋂ m, tails m) = 0 := by
    apply measure_mono_null _ hh
    intro w hw
    rintro ⟨l,hl⟩
    exact no_limit_on_runs w hw l hl
  have how := infinitely_many_large
  rw [hz] at how
  norm_num at how

end
end Mo484945

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484945.main) := by
  intro h
  exact Mo484945.density_bad (by simpa using h 1 0 Mo484945.density Mo484945.density_integrable)
