import OMAStatements.S_arxiv_2010_05596

-- Problem: arxiv-2010.05596 (statement written in this run, statements/arxiv-2010.05596.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_2010_05596

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_05596.main := by
  intro a b hab
  have hmass : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring]
    exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hab))
      (right_ne_zero_of_mul hab)
  have hcurve (x y : ℂ) (hx : x ≠ 0) (hx₁ : x ≠ 1) :
      (x, y) ∈ spectralCurve a b ↔
        x * (((x - 1) * y) ^ 2 - b ^ 2) = a ^ 2 - b ^ 2 := by
    have hx₁' : x - 1 ≠ 0 := sub_ne_zero.mpr hx₁
    change (x ≠ 0 ∧ x ≠ 1 ∧
      y ^ 2 = (b ^ 2 * x - (b ^ 2 - a ^ 2)) / (x * (x - 1) ^ 2)) ↔ _
    rw [and_iff_right hx, and_iff_right hx₁, eq_div_iff (mul_ne_zero hx (pow_ne_zero _ hx₁'))]
    constructor <;> intro h <;> linear_combination h
  have forward (z : ℂ) (hz : z ∈ parameterDomain a b) :
      parametrization a b z ∈ spectralCurve a b ∧ parameter (parametrization a b z) = z := by
    have ha : z ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr hz.1
    have hb : z ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hz.2
    let x := (a ^ 2 - b ^ 2) / (z ^ 2 - b ^ 2)
    let y := -(z * (z ^ 2 - b ^ 2)) / (z ^ 2 - a ^ 2)
    have hx : x ≠ 0 := div_ne_zero hmass hb
    have hxprod : x * (z ^ 2 - b ^ 2) = a ^ 2 - b ^ 2 :=
      div_mul_cancel₀ _ hb
    have hxsub : x - 1 = -(z ^ 2 - a ^ 2) / (z ^ 2 - b ^ 2) := by
      dsimp [x]
      field_simp
      ring
    have hx₁ : x ≠ 1 := sub_ne_zero.mp (hxsub ▸ div_ne_zero (neg_ne_zero.mpr ha) hb)
    have hinv : (x - 1) * y = z := by
      rw [hxsub]
      dsimp [y]
      field_simp
    change (x, y) ∈ spectralCurve a b ∧ (x - 1) * y = z
    exact ⟨(hcurve x y hx hx₁).mpr (by rw [hinv]; exact hxprod), hinv⟩
  have backward (p : ℂ × ℂ) (hp : p ∈ spectralCurve a b) :
      parameter p ∈ parameterDomain a b ∧ parametrization a b (parameter p) = p := by
    obtain ⟨x, y⟩ := p
    have hx : x ≠ 0 := hp.1
    have hx₁ : x ≠ 1 := hp.2.1
    let z := (x - 1) * y
    have h : x * (z ^ 2 - b ^ 2) = a ^ 2 - b ^ 2 := (hcurve x y hx hx₁).mp hp
    have hsub : (x - 1) * (z ^ 2 - b ^ 2) = -(z ^ 2 - a ^ 2) := by
      linear_combination h
    have hb : z ^ 2 - b ^ 2 ≠ 0 := by
      intro hz
      apply hmass
      simpa [hz] using h.symm
    have ha : z ^ 2 - a ^ 2 ≠ 0 := by
      intro hz
      exact mul_ne_zero (sub_ne_zero.mpr hx₁) hb (by simpa [hz] using hsub)
    change (z ^ 2 ≠ a ^ 2 ∧ z ^ 2 ≠ b ^ 2) ∧
      ((a ^ 2 - b ^ 2) / (z ^ 2 - b ^ 2), -(z * (z ^ 2 - b ^ 2)) / (z ^ 2 - a ^ 2)) = (x, y)
    refine ⟨⟨sub_ne_zero.mp ha, sub_ne_zero.mp hb⟩, Prod.ext ?_ ?_⟩
    · exact (div_eq_iff hb).mpr h.symm
    · apply (div_eq_iff ha).mpr
      change -(((x - 1) * y) * (z ^ 2 - b ^ 2)) = y * (z ^ 2 - a ^ 2)
      linear_combination -y * hsub
  have hinv : Set.InvOn parameter (parametrization a b) (parameterDomain a b)
      (spectralCurve a b) := ⟨fun z hz => (forward z hz).2, fun p hp => (backward p hp).2⟩
  refine ⟨hinv.bijOn (fun z hz => (forward z hz).1) (fun p hp => (backward p hp).1),
    hinv, ?_, ?_, ?_⟩
  · intro z hz
    have hid : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
    have ha : AnalyticAt ℂ (fun w : ℂ => w ^ 2 - a ^ 2) z :=
      (hid.pow 2).sub analyticAt_const
    have hb : AnalyticAt ℂ (fun w : ℂ => w ^ 2 - b ^ 2) z :=
      (hid.pow 2).sub analyticAt_const
    exact (analyticAt_const.div hb (sub_ne_zero.mpr hz.2)).prod
      ((hid.mul hb).neg.div ha (sub_ne_zero.mpr hz.1))
  · intro p _
    unfold parameter
    exact (analyticAt_fst.sub analyticAt_const).mul analyticAt_snd
  · intro z _
    simp [parametrization, neg_div]
