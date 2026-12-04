import OMAReductions.R_Erdos101_erdos_101_R58

/- References:
None beyond Mathlib and the parent reduction.
-/

open EuclideanGeometry

private theorem heron_polynomial (A B C : ℝ²) :
    let a₂ := (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2
    let b₂ := (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2
    let c₂ := (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2
    4 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 =
      2 * (a₂ * b₂ + b₂ * c₂ + c₂ * a₂) - (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2) := by
  dsimp
  ring

private theorem dist_lineMap_of_le (p q : ℝ²) {s t : ℝ} (hst : s ≤ t) :
    dist (AffineMap.lineMap p q s) (AffineMap.lineMap p q t) = (t - s) * dist p q := by
  have hd : AffineMap.lineMap p q t - AffineMap.lineMap p q s = (t - s) • (q - p) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_smul]
    abel
  rw [dist_comm (AffineMap.lineMap p q s), dist_eq_norm, hd, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hst), ← dist_eq_norm, dist_comm q p]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58.H1 := by
  refine ⟨heron_polynomial, ?_⟩
  intro S B hB L hL
  constructor
  · intro X Y Z hX hY hZ
    have hdet :
        (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
      by_cases hXY : X = Y
      · simp [hXY]
      have hz : Z ∈ line[ℝ, X, Y] := by
        rw [OMA.R_Erdos101_erdos_101_R58.line_through (hB L hL) hX hY hXY]
        exact hZ
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
      rw [← ht]
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h := heron_polynomial X Y Z
    dsimp at h ⊢
    rw [hdet] at h
    symm
    apply sub_eq_zero.mp
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using h.symm
  · intro p₀ p₁ p₂ p₃ r₁ r₂ _ _ h₀₁ h₁₂ h₂₃ hp₁ hp₂
    subst p₁
    subst p₂
    have hd₀₁ := dist_lineMap_of_le p₀ p₃ h₀₁
    have hd₁₂ := dist_lineMap_of_le p₀ p₃ h₁₂
    have hd₂₃ := dist_lineMap_of_le p₀ p₃ h₂₃
    have hd₀₂ := dist_lineMap_of_le p₀ p₃ (h₀₁.trans h₁₂)
    have hd₁₃ := dist_lineMap_of_le p₀ p₃ (h₁₂.trans h₂₃)
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero]
      at hd₀₁ hd₂₃ hd₀₂ hd₁₃
    rw [hd₀₁, hd₁₂, hd₂₃, hd₀₂, hd₁₃]
    constructor <;> ring
