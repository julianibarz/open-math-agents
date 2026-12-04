import OMAReductions.R_Erdos101_erdos_101_R60
/- References:
None beyond Mathlib.
-/

open EuclideanGeometry AffineSubspace

private lemma median_mem {L : AffineSubspace ℝ ℝ²} {P Q : ℝ²}
    (hP : P ∈ L) (hQ : Q ∈ L) (t : ℝ) : AffineMap.lineMap P Q t ∈ L :=
  (affineSpan_pair_le_of_mem_of_mem hP hQ) (AffineMap.lineMap_mem_affineSpan_pair t P Q)

private lemma median_coord (P Q : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap P Q t i = (1 - t) * P i + t * Q i := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60.H1 := by
  intro S lines hlines L₁ hl₁ L₂ hl₂ L₃ hl₃ A B C M₁ M₂ M₃ G A' B' C'
    hA hM₁ hB hM₂ hC hM₃
  have gB : G = AffineMap.lineMap B M₂ (2 / 3 : ℝ) := by
    apply PiLp.ext
    intro i
    simp only [G, M₁, M₂, median_coord]
    ring
  have gC : G = AffineMap.lineMap C M₃ (2 / 3 : ℝ) := by
    apply PiLp.ext
    intro i
    simp only [G, M₁, M₃, median_coord]
    ring
  have lengths :
      dist A G = 2 * dist G M₁ ∧
      dist A G * dist M₁ A' = dist G M₁ * dist A A' := by
    constructor <;>
      simp only [G, A', dist_left_lineMap, dist_lineMap_right, dist_right_lineMap,
        Real.norm_eq_abs] <;> norm_num <;> ring
  refine ⟨median_mem hA hM₁ _, ?_, ?_, median_mem hA hM₁ _, median_mem hB hM₂ _,
    median_mem hC hM₃ _, gB, gC, ?_, ?_, ?_, ?_, ?_, ?_, lengths⟩
  · rw [gB]
    exact median_mem hB hM₂ _
  · rw [gC]
    exact median_mem hC hM₃ _
  all_goals
    try (apply PiLp.ext; intro i)
    simp only [G, A', B', C', M₁, M₂, M₃, median_coord]
    ring
