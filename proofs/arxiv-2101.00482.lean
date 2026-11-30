import OMAStatements.S_arxiv_2101_00482

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00482.main := by
  intro k ι _ _ w e F hF
  have hEuler := hF.sum_weight_X_mul_pderiv
  refine ⟨hEuler, fun he ↦ ?_⟩
  let J : Ideal (MvPolynomial ι k) := Ideal.span (Set.range fun i ↦ pderiv i F)
  have hDegree : e • F ∈ J := by
    rw [← hEuler]
    apply Ideal.sum_mem
    intro i _
    rw [nsmul_eq_mul]
    exact J.mul_mem_left _ (J.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩))
  have hFMem : F ∈ J := by
    rw [← Nat.cast_smul_eq_nsmul k, Algebra.smul_def] at hDegree
    change C (e : k) * F ∈ J at hDegree
    have h := J.mul_mem_left (C ((e : k)⁻¹)) hDegree
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at h
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact hFMem
    · exact Ideal.subset_span hp
  · exact Ideal.span_mono (Set.subset_insert _ _)
