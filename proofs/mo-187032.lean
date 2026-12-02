import OMAStatements.S_mo_187032
/- References:
CodeGolf, Continuity with respect to weak-star topology, MathOverflow, 2014.
https://mathoverflow.net/questions/187032/continuity-with-respect-to-weak-ast-topology
-/

open MeasureTheory Set OMA.S_mo_187032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  classical
  intro h
  let ξ (μ : SignedMeasure unitInterval) : ℝ :=
    if cumulative μ 0 = 0 then 0 else 1
  have hξ : @Continuous _ _ weakStar inferInstance ξ := by
    apply h {u | IsTimeChange u} (fun _ hu => hu) ξ
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro u hu _ μ ν huv
    have hzero : cumulative ν 0 = cumulative μ 0 := by
      simpa only [hu.2.1] using huv 0
    simp [ξ, hzero, hε.le]
  let atom (x : unitInterval) : SignedMeasure unitInterval :=
    (Measure.dirac x).toSignedMeasure
  have hatom : @Continuous _ _ inferInstance weakStar atom := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro f
    change Continuous (fun x : unitInterval => ∫ᵛ t, f t ∂<•(Measure.dirac x).toSignedMeasure)
    simpa only [VectorMeasure.integral_toSignedMeasure, integral_dirac] using f.continuous
  let _ : TopologicalSpace (SignedMeasure unitInterval) := weakStar
  have hcont : Continuous (ξ ∘ atom) := hξ.comp hatom
  have hmass_zero : cumulative (atom 0) 0 = 1 := by
    simp [cumulative, atom, Measure.toSignedMeasure_apply, measurableSet_Iic,
      Measure.real]
  have hnot_le : ¬ (1 : unitInterval) ≤ 0 := by
    change ¬ (1 : ℝ) ≤ 0
    norm_num
  have hmass_one : cumulative (atom 1) 0 = 0 := by
    simp [cumulative, atom, Measure.toSignedMeasure_apply, measurableSet_Iic,
      Measure.real, hnot_le]
  have hhalf : (1 / 2 : ℝ) ∈ Icc ((ξ ∘ atom) 1) ((ξ ∘ atom) 0) := by
    norm_num [ξ, hmass_zero, hmass_one]
  obtain ⟨x, hx⟩ := intermediate_value_univ 1 0 hcont hhalf
  by_cases hxzero : cumulative (atom x) 0 = 0 <;> norm_num [ξ, hxzero] at hx
