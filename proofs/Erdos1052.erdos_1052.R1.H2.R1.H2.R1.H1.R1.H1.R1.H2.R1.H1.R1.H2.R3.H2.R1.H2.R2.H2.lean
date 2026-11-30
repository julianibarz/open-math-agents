import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2

/- References:
The reduction supplies the window and the split at 31734:
https://github.com/lefttosolve2/open-math-agents/pull/95637
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2.H2 := by
  intro z hz
  refine ⟨0, ?_⟩
  intro n _ _ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ extra window q hWindow _ _ _ hRelation hResidue
  have hUpper : q < 126943 := hWindow.2
  exfalso
  clear * - hz hUpper hRelation hResidue
  omega
