import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R2
/- References:
None beyond Mathlib.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2.H1 := by
  classical
  intro B f1 f2
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro h1 h2
    by_cases hB : B = ∅
    · subst B
      exact ⟨∅, by simp⟩
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hB
    let F1 := B.filter (fun x => f1 x = f1 b)
    let F2 := B.filter (fun x => f2 x = f2 b)
    let S := B \ (F1 ∪ F2)
    have hb1 : b ∈ F1 := Finset.mem_filter.mpr ⟨hb, rfl⟩
    have hb2 : b ∈ F2 := Finset.mem_filter.mpr ⟨hb, rfl⟩
    have hbS : b ∉ S := fun h =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left F2 hb1)
    have hSB : S ⊆ B := fun _ h => (Finset.mem_sdiff.mp h).1
    have hlt : S ⊂ B :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hSB, fun h => hbS (h.symm ▸ hb)⟩
    obtain ⟨M, hMS, hsize, hinj1, hinj2⟩ := ih S hlt
      (fun q => (Finset.card_le_card (Finset.filter_subset_filter _ hSB)).trans (h1 q))
      (fun q => (Finset.card_le_card (Finset.filter_subset_filter _ hSB)).trans (h2 q))
    have hremoved : (F1 ∪ F2).card ≤ 5 := by
      have hcap1 : F1.card ≤ 3 := h1 (f1 b)
      have hcap2 : F2.card ≤ 3 := h2 (f2 b)
      have hcommon : 0 < (F1 ∩ F2).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hb1, hb2⟩⟩
      have hcount := Finset.card_union_add_card_inter F1 F2
      omega
    have hremovedSub : F1 ∪ F2 ⊆ B :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hSsize : S.card = B.card - (F1 ∪ F2).card :=
      Finset.card_sdiff_of_subset hremovedSub
    have hremovedSize := Finset.card_le_card hremovedSub
    have hMB := hMS.trans hSB
    have hinsert (f : ℝ² → ℝ²) (hinj : Set.InjOn f (↑M))
        (havoid : ∀ x ∈ M, f x ≠ f b) : Set.InjOn f (↑(insert b M)) := by
      intro x hx y hy heq
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact (havoid y hy heq.symm).elim
      · exact (havoid x hx heq).elim
      · exact hinj hx hy heq
    refine ⟨insert b M, Finset.insert_subset hb hMB, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hbS (hMS h))]
      omega
    · refine hinsert f1 hinj1 fun x hx heq => (Finset.mem_sdiff.mp (hMS hx)).2 ?_
      exact Finset.mem_union_left F2 (Finset.mem_filter.mpr ⟨hMB hx, heq⟩)
    · refine hinsert f2 hinj2 fun x hx heq => (Finset.mem_sdiff.mp (hMS hx)).2 ?_
      exact Finset.mem_union_right F1 (Finset.mem_filter.mpr ⟨hMB hx, heq⟩)
