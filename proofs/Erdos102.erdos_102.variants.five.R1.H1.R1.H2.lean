import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1

/- References:
jacobmath31415, Dense 4-rich core reduction for Erdős 102 (2026), https://github.com/lefttosolve2/open-math-agents/pull/122998
OMA contributors, Erdos604.erdos_604.variants.average.R2.H1 (2026), https://github.com/lefttosolve2/open-math-agents/blob/de6c4ce9e8/proofs/Erdos604.erdos_604.variants.average.R2.H1.lean
-/

/-! A minimum-degree pruning lemma for four-rich lines. -/

open EuclideanGeometry
open scoped Affine

namespace Erdos102Pruning

private lemma line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
    exact hL.symm

private def richLines (P : Finset ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  {L | IsLine L ∧ 3 < Erdos102.pointsOn P L}

private def richLinesThrough (P : Finset ℝ²) (q : ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  {L | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn P L}

private lemma richLines_pair_image (P : Finset ℝ²) :
    richLines P ⊆ ((P : Set ℝ²) ×ˢ (P : Set ℝ²)).image
      (fun ab => line[ℝ, ab.1, ab.2]) := by
  classical
  intro L hL
  obtain ⟨hline, hcard⟩ := hL
  unfold Erdos102.pointsOn at hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_trans (by decide) hcard)
  obtain ⟨haP, haL⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbP, hbL⟩ := Finset.mem_filter.mp hb
  exact ⟨(a, b), ⟨haP, hbP⟩, line_pair_eq hline haL hbL hab⟩

private lemma richLines_finite (P : Finset ℝ²) : (richLines P).Finite :=
  ((P.finite_toSet.prod P.finite_toSet).image _).subset (richLines_pair_image P)

private lemma richLineCount_le_sq (P : Finset ℝ²) :
    (Erdos102.richLineCount P : ℝ) ≤ (P.card : ℝ) ^ 2 := by
  have hprod := P.finite_toSet.prod P.finite_toSet
  have h : Erdos102.richLineCount P ≤ P.card ^ 2 := by
    change (richLines P).ncard ≤ _
    calc
      (richLines P).ncard ≤
          (((P : Set ℝ²) ×ˢ (P : Set ℝ²)).image (fun ab => line[ℝ, ab.1, ab.2])).ncard :=
        Set.ncard_le_ncard (richLines_pair_image P) (hprod.image _)
      _ ≤ ((P : Set ℝ²) ×ˢ (P : Set ℝ²)).ncard := Set.ncard_image_le hprod
      _ = P.card ^ 2 := by rw [Set.ncard_prod, Set.ncard_coe_finset, pow_two]
  exact_mod_cast h

private lemma erase_loss (P : Finset ℝ²) (q : ℝ²) [DecidableEq ℝ²] :
    (Erdos102.richLineCount P : ℝ) ≤
      Erdos102.richLineCount (P.erase q) + ((richLinesThrough P q).ncard : ℝ) := by
  classical
  have hsub : richLines (P.erase q) ⊆ richLines P := by
    intro L hL
    exact ⟨hL.1, hL.2.trans_le
      (OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1.pointsOn_mono
        (Finset.erase_subset q P) L)⟩
  have hthrough : richLines P \ richLines (P.erase q) ⊆ richLinesThrough P q := by
    intro L hL
    obtain ⟨⟨hline, hcard⟩, hlost⟩ := hL
    refine ⟨hline, ?_, hcard⟩
    by_contra hq
    apply hlost
    refine ⟨hline, ?_⟩
    unfold Erdos102.pointsOn at hcard ⊢
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    · exact hcard
    · exact fun h => hq (Finset.mem_filter.mp h).2
  have hfinite : (richLinesThrough P q).Finite :=
    (richLines_finite P).subset (fun _ hL => ⟨hL.1, hL.2.2⟩)
  have hcount := Set.ncard_le_ncard hthrough hfinite
  rw [Set.ncard_sdiff hsub (richLines_finite _)] at hcount
  have h : (richLines P).ncard ≤ (richLines (P.erase q)).ncard + (richLinesThrough P q).ncard :=
    by omega
  exact_mod_cast h

private lemma prune (d : ℝ) (hd : 0 ≤ d) (P : Finset ℝ²) :
    ∃ Q ⊆ P, (Erdos102.richLineCount P : ℝ) ≤ Erdos102.richLineCount Q + d * P.card ∧
      ∀ q ∈ Q, d ≤ ((richLinesThrough Q q).ncard : ℝ) := by
  classical
  refine Finset.strongInductionOn P ?_
  intro P ih
  by_cases hdeg : ∀ q ∈ P, d ≤ ((richLinesThrough P q).ncard : ℝ)
  · exact ⟨P, subset_rfl, le_add_of_nonneg_right (mul_nonneg hd (Nat.cast_nonneg _)), hdeg⟩
  push Not at hdeg
  obtain ⟨q, hq, hqdeg⟩ := hdeg
  obtain ⟨Q, hQ, hcount, hmin⟩ := ih (P.erase q) (Finset.erase_ssubset hq)
  have hcard : ((P.erase q).card : ℝ) + 1 = P.card := by
    exact_mod_cast Finset.card_erase_add_one hq
  refine ⟨Q, hQ.trans (Finset.erase_subset q P), ?_, hmin⟩
  calc
    (Erdos102.richLineCount P : ℝ) ≤ Erdos102.richLineCount (P.erase q) + d :=
      (erase_loss P q).trans (add_le_add le_rfl hqdeg.le)
    _ ≤ (Erdos102.richLineCount Q : ℝ) + d * (P.erase q).card + d :=
      add_le_add hcount le_rfl
    _ = (Erdos102.richLineCount Q : ℝ) + d * P.card := by
      rw [← hcard, mul_add, mul_one, add_assoc]

end Erdos102Pruning

open Erdos102Pruning in
theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1.H2 := by
  intro c hc P hrich
  obtain ⟨Q, hQP, hcount, hmin⟩ := prune (c / 2 * P.card) (by positivity) P
  have hhalf : c / 2 * (P.card : ℝ) ^ 2 ≤ Erdos102.richLineCount Q := by
    linarith only [hrich, hcount]
  exact ⟨Q, hQP, hhalf, hhalf.trans (richLineCount_le_sq Q), hmin⟩
