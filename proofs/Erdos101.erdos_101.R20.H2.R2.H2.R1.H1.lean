import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2_H2_R1

/- References:
   Local source: reductions/Erdos101.erdos_101.R20.H2.R2.H2.R1.lean,
   four_lines_finite, four_points, and line_through.
-/

namespace Erdos101PencilCounting

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1
open scoped BigOperators Classical

private def good (U : Finset ℝ²) (x : ℝ²) (uv : ℝ² × ℝ²) : Prop :=
  x ≠ uv.1 ∧ x ≠ uv.2 ∧
    line[ℝ, uv.1, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
    line[ℝ, uv.2, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
    line[ℝ, uv.1, x] ≠ line[ℝ, uv.2, x]

private theorem count_at (U : Finset ℝ²) {x : ℝ²} (hx : x ∈ U)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ x ∈ L) :
    9 * A.offDiag.card ≤ (U.offDiag.filter (good U x)).card := by
  let others (L : AffineSubspace ℝ ℝ²) := (U.filter (fun y => y ∈ L)).erase x
  have endpoint {L : AffineSubspace ℝ ℝ²} (hL : L ∈ A) {y : ℝ²} (hy : y ∈ others L) :
      y ∈ U ∧ x ≠ y ∧ line[ℝ, y, x] = L := by
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyU, hyL⟩ := Finset.mem_filter.mp hy
    exact ⟨hyU, hne.symm, line_through (hA L hL).1 hyL (hA L hL).2 hne⟩
  have three : ∀ L ∈ A, (others L).card = 3 := by
    intro L hL
    dsimp [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, (hA L hL).2⟩),
      four_points (hA L hL).1]
  let blocks (LM : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    others LM.1 ×ˢ others LM.2
  have disjointBlocks : (A.offDiag : Set _).PairwiseDisjoint blocks := by
    intro LM hLM PQ hPQ hne
    have hLM' := Finset.mem_offDiag.mp (Finset.mem_coe.mp hLM)
    have hPQ' := Finset.mem_offDiag.mp (Finset.mem_coe.mp hPQ)
    refine Finset.disjoint_left.mpr fun uv huvLM huvPQ => ?_
    obtain ⟨huL, hvM⟩ := Finset.mem_product.mp huvLM
    obtain ⟨huP, hvQ⟩ := Finset.mem_product.mp huvPQ
    exact hne (Prod.ext
      ((endpoint hLM'.1 huL).2.2.symm.trans (endpoint hPQ'.1 huP).2.2)
      ((endpoint hLM'.2.1 hvM).2.2.symm.trans (endpoint hPQ'.2.1 hvQ).2.2))
  have subset : A.offDiag.biUnion blocks ⊆ U.offDiag.filter (good U x) := by
    intro uv huv
    obtain ⟨LM, hLM, huvLM⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨hL, hM, hne⟩ := Finset.mem_offDiag.mp hLM
    obtain ⟨huL, hvM⟩ := Finset.mem_product.mp huvLM
    obtain ⟨huU, hxu, hu⟩ := endpoint hL huL
    obtain ⟨hvU, hxv, hv⟩ := endpoint hM hvM
    have hd : line[ℝ, uv.1, x] ≠ line[ℝ, uv.2, x] := by
      rw [hu, hv]
      exact hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨huU, hvU, ?_⟩, ?_⟩
    · intro he
      exact hd (congrArg (fun y : ℝ² => line[ℝ, y, x]) he)
    · refine ⟨hxu, hxv, ?_, ?_, hd⟩
      · rw [hu]
        exact (hA _ hL).1
      · rw [hv]
        exact (hA _ hM).1
  calc
    9 * A.offDiag.card = ∑ _LM ∈ A.offDiag, (9 : ℕ) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ LM ∈ A.offDiag, (blocks LM).card := by
      apply Finset.sum_congr rfl
      intro LM hLM
      obtain ⟨hL, hM, _⟩ := Finset.mem_offDiag.mp hLM
      simp [blocks, Finset.card_product, three _ hL, three _ hM]
    _ = (A.offDiag.biUnion blocks).card := (Finset.card_biUnion disjointBlocks).symm
    _ ≤ _ := Finset.card_le_card subset

end Erdos101PencilCounting

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.H1 := by
  open Erdos101PencilCounting in
  intro θ hθ
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / θ)
  refine ⟨9 * θ ^ 2 / 2, by positivity, max 2 N, ?_⟩
  intro U hU _ hdeg
  have hU₂ : 2 ≤ U.card := (le_max_left _ _).trans hU
  have hθn : 2 ≤ θ * (U.card : ℝ) := by
    have hle : (N : ℝ) ≤ U.card := by
      exact_mod_cast (le_max_right 2 N).trans hU
    simpa [mul_comm] using (div_le_iff₀ hθ).mp (hN.trans hle)
  let T (uv : ℝ² × ℝ²) := U.filter (fun x => good U x uv)
  have perPoint : ∀ x ∈ U, (9 * θ ^ 2 / 2) * (U.card : ℝ) ^ 2 ≤
      ((U.offDiag.filter (good U x)).card : ℝ) := by
    intro x hx
    have fin := (four_lines_finite U).subset
      (show {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | x ∈ L} ⊆
        linesWithPointsFor 4 (U : Set ℝ²) from fun _ h => h.1)
    let A := fin.toFinset
    have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ x ∈ L :=
      fun _ h => fin.mem_toFinset.mp h
    have hd : θ * (U.card : ℝ) ≤ (A.card : ℝ) := by
      simpa only [A, Set.ncard_eq_toFinset_card _ fin] using hdeg x hx
    have hcount : (9 : ℝ) * (A.offDiag.card : ℝ) ≤
        ((U.offDiag.filter (good U x)).card : ℝ) := by
      exact_mod_cast count_at U hx A hA
    have hd₂ : (2 : ℝ) ≤ A.card := hθn.trans hd
    have hdpos : 0 < A.card := by
      exact_mod_cast (show (0 : ℝ) < A.card by linarith)
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_of_pos_right _ hdpos),
      Nat.cast_mul] at hcount
    have hhalf : θ * (U.card : ℝ) / 2 ≤ (A.card : ℝ) - 1 := by linarith
    have hm := mul_le_mul hd hhalf (by positivity : 0 ≤ θ * (U.card : ℝ) / 2)
      (by positivity : 0 ≤ (A.card : ℝ))
    nlinarith only [hm, hcount]
  have total : (∑ _uv ∈ U.offDiag, (9 * θ ^ 2 / 2) * (U.card : ℝ)) ≤
      ∑ uv ∈ U.offDiag, ((T uv).card : ℝ) := by
    have hpairs : (U.offDiag.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
      have hle : U.offDiag.card ≤ U.card * U.card := by
        rw [Finset.offDiag_card]
        exact Nat.sub_le _ _
      rw [pow_two]
      exact_mod_cast hle
    calc
      (∑ _uv ∈ U.offDiag, (9 * θ ^ 2 / 2) * (U.card : ℝ)) =
          (U.offDiag.card : ℝ) * ((9 * θ ^ 2 / 2) * (U.card : ℝ)) := by
        simp [nsmul_eq_mul]
      _ ≤ (U.card : ℝ) ^ 2 * ((9 * θ ^ 2 / 2) * (U.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hpairs (by positivity)
      _ = ∑ _x ∈ U, (9 * θ ^ 2 / 2) * (U.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ x ∈ U, ((U.offDiag.filter (good U x)).card : ℝ) :=
        Finset.sum_le_sum perPoint
      _ = ∑ uv ∈ U.offDiag, ((T uv).card : ℝ) := by
        simp only [T, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_comm]
  have hne : U.offDiag.Nonempty := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have he : 0 < (U.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp he
    exact ⟨(u, v), Finset.mem_offDiag.mpr
      ⟨hu, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1.symm⟩⟩
  obtain ⟨uv, huv, hcard⟩ := Finset.exists_le_of_sum_le hne total
  obtain ⟨hu, hv, hd⟩ := Finset.mem_offDiag.mp huv
  exact ⟨uv.1, hu, uv.2, hv, hd, T uv, Finset.filter_subset _ _, hcard,
    fun _ hx => (Finset.mem_filter.mp hx).2⟩
