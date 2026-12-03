import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

/- References:
theopavlove, Splitting the good-triangle second moment by the range of the parameter c
(2026), https://github.com/lefttosolve2/open-math-agents/pull/103714
-/

/-! # The triangle second moment for coefficients at most six -/

open Finset
open scoped BigOperators

private theorem incident_triples_bound {α : Type*} [DecidableEq α]
    {T : Finset α} {D : Finset (Finset α)} (hD : D ⊆ T.powersetCard 3)
    {v : α} (hv : v ∈ T) :
    4 * (D.filter (fun s => v ∈ s)).card ^ 2 ≤ (T.card - 1) ^ 4 := by
  have hcard : (D.filter (fun s => v ∈ s)).card ≤ ((T.erase v).powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (fun s : Finset α => s.erase v)
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      obtain ⟨hsub, hthree⟩ := Finset.mem_powersetCard.mp (hD hs'.1)
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro a ha
        obtain ⟨hne, has⟩ := Finset.mem_erase.mp ha
        exact Finset.mem_erase.mpr ⟨hne, hsub has⟩
      · rw [Finset.card_erase_of_mem hs'.2, hthree]
    · intro s hs t ht heq
      have hs' := (Finset.mem_filter.mp hs).2
      have ht' := (Finset.mem_filter.mp ht).2
      calc
        s = insert v (s.erase v) := (Finset.insert_erase hs').symm
        _ = insert v (t.erase v) := congrArg (insert v) heq
        _ = t := Finset.insert_erase ht'
  rw [Finset.card_powersetCard, Nat.choose_two_right] at hcard
  let m := (T.erase v).card
  have hdouble : 2 * (D.filter (fun s => v ∈ s)).card ≤ m * (m - 1) := by
    change (D.filter (fun s => v ∈ s)).card ≤ m * (m - 1) / 2 at hcard
    omega
  have hdouble' : 2 * (D.filter (fun s => v ∈ s)).card ≤ (T.card - 1) ^ 2 := by
    rw [← Finset.card_erase_of_mem hv, pow_two]
    exact hdouble.trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  calc
    4 * (D.filter (fun s => v ∈ s)).card ^ 2 =
        (2 * (D.filter (fun s => v ∈ s)).card) ^ 2 := by ring
    _ ≤ ((T.card - 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hdouble' 2
    _ = (T.card - 1) ^ 4 := by ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  classical
  intro c C _ hc
  refine ⟨0, 5, ?_⟩
  intro T B hN _ _ _ _ _ W _ _ Δ
  let d := fun v => (Δ.filter (fun s => v ∈ s)).card
  change c ^ 2 * (∑ v ∈ T \ B, d v ^ 2) < 9 * T.card ^ 5
  have hD : Δ ⊆ T.powersetCard 3 := by
    intro s hs
    have hs' := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1
    exact Finset.mem_powersetCard.mpr ⟨hs'.1.trans Finset.sdiff_subset, hs'.2⟩
  have hsum :
      ∑ v ∈ T \ B, 4 * d v ^ 2 ≤ (T \ B).card * (T.card - 1) ^ 4 := by
    calc
      ∑ v ∈ T \ B, 4 * d v ^ 2 ≤ ∑ _v ∈ T \ B, (T.card - 1) ^ 4 := by
        exact Finset.sum_le_sum fun v hv =>
          incident_triples_bound hD (Finset.sdiff_subset hv)
      _ = _ := by simp
  have hstrict : (T.card - 1) ^ 4 < T.card ^ 4 :=
    pow_lt_pow_left₀ (by omega) (Nat.zero_le _) (by norm_num)
  have hpos : 0 < T.card := by omega
  calc
    c ^ 2 * (∑ v ∈ T \ B, d v ^ 2) ≤ 36 * (∑ v ∈ T \ B, d v ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2)
    _ = 9 * (∑ v ∈ T \ B, 4 * d v ^ 2) := by
      rw [← Finset.mul_sum, ← mul_assoc, show (9 : ℕ) * 4 = 36 by decide]
    _ ≤ 9 * ((T \ B).card * (T.card - 1) ^ 4) := Nat.mul_le_mul_left _ hsum
    _ ≤ 9 * (T.card * (T.card - 1) ^ 4) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset))
    _ < 9 * T.card ^ 5 := by
      rw [show T.card ^ 5 = T.card * T.card ^ 4 by ring]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hstrict hpos) (by norm_num)
