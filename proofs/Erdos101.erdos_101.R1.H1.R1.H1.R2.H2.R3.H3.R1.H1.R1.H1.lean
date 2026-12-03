import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1
/- References:
   Mathlib, finite-sum Cauchy–Schwarz and affine span of a pair.
-/

/-! Common neighborhoods in the bipartite graph of selected secants. -/

open Finset EuclideanGeometry
open scoped Classical

private theorem common_neighbors {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidableRel R] (s n : ℕ)
    (hn : 0 < n) (hN : 2 * s ^ 2 ≤ n) (hA : 2 * A.card ≤ n) (hB : B.card ≤ n)
    (hE : 4 * n ^ 2 ≤ 3 * s * ∑ y ∈ B, (A.filter (fun x => R x y)).card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 6 * n ≤ s ^ 2 * (B.filter (fun y => R a y ∧ R b y)).card := by
  classical
  by_contra! hsmall
  let d : β → ℕ := fun y => (A.filter (fun x => R x y)).card
  let c : α → α → ℕ := fun a b => (B.filter (fun y => R a y ∧ R b y)).card
  let E := ∑ y ∈ B, d y
  let S := ∑ y ∈ B, d y ^ 2
  have hS : S = ∑ a ∈ A, ∑ b ∈ A, c a b := by
    let i : α → β → ℕ := fun x y => if R x y then 1 else 0
    have hd (y : β) : d y = ∑ x ∈ A, i x y := by
      simp only [d, i, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hc (a b : α) : c a b = ∑ y ∈ B, i a y * i b y := by
      simp only [c, Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases ha : R a y <;> by_cases hb : R b y <;> simp [i, ha, hb]
    calc
      S = ∑ y ∈ B, ∑ a ∈ A, ∑ b ∈ A, i a y * i b y := by
        unfold S
        apply Finset.sum_congr rfl
        intro y _
        rw [hd, pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = ∑ a ∈ A, ∑ y ∈ B, ∑ b ∈ A, i a y * i b y := Finset.sum_comm
      _ = ∑ a ∈ A, ∑ b ∈ A, c a b := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [hc]
        exact Finset.sum_comm
  have hupper : s ^ 2 * S ≤ 6 * n * A.card ^ 2 + A.card * (s ^ 2 * n) := by
    rw [hS, Finset.mul_sum]
    simp only [Finset.mul_sum]
    calc
      (∑ a ∈ A, ∑ b ∈ A, s ^ 2 * c a b) ≤
          ∑ a ∈ A, ∑ b ∈ A, (6 * n + if a = b then s ^ 2 * n else 0) := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        by_cases hab : a = b
        · simp only [if_pos hab]
          have hc : c a b ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans hB
          exact (Nat.mul_le_mul_left _ hc).trans (Nat.le_add_left _ _)
        · simp only [if_neg hab, Nat.add_zero]
          exact (hsmall a ha b hb hab).le
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const,
          Nat.nsmul_eq_mul]
        rw [Finset.sum_congr rfl (fun a ha => if_pos ha)]
        simp only [Finset.sum_const, Nat.nsmul_eq_mul]
        ring
  have hscaled : 4 * (s ^ 2 * S) ≤ 7 * n ^ 3 := by
    have hA2 : 4 * A.card ^ 2 ≤ n ^ 2 := by
      calc
        4 * A.card ^ 2 = (2 * A.card) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hA _
    calc
      4 * (s ^ 2 * S) ≤ 4 * (6 * n * A.card ^ 2 + A.card * (s ^ 2 * n)) :=
        Nat.mul_le_mul_left _ hupper
      _ = 6 * n * (4 * A.card ^ 2) + (2 * A.card) * (2 * s ^ 2) * n := by ring
      _ ≤ 6 * n * n ^ 2 + n * n * n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hA2)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hN))
      _ = 7 * n ^ 3 := by ring
  have hCS : E ^ 2 ≤ n * S := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) d
    simp only [one_mul, one_pow, ← Finset.card_eq_sum_ones] at h
    exact h.trans (Nat.mul_le_mul_right S hB)
  have hlower : 16 * n ^ 4 ≤ 9 * (s ^ 2 * E ^ 2) := by
    calc
      16 * n ^ 4 = (4 * n ^ 2) ^ 2 := by ring
      _ ≤ (3 * s * E) ^ 2 := Nat.pow_le_pow_left hE _
      _ = 9 * (s ^ 2 * E ^ 2) := by ring
  have hbad : 64 * n ^ 4 ≤ 63 * n ^ 4 := by
    calc
      64 * n ^ 4 = 4 * (16 * n ^ 4) := by ring
      _ ≤ 4 * (9 * (s ^ 2 * E ^ 2)) := Nat.mul_le_mul_left _ hlower
      _ ≤ 4 * (9 * (s ^ 2 * (n * S))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCS))
      _ = 9 * n * (4 * (s ^ 2 * S)) := by ring
      _ ≤ 9 * n * (7 * n ^ 3) := Nat.mul_le_mul_left _ hscaled
      _ = 63 * n ^ 4 := by ring
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (by decide : 63 < 64) (pow_pos hn 4))) hbad

private theorem line_edges (V A : Finset ℝ²) (hAV : A ⊆ V)
    (G : Finset (AffineSubspace ℝ ℝ²))
    (hhit : ∀ L ∈ G, ∃ x ∈ A, x ∈ L)
    (hrich : ∀ L ∈ G, 3 ≤ (V.filter (fun y => y ∈ L)).card)
    (hline : ∀ L ∈ G, ∃ p q : ℝ², L = line[ℝ, p, q]) :
    2 * G.card ≤ ∑ y ∈ V, (A.filter (fun x => y ≠ x ∧ line[ℝ, x, y] ∈ G)).card := by
  classical
  let f : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun z => line[ℝ, z.1, z.2]
  let P := (A ×ˢ V).filter (fun z => z.2 ≠ z.1)
  have hfib : ∀ L ∈ G, 2 ≤ (P.filter (fun z => f z = L)).card := by
    intro L hL
    obtain ⟨x, hxA, hxL⟩ := hhit L hL
    let Y := V.filter (fun y => y ∈ L)
    have hxY : x ∈ Y := Finset.mem_filter.mpr ⟨hAV hxA, hxL⟩
    have hY : 2 ≤ (Y.erase x).card := by
      rw [Finset.card_erase_of_mem hxY]
      have h := hrich L hL
      change 3 ≤ Y.card at h
      omega
    let emb : ℝ² ↪ ℝ² × ℝ² := ⟨fun y => (x, y), fun _ _ h => congrArg Prod.snd h⟩
    have hsub : (Y.erase x).map emb ⊆ P.filter (fun z => f z = L) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hyx, hyY⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyV, hyL⟩ := Finset.mem_filter.mp hyY
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyV⟩,
        hyx⟩, ?_⟩
      obtain ⟨p, q, rfl⟩ := hline L hL
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hyx.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    exact hY.trans hcard
  calc
    2 * G.card = ∑ _L ∈ G, 2 := by simp [mul_comm]
    _ ≤ ∑ L ∈ G, (P.filter (fun z => f z = L)).card := Finset.sum_le_sum hfib
    _ = (P.filter (fun z => f z ∈ G)).card := Finset.sum_card_fiberwise_eq_card_filter P G f
    _ = ∑ y ∈ V, (A.filter (fun x => y ≠ x ∧ line[ℝ, x, y] ∈ G)).card := by
      simp only [P, Finset.filter_filter, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_product, f]
      rw [Finset.sum_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1.H1 := by
  classical
  intro s hs
  refine ⟨2 * s ^ 2, ?_⟩
  intro n hn V Vhi hV hsub hsparse G hG hhit hrich hline
  let R : ℝ² → ℝ² → Prop := fun x y => y ≠ x ∧ line[ℝ, x, y] ∈ G
  have hedges : 2 * G.card ≤ ∑ y ∈ V, (Vhi.filter (fun x => R x y)).card :=
    line_edges V Vhi hsub G hhit hrich hline
  have hcount : 4 * n ^ 2 ≤ 3 * s * ∑ y ∈ V, (Vhi.filter (fun x => R x y)).card := by
    calc
      4 * n ^ 2 = 2 * (2 * n ^ 2) := by ring
      _ ≤ 2 * (3 * s * G.card) := Nat.mul_le_mul_left _ hG
      _ = 3 * s * (2 * G.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hedges
  have hnpos : 0 < n :=
    (Nat.mul_pos (by decide) (pow_pos (by omega : 0 < s) 2)).trans_le hn
  obtain ⟨a, ha, b, hb, hab, hY⟩ :=
    common_neighbors Vhi V R s n hnpos hn (hsparse.trans hV) hV hcount
  refine ⟨a, ha, b, hb, hab, V.filter (fun y => R a y ∧ R b y),
    Finset.filter_subset _ _, hY, ?_⟩
  intro y hy
  obtain ⟨_, ⟨hya, hay⟩, hyb, hby⟩ := Finset.mem_filter.mp hy
  exact ⟨hya, hyb, hay, hby⟩
