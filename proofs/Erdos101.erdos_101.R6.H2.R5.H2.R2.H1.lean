import OMAReductions.R_Erdos101_erdos_101_R6_H2_R5_H2_R2
/- References:
Mathlib contributors, Finset.sq_sum_le_card_mul_sum_sq, https://leanprover-community.github.io/mathlib4_docs/find/?pattern=Finset.sq_sum_le_card_mul_sum_sq
-/

open Finset
open scoped BigOperators

namespace FocalNeighborhood

lemma count_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (B : Finset β) (h : ∀ e ∈ S, e.2 ∈ B) (a : α) :
    (S.filter (fun e => e.1 = a)).card = (B.filter (fun b => (a,b) ∈ S)).card := by
  classical
  have he : S.filter (fun e => e.1 = a) =
      (B.filter (fun b => (a,b) ∈ S)).image (fun b => (a,b)) := by
    ext ⟨x,y⟩
    constructor
    · intro he
      obtain ⟨hs, rfl⟩ := mem_filter.mp he
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨h _ hs, hs⟩, rfl⟩
    · intro he
      obtain ⟨b,hb,hxy⟩ := mem_image.mp he
      cases hxy
      exact mem_filter.mpr ⟨(mem_filter.mp hb).2, rfl⟩
  rw [he, card_image_of_injective _ (fun _ _ hp => congrArg Prod.snd hp)]

lemma average_bound {β : Type*} (B : Finset β) (d : β → ℝ) (δ n m : ℝ)
    (hδ : 0 < δ) (hn : 0 < n) (hB : (B.card : ℝ) ≤ n) (hm : 0 ≤ m)
    (htotal : m * (2 * δ * n) ≤ ∑ b ∈ B, d b) :
    m * (4 * δ^2 * n * m) ≤ ∑ b ∈ B, (d b)^2 := by
  have hcs : (∑ b ∈ B, d b)^2 ≤ n * ∑ b ∈ B, (d b)^2 :=
    (sq_sum_le_card_mul_sum_sq (s := B) (f := d)).trans
      (mul_le_mul_of_nonneg_right hB (sum_nonneg fun b _ => sq_nonneg (d b)))
  apply le_of_mul_le_mul_left (a := n) _ hn
  calc
    _ = (m * (2 * δ * n))^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) htotal 2).trans hcs

end FocalNeighborhood

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R2.H1 := by
  classical
  intro δ hδ n hn A B E hE hB hA hdeg
  let N := fun a => B.filter (fun b => (a,b) ∈ E)
  let d := fun b => ((E.filter (fun e => e.2 = b)).card : ℝ)
  let F := fun a => ((E.filter (fun e => e.2 ∈ N a)).card : ℝ)
  have hleft (a) : (E.filter (fun e => e.1 = a)).card = (N a).card :=
    FocalNeighborhood.count_fiber E B (fun e he => (mem_product.mp (hE he)).2) a
  have hright (b) (hb : b ∈ B) : (∑ a ∈ A, if b ∈ N a then (1 : ℝ) else 0) = d b := by
    have hi : (∑ a ∈ A, if b ∈ N a then (1 : ℕ) else 0) =
        (E.filter (fun e => e.2 = b)).card := by
      rw [← Finset.sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      have he : A.filter (fun a => b ∈ N a) = A.filter (fun a => (a,b) ∈ E) := by
        ext a
        simp [N, hb]
      rw [he]
      symm
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        obtain ⟨hs,hb'⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(mem_product.mp (hE hs)).1, by simpa [← hb'] using hs⟩
      · intro e he f hf h
        exact Prod.ext h ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
      · intro a ha
        exact ⟨(a,b), mem_filter.mpr ⟨(mem_filter.mp ha).2,rfl⟩,rfl⟩
    dsimp [d]
    exact_mod_cast hi
  have hfilter (a) : B.filter (fun b => b ∈ N a) = N a := by
    ext b
    simp [N]
  have hsum : ∑ b ∈ B, d b = ∑ a ∈ A, ((N a).card : ℝ) := by
    calc
      _ = ∑ b ∈ B, ∑ a ∈ A, if b ∈ N a then (1 : ℝ) else 0 :=
        sum_congr rfl fun b hb => (hright b hb).symm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a ha
        rw [← sum_filter]
        rw [hfilter]
        simp
  have hf (a) : F a = ∑ b ∈ N a, d b := by
    dsimp [F,d]
    exact_mod_cast (sum_card_fiberwise_eq_card_filter E (N a) Prod.snd).symm
  have hsq : ∑ a ∈ A, F a = ∑ b ∈ B, (d b)^2 := by
    calc
      _ = ∑ a ∈ A, ∑ b ∈ B, if b ∈ N a then d b else 0 := by
        apply sum_congr rfl
        intro a ha
        rw [hf, ← sum_filter]
        rw [hfilter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b hb
        calc
          _ = (∑ a ∈ A, if b ∈ N a then (1 : ℝ) else 0) * d b := by
            rw [sum_mul]
            apply sum_congr rfl
            intro a ha
            split_ifs <;> simp
          _ = _ := by rw [hright b hb, sq]
  have hmin (a) (ha : a ∈ A) : 2 * δ * n ≤ ((N a).card : ℝ) := by
    simpa only [hleft] using hdeg a ha
  have htotal : (A.card : ℝ) * (2 * δ * n) ≤ ∑ b ∈ B, d b := by
    rw [hsum]
    simpa using (sum_le_sum hmin)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hδ) hn') hA
  have havg : (A.card : ℝ) * (4 * δ^2 * n * A.card) ≤ ∑ a ∈ A, F a := by
    rw [hsq]
    exact FocalNeighborhood.average_bound B d δ n A.card hδ hn' (by exact_mod_cast hB)
      (Nat.cast_nonneg _) htotal
  have hex : ∃ a ∈ A, 4 * δ^2 * n * A.card ≤ F a := by
    apply exists_le_of_sum_le (card_pos.mp (by exact_mod_cast ha'))
    simpa using havg
  obtain ⟨a,ha,hfoc⟩ := hex
  exact ⟨a, ha, hmin a ha, hfoc⟩
