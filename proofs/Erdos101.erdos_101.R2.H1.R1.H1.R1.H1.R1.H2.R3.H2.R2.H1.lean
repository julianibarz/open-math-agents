import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2
/- References:
Erdos101Incidence.ordered_pair_moment_le, Open Math Agents, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H1.lean
-/

open scoped BigOperators Classical
open Finset

namespace AnchorPairCount

variable {α β : Type*}

theorem ordered_pair_moment_le (P : Finset α) (Q : Finset β) (row : β → Finset α)
    (bad : α → Finset α) (μ a : ℕ)
    (hrow : ∀ b ∈ Q, row b ⊆ P) (hbad : ∀ x ∈ P, (bad x).card ≤ a)
    (hgood : ∀ x ∈ P, ∀ y ∈ P, y ∉ bad x →
      (Q.filter (fun b => x ∈ row b ∧ y ∈ row b)).card ≤ μ) :
    (∑ b ∈ Q, (row b).card ^ 2) ≤ a * (∑ b ∈ Q, (row b).card) + μ * P.card ^ 2 := by
  classical
  let E : Finset (Σ _ : β, α × α) := Q.sigma (fun b => row b ×ˢ row b)
  let Ebad := E.filter (fun t => t.2.2 ∈ bad t.2.1)
  let Egood := E.filter (fun t => t.2.2 ∉ bad t.2.1)
  have he : E.card = ∑ b ∈ Q, (row b).card ^ 2 := by
    simp [E, Finset.card_sigma, Finset.card_product, pow_two]
  have hbad_fiber (b : β) (hb : b ∈ Q) :
      (Ebad.filter (fun t => t.1 = b)).card ≤ (row b).card * a := by
    let B := (row b).sigma bad
    have hmap : (Ebad.filter (fun t => t.1 = b)).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun t : Σ _ : β, α × α => ⟨t.2.1, t.2.2⟩)
      · intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht, hbad⟩ := Finset.mem_filter.mp ht
        have hfirst := (Finset.mem_product.mp (Finset.mem_sigma.mp ht).2).1
        exact Finset.mem_sigma.mpr ⟨heq ▸ hfirst, hbad⟩
      · intro t ht r hr heq
        have htr := (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hr).2.symm
        have hfst : t.2.1 = r.2.1 := congrArg Sigma.fst heq
        have hsnd : t.2.2 = r.2.2 := congrArg Sigma.snd heq
        exact Sigma.ext htr (heq_of_eq (Prod.ext hfst hsnd))
    refine hmap.trans ?_
    rw [Finset.card_sigma]
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s := row b) (fun x hx => hbad x (hrow b hb hx)))
  have hb : Ebad.card ≤ a * ∑ b ∈ Q, (row b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.fst)
      (fun _ ht => (Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1).1)]
    simpa only [Finset.sum_mul, Nat.mul_comm a] using
      (Finset.sum_le_sum (s := Q) hbad_fiber)
  have hgood_fiber (p : α × α) (hp : p ∈ P ×ˢ P) :
      (Egood.filter (fun t => t.2 = p)).card ≤ μ := by
    by_cases hgood' : p.2 ∈ bad p.1
    · have hzero : Egood.filter (fun t => t.2 = p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        exact (Finset.mem_filter.mp ht).2 (heq.symm ▸ hgood')
      simp [hzero]
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      refine (Finset.card_le_card_of_injOn (fun t : Σ _ : β, α × α => t.1) ?_ ?_).trans
        (hgood p.1 hx p.2 hy hgood')
      · intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        obtain ⟨hb, hp⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1
        exact Finset.mem_filter.mpr ⟨hb, heq ▸ Finset.mem_product.mp hp⟩
      · intro t ht r hr htr
        exact Sigma.ext htr (heq_of_eq
          ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hr).2.symm))
  have hg : Egood.card ≤ μ * P.card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.snd) (t := P ×ˢ P) (s := Egood) (by
      intro t ht
      obtain ⟨hb, hp⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨hrow _ hb hx, hrow _ hb hy⟩)]
    simpa [Finset.card_product, pow_two, Nat.mul_comm μ] using
      (Finset.sum_le_sum (s := P ×ˢ P) hgood_fiber)
  rw [← he, ← Finset.card_filter_add_card_filter_not (p := fun t => t.2.2 ∈ bad t.2.1)]
  exact Nat.add_le_add hb hg

end AnchorPairCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2.H1 := by
  classical
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (108 / δ)
  refine ⟨N, ?_⟩
  intro S T hsize hd hdense _
  let n : ℝ := S.card
  have hcut : 108 / δ < n := hN.trans_le (Nat.cast_le.mpr hsize)
  have hn : 0 < n := (div_pos (by norm_num) hδ).trans hcut
  have hnδ := (div_lt_iff₀ hδ).mp hcut
  let row (y : S) := S.attach.filter (fun x => ∃ w, (x,y,w) ∈ T)
  let E : ℕ := ∑ y ∈ S.attach, (row y).card
  have hE : T.card ≤ E := by
    rw [Finset.card_eq_sum_card_fiberwise (s := T) (t := S.attach)
      (f := fun e => e.2.1) (by simp)]
    apply Finset.sum_le_sum
    intro y _
    apply Finset.card_le_card_of_injOn (fun e => e.1)
    · rintro ⟨x,b,z⟩ he
      obtain ⟨ht,hb⟩ := Finset.mem_filter.mp he
      change b = y at hb
      subst b
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, z, ht⟩
    · rintro ⟨x,b,z⟩ he ⟨x',b',z'⟩ he' hx
      obtain ⟨ht,hb⟩ := Finset.mem_filter.mp he
      obtain ⟨ht',hb'⟩ := Finset.mem_filter.mp he'
      change b = y at hb
      change b' = y at hb'
      change x = x' at hx
      subst b
      subst b'
      subst x'
      exact congrArg (fun a => (x,y,a)) (hd.inj₂ ht ht')
  let k := δ ^ 2 / 6000 * n
  have hk : 0 ≤ k := by dsimp [k]; positivity
  by_contra! hno
  have hpair := AnchorPairCount.ordered_pair_moment_le S.attach S.attach row
    (fun x => {x}) ⌊k⌋₊ 1 (fun _ _ => Finset.filter_subset ..) (by simp) (by
      intro x _ x' _ hne
      have hne' : x ≠ x' := fun h => hne (by simp [h])
      apply Nat.le_floor
      simpa [row, k, n] using (hno x x' hne').le)
  have hp : (∑ y ∈ S.attach, (row y).card ^ 2) ≤ E + ⌊k⌋₊ * S.card ^ 2 := by
    simpa [E] using hpair
  have hcs : E ^ 2 ≤ S.card * ∑ y ∈ S.attach, (row y).card ^ 2 := by
    simpa [E] using (sq_sum_le_card_mul_sum_sq (s := S.attach) (f := fun y => (row y).card))
  have boundNat := hcs.trans (Nat.mul_le_mul_left S.card hp)
  have bound : (E : ℝ)^2 ≤ n * ((E : ℝ) + (⌊k⌋₊ : ℝ) * n^2) := by
    dsimp [n]
    exact_mod_cast boundNat
  have bound' : (E : ℝ)^2 ≤ n * ((E : ℝ) + k * n^2) := by
    apply bound.trans
    gcongr
    exact Nat.floor_le hk
  have lower : δ / 54 * n^2 ≤ (E : ℝ) := hdense.trans (by exact_mod_cast hE)
  have large : 2*n ≤ (E : ℝ) := by
    nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hnδ.le)]
  have absorb := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg E : (0 : ℝ) ≤ E)
  have sqLower := pow_le_pow_left₀ (by positivity : 0 ≤ δ / 54 * n^2) lower 2
  dsimp [k] at bound'
  nlinarith [show 0 < δ^2 * n^4 by positivity]
