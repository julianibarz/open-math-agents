import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R3
import Mathlib

-- Reduction Erdos101.erdos_101.R5.H2.R2.H2.R3.H2.R1 of step Erdos101.erdos_101.R5.H2.R2.H2.R3.H2
-- Credit: @julianibarz

/-! Reduce bounded-degree four-line sparsity to the complex proper-triple estimate. -/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3_H2_R1

open EuclideanGeometry Finset MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_points line_through)

/-- Strip the sample points on complex affine line factors and retain a nonlinear cover. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (d : ℕ),
    NonCollinearFor 5 (T : Set ℝ²) → F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ T, eval (fun i => p i) F = 0) →
    ∃ (E : Finset ℝ²) (C : Finset (MvPolynomial (Fin 2) ℂ)),
      E ⊆ T ∧ E.card ≤ 4 * d ∧ C.card ≤ d ∧
      (∀ G ∈ C, Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ d) ∧
      ∀ p ∈ T \ E, ∃ G ∈ C, eval (fun i => (p i : ℂ)) G = 0

/-- A nonlinear irreducible complex plane curve meets a line in at most its degree. -/
def H2 : Prop :=
  ∀ (G : MvPolynomial (Fin 2) ℂ) (p q : Fin 2 → ℂ) (B : Finset (Fin 2 → ℂ)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ eval r G = 0) → B.card ≤ G.totalDegree

/-- Raz, Sharir and de Zeeuw, Polynomials vanishing on Cartesian products,
Theorem 6.1, https://arxiv.org/html/1504.05012#S6.
Only the balanced qualitative consequence for eligible proper triples is needed.
Two nonassociated nonlinear components, or a first component of degree at least four,
exclude both the line and cubic exceptions. -/
def H3 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (G H I : MvPolynomial (Fin 2) ℂ),
      Irreducible G → Irreducible H → Irreducible I →
      2 ≤ G.totalDegree → 2 ≤ H.totalDegree → 2 ≤ I.totalDegree →
      G.totalDegree ≤ d → H.totalDegree ≤ d → I.totalDegree ≤ d →
      (¬ Associated G H ∨ 4 ≤ G.totalDegree) →
      ∀ (U V W : Finset (Fin 2 → ℂ)),
        U.card ≤ n → V.card ≤ n → W.card ≤ n →
        (∀ p ∈ U, eval p G = 0) → (∀ p ∈ V, eval p H = 0) →
        (∀ p ∈ W, eval p I = 0) →
        (((U ×ˢ (V ×ˢ W)).filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          t.2.2 ∈ line[ℂ, t.1, t.2.1])).card : ℝ) ≤ ε * (n : ℝ) ^ 2

open Finset

private lemma complex_point_injective :
    Function.Injective (fun p : ℝ² => fun i : Fin 2 => (p i : ℂ)) := by
  intro p q h
  ext i
  exact Complex.ofReal_injective (congrFun h i)

private lemma complex_line_mem {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    (fun i => (r i : ℂ)) ∈ line[ℂ, (fun i => (p i : ℂ)), (fun i => (q i : ℂ))] := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(t : ℂ), ?_⟩
  ext i
  have hi := congrArg (fun a : ℝ² => a i) ht
  simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    using congrArg Complex.ofReal (show t * (q i - p i) + p i = r i from by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply] using hi)

private lemma hit_count (T E : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hhit : ∀ L ∈ A, ∃ p ∈ E, p ∈ L) : A.card ≤ E.card * T.card := by
  have hw (L : A) : ∃ p ∈ E, ∃ q ∈ T, p ≠ q ∧ line[ℝ, p, q] = L.val := by
    obtain ⟨p, hpE, hpL⟩ := hhit L L.property
    have hcard := four_points (hA L L.property)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (show 0 < ((T.filter (fun q => q ∈ (L.val : AffineSubspace ℝ ℝ²))).erase p).card
        from (by omega : 0 < (T.filter (fun q => q ∈ L.val)).card - 1) |>.trans_le
          Finset.pred_card_le_card_erase)
    obtain ⟨hqp, hqT, hqL⟩ := (Finset.mem_erase.mp hq).imp_right Finset.mem_filter.mp
    exact ⟨p, hpE, q, hqT, hqp.symm, line_through (hA L L.property) hpL hqL hqp.symm⟩
  choose p hp q hq hne hline using hw
  have hle : (Finset.univ : Finset A).card ≤ (E ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun L : A => (p L, q L))
    · intro L _
      exact Finset.mem_product.mpr ⟨hp L, hq L⟩
    · intro L _ M _ he
      apply Subtype.ext
      exact (hline L).symm.trans ((congrArg (fun t : ℝ² × ℝ² => line[ℝ, t.1, t.2]) he).trans (hline M))
  simpa using hle

private lemma eligible_triple (h₂ : H2)
    {T E : Finset ℝ²} {C : Finset (MvPolynomial (Fin 2) ℂ)}
    (hC : ∀ G ∈ C, Irreducible G ∧ 2 ≤ G.totalDegree)
    (hcover : ∀ p ∈ T \ E, ∃ G ∈ C, eval (fun i => (p i : ℂ)) G = 0)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (havoid : ¬ ∃ p ∈ E, p ∈ L) :
    ∃ G ∈ C, ∃ H ∈ C, ∃ I ∈ C,
      (¬ Associated G H ∨ 4 ≤ G.totalDegree) ∧
      ∃ p ∈ T \ E, ∃ q ∈ T \ E, ∃ r ∈ T \ E,
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ line[ℝ, p, q] = L ∧ r ∈ L ∧
        eval (fun i => (p i : ℂ)) G = 0 ∧ eval (fun i => (q i : ℂ)) H = 0 ∧
        eval (fun i => (r i : ℂ)) I = 0 := by
  let B := T.filter (fun p => p ∈ L)
  have hB : B.card = 4 := four_points hL
  let e : Fin 4 ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  let p (i : Fin 4) : ℝ² := (e i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have hm (i : Fin 4) : p i ∈ T \ E ∧ p i ∈ L := by
    obtain ⟨hT, hL⟩ := Finset.mem_filter.mp (e i).property
    exact ⟨Finset.mem_sdiff.mpr ⟨hT, fun hE => havoid ⟨_, hE, hL⟩⟩, hL⟩
  choose G hGC hGz using fun i => hcover (p i) (hm i).1
  have make (j k : Fin 4) (hj : 0 ≠ j) (hk : 0 ≠ k) (hjk : j ≠ k)
      (he : ¬ Associated (G 0) (G j) ∨ 4 ≤ (G 0).totalDegree) :
      ∃ G ∈ C, ∃ H ∈ C, ∃ I ∈ C,
        (¬ Associated G H ∨ 4 ≤ G.totalDegree) ∧
        ∃ p ∈ T \ E, ∃ q ∈ T \ E, ∃ r ∈ T \ E,
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ line[ℝ, p, q] = L ∧ r ∈ L ∧
          eval (fun i => (p i : ℂ)) G = 0 ∧ eval (fun i => (q i : ℂ)) H = 0 ∧
          eval (fun i => (r i : ℂ)) I = 0 := by
    exact ⟨G 0, hGC 0, G j, hGC j, G k, hGC k, he,
      p 0, (hm 0).1, p j, (hm j).1, p k, (hm k).1, hp.ne hj, hp.ne hk, hp.ne hjk,
      line_through hL (hm 0).2 (hm j).2 (hp.ne hj), (hm k).2, hGz 0, hGz j, hGz k⟩
  by_cases hsame : ∀ j, Associated (G 0) (G j)
  · let Z := B.image (fun x : ℝ² => fun i => (x i : ℂ))
    have h01 : p 0 ≠ p 1 := hp.ne (by decide)
    have heq := line_through hL (hm 0).2 (hm 1).2 h01
    have hZ : Z.card = 4 := (Finset.card_image_of_injective _ complex_point_injective).trans hB
    have hdeg := h₂ (G 0) (fun i => (p 0 i : ℂ)) (fun i => (p 1 i : ℂ)) Z
      (hC _ (hGC 0)).1 (hC _ (hGC 0)).2 (complex_point_injective.ne h01) (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
        have hjx : p j = x := congrArg Subtype.val hj
        rw [← hjx]
        exact ⟨complex_line_mem (heq ▸ (show p j ∈ L from (hm j).2)),
          ((hsame j).map (eval (fun i => (p j i : ℂ)))).eq_zero_iff.mpr (hGz j)⟩)
    rw [hZ] at hdeg
    exact make 1 2 (by decide) (by decide) (by decide) (Or.inr hdeg)
  · push Not at hsame
    obtain ⟨j, hj⟩ := hsame
    have hj0 : 0 ≠ j := by rintro rfl; exact hj (Associated.refl _)
    let R := ((Finset.univ : Finset (Fin 4)).erase 0).erase j
    have hr : R.Nonempty := Finset.card_pos.mp (by
      dsimp [R]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      decide)
    obtain ⟨k, hk⟩ := hr
    obtain ⟨hkj, hk0, _⟩ := (Finset.mem_erase.mp hk).imp_right Finset.mem_erase.mp
    exact make j k hj0 hk0.symm hkj.symm (Or.inl hj)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.H2 := by
  intro strip roots incidence d c hc _
  let ε : ℝ := c / (4 * ((d : ℝ)^3 + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := incidence d ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (16 * (d : ℝ) / c)
  refine ⟨max N (max 1 K), ?_⟩
  intro S T A hsize hTS h5 F hF _ hFd hFz _ hA _
  obtain ⟨E, C, _, hE, hCd, hC, hcover⟩ := strip T F d h5 hF hFd hFz
  let hit := A.filter (fun L => ∃ p ∈ E, p ∈ L)
  let good := A.filter (fun L => ¬ ∃ p ∈ E, p ∈ L)
  have hhit : hit.card ≤ 4 * d * S.card :=
    (hit_count T E hit (fun L h => hA L (Finset.mem_filter.mp h).1)
      (fun L h => (Finset.mem_filter.mp h).2)).trans
        (Nat.mul_le_mul hE (Finset.card_le_card hTS))
  let U (G : MvPolynomial (Fin 2) ℂ) :=
    ((T \ E).filter (fun p => eval (fun i => (p i : ℂ)) G = 0)).image
      (fun p i => (p i : ℂ))
  have hU (G) : (U G).card ≤ S.card :=
    Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset ..)).trans
      ((Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_card hTS)))
  have hz (G) : ∀ z ∈ U G, eval z G = 0 := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hp).2
  let patterns := (C ×ˢ (C ×ˢ C)).filter
    (fun g => ¬ Associated g.1 g.2.1 ∨ 4 ≤ g.1.totalDegree)
  let triples (g : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ) :=
    (U g.1 ×ˢ (U g.2.1 ×ˢ U g.2.2)).filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℂ, t.1, t.2.1])
  have cert (L : good) : ∃ p q r : ℝ², line[ℝ, p, q] = L.val ∧
      ((fun i => (p i : ℂ)), (fun i => (q i : ℂ)), (fun i => (r i : ℂ))) ∈
        patterns.biUnion triples := by
    obtain ⟨hLA, hLgood⟩ := Finset.mem_filter.mp L.property
    obtain ⟨G, hG, H, hH, I, hI, he, p, hp, q, hq, r, hr, hpq, hpr, hqr, hL, hrL,
      hpz, hqz, hrz⟩ :=
      eligible_triple roots (fun G hG => ⟨(hC G hG).1, (hC G hG).2.1⟩) hcover (hA L hLA) hLgood
    refine ⟨p, q, r, hL, Finset.mem_biUnion.mpr ⟨(G, H, I), ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hG, Finset.mem_product.mpr ⟨hH, hI⟩⟩, he⟩
    · have memU (G) (p : ℝ²) (hp : p ∈ T \ E) (hpz : eval (fun i => (p i : ℂ)) G = 0) :
          (fun i => (p i : ℂ)) ∈ U G :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpz⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨memU G p hp hpz, Finset.mem_product.mpr ⟨memU H q hq hqz, memU I r hr hrz⟩⟩,
        complex_point_injective.ne hpq, complex_point_injective.ne hpr,
        complex_point_injective.ne hqr, complex_line_mem (hL ▸ hrL)⟩
  choose p q r hline hm using cert
  have hgood : good.card ≤ (patterns.biUnion triples).card := by
    have hb : (Finset.univ : Finset good).card ≤ (patterns.biUnion triples).card := by
      apply Finset.card_le_card_of_injOn (fun L : good =>
        ((fun i => (p L i : ℂ)), (fun i => (q L i : ℂ)), (fun i => (r L i : ℂ))))
      · intro L _
        exact hm L
      · intro L _ M _ he
        have hp := complex_point_injective (congrArg Prod.fst he)
        have hq := complex_point_injective (congrArg (fun t => t.2.1) he)
        apply Subtype.ext
        rw [← hline L, ← hline M, hp, hq]
    simpa using hb
  have hn : N ≤ S.card := by omega
  have hbound (g) (hg : g ∈ patterns) : ((triples g).card : ℝ) ≤ ε * (S.card : ℝ)^2 := by
    obtain ⟨hg, he⟩ := Finset.mem_filter.mp hg
    obtain ⟨hG, hH, hI⟩ := (Finset.mem_product.mp hg).imp_right Finset.mem_product.mp
    obtain ⟨hG, hGlo, hGhi⟩ := hC _ hG
    obtain ⟨hH, hHlo, hHhi⟩ := hC _ hH
    obtain ⟨hI, hIlo, hIhi⟩ := hC _ hI
    exact hN S.card hn _ _ _ hG hH hI hGlo hHlo hIlo hGhi hHhi hIhi he
      _ _ _ (hU _) (hU _) (hU _) (hz _) (hz _) (hz _)
  have hpatt : patterns.card ≤ d^3 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simpa [Finset.card_product, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul hCd (Nat.mul_le_mul hCd hCd)
  have hgoodR : (good.card : ℝ) ≤ (d : ℝ)^3 * (ε * (S.card : ℝ)^2) := by
    calc
      _ ≤ ∑ g ∈ patterns, ((triples g).card : ℝ) := by
        exact_mod_cast hgood.trans Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ patterns, ε * (S.card : ℝ)^2 := Finset.sum_le_sum hbound
      _ = (patterns.card : ℝ) * (ε * (S.card : ℝ)^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpatt) (by positivity)
  have hεd : (d : ℝ)^3 * ε ≤ c / 4 := by
    have heq : 4 * ((d : ℝ)^3 + 1) * ε = c := by
      dsimp [ε]
      field_simp
    nlinarith [hε.le]
  have hgoodR' : (good.card : ℝ) ≤ (c / 4) * (S.card : ℝ)^2 := by
    rw [← mul_assoc] at hgoodR
    exact hgoodR.trans (mul_le_mul_of_nonneg_right hεd (sq_nonneg _))
  have hK' : (K : ℝ) ≤ S.card := by exact_mod_cast (show K ≤ S.card by omega)
  have hlinear : 4 * (d : ℝ) < (c / 4) * (S.card : ℝ) := by
    have h := ((div_lt_iff₀ hc).mp hK).trans_le (mul_le_mul_of_nonneg_right hK' hc.le)
    linarith
  have hnpos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hhitR : (hit.card : ℝ) < (c / 4) * (S.card : ℝ)^2 := by
    calc
      _ ≤ 4 * (d : ℝ) * (S.card : ℝ) := by exact_mod_cast hhit
      _ < ((c / 4) * (S.card : ℝ)) * (S.card : ℝ) := mul_lt_mul_of_pos_right hlinear hnpos
      _ = _ := by ring
  have hsplit : hit.card + good.card = A.card := Finset.card_filter_add_card_filter_not _
  have hs : (A.card : ℝ) = (hit.card : ℝ) + (good.card : ℝ) := by exact_mod_cast hsplit.symm
  linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3_H2_R1
