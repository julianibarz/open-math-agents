import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R3_H2_R1
import Mathlib

-- Step H1 of reduction Erdos101.erdos_101.R5.H2.R2.H2.R3.H2.R1 (reductions/Erdos101.erdos_101.R5.H2.R2.H2.R3.H2.R1.lean)
-- Credit: @julianibarz

/-! Factor over the complex numbers and bound the deleted real sample. -/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3_H2_R1

open EuclideanGeometry Finset MvPolynomial
open scoped Classical

private lemma complex_factors (F : MvPolynomial (Fin 2) ℂ) (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℂ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree) ∧
      ∀ p : Fin 2 → ℂ, eval p F = 0 → ∃ G ∈ C, eval p G = 0 := by
  by_cases hu : IsUnit F
  · refine ⟨∅, by simp, by simp, ?_⟩
    exact fun p hp => False.elim ((hu.map (eval p)).ne_zero hp)
  obtain ⟨Q, hi, R, he⟩ := WfDvdMonoid.exists_irreducible_factor hu hF
  have hR : R ≠ 0 := by rintro rfl; simp [he] at hF
  have hQ : 1 ≤ Q.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
    have hn : Q.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hc
      exact hi.ne_zero hc
    exact hi.not_isUnit (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  have hdeg : F.totalDegree = Q.totalDegree + R.totalDegree := by
    rw [he, totalDegree_mul_of_isDomain hi.ne_zero hR]
  obtain ⟨cs, hcard, hcs, hzero⟩ := complex_factors R hR
  refine ⟨insert Q cs, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
  · intro G hG
    rcases Finset.mem_insert.mp hG with rfl | hG
    · exact ⟨hi, hQ, by omega⟩
    · obtain ⟨hirr, hlow, hhigh⟩ := hcs G hG
      exact ⟨hirr, hlow, by omega⟩
  · intro p hp
    rw [he, map_mul, mul_eq_zero] at hp
    rcases hp with hz | hz
    · exact ⟨Q, Finset.mem_insert_self _ _, hz⟩
    · obtain ⟨G, hG, hz⟩ := hzero p hz
      exact ⟨G, Finset.mem_insert_of_mem hG, hz⟩
termination_by F.totalDegree
decreasing_by omega

-- Coefficient argument from R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3_H3_R1.
private lemma complex_affine_form {F : MvPolynomial (Fin 2) ℂ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℂ, F = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u, v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1, hu.symm, huv.symm]
  by_cases h2 : w = v
  · simp [h2, hv.symm, huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0
    ext i
    fin_cases i <;> simp [h]
  · apply h1
    ext i
    fin_cases i <;> simp [u, h]
  · apply h2
    ext i
    fin_cases i <;> simp [v, h]

private lemma real_affine_trace (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Collinear ℝ {p : ℝ² | c + a * p 0 + b * p 1 = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by simpa using hne
      exact ⟨0, 0, fun p hp => False.elim (hc (by simpa using hp))⟩
    refine ⟨!₂[0, -c/b], !₂[1, 0], ?_⟩
    intro p hp
    have h : c + b * p 1 = 0 := by simpa using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      exact (eq_div_iff hb).mpr (by linarith)
  · refine ⟨!₂[-c/a, 0], !₂[-b/a, 1], ?_⟩
    intro p hp
    have h : c + a * p 0 + b * p 1 = 0 := hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linarith
    · simp

private lemma line_trace_collinear {G : MvPolynomial (Fin 2) ℂ} (hG : G ≠ 0)
    (hd : G.totalDegree ≤ 1) :
    Collinear ℝ {p : ℝ² | eval (fun i => (p i : ℂ)) G = 0} := by
  obtain ⟨a, b, c, rfl⟩ := complex_affine_form hd
  have he (p : ℝ²) (hp : eval (fun i => (p i : ℂ)) (C c + C a * X 0 + C b * X 1) = 0) :
      c + a * (p 0 : ℂ) + b * (p 1 : ℂ) = 0 := by simpa using hp
  by_cases hre : a.re ≠ 0 ∨ b.re ≠ 0 ∨ c.re ≠ 0
  · apply (real_affine_trace a.re b.re c.re hre).subset
    intro p hp
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (he p hp)
  · have him : a.im ≠ 0 ∨ b.im ≠ 0 ∨ c.im ≠ 0 := by
      by_contra him
      push Not at hre him
      obtain ⟨ha, hb, hc⟩ := hre
      obtain ⟨ha', hb', hc'⟩ := him
      have hzero (z : ℂ) (h₁ : z.re = 0) (h₂ : z.im = 0) : z = 0 := by
        apply Complex.ext <;> assumption
      exact hG (by simp [hzero a ha ha', hzero b hb hb', hzero c hc hc'])
    apply (real_affine_trace a.im b.im c.im him).subset
    intro p hp
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im (he p hp)

private lemma line_trace_card {G : MvPolynomial (Fin 2) ℂ} (hG : G ≠ 0)
    (hd : G.totalDegree ≤ 1) (T : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²)) :
    (T.filter (fun p => eval (fun i => (p i : ℂ)) G = 0)).card ≤ 4 := by
  by_contra! h
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (B : Set ℝ²) (Finset.coe_subset.mpr (hB.trans (Finset.filter_subset ..)))
    B.finite_toSet (by simpa using hcard)
  exact (line_trace_collinear hG hd).subset (fun p hp => (Finset.mem_filter.mp (hB hp)).2)

theorem prove_H1 :
  ∀ (T : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (d : ℕ),
    NonCollinearFor 5 (T : Set ℝ²) → F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ T, eval (fun i => p i) F = 0) →
    ∃ (E : Finset ℝ²) (C : Finset (MvPolynomial (Fin 2) ℂ)),
      E ⊆ T ∧ E.card ≤ 4 * d ∧ C.card ≤ d ∧
      (∀ G ∈ C, Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ d) ∧
      ∀ p ∈ T \ E, ∃ G ∈ C, eval (fun i => (p i : ℂ)) G = 0 := by
  intro T F d hT hF hd hzero
  let P := MvPolynomial.map Complex.ofRealHom F
  have hP : P ≠ 0 := by
    intro h
    apply hF
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    simpa using h
  have hPd : P.totalDegree = F.totalDegree := by
    simp only [P, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (f := Complex.ofRealHom) Complex.ofReal_injective]
  have hPz (p) (hp : p ∈ T) : eval (fun i => (p i : ℂ)) P = 0 := by
    have hcoords : Complex.ofRealHom ∘ (fun i : Fin 2 => p i) = (fun i => (p i : ℂ)) := by
      funext i
      exact Complex.ofRealHom_eq_coe (p i)
    rw [← hcoords]
    simpa only [P, hzero p hp, map_zero] using
      (MvPolynomial.map_eval Complex.ofRealHom (fun i => p i) F).symm
  obtain ⟨cs, hcard, hcs, hfind⟩ := complex_factors P hP
  let linear := cs.filter (fun G => G.totalDegree ≤ 1)
  let nonlinear := cs.filter (fun G => 2 ≤ G.totalDegree)
  let trace (G : MvPolynomial (Fin 2) ℂ) := T.filter (fun p => eval (fun i => (p i : ℂ)) G = 0)
  let E := linear.biUnion trace
  have hcard' : cs.card ≤ d := hcard.trans (hPd ▸ hd)
  refine ⟨E, nonlinear, ?_, ?_, (Finset.card_filter_le _ _).trans hcard', ?_, ?_⟩
  · intro p hp
    obtain ⟨G, _, hpG⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpG).1
  · calc
      E.card ≤ ∑ G ∈ linear, (trace G).card := Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ linear, 4 := Finset.sum_le_sum fun G hG =>
        line_trace_card (hcs G (Finset.mem_filter.mp hG).1).1.ne_zero
          (Finset.mem_filter.mp hG).2 T hT
      _ = 4 * linear.card := by simp [Nat.mul_comm]
      _ ≤ 4 * d := Nat.mul_le_mul_left 4 ((Finset.card_filter_le _ _).trans hcard')
  · intro G hG
    obtain ⟨hG, hlow⟩ := Finset.mem_filter.mp hG
    exact ⟨(hcs G hG).1, hlow, (hcs G hG).2.2.trans (hPd ▸ hd)⟩
  · intro p hp
    obtain ⟨hpT, hpE⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨G, hG, hz⟩ := hfind (fun i => (p i : ℂ)) (hPz p hpT)
    refine ⟨G, Finset.mem_filter.mpr ⟨hG, ?_⟩, hz⟩
    by_contra! hsmall
    exact hpE (Finset.mem_biUnion.mpr
      ⟨G, Finset.mem_filter.mpr ⟨hG, by omega⟩, Finset.mem_filter.mpr ⟨hpT, hz⟩⟩)

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3_H2_R1.H1 := OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3_H2_R1.prove_H1
