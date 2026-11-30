import OMAStatements.S_mo_179522
import Mathlib

namespace OMA.UltraProof

open Polynomial Set
open scoped nonZeroDivisors

private theorem irreducible_binomial (m : ℕ) (hm : m ≠ 0) :
    Irreducible (X ^ m - C (2 : ℤ)) := by
  let f : ℤ[X] := X ^ m - C 2
  have hf : f.Monic := monic_X_pow_sub_C 2 hm
  have hd : f.degree = (m : WithBot ℕ) := by
    rw [degree_eq_natDegree hf.ne_zero, natDegree_X_pow_sub_C]
  refine irreducible_of_eisenstein_criterion
    (Ideal.isPrime_span_singleton_of_prime Int.prime_two) ?_ ?_ ?_ ?_ hf.isPrimitive
  · change f.leadingCoeff ∉ Ideal.span {2}
    rw [hf.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro i hi
    have him : i ≠ m := by
      rintro rfl
      rw [hd] at hi
      exact (lt_irrefl _ hi)
    rw [Ideal.mem_span_singleton]
    simp only [coeff_sub, coeff_X_pow, coeff_C, if_neg him, zero_sub]
    split <;> norm_num
  · rw [hd]
    exact_mod_cast Nat.pos_of_ne_zero hm
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [coeff_X_pow, hm.symm]

private theorem exists_integer_polynomial {q : ℚ[X]} (hq : Irreducible q)
    {x : ℝ} (hx : aeval x q = 0) :
    ∃ P : ℤ[X], Irreducible P ∧ P.natDegree = q.natDegree ∧ aeval x P = 0 := by
  let p : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ q
  obtain ⟨b, hb, hmap⟩ := IsLocalization.integerNormalization_spec ℤ⁰ q
  change p.map (algebraMap ℤ ℚ) = b • q at hmap
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul] at hmap
  have hbq : (b : ℚ) ≠ 0 := by
    exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hp : p ≠ 0 := by
    intro hp
    rw [hp, Polynomial.map_zero] at hmap
    exact (mul_ne_zero (C_ne_zero.mpr hbq) hq.ne_zero) hmap.symm
  refine ⟨p.primPart, ?_, ?_, ?_⟩
  · apply (p.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).2
    have hu : IsUnit (C (b : ℚ)) := isUnit_C.mpr hbq.isUnit
    have hpmap : Irreducible (p.map (algebraMap ℤ ℚ)) :=
      hmap ▸ (associated_unit_mul_left q _ hu).symm.irreducible hq
    have hpmul : p.map (algebraMap ℤ ℚ) =
        C (algebraMap ℤ ℚ p.content) * p.primPart.map (algebraMap ℤ ℚ) := by
      conv_lhs => rw [p.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, map_C]
    have hc : algebraMap ℤ ℚ p.content ≠ 0 :=
      (FaithfulSMul.algebraMap_injective ℤ ℚ).ne (content_eq_zero_iff.not.mpr hp)
    exact (associated_unit_mul_left _ _ (isUnit_C.mpr hc.isUnit)).irreducible (hpmul ▸ hpmap)
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective ℤ ℚ), hmap, natDegree_C_mul hbq]
  · exact aeval_primPart_eq_zero hp (IsLocalization.integerNormalization_aeval_eq_zero ℤ⁰ q hx)

private theorem dense_degree (m : ℕ) (hm : m ≠ 0) :
    Dense {x : ℝ | ∃ P : ℤ[X], S_mo_179522.IsAlgDegree m x P} := by
  let β : ℝ := (2 : ℝ) ^ (1 / (m : ℝ))
  have hmp : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hβ : β ^ m = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    simp [hmp]
  let f : ℚ[X] := X ^ m - C 2
  have hf : Irreducible f := by
    have hZ := (monic_X_pow_sub_C (2 : ℤ) hm).isPrimitive
      |>.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
    simpa [f, C_ofNat] using hZ.mp (irreducible_binomial m hm)
  let shift := Homeomorph.addRight β
  have hd : DenseRange (fun r : ℚ => (r : ℝ) + β) :=
    shift.surjective.denseRange.comp Rat.denseRange_cast shift.continuous
  refine hd.mono ?_
  rintro _ ⟨r, rfl⟩
  let q := f.comp (X + C (-r))
  have hq : Irreducible q :=
    (MulEquiv.irreducible_iff (algEquivAevalXAddC (-r))).2 hf
  have hx : aeval ((r : ℝ) + β) q = 0 := by
    have he : aeval ((r : ℝ) + β) (X + C (-r)) = β := by
      simp
    change aeval ((r : ℝ) + β) (f.comp (X + C (-r))) = 0
    rw [aeval_comp, he]
    simp [f, hβ]
  obtain ⟨P, hP, hdeg, hroot⟩ := exists_integer_polynomial hq hx
  refine ⟨P, hP, ?_, hroot⟩
  rw [hdeg]
  change (f.comp (X + C (-r))).natDegree = m
  rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_X_pow_sub_C]

open S_mo_179522

private theorem ultra_topology (m : ℕ)
    (hd : Dense {x : ℝ | ∃ P : Polynomial ℤ, IsAlgDegree m x P}) :
    IsGδ (UmUltra m) ∧ Dense (UmUltra m) ∧ Uncountable (UmUltra m) := by
  let U : ℕ → Set ℝ := fun n =>
    ⋃ (α : ℝ) (P : Polynomial ℤ) (_ : IsAlgDegree m α P),
      Metric.ball α ((Real.exp (Real.exp (Real.exp (polyHeight P : ℝ)))) ^ (-(n : ℝ)))
  have hU : UmUltra m = ⋂ n, U n := by
    ext x
    simp only [UmUltra, U, mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.mem_ball, Real.dist_eq,
      exists_prop]
    constructor
    · rintro ⟨α, P, h⟩ n
      exact ⟨α n, P n, h n⟩
    · intro h
      choose α P h using h
      exact ⟨α, P, h⟩
  have hopen (n : ℕ) : IsOpen (U n) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hdense (n : ℕ) : Dense (U n) := by
    refine hd.mono ?_
    rintro α ⟨P, hP⟩
    exact mem_iUnion.2 ⟨α, mem_iUnion.2 ⟨P, mem_iUnion.2 ⟨hP,
      Metric.mem_ball_self (Real.rpow_pos_of_pos (Real.exp_pos _) _)⟩⟩⟩
  have hg : IsGδ (UmUltra m) := hU ▸ IsGδ.iInter_of_isOpen hopen
  have hu : Dense (UmUltra m) := hU ▸ dense_iInter_of_isOpen hopen hdense
  refine ⟨hg, hu, (uncountable_iff_not_countable _).2 ?_⟩
  intro hc
  have hs : (UmUltra m).Countable := hc.to_set
  have hi := hu.inter_of_Gδ hg hs.isGδ_compl (hs.dense_compl ℝ)
  simpa using hi.nonempty

end OMA.UltraProof

theorem OMA.solution : type_of% @OMA.S_mo_179522.main := by
  intro m hm
  exact OMA.UltraProof.ultra_topology m (OMA.UltraProof.dense_degree m (Nat.ne_of_gt hm))
