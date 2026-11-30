import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2
/- References:
W. T. Gowers, A new proof of Szemerédi’s theorem for arithmetic progressions of length four, 1998. https://www.cs.umd.edu/~gasarch/TOPICS/vdw/gowers-sz-4AP.pdf
Parseval and the derivative bound adapted from proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R1.H2.R1.H2.lean.
Fourier identities adapted from reductions/Erdos138.erdos_138.variants.upper.R1.H2.R2.H3.R3.lean.
The standard character formula follows reductions/Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.lean.
-/

/-! Derivative spectra and graph energy on a finite cyclic group. -/

namespace Erdos142Spectral

open Finset ComplexConjugate
open scoped BigOperators

variable {P : ℕ} [NeZero P]

private lemma orth (b : ZMod P) :
    ∑ x : ZMod P, ZMod.stdAddChar (N := P) (x * b) = if b = 0 then (P : ℂ) else 0 := by
  classical
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar P)
  rw [h]
  split_ifs <;> simp [ZMod.card]

private lemma inner (v w : ZMod P) (a b : ℂ) :
    ∑ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) = if v = w then a * b * P else 0 := by
  have h : ∀ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) =
      a * b * ZMod.stdAddChar (N := P) (ξ * (v - w)) := by
    intro ξ
    rw [← AddChar.map_neg_eq_conj, show ξ * (v - w) = v * ξ + -(w * ξ) by ring,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [h, ← mul_sum, orth, sub_eq_zero]
  split_ifs <;> simp

/-- Parseval for the standard characters of `ZMod P`. -/
private lemma parseval (h : ZMod P → ℂ) :
    ∑ ξ : ZMod P, ‖∑ v, h v * ZMod.stdAddChar (N := P) (v * ξ)‖ ^ 2 = P * ∑ v, ‖h v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp_rw [inner, sum_ite_eq, mem_univ, if_true]
  ring

/-- The squared modulus of a Fourier coefficient is the transform of the autocorrelation. -/
private lemma dft_normsq (g : ZMod P → ℝ) (ξ : ZMod P) :
    ((‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ v, ((∑ a, g a * g (a + v) : ℝ) : ℂ) * ZMod.stdAddChar (N := P) (v * ξ) := by
  push_cast
  rw [← Complex.mul_conj', ZMod.dft_apply]
  simp_rw [smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine (Equiv.sum_comp (Equiv.addLeft a) _).symm.trans ?_
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [← AddChar.map_neg_eq_conj, neg_neg, show v * ξ = -(a * ξ) + (a + v) * ξ by ring,
    AddChar.map_add_eq_mul]
  ring


private lemma phase_eq {p : ℕ} [NeZero p] (j : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℕ) : ℂ) / (p : ℂ)) =
      ZMod.stdAddChar j := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private lemma correlation_sum (g : ZMod P → ℝ) :
    (∑ h : ZMod P, ∑ x : ZMod P, g x * g (x + h)) = (∑ x, g x) ^ 2 := by
  rw [sum_comm, sq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x) (fun y => g x * g y)]
  rfl

private lemma derivative_bound (g : ZMod P → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod P,
      (∑ t : ZMod P, (∑ x : ZMod P, g x * g (x + t)) ^ 2) ≤
        (P : ℝ) * ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 := by
  classical
  let A (ξ : ZMod P) := ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2
  obtain ⟨ξ, -, hξ⟩ := exists_max_image univ A univ_nonempty
  have hmax (ω : ZMod P) : A ω ≤ A ξ := hξ ω (mem_univ ω)
  have hfourth : (∑ ω : ZMod P, (A ω) ^ 2) =
      P * ∑ t : ZMod P, (∑ x : ZMod P, g x * g (x + t)) ^ 2 := by
    have h := parseval (P := P) fun t => ((∑ x, g x * g (x + t) : ℝ) : ℂ)
    simp_rw [← dft_normsq g, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hsecond : (∑ ω : ZMod P, A ω) = P * ∑ x : ZMod P, (g x) ^ 2 := by
    have h := parseval (P := P) fun x => (g x : ℂ)
    have hneg := Equiv.sum_comp (Equiv.neg (ZMod P))
      (fun ω : ZMod P => ‖∑ x : ZMod P, (g x : ℂ) * ZMod.stdAddChar (x * ω)‖ ^ 2)
    simp only [Equiv.neg_apply, mul_neg] at hneg
    rw [← hneg] at h
    simpa only [A, ZMod.dft_apply, smul_eq_mul, mul_comm (ZMod.stdAddChar _) (↑(g _)),
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  have hsize : (∑ x : ZMod P, (g x) ^ 2) ≤ P := by
    calc
      _ ≤ ∑ _ : ZMod P, (1 : ℝ) := sum_le_sum fun x _ => by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
      _ = _ := by simp [ZMod.card]
  refine ⟨ξ, le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (NeZero.pos P))⟩
  calc
    _ = ∑ ω : ZMod P, (A ω) ^ 2 := hfourth.symm
    _ ≤ ∑ ω : ZMod P, A ξ * A ω := sum_le_sum fun ω _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hmax ω) (sq_nonneg _)
    _ = A ξ * ((P : ℝ) * ∑ x : ZMod P, (g x) ^ 2) := by rw [← mul_sum, hsecond]
    _ ≤ A ξ * ((P : ℝ) * P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = _ := by change A ξ * ((P : ℝ) * P) = (P : ℝ) * ((P : ℝ) * A ξ); ring

private noncomputable abbrev phase (x : ZMod P) : ℂ := ZMod.stdAddChar x

private lemma phase_sub (a b : ZMod P) :
    phase a * conj (phase b) = phase (a - b) := by
  change ZMod.stdAddChar a * conj (ZMod.stdAddChar b) = ZMod.stdAddChar (a - b)
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

private lemma shift_sum {R : Type*} [AddCommMonoid R] (F : ZMod P → R) (x : ZMod P) :
    (∑ y, F (x + y)) = ∑ y, F y :=
  Equiv.sum_comp (Equiv.addLeft x) F

private noncomputable def spectrum (f : ZMod P → ℝ) (ξ : ZMod P → ZMod P) : ℝ :=
  ∑ h, ‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * phase (x * ξ h)‖ ^ 2

private noncomputable def graphEnergy (ξ : ZMod P → ZMod P) : ℝ :=
  ((univ : Finset (ZMod P × ZMod P × ZMod P × ZMod P)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card

private noncomputable def derivative (f : ZMod P → ℝ) (d x : ZMod P) : ℂ :=
  ((f x * f (x + d) : ℝ) : ℂ)

private noncomputable def row (f : ZMod P → ℝ) (ξ : ZMod P → ZMod P) (d x : ZMod P) : ℂ :=
  ∑ z, derivative f d z * phase (d * ξ (z - x))

private noncomputable def phaseCorr (ξ : ZMod P → ZMod P) (d t : ZMod P) : ℂ :=
  ∑ h, phase (d * (ξ h - ξ (h + t)))

private lemma spectrum_expand (f : ZMod P → ℝ) (ξ : ZMod P → ZMod P) :
    (spectrum f ξ : ℂ) = ∑ d, ∑ x, derivative f d x * row f ξ d x := by
  unfold spectrum row
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  have step (h : ZMod P) :
      (∑ y, ∑ x, (f y : ℂ) * (f (y + h) : ℂ) * phase (y * ξ h) *
          ((f x : ℂ) * (f (x + h) : ℂ) * conj (phase (x * ξ h)))) =
        ∑ x, ∑ d, derivative f d x * (derivative f d (x + h) * phase (d * ξ h)) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← shift_sum (fun y => (f y : ℂ) * (f (y + h) : ℂ) * phase (y * ξ h) *
          ((f x : ℂ) * (f (x + h) : ℂ) * conj (phase (x * ξ h)))) x]
    refine sum_congr rfl fun d _ => ?_
    simp only [derivative, Complex.ofReal_mul]
    rw [show x + d + h = x + h + d by abel]
    calc
      _ = (f (x + d) : ℂ) * (f (x + h + d) : ℂ) * (f x : ℂ) * (f (x + h) : ℂ) *
          (phase ((x + d) * ξ h) * conj (phase (x * ξ h))) := by ring
      _ = _ := by rw [phase_sub, show (x + d) * ξ h - x * ξ h = d * ξ h by ring]; ring
  simp_rw [step]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← shift_sum (fun z => derivative f d x * (derivative f d z * phase (d * ξ (z - x)))) x]
  simp only [add_sub_cancel_left]

private lemma row_expand (f : ZMod P → ℝ) (ξ : ZMod P → ZMod P) (d : ZMod P) :
    ((∑ x, ‖row f ξ d x‖ ^ 2 : ℝ) : ℂ) =
      ∑ t, (∑ z, derivative f d z * derivative f d (z + t)) * phaseCorr ξ d t := by
  unfold row phaseCorr
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, derivative, Complex.conj_ofReal,
    sum_mul]
  simp_rw [mul_sum]
  have step (x z : ZMod P) :
      (∑ w, ((f z * f (z + d) : ℝ) : ℂ) * phase (d * ξ (z - x)) *
        (((f w * f (w + d) : ℝ) : ℂ) * conj (phase (d * ξ (w - x))))) =
      ∑ t, derivative f d z * derivative f d (z + t) *
        phase (d * (ξ (z - x) - ξ (z - x + t))) := by
    rw [← shift_sum (fun w => ((f z * f (z + d) : ℝ) : ℂ) * phase (d * ξ (z - x)) *
        (((f w * f (w + d) : ℝ) : ℂ) * conj (phase (d * ξ (w - x))))) z]
    refine sum_congr rfl fun t _ => ?_
    simp only [derivative]
    rw [show z + t - x = z - x + t by abel, mul_sub, ← phase_sub]
    ring
  -- Compare the coefficient for each translation.
  simp_rw [step]
  rw [sum_comm]
  conv_lhs => enter [2, z]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  refine sum_congr rfl fun z _ => ?_
  simp only [← mul_sum, derivative, Complex.ofReal_mul]
  apply congrArg (fun v =>
    ((f z : ℂ) * f (z + d) * ((f (z + t) : ℂ) * f (z + t + d))) * v)
  simpa only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft, sub_eq_add_neg] using
    Equiv.sum_comp ((Equiv.neg (ZMod P)).trans (Equiv.addLeft z))
    (fun h => phase (d * (ξ h - ξ (h + t))))

private lemma graphEnergy_count (ξ : ZMod P → ZMod P) :
    (graphEnergy ξ : ℂ) =
      ∑ t, ∑ h, ∑ k, if ξ h - ξ (h + t) = ξ k - ξ (k + t) then (1 : ℂ) else 0 := by
  classical
  let e : (ZMod P × ZMod P × ZMod P × ZMod P) ≃
      (ZMod P × ZMod P × ZMod P × ZMod P) :=
    { toFun := fun ⟨t,h,k,j⟩ => ⟨h,k+t+j,h+t,k⟩
      invFun := fun ⟨a,b,c,k⟩ => ⟨c-a,a,k,b-k-(c-a)⟩
      left_inv := by
        rintro ⟨t, h, k, j⟩
        simp
        abel
      right_inv := by
        rintro ⟨a, b, c, k⟩
        simp }
  let F : (ZMod P × ZMod P × ZMod P × ZMod P) → ℂ := fun r =>
    if r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2 then 1 else 0
  have hcard : (graphEnergy ξ : ℂ) = ∑ r, F r := by
    simp [F, graphEnergy]
  rw [hcard, ← Equiv.sum_comp e F]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  have htest (j : ZMod P) : F (e (t,h,k,j)) =
      if j = 0 then (if ξ h - ξ (h + t) = ξ k - ξ (k + t) then (1 : ℂ) else 0) else 0 := by
    change (if h + (k + t + j) = h + t + k ∧ ξ h + ξ (k + t + j) = ξ (h + t) + ξ k
      then 1 else 0) = _
    have he : h + (k + t + j) = h + t + k ↔ j = 0 := by
      rw [show h + (k + t + j) = h + t + k + j by abel]
      constructor
      · intro hj
        apply add_left_cancel (a := h + t + k)
        simpa only [add_zero] using hj
      · rintro rfl
        exact add_zero _
    simp only [he]
    by_cases hj : j = 0
    · subst j
      simp only [add_zero, true_and, ↓reduceIte]
      have he' : ξ h + ξ (k + t) = ξ (h + t) + ξ k ↔
          ξ h - ξ (h + t) = ξ k - ξ (k + t) := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (ξ (h + t))]
      simp only [he']
    · simp [hj]
  simp_rw [htest]
  simp

private lemma phaseCorr_energy (ξ : ZMod P → ZMod P) :
    (∑ d, ∑ t, ‖phaseCorr ξ d t‖ ^ 2) = (P : ℝ) * graphEnergy ξ := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [phaseCorr, ← Complex.mul_conj', map_sum, sum_mul, mul_sum, phase_sub, ← mul_sub]
  rw [sum_comm]
  conv_lhs => enter [2, t]; rw [sum_comm]
  conv_lhs => enter [2, t, 2, h]; rw [sum_comm]
  simp_rw [orth, sub_eq_zero]
  rw [graphEnergy_count]
  simp_rw [mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private lemma norm_double_sum (F : ZMod P → ZMod P → ℂ) :
    ‖∑ a, ∑ b, F a b‖ ≤ ∑ a, ∑ b, ‖F a b‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

private lemma double_cs (A : ZMod P → ZMod P → ℝ) :
    (∑ a, ∑ b, A a b) ^ 2 ≤ (P : ℝ) ^ 2 * ∑ a, ∑ b, (A a b) ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod P × ZMod P))
    (fun _ => (1 : ℝ)) (fun r => A r.1 r.2)
  simpa [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, pow_two] using h

private lemma energy_bound (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod P → ZMod P) :
    spectrum f ξ ^ 4 ≤ (P : ℝ) ^ 9 * graphEnergy ξ := by
  have hd (d x : ZMod P) : ‖derivative f d x‖ ≤ 1 := by
    rw [derivative, Complex.norm_real, Real.norm_eq_abs, abs_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (hf x) (hf (x + d)) (abs_nonneg _) zero_le_one
  have hs : 0 ≤ spectrum f ξ := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : spectrum f ξ ≤ ∑ d, ∑ x, ‖row f ξ d x‖ := by
    calc
      _ = ‖(spectrum f ξ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
      _ ≤ ∑ d, ∑ x, ‖derivative f d x * row f ξ d x‖ := by
        rw [spectrum_expand]
        exact norm_double_sum _
      _ ≤ _ := sum_le_sum fun d _ => sum_le_sum fun x _ => by
        rw [norm_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hd d x) (norm_nonneg (row f ξ d x))
  have h₂ : (∑ d, ∑ x, ‖row f ξ d x‖ ^ 2) ≤ (P : ℝ) * ∑ d, ∑ t, ‖phaseCorr ξ d t‖ := by
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    calc
      _ = ‖((∑ x, ‖row f ξ d x‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
      _ ≤ ∑ t, ‖∑ z, derivative f d z * derivative f d (z + t)‖ * ‖phaseCorr ξ d t‖ := by
        rw [row_expand]
        simpa only [norm_mul] using
          (norm_sum_le univ (fun t => (∑ z, derivative f d z * derivative f d (z + t)) *
            phaseCorr ξ d t))
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc
          _ ≤ ∑ z, ‖derivative f d z * derivative f d (z + t)‖ := norm_sum_le _ _
          _ ≤ ∑ _ : ZMod P, (1 : ℝ) := sum_le_sum fun z _ => by
            rw [norm_mul, ← one_mul (1 : ℝ)]
            exact mul_le_mul (hd d z) (hd d (z + t)) (norm_nonneg _) zero_le_one
          _ = _ := by simp [ZMod.card]
  have h₃ : spectrum f ξ ^ 2 ≤ (P : ℝ) ^ 3 * ∑ d, ∑ t, ‖phaseCorr ξ d t‖ := by
    calc
      _ ≤ (∑ d, ∑ x, ‖row f ξ d x‖) ^ 2 := pow_le_pow_left₀ hs h₁ 2
      _ ≤ (P : ℝ) ^ 2 * ∑ d, ∑ x, ‖row f ξ d x‖ ^ 2 := double_cs _
      _ ≤ (P : ℝ) ^ 2 * ((P : ℝ) * ∑ d, ∑ t, ‖phaseCorr ξ d t‖) :=
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = _ := by ring
  calc
    _ = (spectrum f ξ ^ 2) ^ 2 := by ring
    _ ≤ ((P : ℝ) ^ 3 * ∑ d, ∑ t, ‖phaseCorr ξ d t‖) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₃ 2
    _ = (P : ℝ) ^ 6 * (∑ d, ∑ t, ‖phaseCorr ξ d t‖) ^ 2 := by ring
    _ ≤ (P : ℝ) ^ 6 * ((P : ℝ) ^ 2 * ∑ d, ∑ t, ‖phaseCorr ξ d t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (double_cs _) (by positivity)
    _ = _ := by rw [phaseCorr_energy]; ring

end Erdos142Spectral

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2.H3 := by
  classical
  intro p hp f hf
  let g (h x : ZMod p) := f x * f (x + h)
  have hg (h x : ZMod p) : |g h x| ≤ 1 := by
    dsimp only [g]
    rw [abs_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (hf x) (hf (x + h)) (abs_nonneg _) zero_le_one
  choose k hk using fun h : ZMod p => Erdos142Spectral.derivative_bound (g h) (hg h)
  refine ⟨fun h => -k h, ?_, ?_⟩
  · simp_rw [Erdos142Spectral.phase_eq, mul_neg]
    rw [sum_comm]
    rw [mul_sum]
    refine sum_le_sum fun h _ => ?_
    calc
      _ = ∑ t : ZMod p, (∑ x : ZMod p, g h x * g h (x + t)) ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← Erdos142Spectral.correlation_sum (fun x => g h x * g h (x + t)), sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
        simp only [g]
        ring_nf
      _ ≤ (p : ℝ) * ‖ZMod.dft (fun x => (g h x : ℂ)) (k h)‖ ^ 2 := hk h
      _ = _ := by simp only [ZMod.dft_apply, smul_eq_mul, g, mul_comm (ZMod.stdAddChar _) _]
  · simp_rw [Erdos142Spectral.phase_eq]
    exact Erdos142Spectral.energy_bound f hf (fun h => -k h)
