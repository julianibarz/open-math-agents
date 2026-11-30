import OMAStatements.S_mo_29478
/- References:
Wadim Zudilin, Trigonometry related to Rogers–Ramanujan identities, MathOverflow, 2010. https://mathoverflow.net/questions/29478
Max Alekseyev, answer to Trigonometry related to Rogers–Ramanujan identities, MathOverflow, 2024. https://mathoverflow.net/questions/29478#answers
-/

-- Problem: mo-29478 (statement written in this run, statements/mo-29478.lean)
-- Credit: @julianibarz

namespace OMA.MO29478

open OMA.S_mo_29478

private def inputs {K : Type*} [Field K] (b : ℕ → K) (i : Idx 4) : K :=
  (b 2 / b 5) * (if i.val = 2 then b 3 / b 4 else 1)

private def targetValue {K : Type*} [Field K] (b : ℕ → K) : K :=
  1 - (b 2 / b 3) * (b 6 / b 5)

private def factorValue {K : Type*} [Field K] (x : Idx 4 → K) (t : Factor 4) : K :=
  let p := x t.2.1 * (t.2.2.map x).prod
  if t.1 then 1 + p else 1 - p

private def productValue {K : Type*} [Field K] (x : Idx 4 → K) (L : List (Factor 4)) : K :=
  (L.map (factorValue x)).prod

private noncomputable def sine (r m : ℕ) : ℝ :=
  Real.sin ((r : ℝ) * Real.pi / 13 * m)

private lemma small_sine_pos {m : ℕ} (h₁ : 1 ≤ m) (h₂ : m ≤ 6) : 0 < sine 1 m := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast h₁
  have hm₂ : (m : ℝ) ≤ 6 := by exact_mod_cast h₂
  unfold sine
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hm : (0 : ℝ) < m := by linarith
    positivity
  · nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hm₂) Real.pi_pos.le]

private lemma small_sine_lt {m n : ℕ} (hmn : m < n) (hn : n ≤ 6) :
    sine 1 m < sine 1 n := by
  have hmnr : (m : ℝ) < n := by exact_mod_cast hmn
  have hmem (j : ℕ) (hj : j ≤ 6) :
      (1 : ℝ) * Real.pi / 13 * j ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj₆ : (j : ℝ) ≤ 6 := by exact_mod_cast hj
    constructor <;>
      nlinarith [Real.pi_pos, mul_nonneg hj₀ Real.pi_pos.le,
        mul_nonneg (sub_nonneg.mpr hj₆) Real.pi_pos.le]
  simp only [sine, Nat.cast_one]
  apply Real.strictMonoOn_sin (hmem m (by omega)) (hmem n hn)
  nlinarith [mul_pos (sub_pos.mpr hmnr) Real.pi_pos]

private lemma sine9_1 : sine 9 1 = sine 1 4 := by
  simp only [sine, Nat.cast_one, Nat.cast_ofNat]
  rw [show (9 : ℝ) * Real.pi / 13 * 1 =
    Real.pi - 1 * Real.pi / 13 * 4 by ring, Real.sin_pi_sub]

private lemma sine9_2 : sine 9 2 = -sine 1 5 := by
  simp only [sine, Nat.cast_one, Nat.cast_ofNat]
  rw [show (9 : ℝ) * Real.pi / 13 * 2 =
    1 * Real.pi / 13 * 5 + (1 : ℕ) * Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi]
  norm_num

private lemma sine9_3 : sine 9 3 = sine 1 1 := by
  simp only [sine, Nat.cast_one, Nat.cast_ofNat]
  rw [show (9 : ℝ) * Real.pi / 13 * 3 =
    1 * Real.pi / 13 * 1 + (2 : ℕ) * Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi]
  norm_num

private lemma sine9_4 : sine 9 4 = sine 1 3 := by
  simp only [sine, Nat.cast_one, Nat.cast_ofNat]
  rw [show (9 : ℝ) * Real.pi / 13 * 4 =
    -(1 * Real.pi / 13 * 3) + (3 : ℕ) * Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi, Real.sin_neg]
  norm_num

private lemma sine9_5 : sine 9 5 = -sine 1 6 := by
  simp only [sine, Nat.cast_one, Nat.cast_ofNat]
  rw [show (9 : ℝ) * Real.pi / 13 * 5 =
    1 * Real.pi / 13 * 6 + (3 : ℕ) * Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi]
  norm_num

private lemma sine9_6 : sine 9 6 = sine 1 2 := by
  simp only [sine, Nat.cast_one, Nat.cast_ofNat]
  rw [show (9 : ℝ) * Real.pi / 13 * 6 =
    1 * Real.pi / 13 * 2 + (4 : ℕ) * Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi]
  norm_num

private lemma inputs_abs_lt_one (i : Idx 4) : |inputs (sine 9) i| < 1 := by
  have h (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ 6) :
      |sine 1 m / sine 1 n| < 1 := by
    rw [abs_of_pos (div_pos (small_sine_pos hm (by omega))
      (small_sine_pos (by omega) hn))]
    exact (div_lt_one (small_sine_pos (by omega) hn)).mpr (small_sine_lt hmn hn)
  simp only [inputs, sine9_2, sine9_3, sine9_4, sine9_5, neg_div_neg_eq, abs_mul]
  split_ifs
  · calc
      _ ≤ |sine 1 5 / sine 1 6| * 1 :=
        mul_le_mul_of_nonneg_left (h 1 3 (by omega) (by omega) (by omega)).le (abs_nonneg _)
      _ < 1 := by simpa using h 5 6 (by omega) (by omega) (by omega)
  · simpa using h 5 6 (by omega) (by omega) (by omega)

private lemma sin_product_difference (θ : ℝ) :
    Real.sin (θ * 3) * Real.sin (θ * 5) - Real.sin (θ * 2) * Real.sin (θ * 6) =
      Real.sin (θ * 1) * Real.sin (θ * 3) := by
  have product (x y : ℝ) :
      Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  rw [product (θ * 3), product (θ * 2), product (θ * 1)]
  rw [show θ * 3 - θ * 5 = θ * 1 - θ * 3 by ring,
    show θ * 3 + θ * 5 = θ * 2 + θ * 6 by ring,
    show θ * 2 - θ * 6 = -(θ * 1 + θ * 3) by ring, Real.cos_neg]
  ring

private lemma target_negative : targetValue (sine 9) < 0 := by
  have h₃ : 0 < sine 9 3 := by rw [sine9_3]; exact small_sine_pos (by omega) (by omega)
  have h₅ : sine 9 5 < 0 := by
    rw [sine9_5, neg_lt_zero]
    exact small_sine_pos (by omega) (by omega)
  have hs : sine 9 3 * sine 9 5 - sine 9 2 * sine 9 6 = sine 9 1 * sine 9 3 := by
    simpa [sine] using sin_product_difference (9 * Real.pi / 13)
  have h₁ : 0 < sine 9 1 := by rw [sine9_1]; exact small_sine_pos (by omega) (by omega)
  have hd := mul_neg_of_pos_of_neg h₃ h₅
  have he : targetValue (sine 9) = sine 9 1 * sine 9 3 / (sine 9 3 * sine 9 5) := by
    rw [targetValue, div_mul_div_comm, one_sub_div (ne_of_lt hd), hs]
  rw [he]
  exact div_neg_of_pos_of_neg (mul_pos h₁ h₃) hd

private lemma products_positive {x : Idx 4 → ℝ} (hx : ∀ i, |x i| < 1)
    (L : List (Factor 4)) : 0 < productValue x L := by
  have htail (l : List (Idx 4)) : |(l.map x).prod| ≤ 1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul]
      exact mul_le_one₀ (hx i).le (abs_nonneg _) ih
  have hfac (t : Factor 4) : 0 < factorValue x t := by
    have hh : |x t.2.1 * (t.2.2.map x).prod| < 1 := by
      rw [abs_mul]
      calc
        _ ≤ |x t.2.1| * 1 := mul_le_mul_of_nonneg_left (htail _) (abs_nonneg _)
        _ < 1 := by simpa using hx t.2.1
    obtain ⟨hl, hr⟩ := abs_lt.mp hh
    rcases t with ⟨_ | _, i, l⟩ <;> simp [factorValue] <;> linarith
  induction L with
  | nil => simp [productValue]
  | cons t L ih =>
    change 0 < factorValue x t * productValue x L
    exact mul_pos (hfac t) ih

private lemma map_inputs {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (b : ℕ → K) (i : Idx 4) : f (inputs b i) = inputs (f ∘ b) i := by
  by_cases hi : i.val = 2 <;> simp [inputs, hi]

private lemma map_targetValue {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (b : ℕ → K) : f (targetValue b) = targetValue (f ∘ b) := by
  simp [targetValue]

private lemma map_list_product {K L ι : Type*} [Field K] [Field L]
    (f : K →+* L) (g : ι → K) (l : List ι) :
    f (l.map g).prod = (l.map (f ∘ g)).prod := by
  rw [map_list_prod, List.map_map]

private lemma map_productValue {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (x : Idx 4 → K) (l : List (Factor 4)) :
    f (productValue x l) = productValue (f ∘ x) l := by
  have h (t : Factor 4) : f (factorValue x t) = factorValue (f ∘ x) t := by
    rcases t with ⟨_ | _, i, l⟩ <;> simp [factorValue, map_list_product]
  induction l with
  | nil => simp [productValue]
  | cons t l ih =>
    change f (factorValue x t * productValue x l) =
      factorValue (f ∘ x) t * productValue (f ∘ x) l
    rw [map_mul, h, ih]

private lemma map_equation {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (b : ℕ → K) (P Q : List (Factor 4)) :
    targetValue b = productValue (inputs b) P / productValue (inputs b) Q ↔
    targetValue (f ∘ b) =
      productValue (inputs (f ∘ b)) P / productValue (inputs (f ∘ b)) Q := by
  have h : f (targetValue b) = f (productValue (inputs b) P / productValue (inputs b) Q) ↔
      targetValue b = productValue (inputs b) P / productValue (inputs b) Q :=
    f.injective.eq_iff
  simpa only [map_targetValue, map_div₀, map_productValue, Function.comp_def, map_inputs]
    using h.symm

private lemma scale_equation {K : Type*} [Field K] (b : ℕ → K) {c : K} (hc : c ≠ 0)
    (P Q : List (Factor 4)) :
    targetValue (fun m => c * b m) =
      productValue (inputs (fun m => c * b m)) P /
        productValue (inputs (fun m => c * b m)) Q ↔
    targetValue b = productValue (inputs b) P / productValue (inputs b) Q := by
  have hx : inputs (fun m => c * b m) = inputs b := by
    funext i
    simp only [inputs, mul_div_mul_left _ _ hc]
  rw [hx]
  simp only [targetValue, mul_div_mul_left _ _ hc]

private noncomputable abbrev cyclo := Polynomial.cyclotomic 26 ℚ

private instance : Fact (Irreducible cyclo) :=
  ⟨Polynomial.cyclotomic.irreducible_rat (by norm_num)⟩

private abbrev CyclotomicField := AdjoinRoot cyclo

private noncomputable instance : Field CyclotomicField := AdjoinRoot.instField

private noncomputable def root (r : ℕ) : ℂ :=
  Complex.exp (((r : ℝ) * Real.pi / 13 : ℝ) * Complex.I)

private lemma root_primitive (r : ℕ) (hr : r.Coprime 26) :
    IsPrimitiveRoot (root r) 26 := by
  have he : (((r : ℝ) * Real.pi / 13 : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) / (26 : ℕ)) := by
    push_cast
    ring
  unfold root
  rw [he]
  exact Complex.isPrimitiveRoot_exp_of_coprime _ _ (by norm_num) hr

private lemma root_eval (r : ℕ) (hr : r.Coprime 26) :
    Polynomial.eval₂ (algebraMap ℚ ℂ) (root r) cyclo = 0 := by
  rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact (root_primitive _ hr).isRoot_cyclotomic (by norm_num)

private noncomputable def embedding (r : ℕ) (hr : r.Coprime 26) : CyclotomicField →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) (root r) (root_eval r hr)

private def sineDifference {K : Type*} [Field K] (z : K) (m : ℕ) : K :=
  z ^ m - (z ^ m)⁻¹

private lemma sineDifference_root (r m : ℕ) :
    sineDifference (root r) m = (2 * Complex.I) * (sine r m : ℂ) := by
  let θ : ℝ := (r : ℝ) * Real.pi / 13
  have hz : root r ^ m = Complex.exp ((↑(θ * m) : ℂ) * Complex.I) := by
    unfold root
    rw [← Complex.exp_nat_mul]
    congr 1
    change (m : ℂ) * ((↑θ : ℂ) * Complex.I) = ↑(θ * m) * Complex.I
    push_cast
    ring
  rw [sineDifference, hz, ← Complex.exp_neg]
  change _ = (2 * Complex.I) * (↑(Real.sin (θ * m)) : ℂ)
  rw [Complex.ofReal_sin, Complex.sin,
    show -((↑(θ * m) : ℂ) * Complex.I) = -(↑(θ * m) : ℂ) * Complex.I by ring]
  linear_combination
    (Complex.exp ((↑(θ * m) : ℂ) * Complex.I) -
      Complex.exp (-(↑(θ * m) : ℂ) * Complex.I)) * Complex.I_sq

private noncomputable def liftedSines (m : ℕ) : CyclotomicField :=
  sineDifference (AdjoinRoot.root cyclo) m

private lemma embedding_sines (r : ℕ) (hr : r.Coprime 26) :
    embedding r hr ∘ liftedSines =
      fun m => (2 * Complex.I) * (sine r m : ℂ) := by
  funext m
  change embedding r hr (sineDifference (AdjoinRoot.root cyclo) m) = _
  rw [sineDifference, map_sub, map_inv₀, map_pow, embedding, AdjoinRoot.lift_root]
  exact sineDifference_root r m

private lemma conjugate_equation (r : ℕ) (hr : r.Coprime 26) (P Q : List (Factor 4)) :
    targetValue liftedSines =
      productValue (inputs liftedSines) P / productValue (inputs liftedSines) Q ↔
    targetValue (sine r) = productValue (inputs (sine r)) P / productValue (inputs (sine r)) Q := by
  rw [map_equation (embedding r hr) liftedSines, embedding_sines r hr]
  have hc : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact (scale_equation (Complex.ofRealHom ∘ sine r) hc P Q).trans
    (map_equation Complex.ofRealHom (sine r) P Q).symm

private lemma original_sines : bracket 4 3 = sine 1 := by
  funext m
  norm_num [bracket, sine]
  congr 1
  ring

private lemma original_inputs (i : Idx 4) : a (bracket 4 3) 4 3 i.val = inputs (sine 1) i := by
  have h1 : sine 1 1 ≠ 0 := ne_of_gt (small_sine_pos (by omega) (by omega))
  have h2 : sine 1 2 ≠ 0 := ne_of_gt (small_sine_pos (by omega) (by omega))
  have h3 : sine 1 3 ≠ 0 := ne_of_gt (small_sine_pos (by omega) (by omega))
  have h4 : sine 1 4 ≠ 0 := ne_of_gt (small_sine_pos (by omega) (by omega))
  have h5 : sine 1 5 ≠ 0 := ne_of_gt (small_sine_pos (by omega) (by omega))
  have hi : (i.val = 1) ∨ (i.val = 2) ∨ (i.val = 3) := by
    have := i.property
    omega
  rw [original_sines]
  rcases hi with hi | hi | hi <;>
    norm_num [hi, a, inputs, sineFact, Finset.prod_range_succ] <;>
    field_simp [h1, h2, h3, h4, h5]

private lemma original_target : target (bracket 4 3) 4 3 1 = targetValue (sine 1) := by
  rw [original_sines]
  norm_num [target, targetValue, div_mul_div_comm]

private lemma no_possible_quotient (P Q : List (Factor 4)) :
    target (bracket 4 3) 4 3 1 ≠
      outerProd (fun i : Idx 4 => a (bracket 4 3) 4 3 i.val) P /
        outerProd (fun i : Idx 4 => a (bracket 4 3) 4 3 i.val) Q := by
  intro h
  have hx : (fun i : Idx 4 => a (bracket 4 3) 4 3 i.val) = inputs (sine 1) :=
    funext original_inputs
  rw [original_target, hx] at h
  change targetValue (sine 1) = productValue (inputs (sine 1)) P /
    productValue (inputs (sine 1)) Q at h
  have he := (conjugate_equation 9 (by decide) P Q).mp
    ((conjugate_equation 1 (by decide) P Q).mpr h)
  have hpos := div_pos (products_positive inputs_abs_lt_one P)
    (products_positive inputs_abs_lt_one Q)
  rw [← he] at hpos
  exact (not_lt_of_gt hpos) target_negative

end OMA.MO29478

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29478.main) := by
  intro h
  obtain ⟨P, Q, _, hPQ⟩ := h 4 3 (by decide) (by decide) ⟨1, by decide⟩
  exact OMA.MO29478.no_possible_quotient P Q hPQ
