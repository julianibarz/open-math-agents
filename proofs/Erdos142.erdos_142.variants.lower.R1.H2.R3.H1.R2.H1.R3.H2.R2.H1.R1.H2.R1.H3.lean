import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Additive energy from the popular derivative spectrum. -/

open Finset
open scoped BigOperators ComplexConjugate

namespace Erdos142HarvestEnergy

variable {p : ℕ} [NeZero p]

private noncomputable def χ (x : ZMod p) : ℂ := ZMod.stdAddChar x

private lemma char_add (x y : ZMod p) : χ (x + y) = χ x * χ y :=
  AddChar.map_add_eq_mul _ _ _

private lemma char_conj (x : ZMod p) : conj (χ x) = χ (-x) := by
  change conj (↑(ZMod.toCircle x) : ℂ) = ↑(ZMod.toCircle (-x))
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private lemma sum_char (x : ZMod p) :
    ∑ t : ZMod p, χ (x * t) = if x = 0 then (p : ℂ) else 0 := by
  split_ifs with hx
  · subst x
    simp [χ, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hx)

private noncomputable def spectrum (g : ZMod p → ℂ) (t : ZMod p) : ℂ :=
  ∑ x, g x * χ (x * t)

private lemma norm_sq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private lemma parseval (g : ZMod p → ℂ) :
    ∑ t, ‖spectrum g t‖ ^ 2 = (p : ℝ) * ∑ x, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, norm_sq_cast]
  calc
    (∑ t, spectrum g t * conj (spectrum g t)) =
        ∑ x, ∑ y, (g x * conj (g y)) * ∑ t, χ ((x - y) * t) := by
          simp only [spectrum, map_sum, map_mul, char_conj]
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          apply sum_congr rfl
          intro t _
          rw [sub_mul, sub_eq_add_neg, char_add]
          ring
    _ = (p : ℂ) * ∑ x, g x * conj (g x) := by
      simp_rw [sum_char, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
      rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_comm _ _

private lemma char_norm (x : ZMod p) : ‖χ x‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle x)

private noncomputable def correlation (f : ZMod p → ℝ) (h t : ZMod p) : ℂ :=
  spectrum (fun x => ((f x * f (x + h) : ℝ) : ℂ)) t

private lemma corr_bound (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h t : ZMod p) :
    ‖correlation f h t‖ ≤ (p : ℝ) := by
  calc
    ‖correlation f h t‖ ≤ ∑ x : ZMod p, ‖((f x * f (x + h) : ℝ) : ℂ) * χ (x * t)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : ZMod p, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [norm_mul, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      simpa using mul_le_mul (hf x) (hf (x + h)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [ZMod.card]

private lemma corr_parseval_bound (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ d : ZMod p × ZMod p, ‖correlation f d.1 d.2‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
  rw [Fintype.sum_prod_type]
  simp only [correlation, parseval]
  have hb (h x : ZMod p) : ‖((f x * f (x + h) : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    apply (sq_le_one_iff₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr
    simpa using mul_le_mul (hf x) (hf (x + h)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  calc
    _ ≤ ∑ _ : ZMod p, (p : ℝ) * ∑ _ : ZMod p, (1 : ℝ) :=
      sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hb h x) (Nat.cast_nonneg _)
    _ = _ := by simp [ZMod.card]; ring

private lemma shifted_inner (f : ZMod p → ℝ) (h k t : ZMod p) :
    (∑ x : ZMod p, (f (x + h) : ℂ) * (f (x + k) : ℂ) * χ (x * t)) =
      χ (-(h * t)) * correlation f (k - h) t := by
  rw [correlation, spectrum, mul_sum]
  refine Fintype.sum_equiv ((Equiv.addLeft h) : ZMod p ≃ ZMod p) _ _ fun x => ?_
  change (f (x + h) : ℂ) * (f (x + k) : ℂ) * χ (x * t) =
    χ (-(h * t)) * (((f (h + x) * f (h + x + (k - h)) : ℝ) : ℂ) * χ ((h + x) * t))
  have h₁ : h + x + (k - h) = x + k := by ring
  rw [h₁, add_comm h x, Complex.ofReal_mul]
  have hz : -(h * t) + (x + h) * t = x * t := by ring
  calc
    _ = (f (x + h) : ℂ) * (f (x + k) : ℂ) * (χ (-(h * t)) * χ ((x + h) * t)) := by
      rw [← char_add, hz]
    _ = _ := by ring

private lemma popular_mass (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (η : ℝ) (hη : 0 < η)
    (ht : η * (p : ℝ) ^ 3 ≤ ∑ h : ZMod p, ‖correlation f h (ξ h)‖ ^ 2) :
    let U := (univ : Finset (ZMod p)).filter
      (fun h => η / 2 * (p : ℝ) ^ 2 ≤ ‖correlation f h (ξ h)‖ ^ 2)
    η / 2 * (p : ℝ) ^ 3 ≤ ∑ h ∈ U, ‖correlation f h (ξ h)‖ ^ 2 := by
  classical
  intro U
  let v (h : ZMod p) := ‖correlation f h (ξ h)‖ ^ 2
  have hcomp : ∑ h ∈ Uᶜ, v h ≤ (p : ℝ) * (η / 2 * (p : ℝ) ^ 2) := by
    have hle (h : ZMod p) (hh : h ∈ Uᶜ) : v h ≤ η / 2 * (p : ℝ) ^ 2 := by
      have hn : h ∉ U := by simpa using hh
      exact le_of_lt (lt_of_not_ge (fun hv => hn (by simpa [U, v] using hv)))
    have hconstant : 0 ≤ η / 2 * (p : ℝ) ^ 2 := by positivity
    calc
      ∑ h ∈ Uᶜ, v h ≤ ∑ _ ∈ Uᶜ, η / 2 * (p : ℝ) ^ 2 :=
        sum_le_sum hle
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hconstant
        exact_mod_cast (show (Uᶜ : Finset (ZMod p)).card ≤ p by
          simpa [ZMod.card] using card_le_univ (s := Uᶜ))
  change _ ≤ ∑ h ∈ U, v h
  have hs := sum_add_sum_compl U v
  change η * (p : ℝ) ^ 3 ≤ ∑ h, v h at ht
  rw [← hs] at ht
  linarith [calc (p : ℝ) * (η / 2 * (p : ℝ) ^ 2) = η / 2 * (p : ℝ) ^ 3 := by ring]

private lemma norm_sq_sum_bound {A : Type*} [Fintype A] (w F : A → ℂ)
    (hw : ∀ a, ‖w a‖ ≤ 1) :
    ‖∑ a, w a * F a‖ ^ 2 ≤ (Fintype.card A : ℝ) * ∑ a, ‖F a‖ ^ 2 := by
  have h : ‖∑ a, w a * F a‖ ≤ ∑ a, ‖F a‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (hw a) (norm_nonneg (F a))
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1 : ℝ)) (fun a => ‖F a‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hcs

private lemma energy_from_mass (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : ZMod p → ZMod p) (U : Finset (ZMod p)) (η : ℝ) (hη : 0 < η)
    (hm : η / 2 * (p : ℝ) ^ 3 ≤ ∑ h ∈ U, ‖correlation f h (ξ h)‖ ^ 2) :
    η ^ 4 / 16 * (p : ℝ) ^ 3 ≤
      ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) := by
  classical
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let diff (q : ZMod p × ZMod p) := (q.2 - q.1, ξ q.1 - ξ q.2)
  let P := U ×ˢ U
  let fibers (d : ZMod p × ZMod p) := P.filter (fun q => diff q = d)
  let Q := (P ×ˢ P).filter (fun q => diff q.1 = diff q.2)
  let E := (P ×ˢ P).filter (fun t =>
    t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2)
  have henergy : ∑ d, ((fibers d).card : ℝ) ^ 2 = (E.card : ℝ) := by
    suffices he : ∑ d, (fibers d).card ^ 2 = E.card by exact_mod_cast he
    have hQ : ∑ d, (fibers d).card ^ 2 = Q.card := by
      symm
      rw [card_eq_sum_card_fiberwise (f := fun q : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        diff q.1) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun d _ => ?_
      have he : Q.filter (fun q => diff q.1 = d) = fibers d ×ˢ fibers d := by
        ext q
        simp only [Q, fibers, mem_filter, mem_product]
        grind
      rw [he, card_product, pow_two]
    rw [hQ]
    let e : Equiv.Perm ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
      { toFun := fun q => ((q.1.2, q.2.1), (q.2.2, q.1.1))
        invFun := fun q => ((q.2.2, q.1.1), (q.1.2, q.2.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    apply Finset.card_bijective e e.bijective
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp only [e, Equiv.coe_fn_mk, Q, E, diff, P, mem_filter, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,h₁,h₂⟩
      exact ⟨⟨⟨hb,hc⟩,⟨hd,ha⟩⟩,
        by linear_combination h₁, by linear_combination -h₂⟩
    · rintro ⟨⟨⟨hb,hc⟩,⟨hd,ha⟩⟩,h₁,h₂⟩
      exact ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,
        by linear_combination h₁, by linear_combination -h₂⟩
  let C (d : ZMod p × ZMod p) := ‖correlation f d.1 d.2‖
  let S := ∑ q ∈ P, C (diff q)
  have hS : S ^ 2 ≤ (E.card : ℝ) * (p : ℝ) ^ 3 := by
    have hsum : S = ∑ d, ((fibers d).card : ℝ) * C d := by
      dsimp only [S]
      symm
      rw [← Finset.sum_fiberwise P diff (fun q => C (diff q))]
      refine sum_congr rfl fun d _ => ?_
      change (fibers d).card * C d = ∑ q ∈ fibers d, C (diff q)
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun q hq => congrArg C ((mem_filter.mp hq).2.symm)
    rw [hsum]
    calc
      _ ≤ (∑ d, ((fibers d).card : ℝ) ^ 2) * ∑ d, C d ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (E.card : ℝ) * (p : ℝ) ^ 3 := by
        rw [henergy]
        exact mul_le_mul_of_nonneg_left (corr_parseval_bound f hf) (Nat.cast_nonneg _)
  -- Weight each retained shift by the conjugate of its own normalized correlation.
  let a (h : ZMod p) := conj (correlation f h (ξ h)) / (p : ℂ)
  let K (h x : ZMod p) := (f (x + h) : ℂ) * χ (x * ξ h)
  let W (x : ZMod p) := ∑ h ∈ U, a h * K h x
  let T := ∑ x : ZMod p, (f x : ℂ) * W x
  have ha (h : ZMod p) : ‖a h‖ ≤ 1 := by
    simp only [a, norm_div, Complex.norm_conj, Complex.norm_natCast]
    exact (div_le_one hp).mpr (corr_bound f hf h (ξ h))
  have hT : T = ((∑ h ∈ U, ‖correlation f h (ξ h)‖ ^ 2) / (p : ℝ) : ℝ) := by
    simp only [T, W, mul_sum, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast, norm_sq_cast]
    rw [sum_comm, Finset.sum_div]
    refine sum_congr rfl fun h _ => ?_
    calc
      _ = ∑ x : ZMod p, (f x : ℂ) * K h x * a h := by
        exact sum_congr rfl fun x _ => by ring
      _ = correlation f h (ξ h) * a h := by
        rw [← sum_mul]
        congr 1
        exact sum_congr rfl fun x _ => by simp [K, Complex.ofReal_mul, mul_assoc]
      _ = _ := by simp [a, mul_div_assoc]
  have hTlow : η / 2 * (p : ℝ) ^ 2 ≤ ‖T‖ := by
    rw [hT, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp.le)]
    apply (le_div_iff₀ hp).mpr
    calc
      (η / 2 * (p : ℝ) ^ 2) * (p : ℝ) = η / 2 * (p : ℝ) ^ 3 := by ring
      _ ≤ _ := hm
  have hTupper : ‖T‖ ^ 2 ≤ (p : ℝ) * ∑ x : ZMod p, ‖W x‖ ^ 2 := by
    simpa [T, ZMod.card] using norm_sq_sum_bound (fun x => (f x : ℂ)) W
      (fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using hf x)
  -- The cross terms depend on the graph difference, up to a phase of modulus one.
  have hW : ∑ x : ZMod p, ‖W x‖ ^ 2 ≤ S := by
    let I := ∑ x : ZMod p, W x * conj (W x)
    have hI : ‖I‖ = ∑ x, ‖W x‖ ^ 2 := by
      simp only [I, ← norm_sq_cast, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    rw [← hI]
    have heq : I = ∑ q ∈ P, (a q.1 * conj (a q.2) * χ (-(q.1 * (diff q).2))) *
        correlation f (diff q).1 (diff q).2 := by
      simp only [I, W, map_sum, map_mul, P, Finset.sum_product]
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      change (∑ x : ZMod p, (a h * K h x) * (conj (a k) * conj (K k x))) =
        (a h * conj (a k) * χ (-(h * (ξ h - ξ k)))) * correlation f (k - h) (ξ h - ξ k)
      rw [mul_assoc (a h * conj (a k)), ← shifted_inner, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [K, map_mul, Complex.conj_ofReal, char_conj]
      have hchar : χ (x * ξ h) * χ (-(x * ξ k)) = χ (x * (ξ h - ξ k)) := by
        rw [← char_add]
        congr 1
        ring
      rw [← hchar]
      ring
    rw [heq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, char_norm, mul_one, Complex.norm_conj]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa using mul_le_mul (ha q.1) (ha q.2) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hbounds : (η / 2 * (p : ℝ) ^ 2) ^ 2 ≤ (p : ℝ) * S :=
    (pow_le_pow_left₀ (by positivity) hTlow 2).trans
      (hTupper.trans (mul_le_mul_of_nonneg_left hW hp.le))
  have hcancel : (η ^ 4 / 16 * (p : ℝ) ^ 3) * (p : ℝ) ^ 5 ≤
      (E.card : ℝ) * (p : ℝ) ^ 5 := by
    calc
      _ = ((η / 2 * (p : ℝ) ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) * S) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hbounds 2
      _ = S ^ 2 * (p : ℝ) ^ 2 := by ring
      _ ≤ ((E.card : ℝ) * (p : ℝ) ^ 3) * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hS (sq_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right hcancel (by positivity)

set_option maxHeartbeats 1200000 in
theorem proof : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H3 := by
  intro p _ f hf
  dsimp only
  intro ξ η hη ht
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  classical
  have hphase (z : ZMod p) :
      χ z = Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (p : ℂ)) :=
    ZMod.toCircle_apply z
  simp only [← hphase] at ht ⊢
  change η * (p : ℝ) ^ 3 ≤ ∑ h : ZMod p, ‖correlation f h (ξ h)‖ ^ 2 at ht
  let U := (univ : Finset (ZMod p)).filter
    (fun h => η / 2 * (p : ℝ) ^ 2 ≤ ‖correlation f h (ξ h)‖ ^ 2)
  refine ⟨U, fun h hh => (mem_filter.mp hh).2, ?_⟩
  exact energy_from_mass f hf ξ U η hη (popular_mass f ξ η hη ht)

end Erdos142HarvestEnergy

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H3 :=
  Erdos142HarvestEnergy.proof
