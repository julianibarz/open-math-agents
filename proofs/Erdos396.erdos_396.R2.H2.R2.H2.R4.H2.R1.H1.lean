import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R1

/- References:
none
-/

/-! A finite-prime bound for lower-half base-p digits along an arithmetic progression. -/

open Finset

private def lowResidues (p e : ℕ) : Finset ℕ :=
  (range (p ^ e)).filter (fun a => ∀ r : Fin e, 2 * (a / p ^ (r : ℕ) % p) ≤ p)

private lemma lowResidues_card (p : ℕ) (hp : 0 < p) (e : ℕ) :
    (lowResidues p e).card ≤ (p / 2 + 1) ^ e := by
  induction e with
  | zero => simp [lowResidues]
  | succ e ih =>
    calc
      (lowResidues p (e + 1)).card
          ≤ ((lowResidues p e) ×ˢ range (p / 2 + 1)).card := by
            apply card_le_card_of_injOn (fun a => (a / p, a % p))
            · intro a ha
              obtain ⟨ha, hlo⟩ := mem_filter.mp ha
              apply mem_product.mpr
              constructor
              · refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
                · apply (Nat.div_lt_iff_lt_mul hp).mpr
                  simpa only [pow_succ] using mem_range.mp ha
                · intro r
                  rw [Nat.div_div_eq_div_mul, ← pow_succ']
                  exact hlo ⟨(r : ℕ) + 1, Nat.succ_lt_succ r.isLt⟩
              · apply mem_range.mpr
                have h := hlo ⟨0, Nat.succ_pos e⟩
                simp only [pow_zero, Nat.div_one] at h
                change a % p < p / 2 + 1
                omega
            · intro a _ b _ hab
              have hdiv : a / p = b / p := congrArg Prod.fst hab
              have hmod : a % p = b % p := congrArg Prod.snd hab
              calc
                a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
                _ = p * (b / p) + b % p := by rw [hdiv, hmod]
                _ = b := Nat.div_add_mod b p
      _ = (lowResidues p e).card * (p / 2 + 1) := by rw [card_product, card_range]
      _ ≤ (p / 2 + 1) ^ (e + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ ih

private lemma digit_mod_pow (n p e r : ℕ) (hr : r < e) :
    (n % p ^ e) / p ^ r % p = n / p ^ r % p := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self n, ← pow_succ,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.succ_le_of_lt hr))]

private lemma exists_digit_cutoff (C : ℕ) (hC : 0 < C) :
    ∃ e : ℕ, ∀ p : ℕ, 3 ≤ p → C * (p / 2 + 1) ^ e ≤ p ^ e := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1 : ℚ) / (C : ℚ) by positivity)
    (show (3 / 4 : ℚ) < 1 by norm_num)
  refine ⟨e, fun p hp => ?_⟩
  have hd : 4 * (p / 2 + 1) ≤ 3 * p := by omega
  have hd' : 4 * ((p / 2 + 1 : ℕ) : ℚ) ≤ 3 * (p : ℚ) := by exact_mod_cast hd
  have hp' : (0 : ℚ) < p := by positivity
  have hC' : (0 : ℚ) < C := by positivity
  have hratio : ((p / 2 + 1 : ℕ) : ℚ) / p ≤ 3 / 4 := by
    apply (div_le_div_iff₀ hp' (by norm_num : (0 : ℚ) < 4)).mpr
    simpa only [mul_comm] using hd'
  have hpow : ((p / 2 + 1 : ℕ) : ℚ) ^ e / (p : ℚ) ^ e < 1 / (C : ℚ) := by
    rw [← div_pow]
    exact (pow_le_pow_left₀ (by positivity) hratio e).trans_lt he
  have hmul := (div_lt_div_iff₀ (pow_pos hp' e) hC').mp hpow
  exact_mod_cast (show (C : ℚ) * ((p / 2 + 1 : ℕ) : ℚ) ^ e ≤ (p : ℚ) ^ e by
    simpa only [one_mul, mul_one, mul_comm] using hmul.le)
private lemma progression_card {M q T a : ℕ} (hcop : M.Coprime q)
    (S : Finset ℕ) :
    ((range T).filter (fun t => (M * t + a) % q ∈ S)).card ≤
      (T / q + 1) * S.card := by
  rw [← card_range (T / q + 1), ← card_product]
  apply card_le_card_of_injOn (fun t => (t / q, (M * t + a) % q))
  · intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp ht).le)), hs⟩
  · intro t _ u _ htu
    have hdiv : t / q = u / q := congrArg Prod.fst htu
    have hmod : M * t + a ≡ M * u + a [MOD q] := congrArg Prod.snd htu
    have hrem : t ≡ u [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop.symm
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl a) hmod)
    calc
      t = q * (t / q) + t % q := (Nat.div_add_mod t q).symm
      _ = q * (u / q) + u % q := by rw [hdiv, show t % q = u % q from hrem]
      _ = u := Nat.div_add_mod u q

-- Step H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R1 (reductions/Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R1.H1 := by
  classical
  intro k B M Y hB _ _ hM hsmooth
  let C := 2 * (B * (Y + 1))
  obtain ⟨e, he⟩ := exists_digit_cutoff C (by dsimp [C]; positivity)
  refine ⟨Y ^ e, fun T hT => ?_⟩
  let primes := (range (Y + 1)).filter (fun p => p.Prime ∧ B < p)
  let bad := fun p => (range T).filter
    (fun t => (M * t + (M - 1)) % p ^ e ∈ lowResidues p e)
  let exceptions := primes.biUnion bad
  have hsub : exceptions ⊆ range T := by
    intro t ht
    obtain ⟨p, _, htp⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp htp).1
  have hper (p : ℕ) (hp : p ∈ primes) : (B * (Y + 1)) * (bad p).card ≤ T := by
    obtain ⟨hpRange, hprime, hBp⟩ := mem_filter.mp hp
    have hqT : p ^ e ≤ T :=
      (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (mem_range.mp hpRange)) e).trans hT
    have hcop : M.Coprime (p ^ e) :=
      ((hprime.coprime_iff_not_dvd.mpr (fun hd => Nat.not_le_of_lt hBp
        (hsmooth p hprime hd))).symm).pow_right e
    have hcount := progression_card (T := T) (a := M - 1) hcop (lowResidues p e)
    have hsmall := he p (by omega)
    have hscaled : C * (bad p).card ≤ 2 * T := by
      calc
        C * (bad p).card ≤ C * ((T / p ^ e + 1) * (lowResidues p e).card) :=
          Nat.mul_le_mul_left C hcount
        _ = (T / p ^ e + 1) * (C * (lowResidues p e).card) := by ring
        _ ≤ (T / p ^ e + 1) * (p ^ e) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left C
            (lowResidues_card p hprime.pos e)).trans hsmall)
        _ = (T / p ^ e) * p ^ e + p ^ e := by rw [Nat.add_mul, one_mul]
        _ ≤ 2 * T := by
          have hdiv := Nat.div_mul_le_self T (p ^ e)
          omega
    rw [show C = 2 * (B * (Y + 1)) from rfl, Nat.mul_assoc] at hscaled
    omega
  have hcard : exceptions.card ≤ T / B := by
    have hprimes : primes.card ≤ Y + 1 := by
      simpa only [card_range] using
        (card_filter_le (s := range (Y + 1)) (p := fun p => p.Prime ∧ B < p))
    have htotal : (B * (Y + 1)) * exceptions.card ≤ (Y + 1) * T := by
      calc
        (B * (Y + 1)) * exceptions.card
            ≤ (B * (Y + 1)) * ∑ p ∈ primes, (bad p).card :=
              Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ p ∈ primes, (B * (Y + 1)) * (bad p).card := mul_sum _ _ _
        _ ≤ ∑ _p ∈ primes, T := sum_le_sum hper
        _ = primes.card * T := by simp [sum_const]
        _ ≤ (Y + 1) * T := Nat.mul_le_mul_right T hprimes
    apply (Nat.le_div_iff_mul_le (show 0 < B by omega)).mpr
    have hcancel : (Y + 1) * (exceptions.card * B) ≤ (Y + 1) * T := by
      calc
        (Y + 1) * (exceptions.card * B) = (B * (Y + 1)) * exceptions.card := by ac_rfl
        _ ≤ (Y + 1) * T := htotal
    exact Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos Y)
  have hbound : T / B ≤ (k + 1) * (T / B) := by
    rw [Nat.add_mul, one_mul]
    exact Nat.le_add_left _ _
  refine ⟨exceptions, hsub, hcard.trans hbound, ?_⟩
  intro t ht htgood p hp hBp hpY _ _ _
  have hp_mem : p ∈ primes :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpY), hp, hBp⟩
  have hn : M * (t + 1) - 1 = M * t + (M - 1) := by rw [Nat.mul_succ]; omega
  rw [hn]
  by_contra hgood
  apply htgood
  refine mem_biUnion.mpr ⟨p, hp_mem, mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩⟩
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos e)), ?_⟩
  intro r
  rw [digit_mod_pow _ _ _ _ r.isLt]
  exact le_of_not_gt (fun hr => hgood ⟨r, hr⟩)
