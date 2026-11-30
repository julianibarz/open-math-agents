import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
/- References:
Julian Ibarz, core product split in proofs/Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2.R1.H1.lean (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2.R1.H1.lean
Julian Ibarz, binary supplier exclusion in proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2.H1.R2.H1.lean (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2.H1.R2.H1.lean
Mathlib contributors, Euler criterion and the supplementary law for 2 (Mathlib, 2026), https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.html
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Classify the suppliers of a prime congruent to 343 modulo 480. -/

private theorem split_core_product {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (1 + 2 ^ a) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have hodd : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hout : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hpow : (2 : ℕ) ^ a ≠ 0 := (Nat.two_pow_pos a).ne'
  have hs : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two]
    exact Finset.singleton_union ..
  have h2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hodd, Nat.add_zero]
  rw [hs, Finset.prod_insert hout, h2]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : p ≠ 2 := fun he => hout (he ▸ hp)
  rw [Nat.factorization_mul hpow hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, Nat.zero_add]

private theorem no_binary_supplier {t a : ℕ} (ht : t.Prime) (hmod : t % 8 = 7) :
    ¬ t ∣ 1 + 2 ^ a := by
  intro hd
  have : Fact t.Prime := ⟨ht⟩
  have : Fact (2 < t) := ⟨by omega⟩
  have hTwo : legendreSym t 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, hmod]
    decide
  have hEuler := legendreSym.eq_pow t 2
  rw [hTwo] at hEuler
  have hTwoPow : (2 : ZMod t) ^ (t / 2) = 1 := by simpa using hEuler.symm
  have hcast := (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) t).mpr hd
  push_cast at hcast
  have hNegPow : (2 : ZMod t) ^ a = -1 := eq_neg_of_add_eq_zero_right hcast
  have hodd : Odd (t / 2) := ⟨t / 4, by omega⟩
  apply ZMod.neg_one_ne_one (n := t)
  calc
    -1 = ((2 : ZMod t) ^ a) ^ (t / 2) := by rw [hNegPow, hodd.neg_one_pow]
    _ = ((2 : ZMod t) ^ (t / 2)) ^ a := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm a (t / 2)]
    _ = 1 := by rw [hTwoPow, one_pow]

private theorem product_residue_period (t v : ℕ) (hv : 5 ≤ v) :
    (2 ^ (v + 4) * t) % 480 = (2 ^ v * t) % 480 := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 5 := ⟨v - 5, by omega⟩
  rw [show k + 5 + 4 = k + 9 by omega, pow_add 2 k 9, pow_add 2 k 5]
  norm_num
  rw [mul_right_comm (2 ^ k) 512, mul_right_comm (2 ^ k) 32]
  omega

private theorem exponent_representative (t v : ℕ) :
    ∃ j ≤ 8, (j < 5 → j = v) ∧ j % 4 = v % 4 ∧
      (2 ^ v * t) % 480 = (2 ^ j * t) % 480 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hv : v ≤ 8
    · exact ⟨v, hv, fun _ => rfl, rfl, rfl⟩
    · obtain ⟨j, hj, hsmall, hmod, hres⟩ := ih (v - 4) (by omega)
      have hperiod := product_residue_period t (v - 4) (by omega)
      rw [show v - 4 + 4 = v by omega] at hperiod
      exact ⟨j, hj, by omega, by omega, hperiod.trans hres⟩

private theorem classify_exponent {w t v : ℕ} (hw : w.Prime) (ht : t % 480 = 343)
    (heq : 1 + w = 2 ^ v * t) (hno : 1 + w ≠ 8 * t) :
    w % 480 = 223 ∧ v % 4 = 3 ∧ 7 ≤ v := by
  have ht_le : t ≤ 2 ^ v * t := by
    have hpow := Nat.two_pow_pos v
    simpa using Nat.mul_le_mul_right t (show 1 ≤ 2 ^ v by omega)
  have hsmall (p : ℕ) (hp : p ≤ 5) : p ∣ w → p = 1 := by
    intro hd
    rcases (Nat.dvd_prime hw).mp hd with h | h
    · exact h
    · omega
  have h2 : w % 2 ≠ 0 := fun h => by
    have := hsmall 2 (by decide) (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : w % 3 ≠ 0 := fun h => by
    have := hsmall 3 (by decide) (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 : w % 5 ≠ 0 := fun h => by
    have := hsmall 5 (by decide) (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨j, hj, hsmallj, hmod, hres⟩ := exponent_representative t v
  have hres' : (1 + w) % 480 = (2 ^ j % 480 * 343) % 480 := by
    rw [heq, hres, Nat.mul_mod, ht]
  have hv3 : v ≠ 3 := by
    intro h
    apply hno
    simpa [h] using heq
  interval_cases j <;> norm_num at hres' hsmallj hmod <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro a c S b u ha hc hS hbal t htS htmod habove hno
  have ht := (hS t htS).1
  have htb := (hS t htS).2
  have h2b : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
  have htu : ¬ t ∣ u := by
    dsimp [u, b]
    rw [split_core_product ha hc]
    apply ht.not_dvd_mul (no_binary_supplier ht (by omega))
    apply Nat.not_dvd_of_pos_of_lt _ habove
    apply Finset.prod_pos
    intro p hp
    positivity
  have htprod : t ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem (fun p => p) htS
  have htlhs : t ∣ u * ∏ p ∈ S, (1 + p) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right htprod (2 * b)
  obtain ⟨w, hwS, htw⟩ := (Prime.dvd_finsetProd_iff ht.prime _).mp
    ((ht.dvd_mul.mp htlhs).resolve_left htu)
  have htR : ¬ t ∣ (2 * b) * ∏ p ∈ S.erase t, p := by
    apply ht.not_dvd_mul
    · exact ht.not_dvd_mul (fun hd => htb (hd.trans h2b)) htb
    · intro hd
      obtain ⟨p, hp, htp⟩ := (Prime.dvd_finsetProd_iff ht.prime _).mp hd
      exact (Finset.ne_of_mem_erase hp)
        ((Nat.prime_dvd_prime_iff_eq ht (hS p (Finset.mem_of_mem_erase hp)).1).mp htp).symm
  have dvd_balance {d : ℕ} (hd : d ∣ 1 + w) : d ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right
      (hd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hwS)) u
  have hsq : ¬ t * t ∣ 1 + w := by
    intro hd
    have hdR := dvd_balance hd
    rw [← Finset.prod_erase_mul S (fun p => p) htS, ← mul_assoc,
      mul_comm ((2 * b) * ∏ p ∈ S.erase t, p) t] at hdR
    exact htR ((Nat.mul_dvd_mul_iff_left ht.pos).mp hdR)
  obtain ⟨k, hwk⟩ := htw
  have hrhs {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrw : r ∣ 1 + w) :
      r ∣ c ∨ r ∈ S := by
    have hd := dvd_balance hrw
    have hn2 : ¬ r ∣ 2 := fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    rcases hr.dvd_mul.mp hd with hd | hd
    · have hb : r ∣ b := (hr.dvd_mul.mp hd).resolve_left hn2
      exact Or.inl ((hr.dvd_mul.mp hb).resolve_left (fun h => hn2 (hr.dvd_of_dvd_pow h)))
    · obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hr (hS p hp).1).mp hrp
      exact Or.inr (he.symm ▸ hp)
  by_cases hm : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ k
  · obtain ⟨r, hr, hr2, hrk⟩ := hm
    have htr : t * r ∣ 1 + w := by
      rw [hwk]
      exact Nat.mul_dvd_mul_left t hrk
    have hrt : r ≠ t := fun he => hsq (he ▸ htr)
    have hrw : r ∣ 1 + w := (dvd_mul_left r t).trans htr
    exact Or.inr (Or.inr ⟨w, hwS, r, hr, hr2, hrt, hrhs hr hr2 hrw, htr⟩)
  · have hk : k ≠ 0 := by
      intro h
      simp [h] at hwk
    obtain ⟨v, hv⟩ : ∃ v, k = 2 ^ v :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hk (fun {r} hr hd => by
        by_contra hn
        exact hm ⟨r, hr, hn, hd⟩)⟩
    have heq : 1 + w = 2 ^ v * t := by simpa [hv, mul_comm] using hwk
    obtain ⟨hwmod, hvmod, hvge⟩ := classify_exponent (hS w hwS).1 htmod heq (hno w hwS)
    by_cases hlarge : 15 ≤ v
    · exact Or.inr (Or.inl ⟨w, hwS, v, hlarge, hvmod, hwmod, heq⟩)
    · refine Or.inl ⟨w, hwS, hwmod, ?_⟩
      have hvsmall : v = 7 ∨ v = 11 := by omega
      rcases hvsmall with rfl | rfl
      · exact Or.inl (by simpa using heq)
      · exact Or.inr (by simpa using heq)
