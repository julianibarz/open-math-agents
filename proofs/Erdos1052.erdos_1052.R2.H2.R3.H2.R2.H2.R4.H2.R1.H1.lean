import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R1
/- References:
none beyond Mathlib. The core product split is adapted from
proofs/Erdos1052.erdos_1052.R2.H2.R5.H1.R2.H2.R1.H2.lean.
-/

-- Step H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2.R1 (reductions/Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2.R1.lean)
-- Credit: @julianibarz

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

private theorem valuation_ge_five {p : ℕ} (hp : 32 ∣ 1 + p) :
    5 ≤ (1 + p).factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1 + p ≠ 0)).mp hp

private theorem jump_invariants {q r t : ℕ}
    (hqr : ordCompl[2] (1 + q) = r) (hrt : ordCompl[2] (1 + r) = t)
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) (ht3 : 3 ≤ t)
    (hq32 : 32 ∣ 1 + q) (hr32 : 32 ∣ 1 + r) (hfive : ¬ 5 ∣ (1 + q).factorization 2) :
    q % 3 = 1 ∧ q % 31 ≠ 0 ∧ r % 31 ≠ 0 ∧ 6079 ≤ q ∧
      6 ≤ (1 + q).factorization 2 ∧ (t ≠ 3 → 7 ≤ (1 + q).factorization 2) := by
  let k := (1 + q).factorization 2
  have hk5 : 5 ≤ k := valuation_ge_five hq32
  have hk6 : 6 ≤ k := by
    change ¬ 5 ∣ k at hfive
    omega
  have hqeq : 2 ^ k * r = 1 + q := hqr ▸ Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hreq : 2 ^ (1 + r).factorization 2 * t = 1 + r :=
    hrt ▸ Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2
  have hrbound : 32 * t ≤ 1 + r := by
    rw [← hreq]
    exact Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (valuation_ge_five hr32))
  have hqbound : 64 * r ≤ 1 + q := by
    rw [← hqeq]
    exact Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk6)
  have hr95 : 95 ≤ r := by omega
  have hq6079 : 6079 ≤ q := by omega
  have hq3 : ¬ 3 ∣ q := fun h =>
    (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h)
  have hr3 : ¬ 3 ∣ r := fun h =>
    (by omega : 3 ≠ r) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h)
  have hqadd3 : ¬ 3 ∣ 1 + q := by
    rw [← hqeq]
    intro h
    rcases (Nat.prime_three.dvd_mul.mp h) with hpow | hdiv
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hpow)
    · exact hr3 hdiv
  have hqmod : q % 3 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hq3 hqadd3
    omega
  have h31 : Nat.Prime 31 := by decide
  refine ⟨hqmod, ?_, ?_, hq6079, hk6, ?_⟩
  · intro h
    exact (by omega : 31 ≠ q)
      ((Nat.prime_dvd_prime_iff_eq h31 hq).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
  · intro h
    exact (by omega : 31 ≠ r)
      ((Nat.prime_dvd_prime_iff_eq h31 hr).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
  · intro hne
    change 7 ≤ k
    by_contra h
    have hk : k = 6 := by omega
    rw [hk] at hqeq
    norm_num at hqeq
    have hrd : 3 ∣ 1 + r := by omega
    rw [← hreq] at hrd
    rcases (Nat.prime_three.dvd_mul.mp hrd) with hpow | hdiv
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hpow)
    · exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp hdiv).symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R1.H1 := by
  classical
  intro c a S hc ha b u d E J hsub hS hbal
  have hodd : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hp3 (p : ℕ) (hp : p ∈ S) : 3 ≤ p := (Finset.mem_Icc.mp (hsub hp)).1
  have hpodd (p : ℕ) (hp : p ∈ S) : p % 2 = 1 :=
    ((hS p hp).1.eq_two_or_odd).resolve_left (by have := hp3 p hp; omega)
  have hvone (p : ℕ) (hp : p ∈ S) : 1 ≤ (1 + p).factorization 2 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1 + p ≠ 0)).mp
    have := hpodd p hp
    simp only [pow_one]
    omega
  have hES : E ⊆ S := Finset.filter_subset _ _
  have hJE : J ⊆ E := Finset.filter_subset _ _
  have hInv (q : ℕ) (hq : q ∈ J) :
      q % 3 = 1 ∧ q % 31 ≠ 0 ∧ d q % 31 ≠ 0 ∧ 6079 ≤ q ∧
        6 ≤ (1 + q).factorization 2 ∧ (d (d q) ≠ 3 → 7 ≤ (1 + q).factorization 2) := by
    have hqE := hJE hq
    have hqS := hES hqE
    obtain ⟨hrE, hfive⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨htS, hr32⟩ := (Finset.mem_filter.mp hrE).2
    exact jump_invariants rfl rfl (hS q hqS).1 (hS (d q) (hES hrE)).1
      (hS (d (d q)) htS).1 (hp3 _ htS) (Finset.mem_filter.mp hqE).2.2 hr32 hfive
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hU : U ≠ 0 := (Finset.prod_pos (fun p _ => by positivity) : 0 < U).ne'
  have hu : u = (1 + 2 ^ a) * U := split_core_product (by omega) hc
  have hpowa : 2 ∣ (2 : ℕ) ^ a := by
    simpa using Nat.pow_dvd_pow 2 (show 1 ≤ a by omega)
  have huinv : u.factorization 2 = U.factorization 2 := by
    rw [hu, Nat.factorization_mul (by positivity) hU, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 1 + 2 ^ a by omega), zero_add]
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero (by positivity) hU
  have hplus : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    (Finset.prod_pos (fun p _ => by positivity)).ne'
  have hprod : (∏ p ∈ S, p) ≠ 0 :=
    (Finset.prod_pos (fun p hp => (hS p hp).1.pos)).ne'
  have hSzero : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).1.ne_zero)]
    exact Finset.sum_eq_zero fun p hp =>
      Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (hpodd p hp))
  have hb : 2 * b = 2 ^ (a + 1) * c := by dsimp [b]; rw [pow_succ]; ring
  have hb0 : 2 * b ≠ 0 := by
    rw [hb]
    exact mul_ne_zero (Nat.two_pow_pos _).ne' hc.pos.ne'
  have htwo : (2 * b).factorization 2 = a + 1 := by
    rw [hb, Nat.factorization_mul (Nat.two_pow_pos _).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
  have hval := congrArg (fun n : ℕ => n.factorization 2) hbal
  change (u * (∏ p ∈ S, (1 + p))).factorization 2 =
    ((2 * b) * (∏ p ∈ S, p)).factorization 2 at hval
  rw [Nat.factorization_mul hu0 hplus,
    Nat.factorization_mul hb0 hprod, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun p _ => by positivity : ∀ p ∈ S, 1 + p ≠ 0),
    htwo, hSzero, add_zero] at hval
  have hcount (T : Finset ℕ) (hTS : T ⊆ S) :
      (∑ p ∈ S, if p ∈ T then 1 else 0) = T.card := by
    have hfilter : S.filter (fun p => p ∈ T) = T := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hp => ⟨hTS hp, hp⟩⟩
    simp only [Finset.sum_boole, hfilter, Nat.cast_id]
  have hweight : J.card + 4 * E.card + S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc
      J.card + 4 * E.card + S.card =
          ∑ p ∈ S, ((if p ∈ J then 1 else 0) + 4 * (if p ∈ E then 1 else 0) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hcount J (hJE.trans hES), hcount E hES]
        simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases hj : p ∈ J
        · simpa [hj, hJE hj] using (hInv p hj).2.2.2.2.1
        · by_cases he : p ∈ E
          · simpa [hj, he] using valuation_ge_five (Finset.mem_filter.mp he).2.2
          · simpa [hj, he] using hvone p hp
  exact ⟨huinv, by omega, hInv⟩
