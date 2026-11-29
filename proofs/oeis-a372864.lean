import OMAStatements.S_oeis_a372864

-- Problem: A372864: Numbers k such that A372720(k) = 0.
-- Upstream: formal-conjectures statements/oeis-a372864.lean:0 (declaration OMA.S_oeis_a372864.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A372864

open OMA.S_oeis_a372864

private theorem rad_dvd (k : ℕ) : rad k ∣ k :=
  Nat.prod_primeFactors_dvd k

private theorem rad_primeFactors (k : ℕ) : (rad k).primeFactors = k.primeFactors :=
  Nat.primeFactors_prod_primeFactors k

private theorem one_lt_rad {k : ℕ} (hk : 1 < k) : 1 < rad k := by
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  have hmem := hp.mem_primeFactors (Nat.minFac_dvd k) (show k ≠ 0 by omega)
  have hr : k.minFac ∣ rad k := Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (rad_dvd k) (by omega)) hr)

private theorem quotient_spec {k t : ℕ}
    (ht : t ∈ (Finset.Icc 1 k).filter (fun m => m.primeFactors = k.primeFactors)) :
    1 ≤ t / rad k ∧ t / rad k ≤ k / rad k ∧
      (t / rad k).primeFactors ⊆ k.primeFactors := by
  have ht' := Finset.mem_filter.mp ht
  have htI := Finset.mem_Icc.mp ht'.1
  have hd : rad k ∣ t :=
    by simpa only [rad, ht'.2] using rad_dvd t
  have hm := Nat.div_mul_cancel hd
  have hdiv : t / rad k ∣ t := ⟨rad k, hm.symm⟩
  refine ⟨Nat.pos_of_dvd_of_pos hdiv htI.1, Nat.div_le_div_right htI.2, ?_⟩
  rw [← ht'.2]
  exact Nat.primeFactors_mono hdiv (Nat.ne_of_gt htI.1)

-- Dividing by the radical preserves distinctness and bounds all the quotients.
private theorem count_le {k : ℕ} (s : Finset ℕ)
    (hs : ∀ d : ℕ, 1 ≤ d → d ≤ k / rad k → d.primeFactors ⊆ k.primeFactors → d ∈ s) :
    f k ≤ s.card := by
  unfold f
  refine Finset.card_le_card_of_injOn (· / rad k) ?_ ?_
  · intro m hm
    obtain ⟨hm1, hm2, hm3⟩ := quotient_spec hm
    exact hs _ hm1 hm2 hm3
  · intro m hm n hn h
    change m / rad k = n / rad k at h
    have hm' := (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
    have hn' := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
    have hdm : rad k ∣ m := by simpa only [rad, hm'] using rad_dvd m
    have hdn : rad k ∣ n := by simpa only [rad, hn'] using rad_dvd n
    rw [← Nat.div_mul_cancel hdm, ← Nat.div_mul_cancel hdn, h]

private theorem f_le_quotient (k : ℕ) : f k ≤ k / rad k := by
  calc
    f k ≤ (Finset.Icc 1 (k / rad k)).card :=
      count_le _ fun _ h₁ h₂ _ => Finset.mem_Icc.mpr ⟨h₁, h₂⟩
    _ = k / rad k := by simp

private theorem strict_card_divisors {d k : ℕ} (hk : 0 < k) (hd : d ∣ k) (hlt : d < k) :
    d.divisors.card < k.divisors.card := by
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hk).ne'
  have hsub : d.divisors ⊆ k.divisors := by
    intro i hi
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hi).1.trans hd, hk.ne'⟩
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  exact ⟨k, Nat.mem_divisors.mpr ⟨dvd_rfl, hk.ne'⟩,
    fun hm => (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.mem_divisors.mp hm).1).not_gt hlt⟩

-- If the quotients are all powers of one prime, each divides the largest quotient.
private theorem f_lt_of_only_one_small_factor {k : ℕ} (hk : 1 < k) {p : ℕ} (hp : p.Prime)
    (hsmall : ∀ q : ℕ, q ∈ k.primeFactors → q ≤ k / rad k → q = p) :
    f k < k.divisors.card := by
  let t := k / rad k
  have hkpos : 0 < k := by omega
  have ht_mul : t * rad k = k := Nat.div_mul_cancel (rad_dvd k)
  have ht_dvd : t ∣ k := ⟨rad k, ht_mul.symm⟩
  have htpos := Nat.pos_of_dvd_of_pos ht_dvd hkpos
  have ht_lt : t < k := by
    calc
      t = t * 1 := (mul_one _).symm
      _ < t * rad k := Nat.mul_lt_mul_of_pos_left (one_lt_rad hk) htpos
      _ = k := ht_mul
  refine (count_le t.divisors ?_).trans_lt (strict_card_divisors hkpos ht_dvd ht_lt)
  intro d hd1 hdt hsub
  have power {m : ℕ} (hm : 0 < m) (hmt : m ≤ t) (hms : m.primeFactors ⊆ k.primeFactors) :
      m = p ^ m.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hm.ne' fun hq hqm =>
      hsmall _ (hms (hq.mem_primeFactors hqm hm.ne')) ((Nat.le_of_dvd hm hqm).trans hmt)
  have hdpos : 0 < d := by omega
  have hd_pow := power hdpos hdt hsub
  have ht_pow := power htpos le_rfl (Nat.primeFactors_mono ht_dvd hkpos.ne')
  refine Nat.mem_divisors.mpr ⟨?_, htpos.ne'⟩
  rw [hd_pow, ht_pow]
  apply Nat.pow_dvd_pow
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  rwa [← hd_pow, ← ht_pow]

private def primesThrough (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

private theorem mem_primesThrough {n p : ℕ} : p ∈ primesThrough n ↔ p ≤ n ∧ p.Prime := by
  simp [primesThrough]

-- Bertrand gives at least one additional prime when passing from n / 2 to n.
private theorem lt_pow_prime_count {n : ℕ} (hn : 5 ≤ n) :
    n < 2 ^ (primesThrough n).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n < 10
    · interval_cases n <;> decide
    · let m := n / 2
      have hm : 5 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
      have hpn : p ≤ n := by dsimp [m] at hpm; omega
      have hsub : primesThrough m ⊆ primesThrough n := by
        intro q hq
        obtain ⟨hqm, hqprime⟩ := mem_primesThrough.mp hq
        exact mem_primesThrough.mpr ⟨hqm.trans hmn.le, hqprime⟩
      have hc : (primesThrough m).card < (primesThrough n).card :=
        Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).mpr
          ⟨p, mem_primesThrough.mpr ⟨hpn, hp⟩,
            fun h => hmp.not_ge (mem_primesThrough.mp h).1⟩
      have hpow : 2 ^ ((primesThrough m).card + 1) ≤ 2 ^ (primesThrough n).card :=
        (Nat.pow_le_pow_iff_right (by norm_num)).mpr hc
      have hmPow := ih m hmn hm
      rw [pow_succ] at hpow
      have hn2 : n ≤ 2 * m + 1 := by dsimp [m]; omega
      omega

private theorem le_pow_card_of_all_primes_dvd {k n : ℕ} (hk : k ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≤ n → p ∣ k) : n ≤ 2 ^ k.primeFactors.card := by
  have hsub : primesThrough n ⊆ k.primeFactors := by
    intro p hp
    obtain ⟨hpn, hp⟩ := mem_primesThrough.mp hp
    exact hp.mem_primeFactors (h p hp hpn) hk
  have hcount : n ≤ 2 ^ (primesThrough n).card := by
    by_cases hn : 5 ≤ n
    · exact (lt_pow_prime_count hn).le
    · interval_cases n <;> decide
  exact hcount.trans ((Nat.pow_le_pow_iff_right (by norm_num)).mpr (Finset.card_le_card hsub))

private theorem pow_card_le_divisors {k : ℕ} (hk : k ≠ 0) :
    2 ^ k.primeFactors.card ≤ k.divisors.card := by
  rw [Nat.card_divisors hk, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  exact Nat.succ_le_succ ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk
    (Nat.dvd_of_mem_primeFactors hp))

private theorem membership_of_zero {k : ℕ} (hk : 1 < k) (hg : g k = 0) : InA361098 k := by
  have hkpos : 0 < k := by omega
  have heq : k.divisors.card = f k := by
    unfold g at hg
    exact_mod_cast sub_eq_zero.mp hg
  let t := k / rad k
  have hf : f k ≤ t := f_le_quotient k
  have htdvd : t ∣ k := ⟨rad k, (Nat.div_mul_cancel (rad_dvd k)).symm⟩
  have ht : 1 < t := by
    have hd := strict_card_divisors hkpos (one_dvd k) hk
    simp [Nat.divisors_one] at hd
    omega
  have hradpos := Nat.pos_of_dvd_of_pos (rad_dvd k) hkpos
  have hradlt : rad k < k := by
    calc
      rad k = 1 * rad k := (one_mul _).symm
      _ < t * rad k := Nat.mul_lt_mul_of_pos_right ht hradpos
      _ = k := Nat.div_mul_cancel (rad_dvd k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpp
    obtain ⟨p, hp, huniq⟩ := isPrimePow_iff_unique_prime_dvd.mp hpp
    have hlt := f_lt_of_only_one_small_factor hk hp.1 fun q hq _ =>
      huniq q ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq⟩
    exact hlt.ne heq.symm
  · intro hsf
    have hr : rad k = k := Nat.prod_primeFactors_of_squarefree hsf
    exact hradlt.ne hr
  · have hsp : spnd k < t := by
      by_contra! h
      obtain ⟨q, hqk, hq⟩ := Nat.exists_infinite_primes (k + 1)
      have hmem : (spnd k).Prime ∧ ¬ spnd k ∣ k :=
        Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬ p ∣ k})
          ⟨q, hq, fun hd => (Nat.not_le_of_lt hqk) (Nat.le_of_dvd hkpos hd)⟩
      have htlt : t < spnd k :=
        lt_of_le_of_ne h (fun he => hmem.2 (he ▸ htdvd))
      have hall (p : ℕ) (hp : p.Prime) (hpt : p ≤ t) : p ∣ k := by
        by_contra hpd
        have hle : spnd k ≤ p :=
          Nat.sInf_le (s := {p : ℕ | p.Prime ∧ ¬ p ∣ k}) ⟨hp, hpd⟩
        exact (hpt.trans_lt htlt).not_ge hle
      have hcount := le_pow_card_of_all_primes_dvd hkpos.ne' hall
      have hradCard := pow_card_le_divisors hradpos.ne'
      rw [rad_primeFactors] at hradCard
      have hdiv := strict_card_divisors hkpos (rad_dvd k) hradlt
      omega
    calc
      rad k * spnd k < rad k * t := Nat.mul_lt_mul_of_pos_left hsp hradpos
      _ = k := Nat.mul_comm _ _ ▸ Nat.div_mul_cancel (rad_dvd k)
  · by_contra! h
    have hp := Nat.minFac_prime (show k ≠ 1 by omega)
    have hsmall (q : ℕ) (hq : q ∈ k.primeFactors) (hqt : q ≤ t) : q = k.minFac := by
      have hprime := Nat.prime_of_mem_primeFactors hq
      have hdvd := Nat.dvd_of_mem_primeFactors hq
      have hmin := Nat.minFac_le_of_dvd hprime.two_le hdvd
      apply hmin.antisymm'
      by_contra! hlt
      have hle : secondPF k ≤ q :=
        Nat.sInf_le (s := {p : ℕ | p.Prime ∧ p ∣ k ∧ k.minFac < p}) ⟨hprime, hdvd, hlt⟩
      exact (hqt.trans_lt h).not_ge hle
    have hlt := f_lt_of_only_one_small_factor hk hp hsmall
    exact hlt.ne heq.symm

private theorem proper_witness : InA361098 36 ∧ g 36 ≠ 0 := by
  have hpf : (36 : ℕ).primeFactors = {2, 3} := by
    rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    decide
  have hr : rad 36 = 6 := by simp [rad, hpf]
  have hmin : (36 : ℕ).minFac = 2 := by decide
  have hsp : spnd 36 ≤ 5 :=
    Nat.sInf_le (s := {p : ℕ | p.Prime ∧ ¬ p ∣ 36}) ⟨Nat.prime_five, by norm_num⟩
  have hsnd : secondPF 36 ≤ 3 :=
    Nat.sInf_le (s := {p : ℕ | p.Prime ∧ p ∣ 36 ∧ (36 : ℕ).minFac < p})
      ⟨Nat.prime_three, by norm_num, by rw [hmin]; norm_num⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [isPrimePow_iff_card_primeFactors_eq_one, hpf]
    decide
  · intro h
    have he : rad 36 = 36 := Nat.prod_primeFactors_of_squarefree h
    omega
  · rw [hr]
    omega
  · rw [hr]
    norm_num
    omega
  · have hdiv : 6 < (36 : ℕ).divisors.card := by decide
    have hf := f_le_quotient 36
    rw [hr] at hf
    norm_num at hf
    unfold g
    omega

end OMA.A372864

theorem OMA.solution : type_of% @OMA.S_oeis_a372864.main := by
  exact ⟨fun _ hk hg => OMA.A372864.membership_of_zero hk hg, ⟨36, OMA.A372864.proper_witness⟩⟩
