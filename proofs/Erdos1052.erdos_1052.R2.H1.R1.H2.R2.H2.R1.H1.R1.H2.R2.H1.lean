import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2
/- References:
M. V. Subbarao and L. J. Warren, Unitary Perfect Numbers, 1966, https://doi.org/10.4153/CMB-1966-018-4
Left to Solve contributors, Unitary divisor sum and product identity, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean
Left to Solve contributors, Factorization at two and the odd-prime count, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H2.R1.H1.lean
-/

/-! Structural bounds for simple and repeated odd prime factors. -/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4 q hqR hq5 hqexp _ hsupply
  let T := n.primeFactors.erase 2
  have hS : T.filter (fun p => n.factorization p = 1) = S := by
    ext p
    simp [T, S]
    tauto
  have hR : T.filter (fun p => ¬ n.factorization p = 1) = R := by
    ext p
    simp [T, R]
    tauto
  have hcard : S.card + R.card = T.card := by
    rw [← hS, ← hR]
    exact Finset.card_filter_add_card_filter_not _
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  let f := fun p => 1 + p ^ n.factorization p
  change ∏ p ∈ n.primeFactors, f p = 2 * n at hprod
  have hval := congrArg (fun m : ℕ => m.factorization 2) hprod
  change (∏ p ∈ n.primeFactors, f p).factorization 2 = (2 * n).factorization 2 at hval
  rw [Nat.factorization_prod_apply (fun p _ => by dsimp [f]; positivity),
    Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hval
  have hbudget : S.card + R.card ≤ n.factorization 2 + 1 := by
    rw [hcard, add_comm, ← hval]
    calc
      T.card = ∑ _p ∈ T, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ T, (f p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpne, hpmem⟩ := Finset.mem_erase.mp hp
        have hprime := Nat.prime_of_mem_primeFactors hpmem
        apply (Nat.prime_two.dvd_iff_one_le_factorization (by dsimp [f]; positivity)).mp
        obtain ⟨t, ht⟩ := (hprime.odd_of_ne_two hpne).pow (n := n.factorization p)
        exact ⟨t + 1, by dsimp [f]; omega⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)
  have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨q, hqR⟩
  have ha : 4 ≤ n.factorization 2 := by omega
  refine ⟨⟨hbudget, ha⟩, ?_, ?_⟩
  · have htwo : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hSnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hSnonempty
    have hm : m ∈ S := Finset.max'_mem S hSnonempty
    have hmax : ∀ p ∈ S, p ≤ m := fun p hp => Finset.le_max' S p hp
    refine ⟨m, hm, hmax, ?_⟩
    obtain ⟨hmfac, hmne, _⟩ := Finset.mem_filter.mp hm
    have hmprime := Nat.prime_of_mem_primeFactors hmfac
    have hmdvd : m ∣ 2 * n := (Nat.dvd_of_mem_primeFactors hmfac).mul_left 2
    have hsplit : (∏ p ∈ S, f p) * (∏ r ∈ R, f r) = ∏ p ∈ T, f p := by
      rw [← hS, ← hR]
      exact Finset.prod_filter_mul_prod_filter_not T _ f
    rw [← hprod, ← Finset.mul_prod_erase n.primeFactors f htwo, ← hsplit,
      mul_left_comm (f 2)] at hmdvd
    rw [add_comm (2 ^ n.factorization 2) 1]
    apply (hmprime.dvd_mul.mp hmdvd).resolve_left
    intro h
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hmprime.prime _).mp h
    obtain ⟨hpfac, hpne, hpexp⟩ := Finset.mem_filter.mp hp
    have hpodd := (Nat.prime_of_mem_primeFactors hpfac).odd_of_ne_two hpne
    have hmodd := hmprime.odd_of_ne_two hmne
    have hpmax := hmax p hp
    have hm2 := hmprime.two_le
    change m ∣ 1 + p ^ n.factorization p at hd
    rw [hpexp, pow_one] at hd
    obtain ⟨k, hk⟩ := hd
    have hkne : k ≠ 0 := by
      intro hzero
      simp [hzero] at hk
    have hkone : k ≠ 1 := by
      intro hone
      rw [hone, mul_one] at hk
      obtain ⟨a, hpa⟩ := hpodd
      obtain ⟨b, hmb⟩ := hmodd
      omega
    have hmul := Nat.mul_le_mul_left m (show 2 ≤ k by omega)
    omega
  · let U := S.filter (fun p => q ∣ p + 1)
    have hprod_mono (A : Finset ℕ) (hA : A ⊆ U) :
        (∏ p ∈ A, (p + 1)) ≤ ∏ p ∈ U, (p + 1) :=
      Finset.prod_le_prod_of_subset_of_one_le hA (fun _ _ => by positivity)
        (fun _ _ _ => by omega)
    rcases hsupply with ⟨p, hp, hd, hbound⟩ | ⟨p₁, hp₁, p₂, hp₂, hlt, hd₁, hd₂, hbound⟩
    · have hpU : p ∈ U := Finset.mem_filter.mpr
        ⟨hp, ((dvd_pow_self q (by omega : n.factorization q ≠ 0)).mul_left 2).trans hd⟩
      have h := hprod_mono {p} (Finset.singleton_subset_iff.mpr hpU)
      rw [Finset.prod_singleton] at h
      exact hbound.trans h
    · have hp₁U : p₁ ∈ U :=
        Finset.mem_filter.mpr ⟨hp₁, (dvd_mul_left q 2).trans hd₁⟩
      have hp₂U : p₂ ∈ U :=
        Finset.mem_filter.mpr ⟨hp₂, (dvd_mul_left q 2).trans hd₂⟩
      have hpair : ({p₁, p₂} : Finset ℕ) ⊆ U := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hp₁U
        · exact hp₂U
      have h := hprod_mono {p₁, p₂} hpair
      rw [Finset.prod_insert (by simpa using hlt.ne), Finset.prod_singleton] at h
      have hone : 2 * q ≤ p₁ + 1 := Nat.le_of_dvd (by positivity) hd₁
      calc
        2 * q ^ 2 ≤ (2 * q) * (4 * q) := by nlinarith
        _ ≤ (p₁ + 1) * (p₂ + 1) := Nat.mul_le_mul hone hbound
        _ ≤ _ := h
