import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2
/- References:
Pierre de Fermat, Fermat's little theorem (1640), via Mathlib ZMod.pow_card_sub_one_eq_one, https://leanprover-community.github.io/mathlib4_docs/Mathlib/FieldTheory/Finite/Basic.html#ZMod.pow_card_sub_one_eq_one
M. V. Subbarao and L. J. Warren, Unitary perfect numbers (1966), via prod_eq_two_mul in the root reduction, https://doi.org/10.4153/CMB-1966-018-4
-/

/-! Bounds the product of selected shifts by the prime powers with primes congruent to one modulo four. -/

open Finset

private theorem square_shift_prime {q x : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ 1 + x ^ 2) : q % 4 = 1 := by
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
  by_contra hnot
  have hthree : q % 4 = 3 := by omega
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (1 + x ^ 2) q).mpr hd
  push_cast at hz
  have hs : (x : ZMod q) ^ 2 = -1 := by linear_combination hz
  have hx : (x : ZMod q) ≠ 0 := by
    intro hzero
    simp [hzero] at hz
  have hf : (x : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have he : Odd ((q - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have hdouble : q - 1 = 2 * ((q - 1) / 2) := by omega
  rw [hdouble, pow_mul, hs, he.neg_one_pow] at hf
  have hzero : (2 : ZMod q) = 0 := by linear_combination -hf
  have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hzero)
  exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)

private theorem half_shift_mod_four {p e : ℕ} (hp : p % 2 = 1) (he : Even e) :
    (p ^ e) % 4 = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [← mul_two, pow_mul]
  have hk : (p ^ k) % 2 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]
    decide
  have hm : (p ^ k) % 4 = 1 ∨ (p ^ k) % 4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases hm with hm | hm <;> rw [hm] <;> decide

private theorem half_shift_prime {p e q : ℕ} (hp : p % 2 = 1) (he : Even e)
    (hq : q.Prime) (hd : q ∣ (1 + p ^ e) / 2) : q % 4 = 1 := by
  have hm := half_shift_mod_four hp he
  have h2 : q ≠ 2 := by
    rintro rfl
    omega
  have hd' : q ∣ 1 + p ^ e := hd.trans (by
    refine ⟨2, ?_⟩
    omega)
  obtain ⟨k, rfl⟩ := he
  rw [← mul_two, pow_mul] at hd'
  exact square_shift_prime hq h2 hd'

private theorem coprime_of_prime_support {a b : ℕ}
    (h : ∀ q, q.Prime → q ∣ a → ¬ q ∣ b) : a.Coprime b := by
  change a.gcd b = 1
  by_contra hne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
  exact h q hq (hd.trans (Nat.gcd_dvd_left _ _)) (hd.trans (Nat.gcd_dvd_right _ _))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  intro n h hmin h3 _ hfour hsimple
  dsimp only
  let e := n.factorization
  let t := padicValNat 2 n
  let P := n.primeFactors
  let A := P.filter (fun p => p % 4 = 1)
  let B := P.filter (fun p => p % 4 ≠ 1)
  let E := P.filter (fun p => p % 4 = 1 ∧ Even (e p))
  let G := P.filter (fun p => p % 4 = 3 ∧ Even (e p))
  let O := P.filter (fun p => p % 4 = 1 ∧ 3 ≤ e p ∧ Odd (e p))
  let S : Finset ℕ := {5, 13, 17, 37}
  let w := fun p => p ^ e p
  let f := fun p => (1 + w p) / 2
  let X := 305 * (2 ^ t + 1) * (∏ p ∈ G, f p) * (∏ p ∈ E, f p)
  change 305 * (2 ^ t + 1) * (∏ p ∈ G, f p) ≤ 40885 * 2 ^ E.card * (∏ p ∈ O, w p)
  change 24 ≤ t at hmin
  change e 3 = 5 at h3
  have he2 : e 2 = t := Nat.factorization_def _ Nat.prime_two
  have he19 : e 19 = 1 := ((hsimple 19).mpr (by decide)).2.2
  have m2 : 2 ∈ P := Finsupp.mem_support_iff.mpr (by change e 2 ≠ 0; omega)
  have m3 : 3 ∈ P := Finsupp.mem_support_iff.mpr (by change e 3 ≠ 0; rw [h3]; decide)
  have m19 : 19 ∈ P := Finsupp.mem_support_iff.mpr (by change e 19 ≠ 0; rw [he19]; decide)
  have hEG : ∀ p ∈ E ∪ G, p ∈ P ∧ p % 2 = 1 ∧ Even (e p) := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hp, hmod, hEven⟩ := mem_filter.mp hp
      exact ⟨hp, by omega, hEven⟩
    · obtain ⟨hp, hmod, hEven⟩ := mem_filter.mp hp
      exact ⟨hp, by omega, hEven⟩
  have dEG : Disjoint E G := by
    refine disjoint_left.mpr (fun p hpE hpG => ?_)
    have ha := (mem_filter.mp hpE).2.1
    have hb := (mem_filter.mp hpG).2.1
    omega
  have nm2 : 2 ∉ E ∪ G := fun hm => by have := (hEG 2 hm).2.1; omega
  have nm3 : 3 ∉ E ∪ G := by
    intro hm
    have he := Nat.even_iff.mp (hEG 3 hm).2.2
    omega
  have nm19 : 19 ∉ E ∪ G := by
    intro hm
    have he := Nat.even_iff.mp (hEG 19 hm).2.2
    omega
  let T := insert 2 (insert 3 (insert 19 (E ∪ G)))
  let g := fun p => if p = 2 then 2 ^ t + 1 else
    if p = 3 then 61 else if p = 19 then 5 else f p
  have hgne : ∀ p ∈ E ∪ G, g p = f p := by
    intro p hp
    have hne2 : p ≠ 2 := fun he => nm2 (he ▸ hp)
    have hne3 : p ≠ 3 := fun he => nm3 (he ▸ hp)
    have hne19 : p ≠ 19 := fun he => nm19 (he ▸ hp)
    simp [g, hne2, hne3, hne19]
  have hT : T ⊆ P := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact m2
    rcases mem_insert.mp hp with rfl | hp
    · exact m3
    rcases mem_insert.mp hp with rfl | hp
    · exact m19
    exact (hEG p hp).1
  have hg : ∀ p ∈ T, g p ∣ 1 + w p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp [g, w, he2, add_comm]
    rcases mem_insert.mp hp with rfl | hp
    · norm_num [g, w, h3]
    rcases mem_insert.mp hp with rfl | hp
    · norm_num [g, w, he19]
    have hm := half_shift_mod_four (hEG p hp).2.1 (hEG p hp).2.2
    rw [hgne p hp]
    refine ⟨2, ?_⟩
    change (p ^ e p) % 4 = 1 at hm
    change 1 + p ^ e p = (1 + p ^ e p) / 2 * 2
    omega
  have hprod : (∏ p ∈ T, g p) = X := by
    have hn2 : 2 ∉ insert 3 (insert 19 (E ∪ G)) := by simpa using nm2
    have hn3 : 3 ∉ insert 19 (E ∪ G) := by simpa using nm3
    have hrest : (∏ p ∈ E ∪ G, g p) = ∏ p ∈ E ∪ G, f p := prod_congr rfl hgne
    change (∏ p ∈ insert 2 (insert 3 (insert 19 (E ∪ G))), g p) = X
    rw [prod_insert hn2, prod_insert hn3, prod_insert nm19, hrest, prod_union dEG]
    norm_num [g]
    dsimp [X]
    ring
  have hX : X ∣ 2 * n := by
    rw [← hprod, ← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    exact (prod_dvd_prod_of_dvd _ _ hg).trans (prod_dvd_prod_of_subset _ _ _ hT)
  have hprimeX : ∀ q, q.Prime → q ∣ X → q % 4 = 1 := by
    intro q hq hd
    rw [← hprod] at hd
    obtain ⟨p, hp, hd⟩ := (hq.prime.dvd_finsetProd_iff g).mp hd
    rcases mem_insert.mp hp with rfl | hp
    · change q ∣ 2 ^ t + 1 at hd
      have ht0 : t ≠ 0 := by exact ne_of_gt (lt_of_lt_of_le (by decide) hmin)
      have h2 : q ≠ 2 := by
        rintro rfl
        have hd2 : 2 ∣ (2 : ℕ) ^ t := dvd_pow_self 2 ht0
        omega
      obtain ⟨k, hk⟩ := hfour
      change t = 4 * k at hk
      rw [hk, show 4 * k = (2 * k) * 2 by omega, pow_mul, add_comm] at hd
      exact square_shift_prime hq h2 hd
    rcases mem_insert.mp hp with rfl | hp
    · change q ∣ 61 at hd
      rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd]
    rcases mem_insert.mp hp with rfl | hp
    · change q ∣ 5 at hd
      rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd]
    rw [hgne p hp] at hd
    exact half_shift_prime (hEG p hp).2.1 (hEG p hp).2.2 hq hd
  have hn : (∏ p ∈ A, w p) * (∏ p ∈ B, w p) = n := by
    calc
      _ = ∏ p ∈ P, w p := prod_filter_mul_prod_filter_not _ _ _
      _ = n := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne'
  have hcop : X.Coprime (2 * ∏ p ∈ B, w p) := by
    refine coprime_of_prime_support (fun q hq hd hbad => ?_)
    have hq4 := hprimeX q hq hd
    rcases hq.dvd_mul.mp hbad with hbad | hbad
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hbad
      omega
    · obtain ⟨p, hp, hpdiv⟩ := (hq.prime.dvd_finsetProd_iff w).mp hbad
      have hneq := (mem_filter.mp hp).2
      have hpprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have heq := (Nat.prime_dvd_prime_iff_eq hq hpprime).mp (hq.dvd_of_dvd_pow hpdiv)
      exact hneq (heq ▸ hq4)
  have hXA : X ≤ ∏ p ∈ A, w p := by
    apply Nat.le_of_dvd (prod_pos fun p hp => pow_pos
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _)
    have hsplit : (2 * ∏ p ∈ B, w p) * (∏ p ∈ A, w p) = 2 * n := calc
      _ = 2 * ((∏ p ∈ A, w p) * (∏ p ∈ B, w p)) := by ac_rfl
      _ = 2 * n := congrArg (fun x => 2 * x) hn
    exact hcop.dvd_of_dvd_mul_left (hsplit.symm ▸ hX)
  have hS : ∀ p, p ∈ S ↔ p ∈ A ∧ e p = 1 := by
    intro p
    constructor
    · intro hp
      have hdata : p.Prime ∧ 5 ≤ p ∧ p % 4 = 1 ∧
          p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ) := by
        simp only [S, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> decide
      have hval := ((hsimple p).mpr hdata.2.2.2).2.2
      exact ⟨mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by change e p ≠ 0; rw [hval]; decide),
        hdata.2.2.1⟩, hval⟩
    · rintro ⟨hp, he⟩
      obtain ⟨hpP, hmod⟩ := mem_filter.mp hp
      have hpprime := Nat.prime_of_mem_primeFactors hpP
      have hp5 : 5 ≤ p := by have := hpprime.two_le; omega
      have hmem := (hsimple p).mp ⟨hpprime, hp5, he⟩
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | norm_num at hmod
  have hA : A = (S ∪ O) ∪ E := by
    ext p
    simp only [mem_union]
    rw [hS]
    simp only [A, O, E, mem_filter]
    constructor
    · rintro ⟨hp, hm⟩
      by_cases he : Even (e p)
      · exact Or.inr ⟨hp, hm, he⟩
      have hodd : Odd (e p) := Nat.not_even_iff_odd.mp he
      by_cases h1 : e p = 1
      · exact Or.inl (Or.inl ⟨⟨hp, hm⟩, h1⟩)
      have hrem := Nat.odd_iff.mp hodd
      exact Or.inl (Or.inr ⟨hp, hm, by omega, hodd⟩)
    · rintro ((⟨h, _⟩ | ⟨hp,hmod,_,_⟩) | ⟨hp,hmod,_⟩)
      · exact h
      · exact ⟨hp, hmod⟩
      · exact ⟨hp, hmod⟩
  have dSO : Disjoint S O := by
    refine disjoint_left.mpr (fun p hs ho => ?_)
    have h1 := ((hS p).mp hs).2
    have h3 := (mem_filter.mp ho).2.2.1
    omega
  have dSOE : Disjoint (S ∪ O) E := by
    refine disjoint_left.mpr (fun p hp hE => ?_)
    have hEven := Nat.even_iff.mp (mem_filter.mp hE).2.2
    rcases mem_union.mp hp with hs | ho
    · have h1 := ((hS p).mp hs).2
      omega
    · have hOdd := Nat.odd_iff.mp (mem_filter.mp ho).2.2.2
      omega
  have hsimpleProd : (∏ p ∈ S, w p) = 40885 := by
    calc
      _ = ∏ p ∈ S, p := prod_congr rfl (fun p hp => by
        change p ^ e p = p
        rw [((hS p).mp hp).2, pow_one])
      _ = 40885 := by
        norm_num [S, prod_insert, mem_insert, mem_singleton]
  rw [hA, prod_union dSOE, prod_union dSO, hsimpleProd] at hXA
  have hEbound : (∏ p ∈ E, w p) ≤ 2 ^ E.card * (∏ p ∈ E, f p) := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_le_prod' (fun p hp => ?_)
    have hp' := hEG p (mem_union.mpr (Or.inl hp))
    have hm := half_shift_mod_four hp'.2.1 hp'.2.2
    change p ^ e p ≤ 2 * ((1 + p ^ e p) / 2)
    omega
  have hEpos : 0 < ∏ p ∈ E, f p := by
    apply prod_pos
    intro p hp
    have hpow := pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos (e p)
    change 0 < (1 + p ^ e p) / 2
    omega
  apply Nat.le_of_mul_le_mul_right _ hEpos
  calc
    X ≤ (40885 * ∏ p ∈ O, w p) * (∏ p ∈ E, w p) := hXA
    _ ≤ (40885 * ∏ p ∈ O, w p) * (2 ^ E.card * ∏ p ∈ E, f p) :=
      Nat.mul_le_mul_left _ hEbound
    _ = _ := by ac_rfl
