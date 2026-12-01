import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R41
/- References:
Open Math Agents contributors, parallel R41 proof, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H1.R41.H1.lean
Open Math Agents contributors, odd prime-factor count and evenness proofs, 2026, https://github.com/lefttosolve2/open-math-agents/tree/main/reductions
-/

/-! A product bound for unitary perfect numbers not divisible by three. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R2
  (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect prod_primeFactors_pow_self)

namespace OMA.FreiR2

private lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rwa [sum_udiv_eq_prod hpos.ne'] at hs

private lemma card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← prod_eq_two_mul h, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

private lemma two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hnot : 2 ∉ n.primeFactors := fun hp => h2 (Nat.dvd_of_mem_primeFactors hp)
  have hf : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors :=
    Finset.filter_eq_self.mpr fun _ hp he => hnot (he ▸ hp)
  have hv : padicValNat 2 n = 0 := by
    by_contra hne
    exact h2 ((dvd_iff_padicValNat_ne_zero hn0).mpr hne)
  have hcard := card_odd_primeFactors_le h
  rw [hf, hv, zero_add] at hcard
  have hself := prod_primeFactors_pow_self hn0
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

private def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

private lemma ratio_ge_one (q : ℕ) : 1 ≤ ratio q := by
  unfold ratio
  have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith

private lemma ratio_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : ratio b ≤ ratio a := by
  unfold ratio
  apply add_le_add_right
  exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)

private def cap (k : ℕ) : ℚ := ∏ i ∈ range k, ratio (7 + 6 * i)

private lemma cap_mono {k l : ℕ} (h : k ≤ l) : cap k ≤ cap l := by
  unfold cap
  exact prod_le_prod_of_subset_of_one_le (range_mono h)
    (fun _ _ => (by norm_num : (0 : ℚ) ≤ 1).trans (ratio_ge_one _))
    (fun i _ _ => ratio_ge_one (7 + 6 * i))

private lemma progression_bound (s : Finset ℕ) (hs : ∀ q ∈ s, 7 ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ s, ratio q ≤ cap s.card := by
  let e := s.orderEmbOfFin rfl
  have he (i : Fin s.card) : e i ∈ s := s.orderEmbOfFin_mem rfl i
  have hindex (j : ℕ) (hj : j < s.card) : 7 + 6 * j ≤ e ⟨j, hj⟩ := by
    induction j with
    | zero => simpa using (hs _ (he ⟨0, hj⟩)).1
    | succ j ih =>
      have hj' : j < s.card := by omega
      have hlt : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h₀ := (hs _ (he ⟨j, hj'⟩)).2
      have h₁ := (hs _ (he ⟨j + 1, hj⟩)).2
      have h := ih hj'
      omega
  calc
    ∏ q ∈ s, ratio q = ∏ i : Fin s.card, ratio (e i) := by
      change _ = ∏ i : Fin s.card, ratio (e.toEmbedding i)
      rw [← Finset.prod_map, show e = s.orderEmbOfFin rfl from rfl,
        Finset.map_orderEmbOfFin_univ]
    _ ≤ ∏ i : Fin s.card, ratio (7 + 6 * i.val) :=
      prod_le_prod (fun _ _ => (ratio_ge_one _).trans' (by norm_num))
        (fun i _ => ratio_le (by omega) (hindex i.val i.isLt))
    _ = cap s.card := by rw [cap, Fin.prod_univ_eq_prod_range (fun i : ℕ => ratio (7 + 6 * i))]

private lemma cap_small : ratio 4 * cap 9 < 2 := by
  norm_num [cap, ratio, Finset.prod_range_succ]

private lemma cap_large : ratio 1024 * cap 49 < 2 := by
  norm_num [cap, ratio, Finset.prod_range_succ]

private lemma normalized_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hpos : ∀ p ∈ n.primeFactors, 0 < p ^ n.factorization p :=
    fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hr : ∀ p ∈ n.primeFactors,
      ratio (p ^ n.factorization p) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hq : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by exact_mod_cast hpos p hp
    unfold ratio
    push_cast at *
    field_simp
    ring
  have hprod : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) =
      2 * (n : ℚ) := by exact_mod_cast prod_eq_two_mul hn
  have hself : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) =
      (n : ℚ) := by exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hn0 : (0 : ℚ) < n := by exact_mod_cast hn.2
  rw [Finset.prod_congr rfl hr, Finset.prod_div_distrib, hprod, hself]
  field_simp

private lemma odd_components_inj (n : ℕ) :
    Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
  intro p hp q hq heq
  have hp' : p ∈ n.primeFactors := hp
  have hq' : q ∈ n.primeFactors := hq
  have hpow : p ∣ p ^ n.factorization p :=
    dvd_pow_self _ (by simpa [Nat.factorization_eq_zero_iff] using hp')
  change p ^ n.factorization p = q ^ n.factorization q at heq
  rw [heq] at hpow
  have hdiv := (Nat.prime_of_mem_primeFactors hp').dvd_of_dvd_pow hpow
  exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp')
    (Nat.prime_of_mem_primeFactors hq')).mp hdiv

private lemma component_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (p : ℕ) (hp : p ∈ n.primeFactors) :
    p ^ n.factorization p % 3 = 1 := by
  let q := p ^ n.factorization p
  have hn3 : ¬ 3 ∣ 2 * n := by
    intro hd
    rcases (by decide : Nat.Prime 3).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 3 ∣ 2) h
    · exact h3 h
  have hq : ¬ 3 ∣ q := fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have hq1 : ¬ 3 ∣ 1 + q := by
    intro hd
    apply hn3
    rw [← prod_eq_two_mul hn]
    exact hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)
  change q % 3 = 1
  omega

private lemma two_exponent_even (a : ℕ) (ha : 2 ^ a % 3 = 1) : Even a := by
  by_contra h
  have ho : Odd a := Nat.not_even_iff_odd.mp h
  obtain ⟨k, rfl⟩ := ho
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at ha
  norm_num at ha

end OMA.FreiR2

open OMA.FreiR2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R41.H1 := by
  intro n hn h3
  let a := padicValNat 2 n
  let f := fun p : ℕ => p ^ n.factorization p
  let oddPrimes := n.primeFactors.filter (fun p => p ≠ 2)
  let powers := oddPrimes.image f
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hf2 : f 2 = 2 ^ a := by
    change 2 ^ n.factorization 2 = 2 ^ padicValNat 2 n
    rw [Nat.factorization_def _ Nat.prime_two]
  have hmod := component_mod_three hn h3
  have heven : Even a := two_exponent_even a (by simpa only [← hf2] using hmod 2 h2mem)
  refine ⟨heven, ?_, fun p hp _ => hmod p hp⟩
  have ha0 : a ≠ 0 := (dvd_iff_padicValNat_ne_zero hn0).mp h2
  have ha2 : 2 ≤ a := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hinj : Set.InjOn f (oddPrimes : Set ℕ) := by
    intro p hp q hq heq
    exact odd_components_inj n (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 heq
  have hcard : powers.card ≤ a + 1 := by
    change (oddPrimes.image f).card ≤ a + 1
    rw [Finset.card_image_of_injOn hinj]
    exact card_odd_primeFactors_le hn
  have hpower : ∀ q ∈ powers, 7 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpn, hp2⟩ := Finset.mem_filter.mp hp
    have hpprime := Nat.prime_of_mem_primeFactors hpn
    have hmod3 : f p % 3 = 1 := hmod p hpn
    have hodd : Odd (f p) := (hpprime.odd_of_ne_two hp2).pow
    have hp_dvd : p ∣ f p := dvd_pow_self _ (by simpa [Nat.factorization_eq_zero_iff] using hpn)
    have hqpos : 0 < f p := pow_pos hpprime.pos _
    have hq2 := hpprime.two_le.trans (Nat.le_of_dvd hqpos hp_dvd)
    obtain ⟨k, hk⟩ := hodd
    omega
  have hbalance : ratio (2 ^ a) * (∏ q ∈ powers, ratio q) = 2 := by
    have herase : oddPrimes = n.primeFactors.erase 2 := by
      ext p
      simp [oddPrimes, and_comm]
    rw [show powers = oddPrimes.image f from rfl, Finset.prod_image hinj, ← hf2, herase,
      Finset.mul_prod_erase _ (fun p => ratio (f p)) h2mem]
    exact normalized_product hn
  have hh : ∀ b k : ℕ, b ≤ 2 ^ a → 0 < b → powers.card ≤ k →
      2 ≤ ratio b * cap k := by
    intro b k hb hb0 hk
    rw [← hbalance]
    exact mul_le_mul (ratio_le hb0 hb) ((progression_bound powers hpower).trans (cap_mono hk))
      (Finset.prod_nonneg fun q _ => (by norm_num : (0 : ℚ) ≤ 1).trans (ratio_ge_one q))
      ((by norm_num : (0 : ℚ) ≤ 1).trans (ratio_ge_one b))
  change 50 ≤ a
  by_contra hlt
  have ha48 : a ≤ 48 := by
    obtain ⟨k, hk⟩ := heven
    omega
  by_cases ha8 : a ≤ 8
  · have hb : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha2
    exact (not_lt_of_ge (hh 4 9 hb (by decide) (by omega))) cap_small
  · have ha10 : 10 ≤ a := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hb : 1024 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha10
    exact (not_lt_of_ge (hh 1024 49 hb (by decide) (by omega))) cap_large
