import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R2

/- References:
Mathlib, lucas_primality, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html
Open Math Agents, cancellation and support closure, 2026, https://github.com/lefttosolve2/open-math-agents/pull/112739
Open Math Agents, modular Lucas certificates, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.lean
-/
import Mathlib.NumberTheory.LucasPrimality

namespace OMA.BinaryGap
open Finset

private theorem ledger_closed {P : Finset ℕ}
    (ledger : ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0)
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (h3 : 3 < r) (hd : r ∣ q+1) : r ∈ P := by
  by_contra no
  have cap := ledger r h3
  rw [if_neg no] at cap
  have low := single_le_sum (f:=fun p : ℕ => (p+1).factorization r) (fun _ _ => Nat.zero_le _) hq
  have := hr.factorization_pos_of_dvd (by omega : q+1 ≠ 0) hd
  omega



private lemma two_pow_pos : ∀ n : ℕ, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      rw [pow_succ']
      have := two_pow_pos n
      omega

private lemma three_pow_pos : ∀ n : ℕ, 0 < 3 ^ n
  | 0 => by decide
  | n + 1 => by
      rw [pow_succ']
      have := three_pow_pos n
      omega

private lemma two_pow_add : ∀ a b : ℕ, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | _, 0 => by simp
  | a, b + 1 => by
      change 2 ^ ((a + b) + 1) = 2 ^ a * 2 ^ (b + 1)
      rw [pow_succ', pow_succ', two_pow_add a b]
      ring

private lemma three_pow_add : ∀ a b : ℕ, 3 ^ (a + b) = 3 ^ a * 3 ^ b
  | _, 0 => by simp
  | a, b + 1 => by
      change 3 ^ ((a + b) + 1) = 3 ^ a * 3 ^ (b + 1)
      rw [pow_succ', pow_succ', three_pow_add a b]
      ring

private lemma factorization_prod_pos {S : Finset ℕ} (f : ℕ → ℕ) (r : ℕ) :
    (∀ x ∈ S, 0 < f x) →
    (∏ x ∈ S, f x).factorization r = ∑ x ∈ S, (f x).factorization r := by
  refine Finset.induction_on S ?_ ?_
  · intro _; simp
  · intro a s ha ih hf
    have ha0 : f a ≠ 0 := (hf a (by simp)).ne'
    have hs : ∀ x ∈ s, 0 < f x := fun x hx => hf x (by simp [hx])
    have hsp : (∏ x ∈ s, f x) ≠ 0 := (prod_pos hs).ne'
    rw [prod_insert ha, sum_insert ha, Nat.factorization_mul ha0 hsp, Finsupp.add_apply, ih hs]

private lemma sum_ite_eq_one (S : Finset ℕ) (q : ℕ) :
    (∑ x ∈ S, if x = q then 1 else 0) = if q ∈ S then 1 else 0 := by
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [sum_insert ha, ih]
    by_cases h1 : a = q
    · subst h1
      simp [ha]
    · have hmem : (q ∈ insert a s) ↔ q ∈ s := by simp [Ne.symm h1]
      simp [h1, hmem]

private lemma factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => by
    have := (hS p hp).two_le
    omega
  rw [factorization_prod_pos (fun p => p) q hpos]
  have hcongr : (∑ p ∈ S, p.factorization q) = ∑ p ∈ S, if p = q then 1 else 0 := by
    refine sum_congr rfl fun p hp => ?_
    rw [(hS p hp).factorization]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  rw [hcongr, sum_ite_eq_one]

private lemma dvd_of_factorization_pos {n p : ℕ} (hpos : 0 < n.factorization p) : p ∣ n :=
  Nat.dvd_of_factorization_pos hpos.ne'

private lemma prod_succ_cancellation {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    (∏ p ∈ P, (p + 1)) = 2 ^ A * 3 ^ B * ∏ r ∈ P \ leaf, r := by
  dsimp only
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let used := P \ leaf
  have husedP : ∀ r ∈ used, r.Prime ∧ 3 < r := fun r hr => hP r (sdiff_subset hr)
  have hXpos : 0 < ∏ p ∈ P, (p + 1) := prod_pos fun _ _ => by omega
  have hUpos : 0 < ∏ r ∈ used, r := prod_pos fun r hr => by
    have := (husedP r hr).2; omega
  have h2pos : 0 < 2 ^ A := by positivity
  have h3pos : 0 < 3 ^ B := by positivity
  have h23pos : 0 < 2 ^ A * 3 ^ B := Nat.mul_pos h2pos h3pos
  have hYpos : 0 < 2 ^ A * 3 ^ B * ∏ r ∈ used, r := Nat.mul_pos h23pos hUpos
  suffices hfac : ∀ q : ℕ, q.Prime → (∏ p ∈ P, (p + 1)).factorization q =
      (2 ^ A * 3 ^ B * ∏ r ∈ used, r).factorization q by
    exact Nat.dvd_antisymm
      ((Nat.factorization_prime_le_iff_dvd hXpos.ne' hYpos.ne').mp fun q hq => (hfac q hq).le)
      ((Nat.factorization_prime_le_iff_dvd hYpos.ne' hXpos.ne').mp fun q hq => (hfac q hq).ge)
  intro q hq
  rw [factorization_prod_pos (fun p => p + 1) q (fun _ _ => by omega),
    Nat.factorization_mul h23pos.ne' hUpos.ne',
    Nat.factorization_mul h2pos.ne' h3pos.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    factorization_prod_primes (fun r hr => (husedP r hr).1) q]
  have hq2_ge : 2 ≤ q := hq.two_le
  by_cases hq2 : q = 2
  · subst hq2
    have h2not : 2 ∉ used := fun h => by have := (husedP 2 h).2; omega
    have hs2 : (Finsupp.single 2 A) 2 = A := by simp
    have hs3 : (Finsupp.single 3 B) 2 = 0 := by simp
    rw [hs2, hs3, if_neg h2not]
    dsimp only [A]
    omega
  · by_cases hq3 : q = 3
    · subst hq3
      have h3not : 3 ∉ used := fun h => by have := (husedP 3 h).2; omega
      have hs2 : (Finsupp.single 2 A) 3 = 0 := by simp
      have hs3 : (Finsupp.single 3 B) 3 = B := by simp
      rw [hs2, hs3, if_neg h3not]
      dsimp only [B]
      omega
    · have hq_gt3 : 3 < q := by omega
      have hs2 : (Finsupp.single 2 A) q = 0 := by simp [hq2]
      have hs3 : (Finsupp.single 3 B) q = 0 := by simp [hq3]
      rw [hs2, hs3, zero_add, zero_add]
      have hb := hlab q hq_gt3
      by_cases hqu : q ∈ used
      · obtain ⟨hqP, hqnotL⟩ := mem_sdiff.mp hqu
        rw [if_pos hqu]
        rw [if_pos hqP] at hb
        have hnall : ¬ ∀ p ∈ P, ¬ q ∣ p + 1 := fun hall =>
          hqnotL (mem_filter.mpr ⟨hqP, hall⟩)
        push Not at hnall
        obtain ⟨p, hpP, hqd⟩ := hnall
        have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization q)
          (fun _ _ => Nat.zero_le _) hpP
        have hpos := hq.factorization_pos_of_dvd (by omega) hqd
        omega
      · rw [if_neg hqu]
        by_cases hqP : q ∈ P
        · have hqL : q ∈ leaf := by
            by_contra hnl
            exact hqu (mem_sdiff.mpr ⟨hqP, hnl⟩)
          have hall := (mem_filter.mp hqL).2
          have hzero : ∀ p ∈ P, (p + 1).factorization q = 0 := by
            intro p hpP
            by_contra hnz
            exact hall p hpP (dvd_of_factorization_pos (by omega))
          exact sum_eq_zero hzero
        · rw [if_neg hqP] at hb
          exact Nat.le_zero.mp hb

private lemma cancel_SK_and_gap {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hB4 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
    let D := M - 2 ^ (A + 7)
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    (S < K → 2 ^ (A + 7) < M ∧ 1 ≤ D ∧ M = 2 ^ (A + 7) + D) ∧
    (S < K → 2 ^ (A + 7) < 2 ^ 128 * D → (2 ^ 128 + 1) * S < 2 ^ 128 * K) := by
  dsimp only
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let used := P \ leaf
  let C := 3 ^ B * ∏ r ∈ used, r
  let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
  let D := M - 2 ^ (A + 7)
  have hcan : (∏ p ∈ P, (p + 1)) = 2 ^ A * 3 ^ B * ∏ r ∈ used, r :=
    prod_succ_cancellation hP hlab
  have hsplitP : (∏ r ∈ used, r) * (∏ q ∈ leaf, q) = ∏ p ∈ P, p :=
    prod_sdiff (filter_subset _ P)
  have h128 : 128 * 2 ^ A = 2 ^ (A + 7) := by
    rw [two_pow_add A 7, show (2 : ℕ) ^ 7 = 128 by decide]
    ring
  have h243 : 3 ^ (5 - B) * 3 ^ B = 243 := by
    have hB : B ≤ 4 := hB4
    interval_cases B <;> norm_num
  have hS_eq : 128 * (∏ p ∈ P, (p + 1)) = 2 ^ (A + 7) * C := by
    dsimp only [C]
    rw [hcan]
    calc 128 * (2 ^ A * 3 ^ B * ∏ r ∈ used, r)
        = (128 * 2 ^ A) * (3 ^ B * ∏ r ∈ used, r) := by ring
      _ = 2 ^ (A + 7) * (3 ^ B * ∏ r ∈ used, r) := by rw [h128]
  have hK_eq : 243 * (∏ p ∈ P, p) = M * C := by
    dsimp only [M, C]
    rw [← hsplitP, ← h243]
    ring
  have hC_pos : 0 < C := by
    refine Nat.mul_pos (three_pow_pos B) (prod_pos fun r hr => ?_)
    have := (hP r (sdiff_subset hr)).2
    omega
  refine ⟨?_, ?_⟩
  · intro hSK
    rw [hS_eq, hK_eq] at hSK
    have hlt := Nat.lt_of_mul_lt_mul_right hSK
    change 2 ^ (A + 7) < M ∧ 1 ≤ D ∧ M = 2 ^ (A + 7) + D
    dsimp only [D]
    exact ⟨hlt, by omega, by omega⟩
  · intro hSK hgap
    rw [hS_eq, hK_eq] at hSK ⊢
    change 2 ^ (A + 7) < 2 ^ 128 * D at hgap
    have hlt := Nat.lt_of_mul_lt_mul_right hSK
    have hM_eq : M = 2 ^ (A + 7) + D := by
      dsimp only [D]
      omega
    have hsmall : (2 ^ 128 + 1) * 2 ^ (A + 7) < 2 ^ 128 * M := by
      rw [Nat.add_mul, one_mul, hM_eq, Nat.mul_add]
      exact Nat.add_lt_add_left hgap _
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hsmall hC_pos



def pw (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pw m f (b * b % m) (e / 2) * b % m
    else pw m f (b * b % m) (e / 2)

theorem pw_spec (m : ℕ) : ∀ f b e, e < 2 ^ f → pw m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pw]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have key := ih (b * b % m) (e / 2) he2
    have hpow : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, pow_mul, sq]
    by_cases h0 : e = 0
    · subst h0
      simp [pw]
    · by_cases h1 : e % 2 = 1
      · have hsplit : e = 2 * (e / 2) + 1 := by omega
        simp only [pw, h0, h1, if_false, if_true, key, hpow]
        conv_rhs => rw [hsplit, pow_succ]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hsplit : e = 2 * (e / 2) := by omega
        simp only [pw, h0, h1, if_false, key, hpow]
        rw [← hsplit]

/-- A Lucas certificate: `p - 1` is the product of the list `L`, `a` has order dividing `p - 1`,
and `a ^ ((p - 1) / q) ≠ 1` for every `q` in `L`. All computations are modulo `p`. -/
def cert (p a : ℕ) (L : List ℕ) : Bool :=
  decide (1 < p ∧ p < 2 ^ 150) && (p - 1 == L.prod) && (pw p 150 a (p - 1) == 1) &&
    L.all (fun q => pw p 150 a ((p - 1) / q) != 1)

theorem prime_of_cert (p a : ℕ) (L : List ℕ) (hc : cert p a L = true)
    (hL : ∀ q ∈ L, q.Prime) : p.Prime := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨hp, hbound⟩, hprod⟩, hfull⟩, hall⟩ := hc
  have hfuel : ∀ e, e ≤ p - 1 → pw p 150 a e = a ^ e % p := fun e he =>
    pw_spec p 150 a e (by omega)
  have hcast : ∀ e, (a : ZMod p) ^ e = ((a ^ e % p : ℕ) : ZMod p) := by
    intro e
    rw [ZMod.natCast_mod, Nat.cast_pow]
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [hcast, ← hfuel _ le_rfl, hfull, Nat.cast_one]
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have h1 := hall q hx
    have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
    rw [hcast, ← hfuel _ hle] at h
    have hlt : pw p 150 a ((p - 1) / q) < p := by
      rw [hfuel _ hle]
      exact Nat.mod_lt _ (by omega)
    have h2 := (ZMod.natCast_eq_natCast_iff' (pw p 150 a ((p - 1) / q)) 1 p).mp (by rw [h, Nat.cast_one])
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at h2
    exact h1 h2



private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime19 : Nat.Prime 19 := by norm_num

private theorem prime23 : Nat.Prime 23 := by norm_num

private theorem prime29 : Nat.Prime 29 := by norm_num

private theorem prime41 : Nat.Prime 41 := by norm_num

private theorem prime43 : Nat.Prime 43 := by norm_num

private theorem prime47 : Nat.Prime 47 := by norm_num

private theorem prime53 : Nat.Prime 53 := by norm_num

private theorem prime59 : Nat.Prime 59 := by norm_num

private theorem prime67 : Nat.Prime 67 := by norm_num

private theorem prime71 : Nat.Prime 71 := by norm_num

private theorem prime83 : Nat.Prime 83 := by norm_num

private theorem prime97 : Nat.Prime 97 := by norm_num

private theorem prime113 : Nat.Prime 113 := by norm_num

private theorem prime139 : Nat.Prime 139 := by norm_num

private theorem prime331 : Nat.Prime 331 := by norm_num

private theorem prime353 : Nat.Prime 353 := by norm_num

private theorem prime379 : Nat.Prime 379 := by norm_num

private theorem prime419 : Nat.Prime 419 := by norm_num

private theorem prime479 : Nat.Prime 479 := by norm_num

private theorem prime491 : Nat.Prime 491 := by norm_num

private theorem prime499 : Nat.Prime 499 := by norm_num

private theorem prime593 : Nat.Prime 593 := by norm_num

private theorem prime661 : Nat.Prime 661 := by norm_num

private theorem prime811 : Nat.Prime 811 := by norm_num

private theorem prime883 : Nat.Prime 883 := by norm_num

private theorem prime967 : Nat.Prime 967 := by norm_num

private theorem prime997 : Nat.Prime 997 := by norm_num

private theorem prime1021 : Nat.Prime 1021 := by norm_num

private theorem prime1049 : Nat.Prime 1049 := by norm_num

private theorem prime1229 : Nat.Prime 1229 := by norm_num

private theorem prime1993 : Nat.Prime 1993 := by norm_num

private theorem prime2477 : Nat.Prime 2477 := by norm_num

private theorem prime3529 : Nat.Prime 3529 := by norm_num

private theorem prime3541 : Nat.Prime 3541 := by norm_num

private theorem prime4519 : Nat.Prime 4519 := by norm_num

private theorem prime7127 : Nat.Prime 7127 := by norm_num

private theorem prime14401 : Nat.Prime 14401 := by norm_num

private theorem prime15761 : Nat.Prime 15761 := by norm_num

private theorem prime16747 : Nat.Prime 16747 := by norm_num

private theorem prime20639 : Nat.Prime 20639 := by norm_num

private theorem prime31051 : Nat.Prime 31051 := by norm_num

private theorem prime35107 : Nat.Prime 35107 := by norm_num

private theorem prime43691 : Nat.Prime 43691 := by norm_num

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime2357 : Nat.Prime 2357 := by norm_num

private theorem prime89567 : Nat.Prime 89567 := by
  apply prime_of_cert 89567 5 [2, 19, 2357] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime19
  · exact prime2357

private theorem prime919 : Nat.Prime 919 := by norm_num

private theorem prime110281 : Nat.Prime 110281 := by
  apply prime_of_cert 110281 21 [2, 2, 2, 3, 5, 919] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime5
  · exact prime919

private theorem prime73 : Nat.Prime 73 := by norm_num

private theorem prime174763 : Nat.Prime 174763 := by
  apply prime_of_cert 174763 17 [2, 3, 3, 7, 19, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime7
  · exact prime19
  · exact prime73

private theorem prime389 : Nat.Prime 389 := by norm_num

private theorem prime193723 : Nat.Prime 193723 := by
  apply prime_of_cert 193723 2 [2, 3, 83, 389] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime83
  · exact prime389

private theorem prime2687 : Nat.Prime 2687 := by norm_num

private theorem prime537401 : Nat.Prime 537401 := by
  apply prime_of_cert 537401 3 [2, 2, 2, 5, 5, 2687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime5
  · exact prime5
  · exact prime2687

private theorem prime12791 : Nat.Prime 12791 := by norm_num

private theorem prime36070621 : Nat.Prime 36070621 := by
  apply prime_of_cert 36070621 2 [2, 2, 3, 5, 47, 12791] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime5
  · exact prime47
  · exact prime12791

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime31 : Nat.Prime 31 := by norm_num

private theorem prime190093 : Nat.Prime 190093 := by
  apply prime_of_cert 190093 2 [2, 2, 3, 7, 31, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime7
  · exact prime31
  · exact prime73

private theorem prime326199589 : Nat.Prime 326199589 := by
  apply prime_of_cert 326199589 2 [2, 2, 3, 11, 13, 190093] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime11
  · exact prime13
  · exact prime190093

private theorem prime61 : Nat.Prime 61 := by norm_num

private theorem prime1588861 : Nat.Prime 1588861 := by
  apply prime_of_cert 1588861 17 [2, 2, 3, 3, 5, 7, 13, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime5
  · exact prime7
  · exact prime13
  · exact prime97

private theorem prime581523127 : Nat.Prime 581523127 := by
  apply prime_of_cert 581523127 5 [2, 3, 61, 1588861] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime61
  · exact prime1588861

private theorem prime349 : Nat.Prime 349 := by norm_num

private theorem prime1591582393 : Nat.Prime 1591582393 := by
  apply prime_of_cert 1591582393 5 [2, 2, 2, 3, 3, 3, 43, 349, 491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime3
  · exact prime43
  · exact prime349
  · exact prime491

private theorem prime37 : Nat.Prime 37 := by norm_num

private theorem prime4679 : Nat.Prime 4679 := by norm_num

private theorem prime167 : Nat.Prime 167 := by norm_num

private theorem prime130261 : Nat.Prime 130261 := by
  apply prime_of_cert 130261 7 [2, 2, 3, 5, 13, 167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime5
  · exact prime13
  · exact prime167

private theorem prime45102350207 : Nat.Prime 45102350207 := by
  apply prime_of_cert 45102350207 5 [2, 37, 4679, 130261] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime37
  · exact prime4679
  · exact prime130261

private theorem prime239 : Nat.Prime 239 := by norm_num

private theorem prime7577 : Nat.Prime 7577 := by norm_num

private theorem prime507052841 : Nat.Prime 507052841 := by
  apply prime_of_cert 507052841 3 [2, 2, 2, 5, 7, 239, 7577] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime5
  · exact prime7
  · exact prime239
  · exact prime7577

private theorem prime1804094008279 : Nat.Prime 1804094008279 := by
  apply prime_of_cert 1804094008279 15 [2, 3, 593, 507052841] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime593
  · exact prime507052841

private theorem prime101 : Nat.Prime 101 := by norm_num

private theorem prime797 : Nat.Prime 797 := by norm_num

private theorem prime4668827 : Nat.Prime 4668827 := by
  apply prime_of_cert 4668827 2 [2, 29, 101, 797] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime29
  · exact prime101
  · exact prime797

private theorem prime3192581253217 : Nat.Prime 3192581253217 := by
  apply prime_of_cert 3192581253217 5 [2, 2, 2, 2, 2, 3, 17, 419, 4668827] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime17
  · exact prime419
  · exact prime4668827

private theorem prime857 : Nat.Prime 857 := by norm_num

private theorem prime191969 : Nat.Prime 191969 := by
  apply prime_of_cert 191969 3 [2, 2, 2, 2, 2, 7, 857] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime7
  · exact prime857

private theorem prime179 : Nat.Prime 179 := by norm_num

private theorem prime643 : Nat.Prime 643 := by norm_num

private theorem prime817897 : Nat.Prime 817897 := by
  apply prime_of_cert 817897 13 [2, 2, 2, 3, 53, 643] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime53
  · exact prime643

private theorem prime292807127 : Nat.Prime 292807127 := by
  apply prime_of_cert 292807127 5 [2, 179, 817897] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime179
  · exact prime817897

private theorem prime1236617609987387 : Nat.Prime 1236617609987387 := by
  apply prime_of_cert 1236617609987387 2 [2, 11, 191969, 292807127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime11
  · exact prime191969
  · exact prime292807127

private theorem prime307 : Nat.Prime 307 := by norm_num

private theorem prime51577 : Nat.Prime 51577 := by
  apply prime_of_cert 51577 10 [2, 2, 2, 3, 7, 307] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime7
  · exact prime307

private theorem prime4951393 : Nat.Prime 4951393 := by
  apply prime_of_cert 4951393 5 [2, 2, 2, 2, 2, 3, 51577] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime51577

private theorem prime29708359 : Nat.Prime 29708359 := by
  apply prime_of_cert 29708359 3 [2, 3, 4951393] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime4951393

private theorem prime127 : Nat.Prime 127 := by norm_num

private theorem prime354839 : Nat.Prime 354839 := by
  apply prime_of_cert 354839 7 [2, 11, 127, 127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime11
  · exact prime127
  · exact prime127

private theorem prime709679 : Nat.Prime 709679 := by
  apply prime_of_cert 709679 11 [2, 354839] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime2
  · exact prime354839

private theorem prime1419359 : Nat.Prime 1419359 := by
  apply prime_of_cert 1419359 7 [2, 709679] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime2
  · exact prime709679

private theorem prime658582577 : Nat.Prime 658582577 := by
  apply prime_of_cert 658582577 3 [2, 2, 2, 2, 29, 1419359] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime29
  · exact prime1419359

private theorem prime391308152573222861 : Nat.Prime 391308152573222861 := by
  apply prime_of_cert 391308152573222861 2 [2, 2, 5, 29708359, 658582577] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime5
  · exact prime29708359
  · exact prime658582577

private theorem prime443 : Nat.Prime 443 := by norm_num

private theorem prime21401 : Nat.Prime 21401 := by norm_num

private theorem prime347 : Nat.Prime 347 := by norm_num

private theorem prime22853 : Nat.Prime 22853 := by norm_num

private theorem prime109 : Nat.Prime 109 := by norm_num

private theorem prime3989 : Nat.Prime 3989 := by norm_num

private theorem prime7826419 : Nat.Prime 7826419 := by
  apply prime_of_cert 7826419 2 [2, 3, 3, 109, 3989] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime109
  · exact prime3989

private theorem prime4273 : Nat.Prime 4273 := by norm_num

private theorem prime28351 : Nat.Prime 28351 := by norm_num

private theorem prime283511 : Nat.Prime 283511 := by
  apply prime_of_cert 283511 13 [2, 5, 28351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime5
  · exact prime28351

private theorem prime2422885007 : Nat.Prime 2422885007 := by
  apply prime_of_cert 2422885007 5 [2, 4273, 283511] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime4273
  · exact prime283511

private theorem prime21052158321379946080684421 : Nat.Prime 21052158321379946080684421 := by
  apply prime_of_cert 21052158321379946080684421 3 [2, 2, 5, 7, 347, 22853, 7826419, 2422885007] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime5
  · exact prime7
  · exact prime347
  · exact prime22853
  · exact prime7826419
  · exact prime2422885007

private theorem prime42104316642759892161368843 : Nat.Prime 42104316642759892161368843 := by
  apply prime_of_cert 42104316642759892161368843 2 [2, 21052158321379946080684421] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime2
  · exact prime21052158321379946080684421

private theorem prime4790111938187580867605236701672589 : Nat.Prime 4790111938187580867605236701672589 := by
  apply prime_of_cert 4790111938187580867605236701672589 2 [2, 2, 3, 443, 21401, 42104316642759892161368843] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime443
  · exact prime21401
  · exact prime42104316642759892161368843

private theorem prime1013 : Nat.Prime 1013 := by norm_num

private theorem prime81041 : Nat.Prime 81041 := by
  apply prime_of_cert 81041 6 [2, 2, 2, 2, 5, 1013] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime5
  · exact prime1013

private theorem prime173 : Nat.Prime 173 := by norm_num

private theorem prime159161 : Nat.Prime 159161 := by
  apply prime_of_cert 159161 3 [2, 2, 2, 5, 23, 173] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime5
  · exact prime23
  · exact prime173

private theorem prime4774831 : Nat.Prime 4774831 := by
  apply prime_of_cert 4774831 6 [2, 3, 5, 159161] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime5
  · exact prime159161

private theorem prime105046283 : Nat.Prime 105046283 := by
  apply prime_of_cert 105046283 2 [2, 11, 4774831] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime11
  · exact prime4774831

private theorem prime32203 : Nat.Prime 32203 := by norm_num

private theorem prime128813 : Nat.Prime 128813 := by
  apply prime_of_cert 128813 2 [2, 2, 32203] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime32203

private theorem prime2521 : Nat.Prime 2521 := by norm_num

private theorem prime3206713 : Nat.Prime 3206713 := by
  apply prime_of_cert 3206713 5 [2, 2, 2, 3, 53, 2521] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime53
  · exact prime2521

private theorem prime7435193790043 : Nat.Prime 7435193790043 := by
  apply prime_of_cert 7435193790043 2 [2, 3, 3, 128813, 3206713] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime128813
  · exact prime3206713

private theorem prime253184879086547364222623717 : Nat.Prime 253184879086547364222623717 := by
  apply prime_of_cert 253184879086547364222623717 2 [2, 2, 81041, 105046283, 7435193790043] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime81041
  · exact prime105046283
  · exact prime7435193790043

private theorem prime54687933882694230672086722873 : Nat.Prime 54687933882694230672086722873 := by
  apply prime_of_cert 54687933882694230672086722873 7 [2, 2, 2, 3, 3, 3, 253184879086547364222623717] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime3
  · exact prime253184879086547364222623717

private theorem prime12630943961282590292947837861639573 : Nat.Prime 12630943961282590292947837861639573 := by
  apply prime_of_cert 12630943961282590292947837861639573 2 [2, 2, 3, 19, 1013, 54687933882694230672086722873] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime19
  · exact prime1013
  · exact prime54687933882694230672086722873

private theorem prime1669 : Nat.Prime 1669 := by norm_num

private theorem prime170239 : Nat.Prime 170239 := by
  apply prime_of_cert 170239 3 [2, 3, 17, 1669] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime17
  · exact prime1669

private theorem prime9337 : Nat.Prime 9337 := by norm_num

private theorem prime3016549 : Nat.Prime 3016549 := by
  apply prime_of_cert 3016549 2 [2, 2, 3, 3, 3, 17, 31, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime3
  · exact prime17
  · exact prime31
  · exact prime53

private theorem prime1237 : Nat.Prime 1237 := by norm_num

private theorem prime27191 : Nat.Prime 27191 := by norm_num

private theorem prime28724518019 : Nat.Prime 28724518019 := by
  apply prime_of_cert 28724518019 2 [2, 7, 61, 1237, 27191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime7
  · exact prime61
  · exact prime1237
  · exact prime27191

private theorem prime16289996227870929029 : Nat.Prime 16289996227870929029 := by
  apply prime_of_cert 16289996227870929029 2 [2, 2, 47, 3016549, 28724518019] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime47
  · exact prime3016549
  · exact prime28724518019

private theorem prime3041993895592617286875461 : Nat.Prime 3041993895592617286875461 := by
  apply prime_of_cert 3041993895592617286875461 7 [2, 2, 5, 9337, 16289996227870929029] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime5
  · exact prime9337
  · exact prime16289996227870929029

private theorem prime3285341896335125747361684343255577 : Nat.Prime 3285341896335125747361684343255577 := by
  apply prime_of_cert 3285341896335125747361684343255577 3 [2, 2, 2, 13, 61, 170239, 3041993895592617286875461] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime13
  · exact prime61
  · exact prime170239
  · exact prime3041993895592617286875461

private theorem prime19712051378010754484170106059533463 : Nat.Prime 19712051378010754484170106059533463 := by
  apply prime_of_cert 19712051378010754484170106059533463 3 [2, 3, 3285341896335125747361684343255577] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime3285341896335125747361684343255577

private theorem prime78848205512043017936680424238133853 : Nat.Prime 78848205512043017936680424238133853 := by
  apply prime_of_cert 78848205512043017936680424238133853 2 [2, 2, 19712051378010754484170106059533463] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime19712051378010754484170106059533463

private theorem prime20369 : Nat.Prime 20369 := by norm_num

private theorem prime2311 : Nat.Prime 2311 := by norm_num

private theorem prime180259 : Nat.Prime 180259 := by
  apply prime_of_cert 180259 2 [2, 3, 13, 2311] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime13
  · exact prime2311

private theorem prime17863 : Nat.Prime 17863 := by norm_num

private theorem prime1679123 : Nat.Prime 1679123 := by
  apply prime_of_cert 1679123 2 [2, 47, 17863] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime47
  · exact prime17863

private theorem prime2389 : Nat.Prime 2389 := by norm_num

private theorem prime76001 : Nat.Prime 76001 := by
  apply prime_of_cert 76001 3 [2, 2, 2, 2, 2, 5, 5, 5, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime5
  · exact prime5
  · exact prime5
  · exact prime19

private theorem prime587 : Nat.Prime 587 := by norm_num

private theorem prime1923013 : Nat.Prime 1923013 := by
  apply prime_of_cert 1923013 5 [2, 2, 3, 3, 7, 13, 587] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime7
  · exact prime13
  · exact prime587

private theorem prime4143765919434556477 : Nat.Prime 4143765919434556477 := by
  apply prime_of_cert 4143765919434556477 2 [2, 2, 3, 23, 43, 2389, 76001, 1923013] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime3
  · exact prime23
  · exact prime43
  · exact prime2389
  · exact prime76001
  · exact prime1923013

private theorem prime153283582022002587763367574453522847 : Nat.Prime 153283582022002587763367574453522847 := by
  apply prime_of_cert 153283582022002587763367574453522847 3 [2, 3, 20369, 180259, 1679123, 4143765919434556477] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime20369
  · exact prime180259
  · exact prime1679123
  · exact prime4143765919434556477

private theorem prime457 : Nat.Prime 457 := by norm_num

private theorem prime25537 : Nat.Prime 25537 := by norm_num

private theorem prime131 : Nat.Prime 131 := by norm_num

private theorem prime43783 : Nat.Prime 43783 := by norm_num

private theorem prime5516659 : Nat.Prime 5516659 := by
  apply prime_of_cert 5516659 2 [2, 3, 3, 7, 43783] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime7
  · exact prime43783

private theorem prime1531 : Nat.Prime 1531 := by norm_num

private theorem prime119419 : Nat.Prime 119419 := by
  apply prime_of_cert 119419 2 [2, 3, 13, 1531] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime13
  · exact prime1531

private theorem prime8359331 : Nat.Prime 8359331 := by
  apply prime_of_cert 8359331 2 [2, 5, 7, 119419] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime5
  · exact prime7
  · exact prime119419

private theorem prime103 : Nat.Prime 103 := by norm_num

private theorem prime20297 : Nat.Prime 20297 := by norm_num

private theorem prime4181183 : Nat.Prime 4181183 := by
  apply prime_of_cert 4181183 5 [2, 103, 20297] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime103
  · exact prime20297

private theorem prime154770669929 : Nat.Prime 154770669929 := by
  apply prime_of_cert 154770669929 3 [2, 2, 2, 7, 661, 4181183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime7
  · exact prime661
  · exact prime4181183

private theorem prime1238165359433 : Nat.Prime 1238165359433 := by
  apply prime_of_cert 1238165359433 3 [2, 2, 2, 154770669929] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime2
  · exact prime2
  · exact prime154770669929

private theorem prime44879587590105146341849459603 : Nat.Prime 44879587590105146341849459603 := by
  apply prime_of_cert 44879587590105146341849459603 3 [2, 3, 131, 5516659, 8359331, 1238165359433] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime131
  · exact prime5516659
  · exact prime8359331
  · exact prime1238165359433

private theorem prime9427736572701325394656266179927777287 : Nat.Prime 9427736572701325394656266179927777287 := by
  apply prime_of_cert 9427736572701325394656266179927777287 3 [2, 3, 3, 457, 25537, 44879587590105146341849459603] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime3
  · exact prime457
  · exact prime25537
  · exact prime44879587590105146341849459603

private theorem prime94277365727013253946562661799277772871 : Nat.Prime 94277365727013253946562661799277772871 := by
  apply prime_of_cert 94277365727013253946562661799277772871 13 [2, 5, 9427736572701325394656266179927777287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime2
  · exact prime5
  · exact prime9427736572701325394656266179927777287

private def weight (r p : ℕ) : ℕ :=
  if r^5 ∣ p+1 then 5 else if r^4 ∣ p+1 then 4 else if r^3 ∣ p+1 then 3
  else if r^2 ∣ p+1 then 2 else if r^1 ∣ p+1 then 1 else 0

private theorem weight_le {r : ℕ} (hr : r.Prime) (p : ℕ) :
    weight r p ≤ (p+1).factorization r := by
  unfold weight
  repeat' split
  all_goals first | exact (hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by assumption) | exact Nat.zero_le _

private structure Ctx (M : ℕ) (P : Finset ℕ) : Prop where
  seed : ∀ {q : ℕ}, q.Prime → 3 < q → q ∣ M → q ∈ P
  edge : ∀ {p q : ℕ}, p ∈ P → q.Prime → 3 < q → q ∣ p+1 → q ∈ P
  cap : ∀ {r : ℕ}, r.Prime → 3 ≤ r → ∀ F : Finset ℕ, F ⊆ P →
    (∑ p ∈ F, weight r p) ≤ if r = 3 then 4 else 1
  h5 : 5 ∈ P
  h7 : 7 ∈ P
  h11 : 11 ∈ P
  h13 : 13 ∈ P
  no17 : 17 ∉ P
  no23 : 23 ∉ P
  no137 : 137 ∉ P
  no547 : 547 ∉ P


private theorem row129_1 {P : Finset ℕ} (c : Ctx 680564733841876926926749214863536422913 P) : False := by
  have h1591582393 : 1591582393 ∈ P := c.seed prime1591582393 (by decide) (by decide)
  have h419 : 419 ∈ P := c.edge h1591582393 prime419 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {13, 419} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact c.h13
    · exact h419)
  exact (by decide : ¬ ((∑ p ∈ ({13, 419} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row131_1 {P : Finset ℕ} (c : Ctx 2722258935367507707706996859454145691649 P) : False := by
  have h1049 : 1049 ∈ P := c.seed prime1049 (by decide) (by decide)
  have h := c.cap prime5 (by decide) {1049} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    · exact h1049)
  exact (by decide : ¬ ((∑ p ∈ ({1049} : Finset ℕ), weight 5 p) ≤ if 5 = 3 then 4 else 1)) h

private theorem row131_7 {P : Finset ℕ} (c : Ctx 2722258935367507707706996859454145691655 P) : False := by
  have h83 : 83 ∈ P := c.seed prime83 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {83, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h83
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({83, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row132_5 {P : Finset ℕ} (c : Ctx 5444517870735015415413993718908291383301 P) : False := by
  have h14401 : 14401 ∈ P := c.seed prime14401 (by decide) (by decide)
  have h379 : 379 ∈ P := c.edge h14401 prime379 (by decide) (by decide)
  have h := c.cap prime19 (by decide) {14401, 379} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h14401
    · exact h379)
  exact (by decide : ¬ ((∑ p ∈ ({14401, 379} : Finset ℕ), weight 19 p) ≤ if 19 = 3 then 4 else 1)) h

private theorem row133_1 {P : Finset ℕ} (c : Ctx 10889035741470030830827987437816582766593 P) : False := by
  have h43 : 43 ∈ P := c.seed prime43 (by decide) (by decide)
  have h174763 : 174763 ∈ P := c.seed prime174763 (by decide) (by decide)
  have h43691 : 43691 ∈ P := c.edge h174763 prime43691 (by decide) (by decide)
  have h := c.cap prime11 (by decide) {43, 43691} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h43
    · exact h43691)
  exact (by decide : ¬ ((∑ p ∈ ({43, 43691} : Finset ℕ), weight 11 p) ≤ if 11 = 3 then 4 else 1)) h

private theorem row133_7 {P : Finset ℕ} (c : Ctx 10889035741470030830827987437816582766599 P) : False := by
  have h2477 : 2477 ∈ P := c.seed prime2477 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {2477, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h2477
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({2477, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row133_19 {P : Finset ℕ} (c : Ctx 10889035741470030830827987437816582766611 P) : False := by
  have h17 : 17 ∈ P := c.seed prime17 (by decide) (by decide)
  exact c.no17 h17

private theorem row133_25 {P : Finset ℕ} (c : Ctx 10889035741470030830827987437816582766617 P) : False := by
  have h110281 : 110281 ∈ P := c.seed prime110281 (by decide) (by decide)
  have h67 : 67 ∈ P := c.edge h110281 prime67 (by decide) (by decide)
  have h17 : 17 ∈ P := c.edge h67 prime17 (by decide) (by decide)
  exact c.no17 h17

private theorem row133_31 {P : Finset ℕ} (c : Ctx 10889035741470030830827987437816582766623 P) : False := by
  have h593 : 593 ∈ P := c.seed prime593 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {593, 5, 11} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h593
    · exact c.h5
    · exact c.h11)
  exact (by decide : ¬ ((∑ p ∈ ({593, 5, 11} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row134_11 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533195 P) : False := by
  have h36070621 : 36070621 ∈ P := c.seed prime36070621 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {36070621, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h36070621
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({36070621, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row134_17 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533201 P) : False := by
  have h94277365727013253946562661799277772871 : 94277365727013253946562661799277772871 ∈ P := c.seed prime94277365727013253946562661799277772871 (by decide) (by decide)
  have h12630943961282590292947837861639573 : 12630943961282590292947837861639573 ∈ P := c.edge h94277365727013253946562661799277772871 prime12630943961282590292947837861639573 (by decide) (by decide)
  have h491 : 491 ∈ P := c.edge h12630943961282590292947837861639573 prime491 (by decide) (by decide)
  have h41 : 41 ∈ P := c.edge h491 prime41 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {11, 94277365727013253946562661799277772871, 5, 491, 41} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact c.h11
    · exact h94277365727013253946562661799277772871
    · exact c.h5
    · exact h491
    · exact h41)
  exact (by decide : ¬ ((∑ p ∈ ({11, 94277365727013253946562661799277772871, 5, 491, 41} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row134_23 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533207 P) : False := by
  have h883 : 883 ∈ P := c.seed prime883 (by decide) (by decide)
  have h17 : 17 ∈ P := c.edge h883 prime17 (by decide) (by decide)
  exact c.no17 h17

private theorem row134_29 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533213 P) : False := by
  have h581523127 : 581523127 ∈ P := c.seed prime581523127 (by decide) (by decide)
  have h31051 : 31051 ∈ P := c.edge h581523127 prime31051 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {13, 31051} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact c.h13
    · exact h31051)
  exact (by decide : ¬ ((∑ p ∈ ({13, 31051} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row134_35 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533219 P) : False := by
  have h153283582022002587763367574453522847 : 153283582022002587763367574453522847 ∈ P := c.seed prime153283582022002587763367574453522847 (by decide) (by decide)
  have h4790111938187580867605236701672589 : 4790111938187580867605236701672589 ∈ P := c.edge h153283582022002587763367574453522847 prime4790111938187580867605236701672589 (by decide) (by decide)
  have h479 : 479 ∈ P := c.edge h4790111938187580867605236701672589 prime479 (by decide) (by decide)
  have h := c.cap prime5 (by decide) {4790111938187580867605236701672589, 479} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h4790111938187580867605236701672589
    · exact h479)
  exact (by decide : ¬ ((∑ p ∈ ({4790111938187580867605236701672589, 479} : Finset ℕ), weight 5 p) ≤ if 5 = 3 then 4 else 1)) h

private theorem row134_41 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533225 P) : False := by
  have h7127 : 7127 ∈ P := c.seed prime7127 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {5, 7127} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact c.h5
    · exact h7127)
  exact (by decide : ¬ ((∑ p ∈ ({5, 7127} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row134_47 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533231 P) : False := by
  have h379 : 379 ∈ P := c.seed prime379 (by decide) (by decide)
  have h19 : 19 ∈ P := c.edge h379 prime19 (by decide) (by decide)
  have h := c.cap prime5 (by decide) {379, 19} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h379
    · exact h19)
  exact (by decide : ¬ ((∑ p ∈ ({379, 19} : Finset ℕ), weight 5 p) ≤ if 5 = 3 then 4 else 1)) h

private theorem row134_53 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533237 P) : False := by
  have h29 : 29 ∈ P := c.seed prime29 (by decide) (by decide)
  have h193723 : 193723 ∈ P := c.seed prime193723 (by decide) (by decide)
  have h19 : 19 ∈ P := c.edge h193723 prime19 (by decide) (by decide)
  have h := c.cap prime5 (by decide) {29, 19} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h29
    · exact h19)
  exact (by decide : ¬ ((∑ p ∈ ({29, 19} : Finset ℕ), weight 5 p) ≤ if 5 = 3 then 4 else 1)) h

private theorem row134_59 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533243 P) : False := by
  have h3192581253217 : 3192581253217 ∈ P := c.seed prime3192581253217 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {3192581253217, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h3192581253217
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({3192581253217, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_1 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066369 P) : False := by
  have h811 : 811 ∈ P := c.seed prime811 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {811, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h811
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({811, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_13 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066381 P) : False := by
  have h1021 : 1021 ∈ P := c.seed prime1021 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {1021, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1021
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({1021, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_19 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066387 P) : False := by
  have h29 : 29 ∈ P := c.seed prime29 (by decide) (by decide)
  have h326199589 : 326199589 ∈ P := c.seed prime326199589 (by decide) (by decide)
  have h := c.cap prime5 (by decide) {29, 326199589} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h29
    · exact h326199589)
  exact (by decide : ¬ ((∑ p ∈ ({29, 326199589} : Finset ℕ), weight 5 p) ≤ if 5 = 3 then 4 else 1)) h

private theorem row135_25 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066393 P) : False := by
  have h17 : 17 ∈ P := c.seed prime17 (by decide) (by decide)
  exact c.no17 h17

private theorem row135_31 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066399 P) : False := by
  have h35107 : 35107 ∈ P := c.seed prime35107 (by decide) (by decide)
  have h67 : 67 ∈ P := c.edge h35107 prime67 (by decide) (by decide)
  have h17 : 17 ∈ P := c.edge h67 prime17 (by decide) (by decide)
  exact c.no17 h17

private theorem row135_37 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066405 P) : False := by
  have h1804094008279 : 1804094008279 ∈ P := c.seed prime1804094008279 (by decide) (by decide)
  have h45102350207 : 45102350207 ∈ P := c.edge h1804094008279 prime45102350207 (by decide) (by decide)
  have h17 : 17 ∈ P := c.edge h45102350207 prime17 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {5, 11, 45102350207, 17} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact c.h5
    · exact c.h11
    · exact h45102350207
    · exact h17)
  exact (by decide : ¬ ((∑ p ∈ ({5, 11, 45102350207, 17} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row135_43 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066411 P) : False := by
  have h1993 : 1993 ∈ P := c.seed prime1993 (by decide) (by decide)
  have h997 : 997 ∈ P := c.edge h1993 prime997 (by decide) (by decide)
  have h499 : 499 ∈ P := c.edge h997 prime499 (by decide) (by decide)
  have h := c.cap prime5 (by decide) {499} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    · exact h499)
  exact (by decide : ¬ ((∑ p ∈ ({499} : Finset ℕ), weight 5 p) ≤ if 5 = 3 then 4 else 1)) h

private theorem row135_49 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066417 P) : False := by
  have h3529 : 3529 ∈ P := c.seed prime3529 (by decide) (by decide)
  have h353 : 353 ∈ P := c.edge h3529 prime353 (by decide) (by decide)
  have h59 : 59 ∈ P := c.edge h353 prime59 (by decide) (by decide)
  have h := c.cap prime5 (by decide) {3529, 59} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h3529
    · exact h59)
  exact (by decide : ¬ ((∑ p ∈ ({3529, 59} : Finset ℕ), weight 5 p) ≤ if 5 = 3 then 4 else 1)) h

private theorem row135_55 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066423 P) : False := by
  have h3541 : 3541 ∈ P := c.seed prime3541 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {3541, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h3541
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({3541, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_61 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066429 P) : False := by
  have h23 : 23 ∈ P := c.seed prime23 (by decide) (by decide)
  exact c.no23 h23

private theorem row135_67 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066435 P) : False := by
  have h967 : 967 ∈ P := c.seed prime967 (by decide) (by decide)
  have h := c.cap prime11 (by decide) {967} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    · exact h967)
  exact (by decide : ¬ ((∑ p ∈ ({967} : Finset ℕ), weight 11 p) ≤ if 11 = 3 then 4 else 1)) h

private theorem row135_73 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066441 P) : False := by
  have h41 : 41 ∈ P := c.seed prime41 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {41, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h41
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({41, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_79 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066447 P) : False := by
  have h97 : 97 ∈ P := c.seed prime97 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {97} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    · exact h97)
  exact (by decide : ¬ ((∑ p ∈ ({97} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_85 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066453 P) : False := by
  have h53 : 53 ∈ P := c.seed prime53 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {53, 5, 11} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h53
    · exact c.h5
    · exact c.h11)
  exact (by decide : ¬ ((∑ p ∈ ({53, 5, 11} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row135_91 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066459 P) : False := by
  have h16747 : 16747 ∈ P := c.seed prime16747 (by decide) (by decide)
  have h53 : 53 ∈ P := c.edge h16747 prime53 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {5, 11, 53} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact c.h5
    · exact c.h11
    · exact h53)
  exact (by decide : ¬ ((∑ p ∈ ({5, 11, 53} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row135_97 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066465 P) : False := by
  have h78848205512043017936680424238133853 : 78848205512043017936680424238133853 ∈ P := c.seed prime78848205512043017936680424238133853 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {5, 78848205512043017936680424238133853, 11} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact c.h5
    · exact h78848205512043017936680424238133853
    · exact c.h11)
  exact (by decide : ¬ ((∑ p ∈ ({5, 78848205512043017936680424238133853, 11} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row135_103 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066471 P) : False := by
  have h1229 : 1229 ∈ P := c.seed prime1229 (by decide) (by decide)
  have h41 : 41 ∈ P := c.edge h1229 prime41 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {13, 41} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact c.h13
    · exact h41)
  exact (by decide : ¬ ((∑ p ∈ ({13, 41} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_109 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066477 P) : False := by
  have h4519 : 4519 ∈ P := c.seed prime4519 (by decide) (by decide)
  have h113 : 113 ∈ P := c.edge h4519 prime113 (by decide) (by decide)
  have h19 : 19 ∈ P := c.edge h113 prime19 (by decide) (by decide)
  have h := c.cap prime5 (by decide) {4519, 19} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h4519
    · exact h19)
  exact (by decide : ¬ ((∑ p ∈ ({4519, 19} : Finset ℕ), weight 5 p) ≤ if 5 = 3 then 4 else 1)) h

private theorem row135_115 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066483 P) : False := by
  have h537401 : 537401 ∈ P := c.seed prime537401 (by decide) (by decide)
  have h89567 : 89567 ∈ P := c.edge h537401 prime89567 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {537401, 5, 11, 89567} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h537401
    · exact c.h5
    · exact c.h11
    · exact h89567)
  exact (by decide : ¬ ((∑ p ∈ ({537401, 5, 11, 89567} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row135_121 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066489 P) : False := by
  have h15761 : 15761 ∈ P := c.seed prime15761 (by decide) (by decide)
  have h71 : 71 ∈ P := c.edge h15761 prime71 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {15761, 5, 11, 71} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h15761
    · exact c.h5
    · exact c.h11
    · exact h71)
  exact (by decide : ¬ ((∑ p ∈ ({15761, 5, 11, 71} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row132_11 {P : Finset ℕ} (c : Ctx 5444517870735015415413993718908291383307 P) : False := by
  have h47 : 47 ∈ P := c.seed prime47 (by decide) (by decide)
  have h20639 : 20639 ∈ P := c.seed prime20639 (by decide) (by decide)
  have h1236617609987387 : 1236617609987387 ∈ P := c.seed prime1236617609987387 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {47, 20639, 1236617609987387, 5, 11} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h47
    · exact h20639
    · exact h1236617609987387
    · exact c.h5
    · exact c.h11)
  exact (by decide : ¬ ((∑ p ∈ ({47, 20639, 1236617609987387, 5, 11} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem row133_13 {P : Finset ℕ} (c : Ctx 10889035741470030830827987437816582766605 P) : False := by
  have h139 : 139 ∈ P := c.seed prime139 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {139, 13} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h139
    · exact c.h13)
  exact (by decide : ¬ ((∑ p ∈ ({139, 13} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_7 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066375 P) : False := by
  have h661 : 661 ∈ P := c.seed prime661 (by decide) (by decide)
  have h331 : 331 ∈ P := c.edge h661 prime331 (by decide) (by decide)
  have h83 : 83 ∈ P := c.edge h331 prime83 (by decide) (by decide)
  have h := c.cap prime7 (by decide) {13, 83} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact c.h13
    · exact h83)
  exact (by decide : ¬ ((∑ p ∈ ({13, 83} : Finset ℕ), weight 7 p) ≤ if 7 = 3 then 4 else 1)) h

private theorem row135_127 {P : Finset ℕ} (c : Ctx 43556142965880123323311949751266331066495 P) : False := by
  have h17 : 17 ∈ P := c.seed prime17 (by decide) (by decide)
  exact c.no17 h17

private theorem row134_5 {P : Finset ℕ} (c : Ctx 21778071482940061661655974875633165533189 P) : False := by
  have h391308152573222861 : 391308152573222861 ∈ P := c.seed prime391308152573222861 (by decide) (by decide)
  have h17 : 17 ∈ P := c.edge h391308152573222861 prime17 (by decide) (by decide)
  have h := c.cap prime3 (by decide) {391308152573222861, 5, 11, 17} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h391308152573222861
    · exact c.h5
    · exact c.h11
    · exact h17)
  exact (by decide : ¬ ((∑ p ∈ ({391308152573222861, 5, 11, 17} : Finset ℕ), weight 3 p) ≤ if 3 = 3 then 4 else 1)) h

private theorem window {M t : ℕ} {P : Finset ℕ} (ctx : Ctx M P)
    (h3 : 3 ∣ M) (h2 : ¬ 2 ∣ M) (lt : 2^t < M) (hi : t ≤ 135)
    (bad : 2^128*(M-2^t) ≤ 2^t) : False := by
  have low : 128 ≤ t := by
    by_contra! h
    have bound : 2^t ≤ (2:ℕ)^127 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := Nat.mul_le_mul_left (2^128) (show 1 ≤ M-2^t by omega)
    change 340282366920938463463374607431768211456 * (M-2^t) ≤ 2^t at bad
    change 340282366920938463463374607431768211456 * 1 ≤ 340282366920938463463374607431768211456 * (M-2^t) at hle
    change 2^t ≤ 170141183460469231731687303715884105728 at bound
    omega
  obtain ⟨v,hv⟩ := h3
  have oddv : v%2 = 1 := by
    by_contra! hn
    exact h2 ⟨3*(v/2), by omega⟩
  obtain ⟨k,hk⟩ : ∃ k, M = 6*k+3 := ⟨v/2, by omega⟩
  clear oddv hv v h2
  have casesT : t = 128 ∨ t = 129 ∨ t = 130 ∨ t = 131 ∨ t = 132 ∨ t = 133 ∨ t = 134 ∨ t = 135 := by omega
  rcases casesT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · change 340282366920938463463374607431768211456 < M at lt
    change 340282366920938463463374607431768211456 * (M-340282366920938463463374607431768211456) ≤ 340282366920938463463374607431768211456 at bad
    omega

  · change 680564733841876926926749214863536422912 < M at lt
    change 340282366920938463463374607431768211456 * (M-680564733841876926926749214863536422912) ≤ 680564733841876926926749214863536422912 at bad
    have choices : k = 113427455640312821154458202477256070485 := by omega
    rcases choices with rfl
    · exact row129_1 (hk ▸ ctx)

  · change 1361129467683753853853498429727072845824 < M at lt
    change 340282366920938463463374607431768211456 * (M-1361129467683753853853498429727072845824) ≤ 1361129467683753853853498429727072845824 at bad
    omega

  · change 2722258935367507707706996859454145691648 < M at lt
    change 340282366920938463463374607431768211456 * (M-2722258935367507707706996859454145691648) ≤ 2722258935367507707706996859454145691648 at bad
    have choices : k = 453709822561251284617832809909024281941 ∨ k = 453709822561251284617832809909024281942 := by omega
    rcases choices with rfl | rfl
    · exact row131_1 (hk ▸ ctx)
    · exact row131_7 (hk ▸ ctx)

  · change 5444517870735015415413993718908291383296 < M at lt
    change 340282366920938463463374607431768211456 * (M-5444517870735015415413993718908291383296) ≤ 5444517870735015415413993718908291383296 at bad
    have choices : k = 907419645122502569235665619818048563883 ∨ k = 907419645122502569235665619818048563884 := by omega
    rcases choices with rfl | rfl
    · exact row132_5 (hk ▸ ctx)
    · exact row132_11 (hk ▸ ctx)

  · change 10889035741470030830827987437816582766592 < M at lt
    change 340282366920938463463374607431768211456 * (M-10889035741470030830827987437816582766592) ≤ 10889035741470030830827987437816582766592 at bad
    have choices : k = 1814839290245005138471331239636097127765 ∨ k = 1814839290245005138471331239636097127766 ∨ k = 1814839290245005138471331239636097127767 ∨ k = 1814839290245005138471331239636097127768 ∨ k = 1814839290245005138471331239636097127769 ∨ k = 1814839290245005138471331239636097127770 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row133_1 (hk ▸ ctx)
    · exact row133_7 (hk ▸ ctx)
    · exact row133_13 (hk ▸ ctx)
    · exact row133_19 (hk ▸ ctx)
    · exact row133_25 (hk ▸ ctx)
    · exact row133_31 (hk ▸ ctx)

  · change 21778071482940061661655974875633165533184 < M at lt
    change 340282366920938463463374607431768211456 * (M-21778071482940061661655974875633165533184) ≤ 21778071482940061661655974875633165533184 at bad
    have choices : k = 3629678580490010276942662479272194255531 ∨ k = 3629678580490010276942662479272194255532 ∨ k = 3629678580490010276942662479272194255533 ∨ k = 3629678580490010276942662479272194255534 ∨ k = 3629678580490010276942662479272194255535 ∨ k = 3629678580490010276942662479272194255536 ∨ k = 3629678580490010276942662479272194255537 ∨ k = 3629678580490010276942662479272194255538 ∨ k = 3629678580490010276942662479272194255539 ∨ k = 3629678580490010276942662479272194255540 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row134_5 (hk ▸ ctx)
    · exact row134_11 (hk ▸ ctx)
    · exact row134_17 (hk ▸ ctx)
    · exact row134_23 (hk ▸ ctx)
    · exact row134_29 (hk ▸ ctx)
    · exact row134_35 (hk ▸ ctx)
    · exact row134_41 (hk ▸ ctx)
    · exact row134_47 (hk ▸ ctx)
    · exact row134_53 (hk ▸ ctx)
    · exact row134_59 (hk ▸ ctx)

  · change 43556142965880123323311949751266331066368 < M at lt
    change 340282366920938463463374607431768211456 * (M-43556142965880123323311949751266331066368) ≤ 43556142965880123323311949751266331066368 at bad
    have choices : k = 7259357160980020553885324958544388511061 ∨ k = 7259357160980020553885324958544388511062 ∨ k = 7259357160980020553885324958544388511063 ∨ k = 7259357160980020553885324958544388511064 ∨ k = 7259357160980020553885324958544388511065 ∨ k = 7259357160980020553885324958544388511066 ∨ k = 7259357160980020553885324958544388511067 ∨ k = 7259357160980020553885324958544388511068 ∨ k = 7259357160980020553885324958544388511069 ∨ k = 7259357160980020553885324958544388511070 ∨ k = 7259357160980020553885324958544388511071 ∨ k = 7259357160980020553885324958544388511072 ∨ k = 7259357160980020553885324958544388511073 ∨ k = 7259357160980020553885324958544388511074 ∨ k = 7259357160980020553885324958544388511075 ∨ k = 7259357160980020553885324958544388511076 ∨ k = 7259357160980020553885324958544388511077 ∨ k = 7259357160980020553885324958544388511078 ∨ k = 7259357160980020553885324958544388511079 ∨ k = 7259357160980020553885324958544388511080 ∨ k = 7259357160980020553885324958544388511081 ∨ k = 7259357160980020553885324958544388511082 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row135_1 (hk ▸ ctx)
    · exact row135_7 (hk ▸ ctx)
    · exact row135_13 (hk ▸ ctx)
    · exact row135_19 (hk ▸ ctx)
    · exact row135_25 (hk ▸ ctx)
    · exact row135_31 (hk ▸ ctx)
    · exact row135_37 (hk ▸ ctx)
    · exact row135_43 (hk ▸ ctx)
    · exact row135_49 (hk ▸ ctx)
    · exact row135_55 (hk ▸ ctx)
    · exact row135_61 (hk ▸ ctx)
    · exact row135_67 (hk ▸ ctx)
    · exact row135_73 (hk ▸ ctx)
    · exact row135_79 (hk ▸ ctx)
    · exact row135_85 (hk ▸ ctx)
    · exact row135_91 (hk ▸ ctx)
    · exact row135_97 (hk ▸ ctx)
    · exact row135_103 (hk ▸ ctx)
    · exact row135_109 (hk ▸ ctx)
    · exact row135_115 (hk ▸ ctx)
    · exact row135_121 (hk ▸ ctx)
    · exact row135_127 (hk ▸ ctx)

end OMA.BinaryGap

open Finset OMA.BinaryGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro P hp budget ledger no23 no137 no547 h5 h7 h11 h13 no17 bound
  dsimp only
  intro less
  let A := ∑ p ∈ P, (p+1).factorization 2
  let B := ∑ p ∈ P, (p+1).factorization 3
  let F := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p+1)
  let M := 3^(5-B) * ∏ q ∈ F, q
  let t := A+7
  have cancel := cancel_SK_and_gap hp budget ledger
  dsimp only at cancel
  have gt := (cancel.1 less).1
  change 2^t < M at gt
  apply cancel.2 less
  change 2^t < 2^128*(M-2^t)
  by_contra! bad
  have source {q : ℕ} (hq : q.Prime) (hne : q ≠ 3) (hd : q ∣ M) : q ∈ P := by
    rcases hq.dvd_mul.mp hd with h | h
    · exact (hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h))).elim
    · obtain ⟨p,hpF,hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
      exact ((Nat.prime_dvd_prime_iff_eq hq (hp p (mem_filter.mp hpF).1).1).mp hqp) ▸ (mem_filter.mp hpF).1
  have hB : B ≤ 4 := budget
  have h3 : 3 ∣ M := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : 5-B ≠ 0)) _
  have h2 : ¬ 2 ∣ M := fun h => (by have := (hp 2 (source Nat.prime_two (by decide) h)).2; omega)
  apply window (P := P) (M := M) (t := t) ?_ h3 h2 gt (by change A+7 ≤ 135; have : A ≤ 128 := bound; omega) bad
  refine ⟨fun pr hq hd => source pr (by omega) hd, fun h pr hq hd => ledger_closed ledger h pr hq hd,
    ?_, h5, h7, h11, h13, no17, no23, no137, no547⟩
  intro r hr h3r T hT
  calc
    (∑ p ∈ T, weight r p) ≤ ∑ p ∈ T, (p+1).factorization r := sum_le_sum fun p _ => weight_le hr p
    _ ≤ ∑ p ∈ P, (p+1).factorization r := sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.zero_le _)
    _ ≤ if r = 3 then 4 else 1 := by
      by_cases h : r = 3
      · subst r
        simpa using budget
      · have cap := ledger r (by omega)
        split at cap <;> simp [h] <;> omega
