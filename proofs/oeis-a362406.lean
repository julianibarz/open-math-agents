import OMAStatements.S_oeis_a362406

namespace OMA.S_oeis_a362406_proof

open OMA.S_oeis_a362406

/-!
## Part 1: Auxiliary sequences, binary digit sum, and exact 2-adic valuations
-/

def TS : ℕ → ℚ × ℚ
  | 0 => (1, 1)
  | n + 1 =>
    let s := ∑ i : Fin (n + 1), (TS i.1).2 * (TS (n - i.1)).2
    let q := ∑ i : Fin n, (TS (i.1 + 1)).1 * (TS (n - i.1)).1
    (s, (2 * s + q) / (2 * (n + 1) + 1 : ℚ))
decreasing_by all_goals omega

def Sseq (n : ℕ) : ℚ := (TS n).1
def Tseq (n : ℕ) : ℚ := (TS n).2

lemma Sseq_zero : Sseq 0 = 1 := by
  unfold Sseq
  rw [TS.eq_1]

lemma Tseq_zero : Tseq 0 = 1 := by
  unfold Tseq
  rw [TS.eq_1]

lemma Sseq_succ (n : ℕ) :
    Sseq (n + 1) = ∑ i ∈ Finset.range (n + 1), Tseq i * Tseq (n - i) := by
  unfold Sseq Tseq
  rw [TS.eq_2]
  exact Fin.sum_univ_eq_sum_range (fun i => (TS i).2 * (TS (n - i)).2) (n + 1)

lemma Tseq_mul_odd (n : ℕ) :
    (2 * (n : ℚ) + 1) * Tseq n = ∑ i ∈ Finset.range (n + 1), Sseq i * Sseq (n - i) := by
  cases n with
  | zero =>
    simp [Sseq_zero, Tseq_zero]
  | succ m =>
    have hne : (2 * ((m + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have hdef : Tseq (m + 1) =
        (2 * Sseq (m + 1) + ∑ i ∈ Finset.range m, Sseq (i + 1) * Sseq (m - i)) /
          (2 * ((m + 1 : ℕ) : ℚ) + 1) := by
      unfold Tseq Sseq
      rw [TS.eq_2]
      have hq : ∑ i : Fin m, (TS (i.1 + 1)).1 * (TS (m - i.1)).1 =
          ∑ i ∈ Finset.range m, (TS (i + 1)).1 * (TS (m - i)).1 :=
        Fin.sum_univ_eq_sum_range (fun i => (TS (i + 1)).1 * (TS (m - i)).1) m
      rw [hq]
      push_cast
      rfl
    rw [hdef, mul_div_cancel₀ _ hne]
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Sseq_zero, one_mul, mul_one, Nat.succ_sub_succ_eq_sub]
    ring

def s2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + s2 ((n + 1) / 2)

lemma s2_zero : s2 0 = 0 := by
  rw [s2.eq_1]

lemma s2_eq (n : ℕ) : s2 n = n % 2 + s2 (n / 2) := by
  cases n with
  | zero => simp [s2_zero]
  | succ m => rw [s2.eq_2]

lemma s2_one : s2 1 = 1 := by
  rw [s2_eq]
  simp [s2_zero]

lemma s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  rw [s2_eq]
  simp

lemma s2_two_mul_add_one (n : ℕ) : s2 (2 * n + 1) = s2 n + 1 := by
  rw [s2_eq]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, add_comm]

lemma s2_le_self (n : ℕ) : s2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [s2_zero]
    | succ m =>
      rw [s2_eq]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have := ih _ hdiv
      omega

lemma s2_pos {n : ℕ} (hn : 0 < n) : 0 < s2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [s2_eq]
    by_cases hmod : n % 2 = 1
    · omega
    · have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
      have := ih _ hdiv_lt hdiv_pos
      omega

lemma s2_add_le (a b : ℕ) : s2 (a + b) ≤ s2 a + s2 b := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    cases s with
    | zero =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp [s2_zero]
    | succ s' =>
      rw [← hsum, s2_eq a, s2_eq b]
      by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1
      · have h1 : a + b = 2 * (a / 2 + b / 2 + 1) := by omega
        rw [h1, s2_two_mul]
        have hlt1 : a / 2 + b / 2 + 1 < s' + 1 := by omega
        have step1 := ih (a / 2 + b / 2 + 1) hlt1 (a / 2 + b / 2) 1 rfl
        have hlt2 : a / 2 + b / 2 < s' + 1 := by omega
        have step2 := ih (a / 2 + b / 2) hlt2 (a / 2) (b / 2) rfl
        have hs1 := s2_one
        omega
      · have h1 : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
        rw [h1, s2_two_mul_add_one]
        have hlt : a / 2 + b / 2 < s' + 1 := by omega
        have := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        omega
      · have h1 : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
        rw [h1, s2_two_mul_add_one]
        have hlt : a / 2 + b / 2 < s' + 1 := by omega
        have := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        omega
      · have h1 : a + b = 2 * (a / 2 + b / 2) := by omega
        rw [h1, s2_two_mul]
        have hlt : a / 2 + b / 2 < s' + 1 := by omega
        have := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        omega

lemma s2_add_lt_of_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    s2 (a + b) < s2 a + s2 b := by
  have h1 : a + b = 2 * (a / 2 + b / 2 + 1) := by omega
  rw [h1, s2_two_mul, s2_eq a, s2_eq b]
  have step1 := s2_add_le (a / 2 + b / 2) 1
  have step2 := s2_add_le (a / 2) (b / 2)
  have hs1 := s2_one
  omega

def submaskSet (N r : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun A => s2 A + s2 (N - A) = s2 N ∧ A % 3 = r

lemma submaskSet_zero (r : ℕ) :
    (submaskSet 0 r).card = if r = 0 then 1 else 0 := by
  unfold submaskSet
  by_cases hr : r = 0
  · subst hr
    have h : (Finset.range 1).filter (fun A => s2 A + s2 (0 - A) = s2 0 ∧ A % 3 = 0) = {0} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro hA; omega
      · rintro rfl; simp [s2_zero]
    rw [h, Finset.card_singleton]; rfl
  · simp [hr, s2_zero, Ne.symm hr]

lemma submaskSet_two_mul (M r : ℕ) (hr : r < 3) :
    (submaskSet (2 * M) r).card = (submaskSet M ((2 * r) % 3)).card := by
  symm
  refine Finset.card_bij (fun A' _ => 2 * A') ?_ ?_ ?_
  · intro A' hA'
    simp only [submaskSet, Finset.mem_filter, Finset.mem_range] at hA' ⊢
    refine ⟨by omega, ?_, by omega⟩
    have hsub : 2 * M - 2 * A' = 2 * (M - A') := by omega
    rw [hsub, s2_two_mul, s2_two_mul, s2_two_mul]
    exact hA'.2.1
  · intro a _ b _ hab; omega
  · intro A hA
    simp only [submaskSet, Finset.mem_filter, Finset.mem_range] at hA
    have heven : A % 2 = 0 := by
      by_contra hodd
      have hA1 : A % 2 = 1 := by omega
      have hB1 : (2 * M - A) % 2 = 1 := by omega
      have hlt := s2_add_lt_of_odd hA1 hB1
      have hadd : A + (2 * M - A) = 2 * M := by omega
      rw [hadd] at hlt
      omega
    refine ⟨A / 2, ?_, by omega⟩
    simp only [submaskSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, by omega⟩
    set q := A / 2
    have h1 : A = 2 * q := by omega
    have h2 : 2 * M - A = 2 * (M - q) := by omega
    have hs := hA.2.1
    rw [h2, h1, s2_two_mul, s2_two_mul, s2_two_mul] at hs
    exact hs

lemma submaskSet_two_mul_add_one (M r : ℕ) (hr : r < 3) :
    (submaskSet (2 * M + 1) r).card =
      (submaskSet M ((2 * r) % 3)).card + (submaskSet M ((2 * r + 1) % 3)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := submaskSet (2 * M + 1) r) (p := fun A => A % 2 = 0)
  rw [← hsplit]
  congr 1
  · symm
    refine Finset.card_bij (fun A' _ => 2 * A') ?_ ?_ ?_
    · intro A' hA'
      simp only [submaskSet, Finset.mem_filter, Finset.mem_range] at hA' ⊢
      refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
      have hsub : 2 * M + 1 - 2 * A' = 2 * (M - A') + 1 := by omega
      rw [hsub, s2_two_mul, s2_two_mul_add_one, s2_two_mul_add_one]
      omega
    · intro a _ b _ hab; omega
    · intro A hA
      simp only [submaskSet, Finset.mem_filter, Finset.mem_range] at hA
      refine ⟨A / 2, ?_, by omega⟩
      simp only [submaskSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, by omega⟩
      set q := A / 2
      have h1 : A = 2 * q := by omega
      have h2 : 2 * M + 1 - A = 2 * (M - q) + 1 := by omega
      have hs := hA.1.2.1
      rw [h2, h1, s2_two_mul, s2_two_mul_add_one, s2_two_mul_add_one] at hs
      omega
  · symm
    refine Finset.card_bij (fun A' _ => 2 * A' + 1) ?_ ?_ ?_
    · intro A' hA'
      simp only [submaskSet, Finset.mem_filter, Finset.mem_range] at hA' ⊢
      refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
      have hsub : 2 * M + 1 - (2 * A' + 1) = 2 * (M - A') := by omega
      rw [hsub, s2_two_mul, s2_two_mul_add_one, s2_two_mul_add_one]
      omega
    · intro a _ b _ hab; omega
    · intro A hA
      simp only [submaskSet, Finset.mem_filter, Finset.mem_range] at hA
      refine ⟨A / 2, ?_, by omega⟩
      simp only [submaskSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, by omega⟩
      set q := A / 2
      have h1 : A = 2 * q + 1 := by omega
      have h2 : 2 * M + 1 - A = 2 * (M - q) := by omega
      have hs := hA.1.2.1
      rw [h2, h1, s2_two_mul, s2_two_mul_add_one, s2_two_mul_add_one] at hs
      omega

lemma three_mul_submaskSet_card (N r : ℕ) (hr : r < 3) :
    (3 : ℤ) * ((submaskSet N r).card : ℤ) =
      if (N + r) % 3 = 0 then (2 : ℤ) ^ s2 N + 2 * (-1 : ℤ) ^ s2 N
      else (2 : ℤ) ^ s2 N - (-1 : ℤ) ^ s2 N := by
  induction N using Nat.strong_induction_on generalizing r with
  | h N ih =>
    cases N with
    | zero =>
      rw [submaskSet_zero, s2_zero]
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    | succ N' =>
      set n := N' + 1
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.succ_pos N') (by norm_num)
      by_cases heven : n % 2 = 0
      · have hn : n = 2 * (n / 2) := by omega
        rw [hn, submaskSet_two_mul (n / 2) r hr, s2_two_mul]
        rw [ih (n / 2) hlt ((2 * r) % 3) (by omega)]
        have hcond : (n / 2 + (2 * r) % 3) % 3 = 0 ↔ (2 * (n / 2) + r) % 3 = 0 := by
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> omega
        simp only [hcond]
      · have hn : n = 2 * (n / 2) + 1 := by omega
        rw [hn, submaskSet_two_mul_add_one (n / 2) r hr, s2_two_mul_add_one]
        push_cast
        rw [mul_add]
        rw [ih (n / 2) hlt ((2 * r) % 3) (by omega)]
        rw [ih (n / 2) hlt ((2 * r + 1) % 3) (by omega)]
        by_cases h0 : (2 * (n / 2) + 1 + r) % 3 = 0
        · have h1 : (n / 2 + (2 * r) % 3) % 3 ≠ 0 := by
            rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> omega
          have h2 : (n / 2 + (2 * r + 1) % 3) % 3 ≠ 0 := by
            rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> omega
          simp only [h0, h1, h2, ↓reduceIte]
          ring
        · have h12 : ((n / 2 + (2 * r) % 3) % 3 = 0 ∧ (n / 2 + (2 * r + 1) % 3) % 3 ≠ 0) ∨
              ((n / 2 + (2 * r) % 3) % 3 ≠ 0 ∧ (n / 2 + (2 * r + 1) % 3) % 3 = 0) := by
            by_cases h1 : (n / 2 + (2 * r) % 3) % 3 = 0
            · left; refine ⟨h1, ?_⟩
              rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> omega
            · right; refine ⟨h1, ?_⟩
              have hmod : (n / 2) % 3 = 0 ∨ (n / 2) % 3 = 1 ∨ (n / 2) % 3 = 2 := by omega
              rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
                rcases hmod with hm | hm | hm <;> omega
          rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp only [h0, h1, h2, ↓reduceIte] <;> ring

def HasVal2 (q : ℚ) (k : ℕ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Odd a ∧ Odd b ∧ q = (2 : ℚ) ^ k * (a : ℚ) / (b : ℚ)

def HasVal2Ge (q : ℚ) (k : ℕ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Odd b ∧ q = (2 : ℚ) ^ k * (a : ℚ) / (b : ℚ)

lemma HasVal2.ge {q : ℚ} {k : ℕ} (h : HasVal2 q k) : HasVal2Ge q k := by
  rcases h with ⟨a, b, _, hb, hq⟩
  exact ⟨a, b, hb, hq⟩

lemma HasVal2.ge_of_le {q : ℚ} {k m : ℕ} (h : HasVal2 q m) (hkm : k ≤ m) : HasVal2Ge q k := by
  rcases h with ⟨a, b, _, hb, hq⟩
  refine ⟨a * (2 : ℤ) ^ (m - k), b, hb, ?_⟩
  rw [hq]
  push_cast
  have : (2 : ℚ) ^ m = (2 : ℚ) ^ k * (2 : ℚ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [this]
  ring

lemma hasVal2_one : HasVal2 1 0 :=
  ⟨1, 1, odd_one, odd_one, by norm_num⟩

lemma HasVal2.mul {x y : ℚ} {k l : ℕ} (hx : HasVal2 x k) (hy : HasVal2 y l) :
    HasVal2 (x * y) (k + l) := by
  rcases hx with ⟨a1, b1, ha1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, ha2, hb2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, ha1.mul ha2, hb1.mul hb2, ?_⟩
  push_cast
  rw [pow_add]
  ring

lemma HasVal2.two_mul {x : ℚ} {k : ℕ} (hx : HasVal2 x k) : HasVal2 (2 * x) (k + 1) := by
  rcases hx with ⟨a, b, ha, hb, rfl⟩
  refine ⟨a, b, ha, hb, ?_⟩
  rw [pow_succ]
  ring

lemma HasVal2.div_odd {x : ℚ} {k m : ℕ} (hx : HasVal2 x k) (hm : Odd m) :
    HasVal2 (x / (m : ℚ)) k := by
  rcases hx with ⟨a, b, ha, hb, rfl⟩
  refine ⟨a, b * m, ha, hb.mul hm, ?_⟩
  push_cast
  ring

lemma HasVal2Ge.add {x y : ℚ} {k : ℕ} (hx : HasVal2Ge x k) (hy : HasVal2Ge y k) :
    HasVal2Ge (x + y) k := by
  rcases hx with ⟨a1, b1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, rfl⟩
  have hb1_ne : (b1 : ℚ) ≠ 0 := by exact_mod_cast hb1.pos.ne'
  have hb2_ne : (b2 : ℚ) ≠ 0 := by exact_mod_cast hb2.pos.ne'
  refine ⟨a1 * (b2 : ℤ) + a2 * (b1 : ℤ), b1 * b2, hb1.mul hb2, ?_⟩
  push_cast
  field_simp [hb1_ne, hb2_ne]

lemma hasVal2Ge_zero (k : ℕ) : HasVal2Ge 0 k :=
  ⟨0, 1, odd_one, by simp⟩

lemma hasVal2Ge_sum {ι : Type*} (I : Finset ι) (f : ι → ℚ) (k : ℕ)
    (hf : ∀ x ∈ I, HasVal2Ge (f x) k) : HasVal2Ge (∑ x ∈ I, f x) k := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasVal2Ge_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma HasVal2.add_ge_succ {x y : ℚ} {k : ℕ} (hx : HasVal2 x k) (hy : HasVal2Ge y (k + 1)) :
    HasVal2 (x + y) k := by
  rcases hx with ⟨a1, b1, ha1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, rfl⟩
  have hb1_ne : (b1 : ℚ) ≠ 0 := by exact_mod_cast hb1.pos.ne'
  have hb2_ne : (b2 : ℚ) ≠ 0 := by exact_mod_cast hb2.pos.ne'
  refine ⟨a1 * (b2 : ℤ) + 2 * a2 * (b1 : ℤ), b1 * b2, ?_, hb1.mul hb2, ?_⟩
  · have hodd1 : Odd (a1 * (b2 : ℤ)) := ha1.mul (by exact_mod_cast hb2)
    have heven2 : Even (2 * a2 * (b1 : ℤ)) := ⟨a2 * (b1 : ℤ), by ring⟩
    exact hodd1.add_even heven2
  · push_cast
    rw [pow_succ]
    field_simp [hb1_ne, hb2_ne]

lemma HasVal2.add_exact_even {x y : ℚ} {k : ℕ} (hx : HasVal2 x k) (hy : HasVal2 y k) :
    HasVal2Ge (x + y) (k + 1) := by
  rcases hx with ⟨a1, b1, ha1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, ha2, hb2, rfl⟩
  have hb1_ne : (b1 : ℚ) ≠ 0 := by exact_mod_cast hb1.pos.ne'
  have hb2_ne : (b2 : ℚ) ≠ 0 := by exact_mod_cast hb2.pos.ne'
  have h1 : Odd (a1 * (b2 : ℤ)) := ha1.mul (by exact_mod_cast hb2)
  have h2 : Odd (a2 * (b1 : ℤ)) := ha2.mul (by exact_mod_cast hb1)
  rcases h1.add_odd h2 with ⟨c, hc⟩
  refine ⟨c, b1 * b2, hb1.mul hb2, ?_⟩
  have hsum : (a1 : ℚ) * (b2 : ℚ) + (a2 : ℚ) * (b1 : ℚ) = 2 * (c : ℚ) := by
    have : (a1 * (b2 : ℤ) + a2 * (b1 : ℤ) : ℤ) = 2 * c := by omega
    exact_mod_cast this
  have hcomb : (2 : ℚ) ^ k * (a1 : ℚ) / (b1 : ℚ) + (2 : ℚ) ^ k * (a2 : ℚ) / (b2 : ℚ) =
      (2 : ℚ) ^ k * ((a1 : ℚ) * (b2 : ℚ) + (a2 : ℚ) * (b1 : ℚ)) / ((b1 : ℚ) * (b2 : ℚ)) := by
    field_simp [hb1_ne, hb2_ne]
  rw [hcomb, hsum]
  push_cast
  rw [pow_succ]
  ring

lemma hasVal2_sum_exact_parity {ι : Type*} (J : Finset ι) (f : ι → ℚ) (k : ℕ)
    (hf : ∀ x ∈ J, HasVal2 (f x) k) :
    (Odd J.card → HasVal2 (∑ x ∈ J, f x) k) ∧
    (Even J.card → HasVal2Ge (∑ x ∈ J, f x) (k + 1)) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun h => by simp at h, fun _ => by simpa using hasVal2Ge_zero (k + 1)⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    constructor
    · intro hodd
      have heven : Even s.card := by
        rcases hodd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      exact hfa.add_ge_succ (ih'.2 heven)
    · intro heven
      have hodd : Odd s.card := by
        rcases heven with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
      exact hfa.add_exact_even (ih'.1 hodd)

lemma hasVal2_sum_odd_card {ι : Type*} [DecidableEq ι] (I J : Finset ι) (hJI : J ⊆ I)
    (f : ι → ℚ) (k : ℕ)
    (hJ : ∀ x ∈ J, HasVal2 (f x) k)
    (hrest : ∀ x ∈ I \ J, HasVal2Ge (f x) (k + 1))
    (hodd : Odd J.card) :
    HasVal2 (∑ x ∈ I, f x) k := by
  have hsplit : ∑ x ∈ I, f x = (∑ x ∈ J, f x) + ∑ x ∈ I \ J, f x := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hJI]
  rw [hsplit]
  exact ((hasVal2_sum_exact_parity J f k hJ).1 hodd).add_ge_succ
    (hasVal2Ge_sum (I \ J) f (k + 1) hrest)

lemma sum_conv_pair (f : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), f i * f (m - i) =
      (∑ i ∈ Finset.range (m / 2 + m % 2), 2 * (f i * f (m - i))) +
        (if m % 2 = 0 then f (m / 2) * f (m / 2) else 0) := by
  have hsplit : Finset.range (m + 1) =
      (Finset.range (m / 2 + m % 2)) ∪
        ((Finset.range (m + 1)).filter fun i => m / 2 + m % 2 ≤ i) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    omega
  have hdisj : Disjoint (Finset.range (m / 2 + m % 2))
      ((Finset.range (m + 1)).filter fun i => m / 2 + m % 2 ≤ i) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_filter] at hi1 hi2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  by_cases hm : m % 2 = 0
  · simp only [hm, add_zero, ↓reduceIte]
    have hhi : (Finset.range (m + 1)).filter (fun i => m / 2 ≤ i) =
        insert (m / 2) ((Finset.range (m + 1)).filter fun i => m / 2 < i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      omega
    have hnotmem : m / 2 ∉ (Finset.range (m + 1)).filter (fun i => m / 2 < i) := by
      simp
    rw [hhi, Finset.sum_insert hnotmem]
    have hsym : ∑ i ∈ (Finset.range (m + 1)).filter (fun i => m / 2 < i), f i * f (m - i) =
        ∑ i ∈ Finset.range (m / 2), f i * f (m - i) := by
      refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨m - j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [Nat.sub_sub_self (by omega), mul_comm]
    rw [hsym]
    have hdiag : m - m / 2 = m / 2 := by omega
    rw [hdiag, ← Finset.mul_sum, two_mul]
    ring
  · have hm1 : m % 2 = 1 := by omega
    simp only [hm, ↓reduceIte, add_zero]
    have hsym : ∑ i ∈ (Finset.range (m + 1)).filter (fun i => m / 2 + m % 2 ≤ i), f i * f (m - i) =
        ∑ i ∈ Finset.range (m / 2 + m % 2), f i * f (m - i) := by
      refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨m - j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [Nat.sub_sub_self (by omega), mul_comm]
    rw [hsym, ← Finset.mul_sum, two_mul]

lemma hasVal2_conv_self {f : ℕ → ℚ} {r m : ℕ} (hr : r = 1 ∨ r = 2)
    (hf : ∀ i ≤ m, HasVal2 (f i) (s2 (3 * i + r) - 1)) :
    HasVal2 (∑ i ∈ Finset.range (m + 1), f i * f (m - i)) (s2 (3 * m + 2 * r) - 1) := by
  set N := 3 * m + 2 * r
  set k := s2 N
  have hN_pos : 0 < N := by omega
  have hk_pos : 1 ≤ k := s2_pos hN_pos
  have hr3 : r < 3 := by omega
  have hNr : (N + r) % 3 = 0 := by omega
  have hcard_all : (3 : ℤ) * ((submaskSet N r).card : ℤ) =
      (2 : ℤ) ^ k + 2 * (-1 : ℤ) ^ k := by
    have h := three_mul_submaskSet_card N r hr3
    simp only [hNr, ↓reduceIte] at h
    exact h
  set L := m / 2 + m % 2
  set J := (Finset.range L).filter fun i =>
    s2 (3 * i + r) + s2 (3 * (m - i) + r) = k
  have hterm_val : ∀ i ∈ Finset.range L,
      HasVal2 (2 * (f i * f (m - i))) (s2 (3 * i + r) + s2 (3 * (m - i) + r) - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ m := by omega
    have hmi_le : m - i ≤ m := by omega
    have h1 := hf i hi_le
    have h2 := hf (m - i) hmi_le
    have h3 := (h1.mul h2).two_mul
    have hp1 : 1 ≤ s2 (3 * i + r) := s2_pos (by omega)
    have hp2 : 1 ≤ s2 (3 * (m - i) + r) := s2_pos (by omega)
    have hexp : (s2 (3 * i + r) - 1) + (s2 (3 * (m - i) + r) - 1) + 1 =
        s2 (3 * i + r) + s2 (3 * (m - i) + r) - 1 := by omega
    rwa [hexp] at h3
  have hsum_le : ∀ i ∈ Finset.range L,
      k ≤ s2 (3 * i + r) + s2 (3 * (m - i) + r) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hadd : (3 * i + r) + (3 * (m - i) + r) = N := by omega
    change s2 N ≤ _
    rw [← hadd]
    exact s2_add_le _ _
  have hcard_bij : (submaskSet N r).card = 2 * J.card := by
    set Jfull := (Finset.range (m + 1)).filter fun i =>
      s2 (3 * i + r) + s2 (3 * (m - i) + r) = k
    have h1 : (submaskSet N r).card = Jfull.card := by
      symm
      refine Finset.card_bij (fun i _ => 3 * i + r) ?_ ?_ ?_
      · intro i hi
        simp only [Jfull, submaskSet, Finset.mem_filter, Finset.mem_range] at hi ⊢
        refine ⟨by omega, ?_, by omega⟩
        have hsub : N - (3 * i + r) = 3 * (m - i) + r := by omega
        rw [hsub]
        exact hi.2
      · intro a _ b _ hab; omega
      · intro A hA
        simp only [submaskSet, Finset.mem_filter, Finset.mem_range] at hA
        have hAge : r ≤ A := by omega
        have hAle : A ≤ 3 * m + r := by
          have hNA : (N - A) % 3 = r := by omega
          omega
        refine ⟨(A - r) / 3, ?_, by omega⟩
        simp only [Jfull, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hA1 : 3 * ((A - r) / 3) + r = A := by omega
        have hA2 : 3 * (m - (A - r) / 3) + r = N - A := by omega
        rw [hA1, hA2]
        exact hA.2.1
    rw [h1]
    have hnofix : ∀ i ∈ Jfull, i ≠ m - i := by
      intro i hi heq
      simp only [Jfull, Finset.mem_filter, Finset.mem_range] at hi
      have hN2 : N = 2 * (3 * i + r) := by omega
      have hsk : k = s2 (3 * i + r) := by
        change s2 N = s2 (3 * i + r)
        rw [hN2, s2_two_mul]
      have hpos : 1 ≤ s2 (3 * i + r) := s2_pos (by omega)
      rw [← heq] at hi
      omega
    have hsplitJ : Jfull = J ∪ Jfull.filter (fun i => L ≤ i) := by
      ext i
      simp only [Jfull, J, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hL : i < L
        · left; exact ⟨hL, h2⟩
        · right; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro (⟨hL, h2⟩ | ⟨⟨h1, h2⟩, _⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨h1, h2⟩
    have hdisjJ : Disjoint J (Jfull.filter (fun i => L ≤ i)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [J, Finset.mem_filter, Finset.mem_range] at hi1 hi2
      omega
    rw [hsplitJ, Finset.card_union_of_disjoint hdisjJ]
    have hhiJ : (Jfull.filter (fun i => L ≤ i)).card = J.card := by
      refine Finset.card_bij (fun i _ => m - i) ?_ ?_ ?_
      · intro i hi
        simp only [Jfull, J, Finset.mem_filter, Finset.mem_range] at hi ⊢
        have hne : i ≠ m - i := hnofix i (by simp [Jfull, hi.1.1, hi.1.2])
        refine ⟨by omega, ?_⟩
        rw [Nat.sub_sub_self (by omega), add_comm]
        exact hi.1.2
      · intro a ha b hb hab
        simp only [Jfull, Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro j hj
        simp only [J, Finset.mem_filter, Finset.mem_range] at hj
        have hne : j ≠ m - j := by omega
        refine ⟨m - j, ?_, by omega⟩
        simp only [Jfull, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [Nat.sub_sub_self (by omega), add_comm]
        exact hj.2
    rw [hhiJ, two_mul]
  rw [sum_conv_pair]
  by_cases hk1 : k = 1
  · have hJ0 : J.card = 0 := by
      have : (3 : ℤ) * ((2 * J.card : ℕ) : ℤ) = (2 : ℤ) ^ 1 + 2 * (-1 : ℤ) ^ 1 := by
        rw [← hcard_bij, ← hk1]; exact hcard_all
      omega
    have hJempty : J = ∅ := Finset.card_eq_zero.mp hJ0
    have hN_even : N % 2 = 0 := by
      by_contra hodd
      have hN1 : N % 2 = 1 := by omega
      have hdiv_pos : 0 < N / 2 := by omega
      have hdiv_s2 : 1 ≤ s2 (N / 2) := s2_pos hdiv_pos
      have hsN : s2 N = N % 2 + s2 (N / 2) := s2_eq N
      omega
    have hm_even : m % 2 = 0 := by omega
    have hL_eq : m / 2 + 0 = L := by omega
    simp only [hm_even, ↓reduceIte]
    rw [hL_eq]
    have hdiag_s2 : s2 (3 * (m / 2) + r) = 1 := by
      have hN2 : N = 2 * (3 * (m / 2) + r) := by omega
      have : s2 N = s2 (3 * (m / 2) + r) := by rw [hN2, s2_two_mul]
      omega
    have hdiag : HasVal2 (f (m / 2) * f (m / 2)) (k - 1) := by
      have hf1 := hf (m / 2) (by omega)
      have hsq := hf1.mul hf1
      have : (s2 (3 * (m / 2) + r) - 1) + (s2 (3 * (m / 2) + r) - 1) = k - 1 := by omega
      rwa [this] at hsq
    have hrest : HasVal2Ge (∑ i ∈ Finset.range L, 2 * (f i * f (m - i))) (k - 1 + 1) := by
      apply hasVal2Ge_sum
      intro i hi
      have hnotJ : i ∉ J := by rw [hJempty]; simp
      have hlt : k < s2 (3 * i + r) + s2 (3 * (m - i) + r) := by
        have hle := hsum_le i hi
        have hne : s2 (3 * i + r) + s2 (3 * (m - i) + r) ≠ k := by
          intro heq; exact hnotJ (Finset.mem_filter.mpr ⟨hi, heq⟩)
        omega
      exact (hterm_val i hi).ge_of_le (by omega)
    rw [add_comm]
    exact hdiag.add_ge_succ hrest
  · have hk2 : 2 ≤ k := by omega
    have hJodd : Odd J.card := by
      have h3J : (3 : ℤ) * (J.card : ℤ) = (2 : ℤ) ^ (k - 1) + (-1 : ℤ) ^ k := by
        have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
        have : (6 : ℤ) * (J.card : ℤ) = 2 * ((2 : ℤ) ^ (k - 1) + (-1 : ℤ) ^ k) := by
          have hc := hcard_all
          rw [hcard_bij] at hc
          push_cast at hc
          linarith
        linarith
      have hpow_even : (2 : ℤ) ∣ (2 : ℤ) ^ (k - 1) := by
        exact dvd_pow_self 2 (by omega)
      have h3J_odd : ¬ (2 : ℤ) ∣ (3 : ℤ) * (J.card : ℤ) := by
        rw [h3J]
        intro hdvd
        have h1 : (2 : ℤ) ∣ (-1 : ℤ) ^ k := (dvd_add_right hpow_even).mp hdvd
        rcases Nat.even_or_odd k with he | ho
        · rw [he.neg_one_pow] at h1; norm_num at h1
        · rw [ho.neg_one_pow] at h1; norm_num at h1
      rcases Nat.even_or_odd J.card with ⟨c, hc⟩ | hodd
      · exfalso; apply h3J_odd; refine ⟨3 * (c : ℤ), ?_⟩; push_cast [hc]; ring
      · exact hodd
    have hmain : HasVal2 (∑ i ∈ Finset.range L, 2 * (f i * f (m - i))) (k - 1) := by
      refine hasVal2_sum_odd_card (Finset.range L) J (Finset.filter_subset _ _) _ (k - 1) ?_ ?_ hJodd
      · intro i hi
        have hfi := Finset.mem_filter.mp hi
        have hval := hterm_val i hfi.1
        rwa [hfi.2] at hval
      · intro i hi
        rw [Finset.mem_sdiff] at hi
        have hle := hsum_le i hi.1
        have hne : s2 (3 * i + r) + s2 (3 * (m - i) + r) ≠ k := by
          intro heq; exact hi.2 (Finset.mem_filter.mpr ⟨hi.1, heq⟩)
        exact (hterm_val i hi.1).ge_of_le (by omega)
    have hdiag_ge : HasVal2Ge (if m % 2 = 0 then f (m / 2) * f (m / 2) else 0) (k - 1 + 1) := by
      split_ifs with hm
      · have hN2 : N = 2 * (3 * (m / 2) + r) := by omega
        have hs : s2 (3 * (m / 2) + r) = k := by
          change s2 (3 * (m / 2) + r) = s2 N
          rw [hN2, s2_two_mul]
        have hf1 := hf (m / 2) (by omega)
        have hsq := hf1.mul hf1
        rw [hs] at hsq
        exact hsq.ge_of_le (by omega)
      · exact hasVal2Ge_zero _
    exact hmain.add_ge_succ hdiag_ge

lemma hasVal2_Sseq_Tseq (n : ℕ) :
    HasVal2 (Sseq n) (s2 (3 * n + 1) - 1) ∧ HasVal2 (Tseq n) (s2 (3 * n + 2) - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hS : HasVal2 (Sseq n) (s2 (3 * n + 1) - 1) := by
      cases n with
      | zero =>
        rw [Sseq_zero]
        have : s2 1 - 1 = 0 := by rw [s2_one]
        simpa [this] using hasVal2_one
      | succ m =>
        rw [Sseq_succ]
        have hconv := hasVal2_conv_self (f := Tseq) (r := 2) (m := m) (Or.inr rfl)
          (fun i hi => (ih i (by omega)).2)
        have heq : 3 * m + 2 * 2 = 3 * (m + 1) + 1 := by omega
        rwa [heq] at hconv
    have hT : HasVal2 (Tseq n) (s2 (3 * n + 2) - 1) := by
      have hconv := hasVal2_conv_self (f := Sseq) (r := 1) (m := n) (Or.inl rfl)
        (fun i hi => by
          rcases eq_or_lt_of_le hi with rfl | hlt
          · exact hS
          · exact (ih i hlt).1)
      have heq : 3 * n + 2 * 1 = 3 * n + 2 := by omega
      rw [heq, ← Tseq_mul_odd] at hconv
      have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
      have hdiv := hconv.div_odd hodd
      have hne : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
      have hsimp : (2 * (n : ℚ) + 1) * Tseq n / ((2 * n + 1 : ℕ) : ℚ) = Tseq n := by
        push_cast
        exact mul_div_cancel_left₀ _ hne
      rwa [hsimp] at hdiv
    exact ⟨hS, hT⟩

lemma odd_num_of_hasVal2_div_two_pow {x : ℚ} {v e d : ℕ}
    (hx : HasVal2 x v) (hve : v ≤ e) (hd : Odd d) :
    Odd (x / ((d : ℚ) * (2 : ℚ) ^ e)).num := by
  rcases hx with ⟨a, b, ha, hb, rfl⟩
  set q : ℚ := (2 : ℚ) ^ v * (a : ℚ) / (b : ℚ) / ((d : ℚ) * (2 : ℚ) ^ e)
  set D : ℕ := b * d * 2 ^ (e - v)
  have hD_pos : 0 < D := by
    have := hb.pos
    have := hd.pos
    positivity
  have hq_eq : q = (a : ℚ) / (D : ℚ) := by
    simp only [q, D]
    have hpow : (2 : ℚ) ^ e = (2 : ℚ) ^ v * (2 : ℚ) ^ (e - v) := by
      rw [← pow_add, Nat.add_sub_of_le hve]
    push_cast
    rw [hpow]
    have h2v : (2 : ℚ) ^ v ≠ 0 := by positivity
    have h2ev : (2 : ℚ) ^ (e - v) ≠ 0 := by positivity
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.pos.ne'
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.pos.ne'
    field_simp [h2v, h2ev, hb0, hd0]
  have hmul : q.num * (D : ℤ) = a * (q.den : ℤ) := by
    have hq1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (D : ℚ) :=
      (Rat.num_div_den q).trans hq_eq
    have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hrat : (q.num : ℚ) * (D : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp [hqden, hD0] at hq1
      linarith
    exact_mod_cast hrat
  have hdvd : q.num.natAbs ∣ a.natAbs := by
    have hnat : q.num.natAbs * D = a.natAbs * q.den := by
      have := congr_arg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    exact hcop.dvd_of_dvd_mul_right ⟨D, by linarith⟩
  rcases ha with ⟨m, hm⟩
  by_contra hnotodd
  rw [Int.not_odd_iff_even] at hnotodd
  have h2dvd : 2 ∣ q.num.natAbs := by
    rcases hnotodd with ⟨c, hc⟩
    refine ⟨c.natAbs, ?_⟩
    have : q.num = 2 * c := by omega
    rw [this, Int.natAbs_mul]; rfl
  have h2a : 2 ∣ a.natAbs := dvd_trans h2dvd hdvd
  have : a % 2 = 0 := by omega
  omega

lemma den_neg_div_two_pow (q : ℚ) (hq : Odd q.num) (k : ℕ) :
    ((-q) / (2 : ℚ) ^ k).den = 2 ^ k * q.den := by
  have hcop2 : Nat.Coprime q.num.natAbs (2 ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    rcases hq with ⟨m, hm⟩
    have : q.num.natAbs % 2 = 1 := by omega
    exact Nat.odd_iff.mpr this
  have hcop : Nat.Coprime (-q.num).natAbs (2 ^ k * q.den) := by
    rw [Int.natAbs_neg]
    exact hcop2.mul_right q.reduced
  have hpos : 2 ^ k * q.den ≠ 0 := by
    have := q.den_nz
    positivity
  let r : ℚ := ⟨-q.num, 2 ^ k * q.den, hpos, hcop⟩
  have hr : r = (-q) / (2 : ℚ) ^ k := by
    rw [← Rat.num_div_den r, ← Rat.num_div_den q]
    change ((-q.num : ℤ) : ℚ) / ((2 ^ k * q.den : ℕ) : ℚ) =
      -((q.num : ℚ) / (q.den : ℚ)) / (2 : ℚ) ^ k
    push_cast
    ring
  rw [← hr]

/-!
## Part 2: Formal power series identification of `revSinPlusX`
-/

noncomputable def Tps : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k % 2 = 1 then Tseq (k / 2) else 0

noncomputable def Sps : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k % 2 = 0 then Sseq (k / 2) else 0

noncomputable def Gps : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if k % 2 = 1 then Sseq (k / 2) / ((k : ℚ) * (2 : ℚ) ^ (2 * k - 1)) else 0

lemma coeff_Tps (k : ℕ) :
    PowerSeries.coeff k Tps = if k % 2 = 1 then Tseq (k / 2) else 0 :=
  PowerSeries.coeff_mk k _

lemma coeff_Sps (k : ℕ) :
    PowerSeries.coeff k Sps = if k % 2 = 0 then Sseq (k / 2) else 0 :=
  PowerSeries.coeff_mk k _

lemma coeff_Gps (k : ℕ) :
    PowerSeries.coeff k Gps =
      if k % 2 = 1 then Sseq (k / 2) / ((k : ℚ) * (2 : ℚ) ^ (2 * k - 1)) else 0 :=
  PowerSeries.coeff_mk k _

lemma coeff_mul_range (A B : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (A * B) =
      ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i A * PowerSeries.coeff (m - i) B := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B) m

lemma Sps_eq_one_add_Tps_sq : Sps = 1 + Tps ^ 2 := by
  ext k
  rw [map_add, pow_two, coeff_mul_range, coeff_Sps]
  cases k with
  | zero =>
    simp [Sseq_zero, coeff_Tps]
  | succ m =>
    rw [PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    by_cases hk : (m + 1) % 2 = 0
    · simp only [hk, ↓reduceIte]
      set n := (m + 1) / 2 - 1
      have hmn : m + 1 = 2 * (n + 1) := by omega
      have hdiv : (m + 1) / 2 = n + 1 := by omega
      rw [hdiv, Sseq_succ]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1 + 1)) (fun i => i % 2 = 1)]
      have hzero : ∑ i ∈ (Finset.range (m + 1 + 1)).filter (fun i => ¬ i % 2 = 1),
          PowerSeries.coeff i Tps * PowerSeries.coeff (m + 1 - i) Tps = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_filter] at hi
        simp [coeff_Tps, hi.2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨2 * j + 1, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        have h1 : (m + 1 - i) % 2 = 1 := by omega
        have h2 : (m + 1 - i) / 2 = n - i / 2 := by omega
        simp only [coeff_Tps, hi.2, h1, ↓reduceIte, h2]
    · simp only [hk, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hi1 : i % 2 = 1
      · have h2 : (m + 1 - i) % 2 ≠ 1 := by omega
        simp [coeff_Tps, hi1, h2]
      · simp [coeff_Tps, hi1]

lemma derivative_Tps_eq_Sps_sq : PowerSeries.derivative ℚ Tps = Sps ^ 2 := by
  ext k
  rw [PowerSeries.coeff_derivative, pow_two, coeff_mul_range, coeff_Tps]
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 = 1 := by omega
    have hdiv : (k + 1) / 2 = k / 2 := by omega
    simp only [hk1, ↓reduceIte, hdiv]
    set n := k / 2
    have hkn : k = 2 * n := by omega
    have hcast : ((k : ℚ) + 1) = 2 * (n : ℚ) + 1 := by
      rw [hkn]; push_cast; ring
    rw [mul_comm, hcast, Tseq_mul_odd]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i => i % 2 = 0)]
    have hzero : ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ¬ i % 2 = 0),
        PowerSeries.coeff i Sps * PowerSeries.coeff (k - i) Sps = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      simp [coeff_Sps, hi.2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨2 * j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have h1 : (k - i) % 2 = 0 := by omega
      have h2 : (k - i) / 2 = n - i / 2 := by omega
      simp only [coeff_Sps, hi.2, h1, ↓reduceIte, h2]
  · have hk1 : (k + 1) % 2 ≠ 1 := by omega
    simp only [hk1, ↓reduceIte, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hi0 : i % 2 = 0
    · have h2 : (k - i) % 2 ≠ 0 := by omega
      simp [coeff_Sps, hi0, h2]
    · simp [coeff_Sps, hi0]

noncomputable def tps : PowerSeries ℚ := PowerSeries.rescale (1 / 4 : ℚ) Tps
noncomputable def sps : PowerSeries ℚ := PowerSeries.rescale (1 / 4 : ℚ) Sps

lemma sps_eq_one_add_tps_sq : sps = 1 + tps ^ 2 := by
  simp only [sps, tps, Sps_eq_one_add_Tps_sq, map_add, map_one, map_pow]

lemma derivative_tps : PowerSeries.derivative ℚ tps = (1 / 4 : ℚ) • sps ^ 2 := by
  ext k
  rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul]
  simp only [tps, sps, ← map_pow, PowerSeries.coeff_rescale]
  have h := congr_arg (PowerSeries.coeff k) derivative_Tps_eq_Sps_sq
  rw [PowerSeries.coeff_derivative] at h
  rw [← h, pow_succ]
  ring

lemma derivative_Gps : PowerSeries.derivative ℚ Gps = (1 / 2 : ℚ) • sps := by
  ext k
  rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul, coeff_Gps]
  simp only [sps, PowerSeries.coeff_rescale, coeff_Sps]
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 = 1 := by omega
    have hdiv : (k + 1) / 2 = k / 2 := by omega
    simp only [hk, hk1, ↓reduceIte, hdiv]
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hpow : (2 : ℚ) ^ (2 * (k + 1) - 1) = 2 * (4 : ℚ) ^ k := by
      have : 2 * (k + 1) - 1 = 1 + 2 * k := by omega
      rw [this, pow_add, pow_one, pow_mul]
      norm_num
    rw [hpow, one_div_pow]
    push_cast
    have h4 : (4 : ℚ) ^ k ≠ 0 := by positivity
    field_simp [hne, h4]
  · have hk1 : (k + 1) % 2 ≠ 1 := by omega
    simp [hk, hk1]

lemma derivative_sin_rat : PowerSeries.derivative ℚ (PowerSeries.sin ℚ) = PowerSeries.cos ℚ := by
  ext k
  rw [PowerSeries.coeff_derivative]
  simp only [PowerSeries.sin, PowerSeries.cos, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply]
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by
      rcases hk with ⟨m, rfl⟩
      rw [Nat.even_iff]; omega
    simp only [hk, hk1, ↓reduceIte]
    have hdiv : (k + 1) / 2 = k / 2 := by
      rcases hk with ⟨m, rfl⟩; omega
    rw [hdiv, Nat.factorial_succ]
    push_cast
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  · have hk1 : Even (k + 1) := by
      rw [Nat.even_iff] at hk ⊢; omega
    simp [hk, hk1]

lemma derivative_cos_rat : PowerSeries.derivative ℚ (PowerSeries.cos ℚ) = -PowerSeries.sin ℚ := by
  ext k
  rw [PowerSeries.coeff_derivative, map_neg]
  simp only [PowerSeries.sin, PowerSeries.cos, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply]
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by
      rcases hk with ⟨m, rfl⟩
      rw [Nat.even_iff]; omega
    simp [hk, hk1]
  · have hk1 : Even (k + 1) := by
      rw [Nat.even_iff] at hk ⊢; omega
    simp only [hk, hk1, ↓reduceIte]
    have hdiv : (k + 1) / 2 = k / 2 + 1 := by
      rw [Nat.even_iff] at hk; omega
    rw [hdiv, pow_succ, Nat.factorial_succ]
    push_cast
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hne]

lemma Gps_constantCoeff : Gps.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_Gps]
  simp

lemma hasSubst_Gps : PowerSeries.HasSubst Gps := by
  simpa [PowerSeries.HasSubst, ← PowerSeries.constantCoeff.eq_def] using Gps_constantCoeff

lemma constantCoeff_subst_zero (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (f.subst Gps : PowerSeries ℚ) = f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  rw [PowerSeries.coeff_subst' hasSubst_Gps]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : PowerSeries.coeff 0 (Gps ^ d) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, Gps_constantCoeff, zero_pow hd]
    simp [h0]

lemma linear_ode_zero {A B P Q : PowerSeries ℚ}
    (hA0 : A.constantCoeff = 0) (hB0 : B.constantCoeff = 0)
    (hdA : PowerSeries.derivative ℚ A = P * A - Q * B)
    (hdB : PowerSeries.derivative ℚ B = P * B + Q * A) :
    A = 0 ∧ B = 0 := by
  suffices h : ∀ n : ℕ, PowerSeries.coeff n A = 0 ∧ PowerSeries.coeff n B = 0 by
    exact ⟨PowerSeries.ext fun n => by simp [(h n).1], PowerSeries.ext fun n => by simp [(h n).2]⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      exact ⟨by rwa [PowerSeries.coeff_zero_eq_constantCoeff],
             by rwa [PowerSeries.coeff_zero_eq_constantCoeff]⟩
    | succ m =>
      have hmulA : ∀ R : PowerSeries ℚ, PowerSeries.coeff m (R * A) = 0 := by
        intro R
        rw [coeff_mul_range]
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [(ih (m - i) (by omega)).1, mul_zero]
      have hmulB : ∀ R : PowerSeries ℚ, PowerSeries.coeff m (R * B) = 0 := by
        intro R
        rw [coeff_mul_range]
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [(ih (m - i) (by omega)).2, mul_zero]
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      have h1 : PowerSeries.coeff (m + 1) A * ((m : ℚ) + 1) = 0 := by
        rw [← PowerSeries.coeff_derivative, hdA, map_sub, hmulA, hmulB, sub_zero]
      have h2 : PowerSeries.coeff (m + 1) B * ((m : ℚ) + 1) = 0 := by
        rw [← PowerSeries.coeff_derivative, hdB, map_add, hmulB, hmulA, add_zero]
      exact ⟨(mul_eq_zero.mp h1).resolve_right hne, (mul_eq_zero.mp h2).resolve_right hne⟩

lemma sinPlusX_subst_Gps : sinPlusX.subst Gps = PowerSeries.X := by
  set C : PowerSeries ℚ := (PowerSeries.cos ℚ).subst Gps
  set S : PowerSeries ℚ := (PowerSeries.sin ℚ).subst Gps
  have hC0 : C.constantCoeff = 1 := by
    rw [constantCoeff_subst_zero, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [PowerSeries.cos]
  have hS0 : S.constantCoeff = 0 := by
    rw [constantCoeff_subst_zero, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [PowerSeries.sin]
  have ht0 : tps.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [tps, PowerSeries.coeff_rescale, coeff_Tps]
  have hs0 : sps.constantCoeff = 1 := by
    rw [sps_eq_one_add_tps_sq, map_add, map_one, map_pow, ht0]; norm_num
  have hdC : PowerSeries.derivative ℚ C = -(PowerSeries.C (1 / 2 : ℚ) * (sps * S)) := by
    have h := PowerSeries.derivative_subst (f := PowerSeries.cos ℚ) hasSubst_Gps
    rw [derivative_cos_rat, ← PowerSeries.coe_substAlgHom hasSubst_Gps, map_neg,
      PowerSeries.coe_substAlgHom hasSubst_Gps, derivative_Gps, PowerSeries.smul_eq_C_mul] at h
    change PowerSeries.derivative ℚ C = _
    rw [h]
    change -S * (PowerSeries.C (1 / 2 : ℚ) * sps) = _
    ring
  have hdS : PowerSeries.derivative ℚ S = PowerSeries.C (1 / 2 : ℚ) * (sps * C) := by
    have h := PowerSeries.derivative_subst (f := PowerSeries.sin ℚ) hasSubst_Gps
    rw [derivative_sin_rat, derivative_Gps, PowerSeries.smul_eq_C_mul] at h
    change PowerSeries.derivative ℚ S = _
    rw [h]
    ring
  have hdtps : PowerSeries.derivative ℚ tps = PowerSeries.C (1 / 4 : ℚ) * sps ^ 2 := by
    rw [derivative_tps, PowerSeries.smul_eq_C_mul]
  have hC24 : PowerSeries.C (1 / 2 : ℚ) = 2 * PowerSeries.C (1 / 4 : ℚ) := by
    rw [← map_ofNat (PowerSeries.C (R := ℚ)) 2, ← map_mul]
    norm_num
  have hdsps : PowerSeries.derivative ℚ sps = PowerSeries.C (1 / 2 : ℚ) * (tps * sps ^ 2) := by
    conv_lhs => rw [sps_eq_one_add_tps_sq]
    rw [map_add, Derivation.map_one_eq_zero, zero_add, pow_two, Derivation.leibniz, hdtps, hC24]
    simp only [smul_eq_mul]
    ring
  set A : PowerSeries ℚ := sps * C - (1 - tps ^ 2)
  set B : PowerSeries ℚ := sps * S - 2 * tps
  have hA0 : A.constantCoeff = 0 := by
    simp [A, hs0, hC0, ht0]
  have hB0 : B.constantCoeff = 0 := by
    simp [B, hs0, hS0, ht0]
  have hA_eq : sps * C = A + (1 - tps ^ 2) := by simp [A]
  have hB_eq : sps * S = B + 2 * tps := by simp [B]
  have hdA : PowerSeries.derivative ℚ A =
      (PowerSeries.C (1 / 2 : ℚ) * (tps * sps)) * A - (PowerSeries.C (1 / 2 : ℚ) * sps) * B := by
    have h1 : PowerSeries.derivative ℚ A =
        PowerSeries.derivative ℚ sps * C + sps * PowerSeries.derivative ℚ C +
        2 * tps * PowerSeries.derivative ℚ tps := by
      simp only [A, map_sub, Derivation.leibniz, Derivation.map_one_eq_zero, pow_two, smul_eq_mul]
      ring
    rw [h1, hdsps, hdC, hdtps]
    have hmulC : PowerSeries.C (1 / 2 : ℚ) * (tps * sps ^ 2) * C =
        PowerSeries.C (1 / 2 : ℚ) * tps * sps * (sps * C) := by ring
    have hmulS : sps * -(PowerSeries.C (1 / 2 : ℚ) * (sps * S)) =
        -(PowerSeries.C (1 / 2 : ℚ) * sps * (sps * S)) := by ring
    rw [hmulC, hmulS, hA_eq, hB_eq, sps_eq_one_add_tps_sq, hC24]
    ring
  have hdB : PowerSeries.derivative ℚ B =
      (PowerSeries.C (1 / 2 : ℚ) * (tps * sps)) * B + (PowerSeries.C (1 / 2 : ℚ) * sps) * A := by
    have h1 : PowerSeries.derivative ℚ B =
        PowerSeries.derivative ℚ sps * S + sps * PowerSeries.derivative ℚ S -
        2 * PowerSeries.derivative ℚ tps := by
      have hd2 : PowerSeries.derivative ℚ (2 * tps) = 2 * PowerSeries.derivative ℚ tps := by
        rw [two_mul, map_add, ← two_mul]
      simp only [B, map_sub, Derivation.leibniz, hd2, smul_eq_mul]
      ring
    rw [h1, hdsps, hdS, hdtps]
    have hmulS : PowerSeries.C (1 / 2 : ℚ) * (tps * sps ^ 2) * S =
        PowerSeries.C (1 / 2 : ℚ) * tps * sps * (sps * S) := by ring
    have hmulC : sps * (PowerSeries.C (1 / 2 : ℚ) * (sps * C)) =
        PowerSeries.C (1 / 2 : ℚ) * sps * (sps * C) := by ring
    rw [hmulS, hmulC, hA_eq, hB_eq, sps_eq_one_add_tps_sq, hC24]
    ring
  have ⟨hA0', _⟩ := linear_ode_zero hA0 hB0 hdA hdB
  have hspsC : sps * C = 1 - tps ^ 2 := sub_eq_zero.mp hA0'
  set P : PowerSeries ℚ := sinPlusX.subst Gps
  have hP_eq : P = S + Gps := by
    simp only [P, sinPlusX, PowerSeries.subst_add hasSubst_Gps, PowerSeries.subst_X hasSubst_Gps, S]
  have hP0 : P.constantCoeff = 0 := by
    rw [hP_eq, map_add, hS0, Gps_constantCoeff, add_zero]
  have hdP : PowerSeries.derivative ℚ P = 1 := by
    rw [hP_eq, map_add, hdS, derivative_Gps, PowerSeries.smul_eq_C_mul, ← mul_add, hspsC,
      sps_eq_one_add_tps_sq]
    have h2 : (1 - tps ^ 2) + (1 + tps ^ 2) = 2 := by ring
    rw [h2, ← map_ofNat (PowerSeries.C (R := ℚ)) 2, ← map_mul]
    norm_num
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hP0]
    simp
  | succ m =>
    have h := congr_arg (PowerSeries.coeff m) hdP
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_one] at h
    rw [PowerSeries.coeff_X]
    cases m with
    | zero =>
      simp at h ⊢
      exact h
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h ⊢
      have hne : ((m' + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_right hne

lemma coeff_pow_eq_zero_of_lt {Q : PowerSeries ℚ} (hQ : Q.constantCoeff = 0)
    {d m : ℕ} (h : m < d) : PowerSeries.coeff m (Q ^ d) = 0 := by
  obtain ⟨R, rfl⟩ : PowerSeries.X ∣ Q := PowerSeries.X_dvd_iff.mpr hQ
  rw [mul_pow, PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

lemma coeff_subst_range (P Q : PowerSeries ℚ) (hQ : Q.constantCoeff = 0) (m : ℕ) :
    PowerSeries.coeff m (P.subst Q) =
      ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d P * PowerSeries.coeff m (Q ^ d) := by
  have hS : PowerSeries.HasSubst Q := by
    simpa [PowerSeries.HasSubst, ← PowerSeries.constantCoeff.eq_def] using hQ
  rw [PowerSeries.coeff_subst' hS]
  have hsub : (Function.support fun d => PowerSeries.coeff d P • PowerSeries.coeff m (Q ^ d)) ⊆
      ↑(Finset.range (m + 1)) := by
    intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul, Finset.mem_coe, Finset.mem_range] at hd ⊢
    by_contra h
    have hlt : m < d := by omega
    rw [coeff_pow_eq_zero_of_lt hQ hlt, mul_zero] at hd
    exact hd rfl
  rw [finsum_eq_sum_of_support_subset _ hsub]
  simp only [smul_eq_mul]

lemma X_pow_succ_dvd_pow_sub_pow {A B : PowerSeries ℚ} {k d : ℕ}
    (hXAB : PowerSeries.X ^ k ∣ A - B) (hXA : PowerSeries.X ∣ A) (hXB : PowerSeries.X ∣ B)
    (hd : 2 ≤ d) : PowerSeries.X ^ (k + 1) ∣ A ^ d - B ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 1 < d + 1)) with rfl | hd2
    · have hsq : A ^ 2 - B ^ 2 = (A - B) * (A + B) := by ring
      rw [hsq, pow_succ]
      exact mul_dvd_mul hXAB (dvd_add hXA hXB)
    · have hrec : A ^ (d + 1) - B ^ (d + 1) = (A ^ d - B ^ d) * A + B ^ d * (A - B) := by ring
      rw [hrec]
      apply dvd_add
      · exact dvd_mul_of_dvd_left (ih hd2) A
      · rw [pow_succ, mul_comm (B ^ d)]
        exact mul_dvd_mul hXAB (dvd_pow hXB (by omega))

lemma eq_of_subst_eq {P A B : PowerSeries ℚ}
    (hP1 : PowerSeries.coeff 1 P ≠ 0)
    (hA0 : A.constantCoeff = 0) (hB0 : B.constantCoeff = 0)
    (hsub : P.subst A = P.subst B) : A = B := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0]
    | succ m =>
      have heq := congr_arg (PowerSeries.coeff (m + 1)) hsub
      rw [coeff_subst_range P A hA0, coeff_subst_range P B hB0] at heq
      have hpow : ∀ d ≥ 2, PowerSeries.coeff (m + 1) (A ^ d) = PowerSeries.coeff (m + 1) (B ^ d) := by
        intro d hd
        have hXAB : PowerSeries.X ^ (m + 1) ∣ A - B := by
          rw [PowerSeries.X_pow_dvd_iff]
          intro j hj
          rw [map_sub, sub_eq_zero]
          exact ih j hj
        have hXd := X_pow_succ_dvd_pow_sub_pow hXAB
          (PowerSeries.X_dvd_iff.mpr hA0) (PowerSeries.X_dvd_iff.mpr hB0) hd
        have h0 := (PowerSeries.X_pow_dvd_iff.mp hXd) (m + 1) (by omega)
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      have hsum_eq :
          ∑ d ∈ Finset.range (m + 2), PowerSeries.coeff d P * PowerSeries.coeff (m + 1) (A ^ d) -
          ∑ d ∈ Finset.range (m + 2), PowerSeries.coeff d P * PowerSeries.coeff (m + 1) (B ^ d) =
          PowerSeries.coeff 1 P * (PowerSeries.coeff (m + 1) A - PowerSeries.coeff (m + 1) B) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 1]
        · simp [mul_sub]
        · intro d hd hd1
          rw [Finset.mem_range] at hd
          rcases d with _ | _ | d
          · simp
          · exact absurd rfl hd1
          · rw [hpow (d + 2) (by omega), sub_self]
        · simp
      have h0 : PowerSeries.coeff 1 P * (PowerSeries.coeff (m + 1) A - PowerSeries.coeff (m + 1) B) = 0 := by
        rw [← hsum_eq, heq, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hP1
      · exact sub_eq_zero.mp h

lemma Gps_eq_revSinPlusX : Gps = revSinPlusX := by
  have hsin0 : sinPlusX.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [sinPlusX, PowerSeries.sin]
  have hsin1 : PowerSeries.coeff 1 sinPlusX ≠ 0 := by
    have : PowerSeries.coeff 1 sinPlusX = 2 := by
      simp [sinPlusX, PowerSeries.sin]; norm_num
    rw [this]; norm_num
  have hrev0 : revSinPlusX.constantCoeff = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit sinPlusX _
  have hrev_sub : sinPlusX.subst revSinPlusX = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right sinPlusX hsin0 _
  exact eq_of_subst_eq hsin1 Gps_constantCoeff hrev0 (sinPlusX_subst_Gps.trans hrev_sub.symm)

lemma coeff_revSinPlusX_odd (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) revSinPlusX =
      Sseq n / ((2 * n + 1 : ℚ) * (2 : ℚ) ^ (4 * n + 1)) := by
  rw [← Gps_eq_revSinPlusX, coeff_Gps]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  have h3 : 2 * (2 * n + 1) - 1 = 4 * n + 1 := by omega
  simp only [h1, ↓reduceIte, h2, h3]
  push_cast
  rfl

/-!
## Part 3: Derivatives of `dottieInv` at `π / 2`
-/

lemma dottieFunc_strictMono : StrictMono dottieFunc := by
  intro x y hxy
  simp only [dottieFunc]
  have ht : 0 < (y - x) / 2 := by linarith
  have h1 : |Real.cos y - Real.cos x| < y - x := by
    have htrig : Real.cos y - Real.cos x =
        -2 * Real.sin ((y + x) / 2) * Real.sin ((y - x) / 2) := by
      have := Real.cos_sub_cos y x
      linarith
    rw [htrig, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs1 : |Real.sin ((y + x) / 2)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin ((y - x) / 2)| < (y - x) / 2 := by
      rw [abs_lt]
      constructor
      · by_cases hsign : 0 ≤ Real.sin ((y - x) / 2)
        · linarith
        · by_cases hgt : 1 < (y - x) / 2
          · linarith [Real.neg_one_le_sin ((y - x) / 2)]
          · have hpos : 0 < Real.sin ((y - x) / 2) :=
              Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_gt_three])
            linarith
      · exact Real.sin_lt ht
    calc 2 * |Real.sin ((y + x) / 2)| * |Real.sin ((y - x) / 2)|
        ≤ 2 * 1 * |Real.sin ((y - x) / 2)| := by gcongr
      _ = 2 * |Real.sin ((y - x) / 2)| := by ring
      _ < 2 * ((y - x) / 2) := by linarith
      _ = y - x := by ring
  linarith [(abs_lt.mp h1).2]

lemma dottieFunc_continuous : Continuous dottieFunc := by
  unfold dottieFunc
  fun_prop

lemma dottieFunc_surjective : Function.Surjective dottieFunc := by
  intro y
  have hle : dottieFunc (y - 1) ≤ y := by
    simp only [dottieFunc]
    linarith [Real.neg_one_le_cos (y - 1)]
  have hge : y ≤ dottieFunc (y + 1) := by
    simp only [dottieFunc]
    linarith [Real.cos_le_one (y + 1)]
  have hmem : y ∈ Set.Icc (dottieFunc (y - 1)) (dottieFunc (y + 1)) := ⟨hle, hge⟩
  have hcont : ContinuousOn dottieFunc (Set.Icc (y - 1) (y + 1)) :=
    dottieFunc_continuous.continuousOn
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1) hcont hmem
  exact ⟨x, hx⟩

lemma dottieFunc_bijective : Function.Bijective dottieFunc :=
  ⟨dottieFunc_strictMono.injective, dottieFunc_surjective⟩

lemma dottieFunc_inv (y : ℝ) : dottieFunc (dottieInv y) = y :=
  Function.rightInverse_invFun dottieFunc_surjective y

lemma dottieInv_func (x : ℝ) : dottieInv (dottieFunc x) = x :=
  Function.leftInverse_invFun dottieFunc_strictMono.injective x

lemma dottieInv_pi_div_two : dottieInv (Real.pi / 2) = Real.pi / 2 := by
  have h : dottieFunc (Real.pi / 2) = Real.pi / 2 := by
    simp [dottieFunc, Real.cos_pi_div_two]
  conv_lhs => rw [← h]
  exact dottieInv_func (Real.pi / 2)

lemma dottieInv_continuous : Continuous dottieInv := by
  let iso : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective dottieFunc dottieFunc_bijective
      map_rel_iff' := dottieFunc_strictMono.le_iff_le }
  have hEq : dottieInv = iso.symm := by
    ext y
    apply dottieFunc_strictMono.injective
    rw [dottieFunc_inv]
    exact (iso.apply_symm_apply y).symm
  rw [hEq]
  exact iso.symm.continuous

def goodSet : Set ℝ := dottieInv ⁻¹' Set.Ioo 0 Real.pi

lemma isOpen_goodSet : IsOpen goodSet :=
  isOpen_Ioo.preimage dottieInv_continuous

lemma pi_div_two_mem_goodSet : Real.pi / 2 ∈ goodSet := by
  simp only [goodSet, Set.mem_preimage, Set.mem_Ioo, dottieInv_pi_div_two]
  constructor <;> linarith [Real.pi_pos]

lemma one_add_sin_pos_on_goodSet {y : ℝ} (hy : y ∈ goodSet) :
    0 < 1 + Real.sin (dottieInv y) := by
  simp only [goodSet, Set.mem_preimage, Set.mem_Ioo] at hy
  linarith [Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2]

lemma hasDerivAt_dottieFunc (x : ℝ) :
    HasDerivAt dottieFunc (1 + Real.sin x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => Real.cos t) (-Real.sin x) x := Real.hasDerivAt_cos x
  exact (h1.fun_sub h2).congr_deriv (by ring)

lemma hasDerivAt_dottieInv {y : ℝ} (hy : y ∈ goodSet) :
    HasDerivAt dottieInv (1 + Real.sin (dottieInv y))⁻¹ y := by
  have hpos := one_add_sin_pos_on_goodSet hy
  have hf := hasDerivAt_dottieFunc (dottieInv y)
  have hleft : ∀ᶠ z in nhds y, dottieFunc (dottieInv z) = z :=
    Filter.Eventually.of_forall dottieFunc_inv
  have hcont : ContinuousAt dottieInv y := dottieInv_continuous.continuousAt
  exact HasDerivAt.of_local_left_inverse hcont hf (ne_of_gt hpos) hleft

noncomputable def hReal (x : ℝ) : ℝ := dottieInv (Real.pi / 2 + x) - Real.pi / 2

def Uset : Set ℝ := (fun u : ℝ => Real.pi / 2 + 4 * u) ⁻¹' goodSet

noncomputable def Treal (u : ℝ) : ℝ := Real.tan (hReal (4 * u) / 2)

noncomputable def Sreal (u : ℝ) : ℝ := 1 + (Treal u) ^ 2

lemma isOpen_Uset : IsOpen Uset :=
  isOpen_goodSet.preimage (by fun_prop)

lemma zero_mem_Uset : (0 : ℝ) ∈ Uset := by
  simpa [Uset] using pi_div_two_mem_goodSet

lemma hReal_zero : hReal 0 = 0 := by
  simp [hReal, dottieInv_pi_div_two]

lemma Treal_zero : Treal 0 = 0 := by
  simp [Treal, hReal_zero]

lemma cos_half_hReal_pos {u : ℝ} (hu : u ∈ Uset) :
    0 < Real.cos (hReal (4 * u) / 2) := by
  simp only [Uset, goodSet, Set.mem_preimage, Set.mem_Ioo] at hu
  apply Real.cos_pos_of_mem_Ioo
  simp only [hReal, Set.mem_Ioo]
  constructor <;> linarith

lemma trig_one_add_sin_eq {u : ℝ} :
    1 + Real.sin (dottieInv (Real.pi / 2 + 4 * u)) =
      2 * (Real.cos (hReal (4 * u) / 2)) ^ 2 := by
  have h1 : dottieInv (Real.pi / 2 + 4 * u) = hReal (4 * u) + Real.pi / 2 := by
    simp [hReal]
  rw [h1, Real.sin_add_pi_div_two]
  have h2 : hReal (4 * u) = 2 * (hReal (4 * u) / 2) := by ring
  conv_lhs => rw [h2]
  rw [Real.cos_two_mul]
  ring

lemma Sreal_eq_inv_cos_sq {u : ℝ} (hu : u ∈ Uset) :
    Sreal u = ((Real.cos (hReal (4 * u) / 2)) ^ 2)⁻¹ := by
  have hc : Real.cos (hReal (4 * u) / 2) ≠ 0 := (cos_half_hReal_pos hu).ne'
  simp only [Sreal, Treal, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin (hReal (4 * u) / 2) ^ 2 + Real.cos (hReal (4 * u) / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  field_simp [hc]
  linarith

lemma hasDerivAt_hReal_four {u : ℝ} (hu : u ∈ Uset) :
    HasDerivAt (fun v => hReal (4 * v)) (2 * Sreal u) u := by
  have hd := hasDerivAt_dottieInv hu
  have haff : HasDerivAt (fun v : ℝ => Real.pi / 2 + 4 * v) 4 u := by
    simpa using (hasDerivAt_const u (Real.pi / 2)).fun_add
      ((hasDerivAt_const u (4 : ℝ)).fun_mul (hasDerivAt_id u))
  have hcomp : HasDerivAt (fun v : ℝ => dottieInv (Real.pi / 2 + 4 * v) - Real.pi / 2)
      ((1 + Real.sin (dottieInv (Real.pi / 2 + 4 * u)))⁻¹ * 4) u :=
    (hd.comp u haff).fun_sub (hasDerivAt_const u (Real.pi / 2)) |>.congr_deriv (by ring)
  refine hcomp.congr_deriv ?_
  rw [trig_one_add_sin_eq, Sreal_eq_inv_cos_sq hu]
  have hc : Real.cos (hReal (4 * u) / 2) ≠ 0 := (cos_half_hReal_pos hu).ne'
  field_simp [hc]
  ring

lemma hasDerivAt_Treal {u : ℝ} (hu : u ∈ Uset) :
    HasDerivAt Treal ((Sreal u) ^ 2) u := by
  have hh := hasDerivAt_hReal_four hu
  have hhalf : HasDerivAt (fun v => hReal (4 * v) / 2) (Sreal u) u := by
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh.div_const 2
  have hc : Real.cos (hReal (4 * u) / 2) ≠ 0 := (cos_half_hReal_pos hu).ne'
  have htan := (Real.hasDerivAt_tan hc).comp u hhalf
  refine htan.congr_deriv ?_
  rw [Sreal_eq_inv_cos_sq hu]
  ring

lemma contDiffOn_Treal (n : ℕ) : ContDiffOn ℝ n Treal Uset := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro u hu
    exact (hasDerivAt_Treal hu).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Uset]
    refine ⟨fun u hu => (hasDerivAt_Treal hu).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hEq : Set.EqOn (deriv Treal) (fun u => (1 + (Treal u) ^ 2) ^ 2) Uset := by
      intro u hu
      exact (hasDerivAt_Treal hu).deriv
    have hcd : ContDiffOn ℝ n (fun u => (1 + (Treal u) ^ 2) ^ 2) Uset :=
      (contDiffOn_const.add (ih.pow 2)).pow 2
    exact hcd.congr hEq

lemma contDiffAt_Treal (n : ℕ) : ContDiffAt ℝ n Treal 0 :=
  (contDiffOn_Treal n).contDiffAt (isOpen_Uset.mem_nhds zero_mem_Uset)

lemma contDiffAt_Sreal (n : ℕ) : ContDiffAt ℝ n Sreal 0 :=
  contDiffAt_const.add ((contDiffAt_Treal n).pow 2)

lemma iteratedDeriv_mul_div_factorial {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    iteratedDeriv k (f * g) 0 / (k.factorial : ℝ) =
      ∑ i ∈ Finset.range (k + 1),
        (iteratedDeriv i f 0 / (i.factorial : ℝ)) *
        (iteratedDeriv (k - i) g 0 / ((k - i).factorial : ℝ)) := by
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp hi
  have hch : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hi0 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hki0 : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk0, hi0, hki0]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (k - i) g 0 * hch

lemma iteratedDeriv_Treal_Sreal_zero (k : ℕ) :
    (iteratedDeriv k Treal 0 / (k.factorial : ℝ) =
      if k % 2 = 1 then (Tseq (k / 2) : ℝ) else 0) ∧
    (iteratedDeriv k Sreal 0 / (k.factorial : ℝ) =
      if k % 2 = 0 then (Sseq (k / 2) : ℝ) else 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hT : iteratedDeriv k Treal 0 / (k.factorial : ℝ) =
        if k % 2 = 1 then (Tseq (k / 2) : ℝ) else 0 := by
      cases k with
      | zero =>
        simp [Treal_zero]
      | succ m =>
        have hderiv : deriv Treal =ᶠ[nhds 0] Sreal * Sreal := by
          filter_upwards [isOpen_Uset.mem_nhds zero_mem_Uset] with u hu
          simpa [Pi.mul_apply, pow_two] using (hasDerivAt_Treal hu).deriv
        rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq]
        rw [Nat.factorial_succ]
        push_cast
        rw [div_mul_eq_div_div, div_right_comm]
        rw [iteratedDeriv_mul_div_factorial (contDiffAt_Sreal m) (contDiffAt_Sreal m)]
        have hsum_eq :
            ∑ i ∈ Finset.range (m + 1),
              (iteratedDeriv i Sreal 0 / (i.factorial : ℝ)) *
              (iteratedDeriv (m - i) Sreal 0 / ((m - i).factorial : ℝ)) =
            ∑ i ∈ Finset.range (m + 1),
              (if i % 2 = 0 then (Sseq (i / 2) : ℝ) else 0) *
              (if (m - i) % 2 = 0 then (Sseq ((m - i) / 2) : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [(ih i (by omega)).2, (ih (m - i) (by omega)).2]
        rw [hsum_eq]
        by_cases hm : m % 2 = 0
        · have hm1_odd : (m + 1) % 2 = 1 := by omega
          have hdiv : (m + 1) / 2 = m / 2 := by omega
          simp only [hm1_odd, ↓reduceIte, hdiv]
          set n := m / 2
          have hmn : m = 2 * n := by omega
          have hcollapse :
              ∑ i ∈ Finset.range (m + 1),
                (if i % 2 = 0 then (Sseq (i / 2) : ℝ) else 0) *
                (if (m - i) % 2 = 0 then (Sseq ((m - i) / 2) : ℝ) else 0) =
              ∑ j ∈ Finset.range (n + 1), (Sseq j : ℝ) * (Sseq (n - j) : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun i => i % 2 = 0)]
            have hz : ∑ i ∈ (Finset.range (m + 1)).filter (fun i => ¬ i % 2 = 0),
                (if i % 2 = 0 then (Sseq (i / 2) : ℝ) else 0) *
                (if (m - i) % 2 = 0 then (Sseq ((m - i) / 2) : ℝ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_filter] at hi; simp [hi.2]
            rw [hz, add_zero]
            refine Finset.sum_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
            · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨2 * j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_range] at hi
              have h1 : (m - i) % 2 = 0 := by omega
              have h2 : (m - i) / 2 = n - i / 2 := by omega
              simp only [hi.2, h1, ↓reduceIte, h2]
          rw [hcollapse]
          have hrec : ((2 * (n : ℚ) + 1) * Tseq n : ℝ) =
              ∑ j ∈ Finset.range (n + 1), (Sseq j : ℝ) * (Sseq (n - j) : ℝ) := by
            have := congr_arg (Rat.cast (K := ℝ)) (Tseq_mul_odd n)
            simpa using this
          rw [← hrec]
          have hcast : ((m : ℝ) + 1) = (2 * (n : ℝ) + 1) := by
            rw [hmn]; push_cast; ring
          push_cast
          rw [hcast, mul_div_cancel_left₀ _ (by positivity)]
        · have hm1_even : (m + 1) % 2 ≠ 1 := by omega
          simp only [hm1_even, ↓reduceIte]
          have hzero : ∑ i ∈ Finset.range (m + 1),
              (if i % 2 = 0 then (Sseq (i / 2) : ℝ) else 0) *
              (if (m - i) % 2 = 0 then (Sseq ((m - i) / 2) : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [Finset.mem_range] at hi
            by_cases hi0 : i % 2 = 0
            · have h2 : (m - i) % 2 ≠ 0 := by omega
              simp [hi0, h2]
            · simp [hi0]
          rw [hzero, zero_div]
    have hS : iteratedDeriv k Sreal 0 / (k.factorial : ℝ) =
        if k % 2 = 0 then (Sseq (k / 2) : ℝ) else 0 := by
      have hSeq : Sreal = (fun _ => (1 : ℝ)) + fun u => Treal u * Treal u := by
        ext u; simp [Sreal, pow_two]
      cases k with
      | zero =>
        simp [Sreal, Treal_zero, Sseq_zero]
      | succ m =>
        rw [hSeq, iteratedDeriv_add (contDiffAt_const) ((contDiffAt_Treal _).mul (contDiffAt_Treal _))]
        rw [iteratedDeriv_const]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have hmul_eq : (fun u => Treal u * Treal u) = Treal * Treal := rfl
        rw [hmul_eq, iteratedDeriv_mul_div_factorial (contDiffAt_Treal _) (contDiffAt_Treal _)]
        have hsum_eq :
            ∑ i ∈ Finset.range (m + 1 + 1),
              (iteratedDeriv i Treal 0 / (i.factorial : ℝ)) *
              (iteratedDeriv (m + 1 - i) Treal 0 / ((m + 1 - i).factorial : ℝ)) =
            ∑ i ∈ Finset.range (m + 1 + 1),
              (if i % 2 = 1 then (Tseq (i / 2) : ℝ) else 0) *
              (if (m + 1 - i) % 2 = 1 then (Tseq ((m + 1 - i) / 2) : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have h1 : iteratedDeriv i Treal 0 / (i.factorial : ℝ) =
              if i % 2 = 1 then (Tseq (i / 2) : ℝ) else 0 := by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
            · exact hT
            · exact (ih i hlt).1
          have h2 : iteratedDeriv (m + 1 - i) Treal 0 / ((m + 1 - i).factorial : ℝ) =
              if (m + 1 - i) % 2 = 1 then (Tseq ((m + 1 - i) / 2) : ℝ) else 0 := by
            by_cases hi0 : i = 0
            · subst hi0; simpa using hT
            · exact (ih (m + 1 - i) (by omega)).1
          rw [h1, h2]
        rw [hsum_eq]
        by_cases hk : (m + 1) % 2 = 0
        · simp only [hk, ↓reduceIte]
          set n := (m + 1) / 2 - 1
          have hmn : m + 1 = 2 * (n + 1) := by omega
          have hdiv : (m + 1) / 2 = n + 1 := by omega
          rw [hdiv]
          have hrec : (Sseq (n + 1) : ℝ) =
              ∑ j ∈ Finset.range (n + 1), (Tseq j : ℝ) * (Tseq (n - j) : ℝ) := by
            have := congr_arg (Rat.cast (K := ℝ)) (Sseq_succ n)
            simpa using this
          rw [hrec]
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1 + 1)) (fun i => i % 2 = 1)]
          have hz : ∑ i ∈ (Finset.range (m + 1 + 1)).filter (fun i => ¬ i % 2 = 1),
              (if i % 2 = 1 then (Tseq (i / 2) : ℝ) else 0) *
              (if (m + 1 - i) % 2 = 1 then (Tseq ((m + 1 - i) / 2) : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_filter] at hi; simp [hi.2]
          rw [hz, add_zero]
          refine Finset.sum_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨2 * j + 1, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi
            have h1 : (m + 1 - i) % 2 = 1 := by omega
            have h2 : (m + 1 - i) / 2 = n - i / 2 := by omega
            simp only [hi.2, h1, ↓reduceIte, h2]
        · simp only [hk, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hi1 : i % 2 = 1
          · have h2 : (m + 1 - i) % 2 ≠ 1 := by omega
            simp [hi1, h2]
          · simp [hi1]
    exact ⟨hT, hS⟩

lemma iteratedDeriv_comp_const_mul_eq (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv m (fun u => f (c * u)) x = c ^ m * iteratedDeriv m f (c * x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun u => f (c * u)) =
        fun u => c ^ m * iteratedDeriv m f (c * u) := funext ih
    rw [hfun, deriv_const_mul_field, deriv_comp_mul_left c (iteratedDeriv m f) x]
    ring

lemma iteratedDeriv_dottieInv_pi_div_two (n : ℕ) :
    iteratedDeriv (2 * n + 1) dottieInv (Real.pi / 2) / ((2 * n + 1).factorial : ℝ) =
      ((Sseq n / ((2 * n + 1 : ℚ) * (2 : ℚ) ^ (4 * n + 1)) : ℚ) : ℝ) := by
  have h1 : deriv (fun v => hReal (4 * v)) =ᶠ[nhds 0] fun v => 2 * Sreal v := by
    filter_upwards [isOpen_Uset.mem_nhds zero_mem_Uset] with u hu
    exact (hasDerivAt_hReal_four hu).deriv
  have h2 : iteratedDeriv (2 * n + 1) (fun v => hReal (4 * v)) 0 =
      2 * iteratedDeriv (2 * n) Sreal 0 := by
    rw [iteratedDeriv_succ', h1.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  have h3 : iteratedDeriv (2 * n + 1) (fun v => hReal (4 * v)) 0 =
      4 ^ (2 * n + 1) * iteratedDeriv (2 * n + 1) hReal 0 := by
    simpa using iteratedDeriv_comp_const_mul_eq (2 * n + 1) 4 hReal 0
  have h4 : iteratedDeriv (2 * n + 1) hReal 0 =
      iteratedDeriv (2 * n + 1) dottieInv (Real.pi / 2) := by
    have hsub : hReal = (fun x => dottieInv (Real.pi / 2 + x)) - (fun _ => Real.pi / 2) := rfl
    rw [hsub]
    have hdiff : ContDiffAt ℝ ((2 * n + 1 : ℕ) : WithTop ℕ∞)
        (fun x => dottieInv (Real.pi / 2 + x)) 0 := by
      have hscale : (fun x => dottieInv (Real.pi / 2 + x)) =
          fun x => hReal (4 * (x / 4)) + Real.pi / 2 := by
        ext x; simp [hReal]; ring_nf
      rw [hscale]
      have hcd : ContDiffOn ℝ ((2 * n + 1 : ℕ) : WithTop ℕ∞) (fun v => hReal (4 * v)) Uset := by
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Uset]
        refine ⟨fun u hu => (hasDerivAt_hReal_four hu).differentiableAt.differentiableWithinAt,
          fun h => by exfalso; exact absurd h (WithTop.coe_ne_top), ?_⟩
        have hEq : Set.EqOn (deriv fun v => hReal (4 * v)) (fun u => 2 * Sreal u) Uset :=
          fun u hu => (hasDerivAt_hReal_four hu).deriv
        exact (contDiffOn_const.mul (contDiffOn_const.add ((contDiffOn_Treal (2 * n)).pow 2))).congr hEq
      have hcd0 : ContDiffAt ℝ ((2 * n + 1 : ℕ) : WithTop ℕ∞) (fun v => hReal (4 * v)) 0 :=
        hcd.contDiffAt (isOpen_Uset.mem_nhds zero_mem_Uset)
      have hdiv4 : ContDiffAt ℝ ((2 * n + 1 : ℕ) : WithTop ℕ∞) (fun x : ℝ => x / 4) (0 : ℝ) := by
        fun_prop
      have hcomp := ContDiffAt.comp (0 : ℝ) (by simpa using hcd0) hdiv4
      exact hcomp.add contDiffAt_const
    rw [iteratedDeriv_sub hdiff contDiffAt_const, iteratedDeriv_const]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    simp [iteratedDeriv_comp_const_add]
  have hS := (iteratedDeriv_Treal_Sreal_zero (2 * n)).2
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp only [hmod, ↓reduceIte, hdiv] at hS
  have hfac : ((2 * n + 1).factorial : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h4eq : (4 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ (4 * n + 1) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul]
    have : 2 * (2 * n + 1) = 1 + (4 * n + 1) := by omega
    rw [this, pow_add, pow_one]
  have hcomb : 4 ^ (2 * n + 1) * iteratedDeriv (2 * n + 1) dottieInv (Real.pi / 2) =
      2 * iteratedDeriv (2 * n) Sreal 0 := by
    rw [← h4, ← h3, h2]
  have h2n1ne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfacne : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have h2ne : (2 : ℝ) ^ (4 * n + 1) ≠ 0 := by positivity
  push_cast
  rw [hfac]
  have hval : iteratedDeriv (2 * n) Sreal 0 = (Sseq n : ℝ) * ((2 * n).factorial : ℝ) := by
    rwa [div_eq_iff hfacne] at hS
  rw [hval, h4eq] at hcomb
  have hfin : iteratedDeriv (2 * n + 1) dottieInv (Real.pi / 2) =
      (Sseq n : ℝ) * ((2 * n).factorial : ℝ) / (2 : ℝ) ^ (4 * n + 1) := by
    rw [eq_div_iff h2ne]
    linarith
  rw [hfin]
  field_simp [h2n1ne, hfacne, h2ne]
  push_cast
  ring

/-!
## Part 4: Combining everything
-/

lemma kaplanRealCoeff_eq_rat (n : ℕ) :
    kaplanRealCoeff n =
      (((if n = 0 then (1 / 2 : ℚ) else 0) +
        (-1 / 2 : ℚ) ^ (2 * n + 1) * PowerSeries.coeff (2 * n + 1) revSinPlusX : ℚ) : ℝ) := by
  unfold kaplanRealCoeff
  have h := iteratedDeriv_dottieInv_pi_div_two n
  rw [← coeff_revSinPlusX_odd n] at h
  rw [div_mul_eq_mul_div, mul_div_assoc, h]
  split_ifs <;> push_cast <;> rfl

lemma a306254_eq_den (n : ℕ) :
    a306254 n =
      ((if n = 0 then (1 / 2 : ℚ) else 0) +
        (-1 / 2 : ℚ) ^ (2 * n + 1) * PowerSeries.coeff (2 * n + 1) revSinPlusX).den := by
  unfold a306254
  set q : ℚ := (if n = 0 then (1 / 2 : ℚ) else 0) +
    (-1 / 2 : ℚ) ^ (2 * n + 1) * PowerSeries.coeff (2 * n + 1) revSinPlusX
  have hex : ∃ r : ℚ, (r : ℝ) = kaplanRealCoeff n := ⟨q, (kaplanRealCoeff_eq_rat n).symm⟩
  rw [dif_pos hex]
  have hq : hex.choose = q :=
    Rat.cast_injective (hex.choose_spec.trans (kaplanRealCoeff_eq_rat n))
  rw [hq]

lemma main_proof :
    ∀ n : ℕ, (a362406 n : ℚ) = 2 * (a306254 n : ℚ) / (4 : ℚ) ^ (n + 1) := by
  intro n
  cases n with
  | zero =>
    have hq0 : PowerSeries.coeff 1 revSinPlusX = 1 / 2 := by
      have h := coeff_revSinPlusX_odd 0
      simpa [Sseq_zero] using h
    have ha : a362406 0 = 2 := by
      unfold a362406
      rw [show 2 * 0 + 1 = 1 from rfl, hq0]
      norm_num
    have hb : a306254 0 = 4 := by
      rw [a306254_eq_den 0]
      simp only [↓reduceIte, mul_zero, zero_add, hq0]
      norm_num
    rw [ha, hb]
    norm_num
  | succ m =>
    set n := m + 1
    set q : ℚ := PowerSeries.coeff (2 * n + 1) revSinPlusX
    have hq_eq : q = Sseq n / (((2 * n + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (4 * n + 1)) := by
      simpa [q] using coeff_revSinPlusX_odd n
    have hval : HasVal2 (Sseq n) (s2 (3 * n + 1) - 1) := (hasVal2_Sseq_Tseq n).1
    have hle : s2 (3 * n + 1) - 1 ≤ 4 * n + 1 := by
      have := s2_le_self (3 * n + 1)
      omega
    have hodd_q : Odd q.num := by
      rw [hq_eq]
      exact odd_num_of_hasVal2_div_two_pow hval hle ⟨n, rfl⟩
    have hkap : a306254 n = 2 ^ (2 * n + 1) * a362406 n := by
      rw [a306254_eq_den n]
      have hne0 : n ≠ 0 := Nat.succ_ne_zero m
      simp only [hne0, ↓reduceIte, zero_add]
      have hpow : (-1 / 2 : ℚ) ^ (2 * n + 1) * q = (-q) / (2 : ℚ) ^ (2 * n + 1) := by
        have hneg : (-1 / 2 : ℚ) = -(1 / 2 : ℚ) := by norm_num
        rw [hneg, Odd.neg_pow ⟨n, rfl⟩, one_div_pow]
        ring
      rw [hpow, den_neg_div_two_pow q hodd_q (2 * n + 1)]
      rfl
    rw [hkap]
    push_cast
    have h4 : (4 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ (2 * n + 1) := by
      have h42 : (4 : ℚ) = 2 ^ 2 := by norm_num
      rw [h42, ← pow_mul]
      have : 2 * (n + 1) = 1 + (2 * n + 1) := by omega
      rw [this, pow_add, pow_one]
    rw [h4]
    have h2ne : (2 : ℚ) ^ (2 * n + 1) ≠ 0 := by positivity
    field_simp [h2ne]

end OMA.S_oeis_a362406_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a362406.main :=
  OMA.S_oeis_a362406_proof.main_proof
