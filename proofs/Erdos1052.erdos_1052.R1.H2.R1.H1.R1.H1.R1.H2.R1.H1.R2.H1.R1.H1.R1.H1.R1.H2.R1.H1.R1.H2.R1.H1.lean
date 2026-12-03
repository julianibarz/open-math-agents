import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
/- References:
Open Math Agents contributors, unitary perfect balance equation and valuation bound, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private lemma descendIndices (P : ℕ → Prop) {m : ℕ} (hm : P m)
    (step : ∀ i < m, P (i + 1) → P i) : ∀ i ≤ m, P i := by
  induction m with
  | zero => intro i hi; simpa [Nat.eq_zero_of_le_zero hi] using hm
  | succ m ih =>
    intro i hi
    rcases lt_or_eq_of_le hi with hl | rfl
    · exact ih (step m (by omega) hm) (fun j hj => step j (by omega)) i (by omega)
    · exact hm

private lemma increasingPrefix {p : ℕ → ℕ} {m : ℕ}
    (step : ∀ i < m, p i < p (i + 1)) {j : ℕ} (hj : j ≤ m) :
    ∀ i < j, p i < p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
    · exact lt_trans (ih (by omega) i hl) (step j (by omega))
    · exact step i (by omega)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro n a q H ha hn hsquare hq hqn hqmod m p h hpath hstep
  have hn0 := hn.2.ne'
  let F := fun r : ℕ => 1 + r ^ n.factorization r
  have hprod : ∏ r ∈ n.primeFactors, F r = 2 * n := prod_eq_two_mul hn
  have component (r : ℕ) (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ n) :
      F r = r + 1 := by
    have hpos := hr.factorization_pos_of_dvd hn0 hd
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro hle
      have heq := (hsquare r).mp ⟨hr, by omega, (hr.pow_dvd_iff_le_factorization hn0).2 hle⟩
      omega
    simp [F, show n.factorization r = 1 by omega, Nat.add_comm]
  have closePrime (r : ℕ) (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ n) :
      r ∣ n ∧ r + 1 ∣ 2 * n := by
    refine ⟨hd, ?_⟩
    rw [← hprod, ← component r hr hr3 hd]
    exact dvd_prod_of_mem F (Nat.mem_primeFactors.mpr ⟨hr, hd, hn0⟩)
  have removeTwo (r : ℕ) (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ 2 * n) : r ∣ n := by
    exact (hr.dvd_mul.mp hd).resolve_left (fun h2 => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega)
  have down (t : ℕ) (path : Relation.ReflTransGen
      (fun u v : ℕ => v ∈ (u + 1).primeFactors.filter (3 < ·)) q t) :
      t ∣ n ∧ t + 1 ∣ 2 * n := by
    induction path with
    | refl => exact closePrime q hq (by have := hq.two_le; omega) hqn
    | @tail u v _ edge ih =>
      obtain ⟨hv, hv3⟩ := mem_filter.mp edge
      have hvp := Nat.prime_of_mem_primeFactors hv
      exact closePrime v hvp hv3 (removeTwo v hvp hv3 ((Nat.dvd_of_mem_primeFactors hv).trans ih.2))
  have hall : ∀ i ≤ m, p i ∣ n ∧ p i + 1 ∣ 2 * n := by
    apply descendIndices (fun i => p i ∣ n ∧ p i + 1 ∣ 2 * n) (down _ hpath)
    intro i hi hnext
    obtain ⟨hp, _, hmod, _, _, _, _, heq⟩ := hstep i hi
    have hgt : 3 < p i := by have := hp.two_le; omega
    have hd : p i ∣ p (i + 1) + 1 := ⟨2 ^ h i, by rw [heq, mul_comm]⟩
    exact closePrime _ hp hgt (removeTwo _ hp hgt (hd.trans hnext.2))
  refine ⟨hall, ?_⟩
  have inc : ∀ i < m, p i < p (i + 1) := by
    intro i hi
    obtain ⟨hp, _, _, _, hpos, _, _, heq⟩ := hstep i hi
    have hpow : 2 ^ 1 ≤ 2 ^ h i := Nat.pow_le_pow_right (by decide) hpos
    have hh := Nat.mul_le_mul_right (p i) hpow
    simp only [pow_one] at hh
    have := hp.two_le
    omega
  let f := fun i => p (i + 1)
  have inj : Set.InjOn f ↑(range m) := by
    intro i hi j hj he
    change p (i + 1) = p (j + 1) at he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_trichotomy i j with hl | heq | hg
    · have := increasingPrefix inc (j := j + 1) (by omega) (i + 1) (by omega)
      omega
    · exact heq
    · have := increasingPrefix inc (j := i + 1) (by omega) (j + 1) (by omega)
      omega
  have sub : (range m).image f ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    have hl := mem_range.mp hi
    exact Nat.mem_primeFactors.mpr ⟨(hstep i hl).2.1, (hall (i+1) (by omega)).1, hn0⟩
  have dvdF : ∀ i ∈ range m, 2 ^ h i ∣ F (f i) := by
    intro i hi
    have hl := mem_range.mp hi
    obtain ⟨_, hp, _, hmod, _, _, _, heq⟩ := hstep i hl
    have hg : 3 < p (i+1) := by have := hp.two_le; omega
    change 2 ^ h i ∣ F (p (i+1))
    rw [component _ hp hg (hall (i+1) (by omega)).1, heq]
    exact dvd_mul_right _ _
  have hd : 2 ^ (∑ i ∈ range m, h i) ∣ 2 * n := by
    rw [← hprod, ← prod_pow_eq_pow_sum]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ F sub)
    rw [prod_image inj]
    exact prod_dvd_prod_of_dvd _ _ dvdF
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hd
  rw [padicValNat.mul (by decide) hn0, padicValNat_self] at hle
  omega
