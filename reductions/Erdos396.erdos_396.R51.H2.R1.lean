import OMAReductions.R_Erdos396_erdos_396_R51
import Mathlib

/-!
Above the cube-root cutoff and for `p > 2 * k`, a prime dividing the
descending window cannot use the units digit. Its only possible carry is
at `p ^ 2`. Above the square-root cutoff this carry is impossible as well.
-/

namespace OMA.R_Erdos396_erdos_396_R51_H2_R1

open Finset

/-- The carry inequality in the cube-root range is a squarefreeness and
single-remainder test at each prime dividing the window. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → 2 * k < p → n + n < p ^ 3 →
    (((n.descFactorial (k + 1)).factorization p ≤
      ((Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card) ↔
    (¬ p ∣ n.descFactorial (k + 1) ∨
      (¬ p ^ 2 ∣ n.descFactorial (k + 1)) ∧ p ^ 2 ≤ n % p ^ 2 + n % p ^ 2))

/-- Find a single aligned endpoint passing the original test below the
cutoff and the local remainder test above it. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → (p ≤ 2 * k ∨ p ^ 3 ≤ n + n) →
      (n.descFactorial (k + 1)).factorization p ≤
        ((Ico 1 (Nat.log p (n + n) + 1)).filter
          (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → 2 * k < p → n + n < p ^ 3 →
      ¬ p ∣ n.descFactorial (k + 1) ∨
        (¬ p ^ 2 ∣ n.descFactorial (k + 1)) ∧ p ^ 2 ≤ n % p ^ 2 + n % p ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R51.H2 := by
  intro hlocal hwitness k
  obtain ⟨n, hkn, halign, hlow, hhigh⟩ := hwitness k
  refine ⟨n, hkn, halign, fun p hp hwidth => ?_⟩
  by_cases hcut : p ≤ 2 * k ∨ p ^ 3 ≤ n + n
  · exact hlow p hp hwidth hcut
  · have hunit : 2 * k < p := by omega
    have hcube : n + n < p ^ 3 := by omega
    exact (hlocal k n p hkn hp hunit hcube).mpr (hhigh p hp hwidth hunit hcube)

end OMA.R_Erdos396_erdos_396_R51_H2_R1
