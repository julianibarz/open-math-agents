import OMAReductions.R_oeis_a360930_R1

-- Step H1 of reduction oeis-a360930.R1 (reductions/oeis-a360930.R1.lean)
-- Credit: @julianibarz

namespace OMA.R_oeis_a360930_R1

private def noDiv6 (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d =>
    if Nat.blt p (d * d) then true
    else if Nat.beq (p % d) 0 then false
    else if Nat.beq (p % (d + 2)) 0 then false
    else if Nat.beq (p % (d + 6)) 0 then false
    else if Nat.beq (p % (d + 8)) 0 then false
    else noDiv6 p f (d + 12)

private def isPrimeB (p : ℕ) : Bool :=
  if Nat.beq p 2 || Nat.beq p 3 then true
  else Nat.ble 5 p && !Nat.beq (p % 2) 0 && !Nat.beq (p % 3) 0 && noDiv6 p 60 5

private theorem noDiv6_sound (p : ℕ) : ∀ f d, noDiv6 p f d = true → d % 6 = 5 →
    ∀ m, d ≤ m → m * m ≤ p → (m % 6 = 5 ∨ m % 6 = 1) → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv6] at h
  | succ f ih =>
    intro d h hd m hdm hmm hm6 hdiv
    simp only [noDiv6] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        by_cases h3 : Nat.beq (p % (d + 2)) 0 = true
        · rw [if_pos h3] at h; exact Bool.false_ne_true h
        · rw [if_neg h3] at h
          by_cases h4 : Nat.beq (p % (d + 6)) 0 = true
          · rw [if_pos h4] at h; exact Bool.false_ne_true h
          · rw [if_neg h4] at h
            by_cases h5 : Nat.beq (p % (d + 8)) 0 = true
            · rw [if_pos h5] at h; exact Bool.false_ne_true h
            · rw [if_neg h5] at h
              by_cases heq1 : m = d
              · subst heq1
                exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
              · by_cases heq2 : m = d + 2
                · subst heq2
                  exact h3 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
                · by_cases heq3 : m = d + 6
                  · subst heq3
                    exact h4 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
                  · by_cases heq4 : m = d + 8
                    · subst heq4
                      exact h5 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
                    · have hmge : d + 12 ≤ m := by omega
                      exact ih (d + 12) h (by omega) m hmge hmm hm6 hdiv

private theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  unfold isPrimeB at h
  by_cases h23 : (Nat.beq p 2 || Nat.beq p 3) = true
  · simp only [Bool.or_eq_true, Nat.beq_eq] at h23
    rcases h23 with rfl | rfl <;> decide
  · rw [if_neg h23] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
    obtain ⟨⟨⟨h5, hp2⟩, hp3⟩, hnd⟩ := h
    by_contra hnp
    have hp1 : p ≠ 1 := by omega
    have hmp := Nat.minFac_prime hp1
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hdvd := Nat.minFac_dvd p
    have hm2 : p.minFac ≠ 2 := by
      intro he; rw [he] at hdvd; have h0 : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd; rw [h0] at hp2; exact absurd hp2 (by decide)
    have hm3 : p.minFac ≠ 3 := by
      intro he; rw [he] at hdvd; have h0 : p % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd; rw [h0] at hp3; exact absurd hp3 (by decide)
    have hm_ge2 := hmp.two_le
    have hm_nd2 : ¬ 2 ∣ p.minFac := by
      intro hd; rcases hmp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    have hm_nd3 : ¬ 3 ∣ p.minFac := by
      intro hd; rcases hmp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hm5 : 5 ≤ p.minFac := by omega
    have hm6 : p.minFac % 6 = 5 ∨ p.minFac % 6 = 1 := by omega
    exact noDiv6_sound p 60 5 hnd (by decide) p.minFac hm5 (by rw [← pow_two]; exact hsq) hm6 hdvd

private def checkOdd (n q : ℕ) : Bool :=
  Nat.blt (q * (q - 1)) n && isPrimeB q && isPrimeB (n - q * (q - 1))

private def checkOddList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q :: qs => checkOdd n q && checkOddList (n + 2) qs

private theorem checkOdd_sound (n q : ℕ) (h : checkOdd n q = true) :
    OMA.S_oeis_a360930.Expressible n := by
  simp only [checkOdd, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hlt, hq⟩, hp⟩ := h
  exact ⟨n - q * (q - 1), q, isPrimeB_sound _ hp, isPrimeB_sound _ hq, by omega⟩

private theorem checkOddList_sound : ∀ (l : List ℕ) (n : ℕ), checkOddList n l = true →
    ∀ i, i < l.length → OMA.S_oeis_a360930.Expressible (n + 2 * i) := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons q qs ih =>
    intro n h i hi
    simp only [checkOddList, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using checkOdd_sound n q h.1
    | succ i =>
      have hres := ih (n + 2) h.2 i (by simpa using hi)
      rwa [show n + 2 + 2 * i = n + 2 * (i + 1) by omega] at hres

private def w0 : List ℕ := [877, 797, 787, 857, 563, 859, 857, 863, 823, 853, 863, 877, 877, 857, 823, 877, 827, 859, 863, 863, 823, 857, 821, 877, 743]
private def w1 : List ℕ := [857, 877, 859, 863, 673, 863, 857, 877, 877, 701, 859, 877, 863, 853, 821, 857, 859, 877, 743, 733, 863, 827, 751, 859, 773]
private def w2 : List ℕ := [877, 877, 863, 877, 853, 809, 877, 821, 857, 853, 863, 821, 859, 877, 743, 877, 877, 857, 859, 823, 863, 727, 863, 857, 733]
private def w3 : List ℕ := [877, 857, 853, 823, 701, 829, 859, 863, 859, 863, 683, 757, 877, 863, 811, 859, 839, 877, 863, 701, 877, 877, 827, 757, 863]
private def w4 : List ℕ := [863, 877, 877, 863, 661, 829, 809, 877, 877, 863, 811, 827, 863, 877, 853, 863, 877, 877, 857, 751, 853, 839, 877, 877, 863]
private def w5 : List ℕ := [859, 859, 863, 877, 863, 839, 877, 859, 857, 811, 877, 857, 859, 863, 761, 859, 827, 863, 859, 863, 863, 739, 853, 863, 853]
private def w6 : List ℕ := [877, 839, 853, 857, 821, 877, 877, 863, 859, 853, 809, 877, 863, 719, 751, 877, 857, 859, 877, 863, 859, 839, 827, 877, 761]
private def w7 : List ℕ := [863, 751, 857, 863, 811, 859, 677, 877, 809, 773, 877, 829, 797, 829, 863, 863, 877, 827, 863, 811, 829, 857, 877, 877, 863]
private def w8 : List ℕ := [811, 857, 761, 823, 823, 857, 811, 877, 863, 661, 877, 827, 877, 857, 821, 877, 857, 863, 877, 823, 863, 811, 863, 857, 853]
private def w9 : List ℕ := [827, 857, 877, 877, 761, 823, 811, 863, 877, 821, 863, 859, 859, 857, 631, 877, 827, 829, 877, 743, 877, 877, 863, 877, 863]
private def w10 : List ℕ := [839, 859, 857, 863, 823, 811, 857, 859, 823, 821, 877, 877, 809, 853, 863, 857, 829, 877, 863, 853, 877, 857, 859, 859, 863]
private def w11 : List ℕ := [853, 859, 863, 877, 823, 863, 811, 877, 839, 853, 877, 809, 859, 877, 701, 859, 859, 821, 829, 863, 827, 769, 877, 677, 643]
private def w12 : List ℕ := [829, 827, 823, 863, 821, 877, 877, 857, 877, 853, 827, 877, 877, 857, 823, 877, 839, 829, 877, 773, 859, 859, 863, 877, 863]
private def w13 : List ℕ := [863, 877, 863, 857, 853, 863, 839, 877, 859, 773, 823, 857, 821, 877, 823, 857, 619, 857, 863, 823, 863, 809, 877, 877, 773]
private def w14 : List ℕ := [769, 877, 863, 877, 821, 857, 859, 853, 683, 673, 859, 857, 877, 859, 863, 811, 877, 839, 859, 853, 827, 859, 839, 827, 853]
private def w15 : List ℕ := [863, 857, 859, 877, 863, 877, 877, 863, 877, 761, 821, 877, 877, 773, 853, 863, 827, 853, 877, 761, 877, 757, 863, 787, 811]
private def w16 : List ℕ := [863, 769, 877, 863, 823, 859, 857, 853, 859, 863, 811, 857, 857, 859, 863, 827, 811, 877, 863, 673, 859, 839, 877, 827, 863]
private def w17 : List ℕ := [877, 859, 857, 757, 863, 797, 877, 857, 773, 661, 863, 797, 859, 877, 863, 859, 877, 587, 829, 853, 827, 877, 859, 863, 823]
private def w18 : List ℕ := [829, 839, 877, 877, 773, 877, 827, 863, 877, 853, 857, 787, 877, 839, 853, 877, 857, 859, 857, 863, 877, 877, 857, 877, 853]
private def w19 : List ℕ := [827, 859, 863, 809, 823, 877, 809, 823, 877, 743, 829, 877, 863, 877, 743, 857, 877, 877, 839, 853, 863, 857, 877, 877, 821]
private theorem ok0 : checkOddList 772279 w0 = true := rfl
private theorem ok1 : checkOddList 772329 w1 = true := rfl
private theorem ok2 : checkOddList 772379 w2 = true := rfl
private theorem ok3 : checkOddList 772429 w3 = true := rfl
private theorem ok4 : checkOddList 772479 w4 = true := rfl
private theorem ok5 : checkOddList 772529 w5 = true := rfl
private theorem ok6 : checkOddList 772579 w6 = true := rfl
private theorem ok7 : checkOddList 772629 w7 = true := rfl
private theorem ok8 : checkOddList 772679 w8 = true := rfl
private theorem ok9 : checkOddList 772729 w9 = true := rfl
private theorem ok10 : checkOddList 772779 w10 = true := rfl
private theorem ok11 : checkOddList 772829 w11 = true := rfl
private theorem ok12 : checkOddList 772879 w12 = true := rfl
private theorem ok13 : checkOddList 772929 w13 = true := rfl
private theorem ok14 : checkOddList 772979 w14 = true := rfl
private theorem ok15 : checkOddList 773029 w15 = true := rfl
private theorem ok16 : checkOddList 773079 w16 = true := rfl
private theorem ok17 : checkOddList 773129 w17 = true := rfl
private theorem ok18 : checkOddList 773179 w18 = true := rfl
private theorem ok19 : checkOddList 773229 w19 = true := rfl

end OMA.R_oeis_a360930_R1

open OMA.R_oeis_a360930_R1

theorem OMA.solution : OMA.R_oeis_a360930_R1.H1 := by
  intro n hodd hgt hle
  set k := (n - 772279) / 2
  have hn : n = 772279 + 2 * k := by omega
  have hk : k < 500 := by omega
  set c := k / 25
  set r := k % 25
  have hc : c < 20 := by omega
  have hr : r < 25 := by omega
  have hkr : k = 25 * c + r := by omega
  rw [hn, hkr]
  interval_cases c
  · simpa [show 772279 + 2 * (25 * 0 + r) = 772279 + 2 * r by omega] using checkOddList_sound w0 772279 ok0 r hr
  · simpa [show 772279 + 2 * (25 * 1 + r) = 772329 + 2 * r by omega] using checkOddList_sound w1 772329 ok1 r hr
  · simpa [show 772279 + 2 * (25 * 2 + r) = 772379 + 2 * r by omega] using checkOddList_sound w2 772379 ok2 r hr
  · simpa [show 772279 + 2 * (25 * 3 + r) = 772429 + 2 * r by omega] using checkOddList_sound w3 772429 ok3 r hr
  · simpa [show 772279 + 2 * (25 * 4 + r) = 772479 + 2 * r by omega] using checkOddList_sound w4 772479 ok4 r hr
  · simpa [show 772279 + 2 * (25 * 5 + r) = 772529 + 2 * r by omega] using checkOddList_sound w5 772529 ok5 r hr
  · simpa [show 772279 + 2 * (25 * 6 + r) = 772579 + 2 * r by omega] using checkOddList_sound w6 772579 ok6 r hr
  · simpa [show 772279 + 2 * (25 * 7 + r) = 772629 + 2 * r by omega] using checkOddList_sound w7 772629 ok7 r hr
  · simpa [show 772279 + 2 * (25 * 8 + r) = 772679 + 2 * r by omega] using checkOddList_sound w8 772679 ok8 r hr
  · simpa [show 772279 + 2 * (25 * 9 + r) = 772729 + 2 * r by omega] using checkOddList_sound w9 772729 ok9 r hr
  · simpa [show 772279 + 2 * (25 * 10 + r) = 772779 + 2 * r by omega] using checkOddList_sound w10 772779 ok10 r hr
  · simpa [show 772279 + 2 * (25 * 11 + r) = 772829 + 2 * r by omega] using checkOddList_sound w11 772829 ok11 r hr
  · simpa [show 772279 + 2 * (25 * 12 + r) = 772879 + 2 * r by omega] using checkOddList_sound w12 772879 ok12 r hr
  · simpa [show 772279 + 2 * (25 * 13 + r) = 772929 + 2 * r by omega] using checkOddList_sound w13 772929 ok13 r hr
  · simpa [show 772279 + 2 * (25 * 14 + r) = 772979 + 2 * r by omega] using checkOddList_sound w14 772979 ok14 r hr
  · simpa [show 772279 + 2 * (25 * 15 + r) = 773029 + 2 * r by omega] using checkOddList_sound w15 773029 ok15 r hr
  · simpa [show 772279 + 2 * (25 * 16 + r) = 773079 + 2 * r by omega] using checkOddList_sound w16 773079 ok16 r hr
  · simpa [show 772279 + 2 * (25 * 17 + r) = 773129 + 2 * r by omega] using checkOddList_sound w17 773129 ok17 r hr
  · simpa [show 772279 + 2 * (25 * 18 + r) = 773179 + 2 * r by omega] using checkOddList_sound w18 773179 ok18 r hr
  · simpa [show 772279 + 2 * (25 * 19 + r) = 773229 + 2 * r by omega] using checkOddList_sound w19 773229 ok19 r hr
