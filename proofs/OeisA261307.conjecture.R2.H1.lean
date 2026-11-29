import OMAReductions.R_OeisA261307_conjecture_R2

-- Step H1 of reduction OeisA261307.conjecture.R2 (reductions/OeisA261307.conjecture.R2.lean)
-- Credit: @julianibarz

/-! The first nonunit jump leaves enough height to reach any possible least factor. -/

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2.H1 := by
  intro q x hq hx hxq hfree hg
  dsimp only
  have nine_mul_le (t : ℕ) (ht : t ^ 2 ≤ 8 * q + 7) : 9 * t ≤ q := by
    have hsquare : (9 * t) ^ 2 ≤ q ^ 2 := by
      calc
        (9 * t) ^ 2 = 81 * t ^ 2 := by ring
        _ ≤ 81 * (8 * q + 7) := Nat.mul_le_mul_left 81 ht
        _ ≤ 729 * q := by omega
        _ ≤ q * q := Nat.mul_le_mul_right q (by omega)
        _ = q ^ 2 := (pow_two q).symm
    by_contra! h
    exact (not_lt_of_ge hsquare) (Nat.pow_lt_pow_left h (by omega))
  let N := 8 * q + 7
  let g := Nat.gcd x N
  change 1 < g at hg
  intro p hp
  change p ^ 2 ≤ N - 7 * (g - 1) at hp
  change p ≤ x - g
  have hgx : g ∣ x := Nat.gcd_dvd_left x N
  have hgN : g ∣ N := Nat.gcd_dvd_right x N
  have hgle : g ≤ x := Nat.le_of_dvd hx hgx
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNnotprime : ¬Nat.Prime N :=
    Nat.not_prime_of_dvd_of_lt hgN (by omega) (by dsimp [N]; omega)
  let d := N.minFac
  have hdprime : Nat.Prime d := Nat.minFac_prime (by dsimp [N]; omega)
  have hdq : 9 * d ≤ q :=
    nine_mul_le d (Nat.minFac_sq_le_self hNpos hNnotprime)
  -- The largest multiple of d at most q must lie at or below x.
  have hxbound : q < x + d := by
    have hrem := Nat.mod_lt q hdprime.pos
    have hdiv := Nat.mod_add_div q d
    by_contra! h
    have hdg : d ∣ Nat.gcd (d * (q / d)) N :=
      Nat.dvd_gcd ⟨q / d, rfl⟩ (Nat.minFac_dvd N)
    rw [hfree (d * (q / d)) (by omega) (by omega)] at hdg
    exact hdprime.not_dvd_one hdg
  -- Subtracting 8 * x from N leaves a positive remainder below x.
  have hglt : g < x := by
    by_contra! h
    have he : g = x := by omega
    rw [he] at hgN
    have hremDvd : x ∣ N - 8 * x := Nat.dvd_sub hgN ⟨8, by omega⟩
    have hrempos : 0 < N - 8 * x := by dsimp [N]; omega
    have hremle := Nat.le_of_dvd hrempos hremDvd
    dsimp [N] at hremle
    omega
  have hdouble : 2 * g ≤ x := by
    obtain ⟨k, hk⟩ := hgx
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hk <;> omega
    calc
      2 * g = g * 2 := Nat.mul_comm _ _
      _ ≤ g * k := Nat.mul_le_mul_left g hk2
      _ = x := hk.symm
  have hpq : 9 * p ≤ q :=
    nine_mul_le p (hp.trans (Nat.sub_le _ _))
  omega
