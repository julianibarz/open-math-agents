import OMAStatements.S_oeis_a270776
/- References:
Felix Fröhlich, OEIS A270776, 2016, https://oeis.org/A270776
Kevin A. Broughan, Relaxations of the ABC conjecture using integer kth roots, 2006, Theorem 5.6, https://www.kevinbroughan.nz/papers/abc01.pdf
-/

-- Problem: A270776: Smallest non-Wieferich prime to base n, i.e., smallest prime p such that n^(p-1) != 1 (mod p^2).
-- Upstream: formal-conjectures statements/oeis-a270776.lean:0 (declaration OMA.S_oeis_a270776.main)

theorem OMA.solution : type_of% @OMA.S_oeis_a270776.main := by
  intro n k ε hn hk hε hbound habc
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hex : ∃ q : ℕ, q.Prime ∧ n ^ (q - 1) % q ^ 2 ≠ 1 := by
    refine ⟨p, hp, ?_⟩
    intro h
    have hpTwo := hp.two_le
    have hpPow : p ∣ n ^ (p - 1) :=
      hpn.trans (dvd_pow_self n (by omega))
    have hpSquare : p ∣ p ^ 2 := dvd_pow_self p (by decide)
    have hdiv := (Nat.dvd_mod_iff hpSquare).2 hpPow
    rw [h] at hdiv
    exact hp.ne_one (Nat.dvd_one.mp hdiv)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun q hq => Nat.find_min' hex hq⟩
