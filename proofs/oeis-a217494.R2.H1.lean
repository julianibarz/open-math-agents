import OMAReductions.R_oeis_a217494_R2

-- Universality of the starting value 2/3 in the Lucas-Lehmer test (Bosma 1993).
open QuadraticAlgebra in
theorem OMA.solution : OMA.R_oeis_a217494_R2.H1 := by
  intro p hp h7 hM
  let q := 2 ^ p - 1
  change q.Prime at hM
  have : Fact q.Prime := ⟨hM⟩
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have h8dvd : 8 ∣ 2 ^ p := by
    have : 2 ^ 3 ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hq8 : q % 8 = 7 := by
    obtain ⟨k, hk⟩ := h8dvd
    have hkpos : 0 < k := by
      have : 0 < 2 ^ p := by positivity
      omega
    dsimp [q]
    omega
  have hq4 : q % 4 = 3 := by omega
  have h2p_mod3 : 2 ^ p % 3 = 2 := by
    obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    rw [hk, pow_succ, pow_mul]
    have h4 : (2 ^ 2) ^ k % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    rw [Nat.mul_mod, h4]
  have hq3 : q % 3 = 1 := by
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    dsimp [q]
    omega
  have h3dvd : 3 ∣ 2 ^ p + 1 := by omega
  have h3ne : (3 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hle := Nat.le_of_dvd (by decide) h'
    omega
  have hu0 : (((2 ^ p + 1) / 3 : ℕ) : ZMod q) = 2 * (3 : ZMod q)⁻¹ := by
    have hmul : 3 * ((2 ^ p + 1) / 3) = q + 2 := by
      have h1 := Nat.mul_div_cancel' h3dvd
      have h2 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      dsimp [q]
      omega
    have hcast : (3 : ZMod q) * (((2 ^ p + 1) / 3 : ℕ) : ZMod q) = 2 := by
      have hc := congrArg (fun t : ℕ => (t : ZMod q)) hmul
      push_cast at hc
      rw [ZMod.natCast_self, zero_add] at hc
      exact hc
    calc (((2 ^ p + 1) / 3 : ℕ) : ZMod q)
        = (3 : ZMod q)⁻¹ * ((3 : ZMod q) * (((2 ^ p + 1) / 3 : ℕ) : ZMod q)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h3ne, one_mul]
      _ = (3 : ZMod q)⁻¹ * 2 := by rw [hcast]
      _ = 2 * (3 : ZMod q)⁻¹ := mul_comm _ _
  -- Work in K = QuadraticAlgebra (ZMod q) (-2) 0, i.e. (ZMod q)[sqrt(-2)]
  let C : ZMod q →+* QuadraticAlgebra (ZMod q) (-2) 0 := algebraMap _ _
  let inv3 : ZMod q := (3 : ZMod q)⁻¹
  let π : QuadraticAlgebra (ZMod q) (-2) 0 := ⟨1, 1⟩
  let πb : QuadraticAlgebra (ZMod q) (-2) 0 := ⟨1, -1⟩
  let β : QuadraticAlgebra (ZMod q) (-2) 0 := -(π ^ 2) * C inv3
  let βb : QuadraticAlgebra (ZMod q) (-2) 0 := -(πb ^ 2) * C inv3
  have hC_re : ∀ a : ZMod q, (C a).re = a := fun _ => rfl
  have hC_im : ∀ a : ZMod q, (C a).im = 0 := fun _ => rfl
  have hπ_prod : π * πb = C 3 := by
    ext <;> simp [π, πb, hC_re, hC_im]
    ring
  have hβ_prod : β * βb = 1 := by
    have h3inv : (3 : ZMod q) * inv3 = 1 := mul_inv_cancel₀ h3ne
    have h1 : β * βb = (π * πb) ^ 2 * C (inv3 ^ 2) := by
      dsimp [β, βb]
      rw [map_pow]
      ring
    rw [h1, hπ_prod, ← map_pow, ← map_mul]
    have h9 : (3 : ZMod q) ^ 2 * inv3 ^ 2 = 1 := by
      rw [← mul_pow, h3inv, one_pow]
    rw [h9, map_one]
  have hβ_sum : β + βb = C (2 * inv3) := by
    ext <;> simp [β, βb, π, πb, pow_two, hC_re, hC_im] <;> ring
  have hiter : ∀ k : ℕ,
      C (Nat.iterate (fun x : ZMod q => x ^ 2 - 2) k (2 * inv3)) =
        β ^ (2 ^ k) + βb ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      simp [hβ_sum]
    | succ k ih =>
      rw [Function.iterate_succ_apply', map_sub, map_pow, map_ofNat, ih]
      have hprod : β ^ (2 ^ k) * βb ^ (2 ^ k) = 1 := by
        rw [← mul_pow, hβ_prod, one_pow]
      rw [pow_succ 2 k, pow_mul, pow_mul]
      calc (β ^ 2 ^ k + βb ^ 2 ^ k) ^ 2 - 2
          = (β ^ 2 ^ k) ^ 2 + (βb ^ 2 ^ k) ^ 2 + 2 * (β ^ 2 ^ k * βb ^ 2 ^ k) - 2 := by ring
        _ = (β ^ 2 ^ k) ^ 2 + (βb ^ 2 ^ k) ^ 2 := by rw [hprod]; ring
  -- Compute π ^ q = πb via Frobenius
  have hC_inj : Function.Injective C := by
    intro a b h
    simpa [hC_re] using congrArg QuadraticAlgebra.re h
  have hchar : CharP (QuadraticAlgebra (ZMod q) (-2) 0) q :=
    charP_of_injective_ringHom hC_inj q
  have h2_sq : IsSquare (2 : ZMod q) :=
    (ZMod.exists_sq_eq_two_iff (show q ≠ 2 by omega)).2 (Or.inr hq8)
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hle := Nat.le_of_dvd (by decide) h'
    omega
  have h2pow : (2 : ZMod q) ^ (q / 2) = 1 := (ZMod.euler_criterion q h2ne).1 h2_sq
  have hneg1pow : (-1 : ZMod q) ^ (q / 2) = -1 := by
    have hodd : Odd (q / 2) := ⟨q / 4, by omega⟩
    exact hodd.neg_one_pow
  have hneg2pow : (-2 : ZMod q) ^ (q / 2) = -1 := by
    rw [show (-2 : ZMod q) = (-1) * 2 by ring, mul_pow, hneg1pow, h2pow, mul_one]
  have hπ_frob : π ^ q = πb := by
    have hω_def : π = 1 + ω := by ext <;> simp [π]
    have hπb_def : πb = 1 - ω := by ext <;> simp [πb]
    rw [hω_def, hπb_def, add_pow_char]
    rw [one_pow]
    have hωq : (ω : QuadraticAlgebra (ZMod q) (-2) 0) ^ q = -ω := by
      have hqodd : q = 2 * (q / 2) + 1 := by omega
      have hω2 : (ω : QuadraticAlgebra (ZMod q) (-2) 0) ^ 2 = C (-2) := by
        ext <;> simp [pow_two, hC_re, hC_im]
      calc (ω : QuadraticAlgebra (ZMod q) (-2) 0) ^ q
          = ω ^ (2 * (q / 2) + 1) := congrArg (ω ^ ·) hqodd
        _ = (ω ^ 2) ^ (q / 2) * ω := by rw [pow_succ, pow_mul]
        _ = C (-2) ^ (q / 2) * ω := by rw [hω2]
        _ = C ((-2 : ZMod q) ^ (q / 2)) * ω := by rw [← map_pow]
        _ = C (-1) * ω := by rw [hneg2pow]
        _ = -ω := by rw [map_neg, map_one]; ring
    rw [hωq]
    ring
  have hπ_2p : π ^ (2 ^ p) = C 3 := by
    have hq1 : 2 ^ p = q + 1 := by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      dsimp [q]
      omega
    rw [hq1, pow_succ, hπ_frob, mul_comm, hπ_prod]
  -- Compute (3 : ZMod q) ^ (q / 2) = -1 via quadratic reciprocity
  have h3pow : (3 : ZMod q) ^ (q / 2) = -1 := by
    have hleg : legendreSym q 3 = -1 := by
      have h3prime : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hqr := legendreSym.quadratic_reciprocity (p := q) (q := 3)
        (by omega) (by decide) (by omega)
      have hpow : (-1 : ℤ) ^ (q / 2 * (3 / 2)) = -1 := by
        have hodd : Odd (q / 2 * (3 / 2)) := ⟨q / 4, by omega⟩
        exact hodd.neg_one_pow
      rw [hpow] at hqr
      have h3q : legendreSym 3 q = 1 := by
        have hqmod : ((q : ℤ) : ZMod 3) = (1 : ZMod 3) := by
          rw [Int.cast_natCast, ← ZMod.natCast_mod, hq3]
          simp
        rw [legendreSym.eq_one_iff]
        · rw [hqmod]; exact ⟨1, by simp⟩
        · rw [hqmod]; exact one_ne_zero
      rw [h3q, one_mul] at hqr
      exact hqr
    have heul := legendreSym.eq_pow q 3
    rw [hleg] at heul
    simpa using heul.symm
  have hinv3_pow : inv3 ^ (q / 2) = -1 := by
    dsimp [inv3]
    rw [inv_pow, h3pow, inv_neg, inv_one]
  -- Compute β ^ (2 ^ (p - 1)) = -1
  have hβ_half : β ^ (2 ^ (p - 1)) = -1 := by
    have heven : Even (2 ^ (p - 1)) := by
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']
      exact even_two_mul _
    dsimp [β]
    rw [mul_pow, neg_pow, heven.neg_one_pow, one_mul, ← pow_mul,
      show 2 * 2 ^ (p - 1) = 2 ^ p by rw [← pow_succ', show p - 1 + 1 = p by omega],
      hπ_2p, ← map_pow, ← map_mul]
    have hexp : 2 ^ (p - 1) = q / 2 + 1 := by
      have h1 : 2 ^ p = 2 * 2 ^ (p - 1) := by
        rw [← pow_succ', show p - 1 + 1 = p by omega]
      dsimp [q]
      omega
    rw [hexp, pow_succ, ← mul_assoc, mul_comm (3 : ZMod q) _, mul_assoc,
      mul_inv_cancel₀ h3ne, mul_one, hinv3_pow, map_neg, map_one]
  -- Deduce β ^ (2 ^ (p - 2)) + βb ^ (2 ^ (p - 2)) = 0
  have hsum0 : β ^ (2 ^ (p - 2)) + βb ^ (2 ^ (p - 2)) = 0 := by
    have hsq : (β ^ (2 ^ (p - 2))) ^ 2 = -1 := by
      rw [← pow_mul, show 2 ^ (p - 2) * 2 = 2 ^ (p - 1) by
        rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]]
      exact hβ_half
    have hprod : β ^ (2 ^ (p - 2)) * βb ^ (2 ^ (p - 2)) = 1 := by
      rw [← mul_pow, hβ_prod, one_pow]
    have heq : β ^ (2 ^ (p - 2)) = - βb ^ (2 ^ (p - 2)) := by
      calc β ^ (2 ^ (p - 2))
          = β ^ (2 ^ (p - 2)) * (β ^ (2 ^ (p - 2)) * βb ^ (2 ^ (p - 2))) := by
            rw [hprod, mul_one]
        _ = (β ^ (2 ^ (p - 2))) ^ 2 * βb ^ (2 ^ (p - 2)) := by ring
        _ = (-1) * βb ^ (2 ^ (p - 2)) := by rw [hsq]
        _ = - βb ^ (2 ^ (p - 2)) := by ring
    rw [heq, neg_add_cancel]
  have hC0 : C (Nat.iterate (fun x : ZMod q => x ^ 2 - 2) (p - 2) (2 * inv3)) =
      (0 : QuadraticAlgebra (ZMod q) (-2) 0) := by
    rw [hiter (p - 2), hsum0]
  rw [hu0]
  have hre := congrArg QuadraticAlgebra.re hC0
  simpa [hC_re] using hre
