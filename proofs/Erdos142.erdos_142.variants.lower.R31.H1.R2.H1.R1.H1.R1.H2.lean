import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1
/- References:
Modular second differences adapted from proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.H1.lean (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.H1.lean
Signed progression and reversal adapted from proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H2.lean (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H2.lean
-/

private lemma erdos142_affine_of_second_diff (x : ℕ → ℕ) (k : ℕ)
    (hsecond : ∀ i : ℕ, i + 2 < k → x i + x (i + 2) = x (i + 1) + x (i + 1)) :
    ∀ i : ℕ, i < k → (x i : ℤ) = x 0 + (i : ℤ) * ((x 1 : ℤ) - x 0) := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero =>
      intro
      ring
  | one =>
      intro
      ring
  | more i ih₀ ih₁ =>
      intro hi
      have hs : (x i : ℤ) + x (i + 2) = (x (i + 1) : ℤ) + x (i + 1) := by
        exact_mod_cast hsecond i hi
      rw [ih₀ (by omega), ih₁ (by omega)] at hs
      push_cast at hs ⊢
      linarith only [hs]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro k p hk A hbound hfree
  let castNat : ℕ → ZMod p := fun a => (a : ZMod p)
  have cast_val {a : ℕ} (ha : a ∈ A) : (castNat a).val = a :=
    ZMod.val_natCast_of_lt (by have := hbound a ha; omega)
  refine ⟨A.image castNat, Finset.card_image_of_injOn ?_, ?_⟩
  · intro a ha b hb he
    simpa only [cast_val ha, cast_val hb] using congrArg ZMod.val he
  · intro S hS hAP
    obtain ⟨a, d, hcard, hset⟩ := hAP
    have haS : a ∈ S := by
      rw [hset]
      exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
    have val_mem {z : ZMod p} (hz : z ∈ S) : z.val ∈ A := by
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (hS hz)
      rwa [← he, cast_val hb]
    have hp : 0 < p := by
      have := hbound a.val (val_mem haS)
      omega
    letI : NeZero p := ⟨by omega⟩
    let x (i : ℕ) := (a + (i : ZMod p) * d).val
    have hxCast (i : ℕ) : (x i : ZMod p) = a + (i : ZMod p) * d :=
      ZMod.natCast_zmod_val _
    have hx (i : ℕ) (hi : i < k) : x i ∈ A := by
      apply val_mem
      rw [hset]
      exact ⟨i, by exact_mod_cast hi, by rw [nsmul_eq_mul]⟩
    have hsecond (i : ℕ) (hi : i + 2 < k) :
        x i + x (i + 2) = x (i + 1) + x (i + 1) := by
      have h₀ := hbound _ (hx i (by omega))
      have h₁ := hbound _ (hx (i + 1) (by omega))
      have h₂ := hbound _ (hx (i + 2) hi)
      have hcast : ((x i + x (i + 2) : ℕ) : ZMod p) =
          ((x (i + 1) + x (i + 1) : ℕ) : ZMod p) := by
        simp only [Nat.cast_add, hxCast, Nat.cast_one, Nat.cast_ofNat]
        ring
      have hval := congrArg ZMod.val hcast
      simpa only [ZMod.val_natCast_of_lt (by omega : x i + x (i + 2) < p),
        ZMod.val_natCast_of_lt (by omega : x (i + 1) + x (i + 1) < p)] using hval
    let step : ℤ := (x 1 : ℤ) - x 0
    have haffine (i : ℕ) (hi : i < k) : (x i : ℤ) = x 0 + (i : ℤ) * step :=
      erdos142_affine_of_second_diff x k hsecond i hi
    have hval_inj : Set.InjOn (ZMod.val : ZMod p → ℕ) S :=
      (ZMod.val_injective p).injOn
    have hmem (y : ℕ) :
        y ∈ ZMod.val '' S ↔ ∃ i : ℕ, i < k ∧ x i = y := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hset] at hz
        obtain ⟨i, hi, rfl⟩ := hz
        exact ⟨i, by exact_mod_cast hi, by simp only [x, nsmul_eq_mul]⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨a + (i : ZMod p) * d, ?_, rfl⟩
        rw [hset]
        exact ⟨i, by exact_mod_cast hi, by rw [nsmul_eq_mul]⟩
    apply hfree (ZMod.val '' S)
    · rintro _ ⟨z, hz, rfl⟩
      exact val_mem hz
    have asAP (b e : ℕ)
        (hparam : ∀ y : ℕ, (∃ i : ℕ, i < k ∧ x i = y) ↔
          ∃ i : ℕ, i < k ∧ b + i * e = y) :
        (ZMod.val '' S).IsAPOfLength k := by
      refine ⟨b, e, hval_inj.encard_image.trans hcard, ?_⟩
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi, he⟩ := (hparam y).mp ((hmem y).mp hy)
        exact ⟨i, by exact_mod_cast hi, by simpa only [smul_eq_mul] using he⟩
      · rintro ⟨i, hi, he⟩
        exact (hmem y).mpr ((hparam y).mpr
          ⟨i, by exact_mod_cast hi, by simpa only [smul_eq_mul] using he⟩)
    by_cases hsign : 0 ≤ step
    · have he : (step.toNat : ℤ) = step := Int.natCast_toNat_eq_self.mpr hsign
      have hform (i : ℕ) (hi : i < k) : x i = x 0 + i * step.toNat := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [he]
        exact haffine i hi
      apply asAP (x 0) step.toNat
      intro y
      exact exists_congr fun i => and_congr_right fun hi => by rw [hform i hi]
    · let last := k - 1
      have hlast : last < k := by dsimp [last]; omega
      have he : ((-step).toNat : ℤ) = -step := Int.natCast_toNat_eq_self.mpr (by omega)
      have hform (i : ℕ) (hi : i < k) : x (last - i) = x last + i * (-step).toNat := by
        have hindex : last - i < k := by omega
        have hcast : ((last - i : ℕ) : ℤ) = (last : ℤ) - (i : ℤ) := by
          dsimp [last]
          omega
        apply Int.ofNat_inj.mp
        push_cast
        rw [he, haffine (last - i) hindex, haffine last hlast, hcast]
        ring
      apply asAP (x last) (-step).toNat
      intro y
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi' : last - i < k := by omega
        refine ⟨last - i, hi', ?_⟩
        rw [← hform (last - i) hi']
        congr 1
        dsimp [last]
        omega
      · rintro ⟨i, hi, rfl⟩
        exact ⟨last - i, by omega, hform i hi⟩
