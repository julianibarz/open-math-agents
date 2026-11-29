import OMAStatements.S_mse_3589121

namespace Mse3589121

open DihedralGroup

private lemma zmod_two_mul_half_ne_zero {m : ℕ} (hm : 0 < m) :
    ((m : ℕ) : ZMod (2 * m)) ≠ 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma zmod_two_mul_half_add_self (m : ℕ) :
    ((m : ℕ) : ZMod (2 * m)) + ((m : ℕ) : ZMod (2 * m)) = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

private lemma zmod_two_mul_add_self_eq_zero_iff {m : ℕ} (hm : 0 < m) (x : ZMod (2 * m)) :
    x + x = 0 ↔ x = 0 ∨ x = (m : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  constructor
  · intro hx
    have hval := congrArg ZMod.val hx
    rw [ZMod.val_add, ZMod.val_zero] at hval
    have hlt : x.val < 2 * m := x.val_lt
    have hdvd : 2 * m ∣ x.val + x.val := Nat.dvd_of_mod_eq_zero hval
    rcases hdvd with ⟨k, hk⟩
    have hk_lt : k < 2 := by
      by_contra hk2
      have h2 : 2 ≤ k := by omega
      have hmul : 2 * m * 2 ≤ 2 * m * k := Nat.mul_le_mul_left (2 * m) h2
      omega
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left
      have hx0 : x.val = 0 := by omega
      exact (ZMod.val_eq_zero x).mp hx0
    · right
      have hxm : x.val = m := by omega
      rw [← ZMod.natCast_zmod_val x, hxm]
  · rintro (rfl | rfl)
    · simp
    · exact zmod_two_mul_half_add_self m

private def evenCommuteEquiv {m : ℕ} (hm : 0 < m) :
    { p : DihedralGroup (2 * m) × DihedralGroup (2 * m) // Commute p.1 p.2 } ≃
      (Bool × ZMod (2 * m)) ⊕ (ZMod (2 * m) × Bool) ⊕
      (ZMod (2 * m) × Bool) ⊕ (ZMod (2 * m) × ZMod (2 * m)) where
  toFun
    | ⟨⟨r i, sr j⟩, _⟩ => Sum.inl (decide (i = 0), j)
    | ⟨⟨sr i, r j⟩, _⟩ => Sum.inr (Sum.inl (i, decide (j = 0)))
    | ⟨⟨sr i, sr j⟩, _⟩ => Sum.inr (Sum.inr (Sum.inl (i, decide (j = i))))
    | ⟨⟨r i, r j⟩, _⟩ => Sum.inr (Sum.inr (Sum.inr (i, j)))
  invFun
    | Sum.inl (b, j) =>
      ⟨⟨r (if b then 0 else m), sr j⟩, by
        cases b
        · change r (m : ZMod (2 * m)) * sr j = sr j * r (m : ZMod (2 * m))
          simp only [r_mul_sr, sr_mul_r, sr.injEq]
          have h := zmod_two_mul_half_add_self m
          have hneg : -((m : ℕ) : ZMod (2 * m)) = (m : ZMod (2 * m)) :=
            neg_eq_iff_add_eq_zero.mpr h
          rw [sub_eq_add_neg, hneg]
        · change r (0 : ZMod (2 * m)) * sr j = sr j * r (0 : ZMod (2 * m))
          simp⟩
    | Sum.inr (Sum.inl (i, b)) =>
      ⟨⟨sr i, r (if b then 0 else m)⟩, by
        cases b
        · change sr i * r (m : ZMod (2 * m)) = r (m : ZMod (2 * m)) * sr i
          simp only [sr_mul_r, r_mul_sr, sr.injEq]
          have h := zmod_two_mul_half_add_self m
          have hneg : -((m : ℕ) : ZMod (2 * m)) = (m : ZMod (2 * m)) :=
            neg_eq_iff_add_eq_zero.mpr h
          rw [sub_eq_add_neg, hneg]
        · change sr i * r (0 : ZMod (2 * m)) = r (0 : ZMod (2 * m)) * sr i
          simp⟩
    | Sum.inr (Sum.inr (Sum.inl (i, b))) =>
      ⟨⟨sr i, sr (if b then i else i + m)⟩, by
        cases b
        · change sr i * sr (i + (m : ZMod (2 * m))) = sr (i + (m : ZMod (2 * m))) * sr i
          simp only [sr_mul_sr, r.injEq]
          have h := zmod_two_mul_half_add_self m
          have hneg : -((m : ℕ) : ZMod (2 * m)) = (m : ZMod (2 * m)) :=
            neg_eq_iff_add_eq_zero.mpr h
          have hl : i + (m : ZMod (2 * m)) - i = (m : ZMod (2 * m)) := by ring
          have hr : i - (i + (m : ZMod (2 * m))) = -(m : ZMod (2 * m)) := by ring
          rw [hl, hr, hneg]
        · change sr i * sr i = sr i * sr i
          rfl⟩
    | Sum.inr (Sum.inr (Sum.inr (i, j))) =>
      ⟨⟨r i, r j⟩, congrArg r (add_comm i j)⟩
  left_inv
    | ⟨⟨r i, sr j⟩, h⟩ => by
      have heq : j - i = j + i := sr.inj h.eq
      have hi : i + i = 0 := by
        have h1 : j - i - j = j + i - j := congrArg (fun x => x - j) heq
        have h2 : -i = i := by simpa [sub_eq_add_neg, add_assoc, add_left_comm] using h1
        exact neg_eq_iff_add_eq_zero.mp h2
      rcases (zmod_two_mul_add_self_eq_zero_iff hm i).mp hi with rfl | rfl
      · simp
      · simp [zmod_two_mul_half_ne_zero hm]
    | ⟨⟨sr i, r j⟩, h⟩ => by
      have heq : i + j = i - j := sr.inj h.eq
      have hj : j + j = 0 := by
        have h1 : i + j - i = i - j - i := congrArg (fun x => x - i) heq
        have h2 : j = -j := by simpa [sub_eq_add_neg, add_assoc, add_left_comm] using h1
        exact neg_eq_iff_add_eq_zero.mp h2.symm
      rcases (zmod_two_mul_add_self_eq_zero_iff hm j).mp hj with rfl | rfl
      · simp
      · simp [zmod_two_mul_half_ne_zero hm]
    | ⟨⟨sr i, sr j⟩, h⟩ => by
      have heq : j - i = i - j := r.inj h.eq
      have hji : (j - i) + (j - i) = 0 := by
        have h1 : -(j - i) = j - i := by rw [neg_sub, ← heq]
        exact neg_eq_iff_add_eq_zero.mp h1
      rcases (zmod_two_mul_add_self_eq_zero_iff hm (j - i)).mp hji with h0 | hm'
      · have hj : j = i := sub_eq_zero.mp h0
        subst hj
        simp
      · have hj : j = i + (m : ZMod (2 * m)) := by
          rw [← hm']; ring
        subst hj
        have hne : i + (m : ZMod (2 * m)) ≠ i := by
          intro hc
          have : (m : ZMod (2 * m)) = 0 := by
            have := congrArg (fun x => x - i) hc
            simpa using this
          exact zmod_two_mul_half_ne_zero hm this
        simp [hne]
    | ⟨⟨r _, r _⟩, _⟩ => rfl
  right_inv
    | Sum.inl (b, j) => by
      cases b <;> simp [zmod_two_mul_half_ne_zero hm]
    | Sum.inr (Sum.inl (i, b)) => by
      cases b <;> simp [zmod_two_mul_half_ne_zero hm]
    | Sum.inr (Sum.inr (Sum.inl (i, b))) => by
      cases b
      · have hne : i + (m : ZMod (2 * m)) ≠ i := by
          intro hc
          have : (m : ZMod (2 * m)) = 0 := by
            have := congrArg (fun x => x - i) hc
            simpa using this
          exact zmod_two_mul_half_ne_zero hm this
        simp [hne]
      · simp
    | Sum.inr (Sum.inr (Sum.inr (_, _))) => rfl

private lemma card_conjClasses_dihedralGroup_two_mul {m : ℕ} (hm : 0 < m) :
    Nat.card (ConjClasses (DihedralGroup (2 * m))) = m + 3 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hcomm :
      Nat.card { p : DihedralGroup (2 * m) × DihedralGroup (2 * m) // Commute p.1 p.2 } =
        (m + 3) * (4 * m) := by
    rw [Nat.card_congr (evenCommuteEquiv hm)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      ZMod.card]
    ring
  have hrel := card_comm_eq_card_conjClasses_mul_card (G := DihedralGroup (2 * m))
  rw [hcomm, DihedralGroup.nat_card] at hrel
  have hmul : (m + 3) * (4 * m) = Nat.card (ConjClasses (DihedralGroup (2 * m))) * (4 * m) := by
    calc (m + 3) * (4 * m)
      _ = Nat.card (ConjClasses (DihedralGroup (2 * m))) * (2 * (2 * m)) := hrel
      _ = Nat.card (ConjClasses (DihedralGroup (2 * m))) * (4 * m) := by ring
  exact (Nat.mul_right_cancel (by omega : 0 < 4 * m) hmul).symm

end Mse3589121

theorem OMA.solution : type_of% @OMA.S_mse_3589121.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Mse3589121.card_conjClasses_dihedralGroup_two_mul (m := 2) (by omega)
  · exact Mse3589121.card_conjClasses_dihedralGroup_two_mul (m := 4) (by omega)
  · exact Mse3589121.card_conjClasses_dihedralGroup_two_mul (m := 8) (by omega)
  · exact Mse3589121.card_conjClasses_dihedralGroup_two_mul (m := 16) (by omega)
  · exact Mse3589121.card_conjClasses_dihedralGroup_two_mul (m := 32) (by omega)
