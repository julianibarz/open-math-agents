import OMAStatements.S_arxiv_2505_21477

private lemma square_sum_zero_iff (x y : ℂ) :
    x ^ 2 + y ^ 2 = 0 ↔ x = Complex.I * y ∨ x = -Complex.I * y := by
  have hfactor : (x - Complex.I * y) * (x + Complex.I * y) = x ^ 2 + y ^ 2 := by
    calc
      _ = x ^ 2 - Complex.I ^ 2 * y ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [← hfactor, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul]

private lemma eq_zero_of_two_mul_eq_zero {x : ℂ} (hx : 2 * x = 0) : x = 0 :=
  (mul_eq_zero.mp hx).resolve_left (by norm_num)

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21477.main := by
  intro a b c d e f hn
  constructor
  · rintro ⟨hq₁, hq₂, u, v, huv, ha, hb, hc, hd, he, hf⟩
    by_cases hv : v = 0
    · subst v
      have hu : u ≠ 0 := huv.resolve_right (not_not_intro rfl)
      have ha₀ : a = 0 := eq_zero_of_two_mul_eq_zero ((mul_eq_zero.mp ha).resolve_left hu)
      have hb₀ : b = 0 := eq_zero_of_two_mul_eq_zero
        ((mul_eq_zero.mp (by simpa using hb : u * (2 * b) = 0)).resolve_left hu)
      have hc₀ : c = 0 :=
        (mul_eq_zero.mp (by simpa using hd : u * c = 0)).resolve_left hu
      have hd₀ : d = 0 := by
        simpa [hc₀] using (mul_eq_zero.mp hc).resolve_left hu
      have hz : e = Complex.I * f ∨ e = -Complex.I * f :=
        (square_sum_zero_iff e f).mp (by simpa [hb₀] using hq₂)
      have hf₀ : f ≠ 0 := by
        intro h
        have he₀ : e = 0 := hz.elim (fun he' => by simpa [h] using he')
          (fun he' => by simpa [h] using he')
        exact hn (by simp [ha₀, hb₀, hc₀, hd₀, he₀, h])
      exact Or.inr ⟨ha₀, hb₀, hc₀, hd₀, hf₀, hz⟩
    · have he₀ : e = 0 := eq_zero_of_two_mul_eq_zero ((mul_eq_zero.mp he).resolve_left hv)
      have hf₀ : f = 0 := eq_zero_of_two_mul_eq_zero ((mul_eq_zero.mp hf).resolve_left hv)
      have hbd : b * d = 0 := by simpa [he₀, hf₀] using hq₂
      have hd₀ : d = 0 := by
        rcases mul_eq_zero.mp hbd with hb₀ | hd₀
        · exact (mul_eq_zero.mp (by simpa [hb₀] using hb : v * d = 0)).resolve_left hv
        · exact hd₀
      have hu₀ : u = 0 := by
        by_contra hu
        have ha₀ := eq_zero_of_two_mul_eq_zero ((mul_eq_zero.mp ha).resolve_left hu)
        have hb₀ : b = 0 := eq_zero_of_two_mul_eq_zero
          ((mul_eq_zero.mp (by simpa [hd₀] using hb : u * (2 * b) = 0)).resolve_left hu)
        have hc₀ : c = 0 := eq_zero_of_two_mul_eq_zero
          ((mul_eq_zero.mp (by simpa [hd₀] using hc : u * (2 * c) = 0)).resolve_left hu)
        exact hn (by simp [ha₀, hb₀, hc₀, hd₀, he₀, hf₀])
      have hb₀ : b = 0 :=
        (mul_eq_zero.mp (by simpa [hu₀] using hd : v * b = 0)).resolve_left hv
      have hz : a = Complex.I * c ∨ a = -Complex.I * c :=
        (square_sum_zero_iff a c).mp (by simpa [hb₀, hd₀] using hq₁)
      have hc₀ : c ≠ 0 := by
        intro h
        have ha₀ : a = 0 := hz.elim (fun ha' => by simpa [h] using ha')
          (fun ha' => by simpa [h] using ha')
        exact hn (by simp [ha₀, hb₀, h, hd₀, he₀, hf₀])
      exact Or.inl ⟨hb₀, hd₀, he₀, hf₀, hc₀, hz⟩
  · rintro (⟨rfl, rfl, rfl, rfl, _, hz⟩ | ⟨rfl, rfl, rfl, rfl, _, hz⟩)
    · refine ⟨?_, by simp, 0, 1, Or.inr one_ne_zero, ?_⟩
      · simpa using (square_sum_zero_iff a c).mpr hz
      · simp
    · refine ⟨by simp, ?_, 1, 0, Or.inl one_ne_zero, ?_⟩
      · simpa using (square_sum_zero_iff e f).mpr hz
      · simp
