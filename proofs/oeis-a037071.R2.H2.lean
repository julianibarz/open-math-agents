import OMAReductions.R_oeis_a037071_R2

-- Step H2 of reduction oeis-a037071.R2 (reductions/oeis-a037071.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_oeis_a037071_R2.H2 := by
  intro l d
  induction l with
  | nil =>
    intro n hcount _
    have hn : n = 0 := by simpa using hcount.symm
    subst n
    exact Or.inl rfl
  | cons c l ih =>
    intro n hcount hlen
    by_cases hc : c = d
    · subst c
      have hn : l.count d + 1 = n := by
        simpa [List.count_cons] using hcount
      have htail : l.length ≤ l.count d + 1 := by
        simp only [List.length_cons] at hlen
        omega
      rcases ih (l.count d) rfl htail with hsame | ⟨a, b, e, hab, he, hsplit⟩
      · left
        rw [← hn, List.replicate_succ]
        exact congrArg (List.cons d) hsame
      · right
        refine ⟨a + 1, b, e, by omega, he, ?_⟩
        rw [List.replicate_succ, List.cons_append]
        exact congrArg (List.cons d) hsplit
    · have hn : l.count d = n := by
        simpa [List.count_cons, hc] using hcount
      have hfull : l.count d = l.length := by
        have hle : l.count d ≤ l.length := List.count_le_length
        simp only [List.length_cons] at hlen
        omega
      have hsame : l = List.replicate n d := by
        rw [← hn, hfull]
        exact List.eq_replicate_length.mpr fun x hx =>
          (List.count_eq_length.mp hfull x hx).symm
      exact Or.inr ⟨0, n, c, Nat.zero_add n, hc, congrArg (List.cons c) hsame⟩
