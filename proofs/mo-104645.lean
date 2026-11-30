import OMAStatements.S_mo_104645

/- References:
Suvrit, Descartes rule of signs for a noncommutative polynomial in matrix variables (2012), https://mathoverflow.net/questions/104645
L. E. J. Brouwer, Brouwer fixed-point theorem (1911), https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
H. W. Kuhn, Some Combinatorial Lemmas in Topology (1960), https://doi.org/10.1147/rd.45.0508
harfe, fixed-point-theorems-lean4 (2026), https://github.com/harfe/fixed-point-theorems-lean4/tree/0684d5803ab318f7c02b0878928bc0cd0d655d9d
Mathlib4 contributors, spectral theorem and Schur product theorem, https://github.com/leanprover-community/mathlib4
-/

-- Problem: mo-104645 (statement written in this run, statements/mo-104645.lean)
-- Credit: @julianibarz

namespace MatrixDescartesBrouwer

/-
Brouwer fixed-point theorem copied from proofs/mo-309804.lean, adapted there from harfe/fixed-point-theorems-lean4,
commit 0684d5803ab318f7c02b0878928bc0cd0d655d9d.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

section

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 Some Combinatorial Lemmas in Topology
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section

open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I : Fin (k+1) → SC2.G | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end

section

/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end

section

/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

end
end MatrixDescartesBrouwer

namespace MatrixDescartes
open Matrix MeasureTheory Set
open scoped BigOperators

/-- Fractional powers are positive integrals of these scalar functions. -/
noncomputable def resolvent (a s : ℝ) : ℝ := a / (a + s)

lemma resolvent_integrable {p a : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) :
    IntegrableOn (fun s => s ^ (p - 1) * resolvent a s) (Ioi 0) := by
  have hm : Measurable (fun s : ℝ => s ^ (p - 1) * resolvent a s) := by
    unfold resolvent
    fun_prop
  have hnear : IntegrableOn (fun s => s ^ (p - 1) * resolvent a s) (Ioc 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < p - 1)).1
    refine h.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_of_nonneg (by unfold resolvent; positivity)]
    apply mul_le_of_le_one_right (by positivity)
    exact (div_le_one (by positivity)).2 (by linarith)
  have hfar : IntegrableOn (fun s => s ^ (p - 1) * resolvent a s) (Ioi 1) := by
    have h := (integrableOn_Ioi_rpow_of_lt (a := p - 2) (by linarith) zero_lt_one).const_mul a
    refine h.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_of_nonneg (by unfold resolvent; positivity)]
    calc
      s ^ (p - 1) * resolvent a s ≤ s ^ (p - 1) * (a / s) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_left ha.le hs0 (by linarith)
      _ = a * s ^ (p - 2) := by
        rw [show s ^ (p - 2) = s ^ (p - 1) / s by
          calc
            s ^ (p - 2) = s ^ ((p - 1) - 1) := by congr 1; ring
            _ = _ := by rw [Real.rpow_sub hs0, Real.rpow_one]]
        ring
  have he : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro h
      by_cases hh : x ≤ 1
      · exact Or.inl ⟨h, hh⟩
      · exact Or.inr (lt_of_not_ge hh)
  rw [← he]
  exact hnear.union hfar

noncomputable def normalization (p : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, s ^ (p - 1) * resolvent 1 s

lemma normalization_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) : 0 < normalization p := by
  unfold normalization
  have hpos (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 < s ^ (p - 1) * resolvent 1 s := by
    have hs0 : 0 < s := hs
    unfold resolvent
    positivity
  have hae : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun s : ℝ => s ^ (p - 1) * resolvent 1 s) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact (hpos s hs).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hae
    (resolvent_integrable hp hp' zero_lt_one)).2
  have hset :
      Function.support (fun s : ℝ => s ^ (p - 1) * resolvent 1 s) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr (fun s hs => (hpos s hs).ne')
  rw [hset, Real.volume_Ioi]
  simp

lemma integral_resolvent {p a : ℝ} (ha : 0 < a) :
    (∫ s : ℝ in Ioi 0, s ^ (p - 1) * resolvent a s) = normalization p * a ^ p := by
  have h := integral_comp_mul_left_Ioi (fun s : ℝ => s ^ (p - 1) * resolvent a s) 0 ha
  simp only [mul_zero, smul_eq_mul] at h
  have he : (fun s : ℝ => (a * s) ^ (p - 1) * resolvent a (a * s)) =ᵐ[volume.restrict (Ioi 0)]
      (fun s : ℝ => a ^ (p - 1) * (s ^ (p - 1) * resolvent 1 s)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hr : resolvent a (a * s) = resolvent 1 s := by
      unfold resolvent
      field_simp [ha.ne', (show 0 < 1 + s by positivity).ne',
        (show 0 < a + a * s by positivity).ne']
    rw [Real.mul_rpow ha.le hs0.le, hr, mul_assoc]
  rw [integral_congr_ae he, integral_const_mul] at h
  change a ^ (p - 1) * normalization p = a⁻¹ *
    (∫ s : ℝ in Ioi 0, s ^ (p - 1) * resolvent a s) at h
  rw [Real.rpow_sub ha, Real.rpow_one] at h
  have h' := congrArg (fun x : ℝ => a * x) h
  have hh : a * (a ^ p / a * normalization p) = normalization p * a ^ p := by
    field_simp
  rw [hh, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h'
  exact h'.symm

noncomputable def weight (p s : ℝ) : ℝ := s ^ (p - 1) / normalization p

lemma weight_resolvent_integrable {p a : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) :
    IntegrableOn (fun s => weight p s * resolvent a s) (Ioi 0) := by
  change Integrable _ (volume.restrict (Ioi 0))
  convert (resolvent_integrable hp hp' ha).const_mul (normalization p)⁻¹ using 1
  ext s
  unfold weight
  ring

lemma weight_resolvent_eq {p a : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) :
    (∫ s : ℝ in Ioi 0, weight p s * resolvent a s) = a ^ p := by
  unfold weight
  simp_rw [div_eq_inv_mul, mul_assoc]
  rw [integral_const_mul, integral_resolvent ha, ← mul_assoc,
    inv_mul_cancel₀ (normalization_pos hp hp').ne', one_mul]

end MatrixDescartes

namespace MatrixDescartes
open Matrix MeasureTheory Set
open scoped BigOperators

variable {α : Type*} [Fintype α]

def quad (A : Matrix α α ℝ) (u : α → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * u j * A i j

lemma quad_eq (A : Matrix α α ℝ) (u : α → ℝ) :
    quad A u = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [quad, dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quad_nonneg {A : Matrix α α ℝ} (hA : A.PosSemidef) (u : α → ℝ) : 0 ≤ quad A u := by
  rw [quad_eq]
  exact hA.dotProduct_mulVec_nonneg _

lemma quad_pos {A : Matrix α α ℝ} (hA : A.PosDef) {u : α → ℝ} (hu : u ≠ 0) :
    0 < quad A u := by
  rw [quad_eq]
  exact hA.dotProduct_mulVec_pos hu

/-- The matrix of reciprocals of eigenvalue sums is a Gram matrix in L². -/
noncomputable def cauchy (a : α → ℝ) : Matrix α α ℝ :=
  of fun i j => 1 / (a i + a j)

lemma cauchy_psd {a : α → ℝ} (ha : ∀ i, 0 < a i) : (cauchy a).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [cauchy, conjTranspose_apply, add_comm]
  intro u
  rw [← quad_eq]
  have hInt (i j : α) : IntegrableOn (fun t => Real.exp (-(a i + a j) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith [ha i, ha j]) 0
  have hEq (i j : α) :
      (∫ t : ℝ in Ioi 0, Real.exp (-(a i + a j) * t)) = cauchy a i j := by
    rw [integral_exp_mul_Ioi (by linarith [ha i, ha j])]
    simp only [mul_zero, Real.exp_zero, cauchy, of_apply, neg_div_neg_eq]
  have hpoint (t : ℝ) :
      (∑ i, ∑ j, (u i * u j) * Real.exp (-(a i + a j) * t)) =
      (∑ i, u i * Real.exp (- a i * t)) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show -(a i + a j) * t = - a i * t + - a j * t by ring, Real.exp_add]
    ring
  calc
    0 ≤ ∫ t : ℝ in Ioi 0, ∑ i, ∑ j, (u i * u j) * Real.exp (-(a i + a j) * t) := by
      apply integral_nonneg
      intro t
      change 0 ≤ ∑ i, ∑ j, (u i * u j) * Real.exp (-(a i + a j) * t)
      rw [hpoint t]
      exact sq_nonneg _
    _ = quad (cauchy a) u := by
      rw [integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ (fun j _ => (hInt i j).const_mul (u i * u j)))]
      unfold quad
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ (fun j _ => (hInt i j).const_mul (u i * u j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, hEq]

end MatrixDescartes

namespace MatrixDescartes
open Matrix MeasureTheory Set
open scoped BigOperators

variable {α : Type*} [Fintype α]

lemma integral_psd (F : ℝ → Matrix α α ℝ) (hF : ∀ s > 0, (F s).PosSemidef)
    (hi : ∀ i j, IntegrableOn (fun s => F s i j) (Ioi 0)) :
    (of fun i j => ∫ s : ℝ in Ioi 0, F s i j).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_trivial]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    simpa only [star_trivial] using (hF s hs).isHermitian.apply i j
  intro u
  rw [← quad_eq]
  have he : quad (of fun i j => ∫ s : ℝ in Ioi 0, F s i j) u =
      ∫ s : ℝ in Ioi 0, quad (F s) u := by
    unfold quad
    rw [integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => (hi i j).const_mul (u i * u j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ (fun j _ => (hi i j).const_mul (u i * u j))]
    simp_rw [integral_const_mul, of_apply]
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  exact quad_nonneg (hF s hs) u

def gram (u : α → ℝ) : Matrix α α ℝ := vecMulVec u u

lemma gram_psd (u : α → ℝ) : (gram u).PosSemidef := by
  simpa [gram, Pi.star_def] using posSemidef_vecMulVec_self_star u

noncomputable def powerKernel (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f a + f b) / (a + b)

noncomputable def diffKernel (s a b : ℝ) : ℝ := s / ((a + s) * (b + s))

noncomputable def gapKernel (f : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (k a b : ℝ) : ℝ :=
  (1 / (a + k) + 1 / (b + k)) * powerKernel f a b
    - 1 / (a + k) * q b k - 1 / (b + k) * q a k

lemma resolvent_power_psd {a : α → ℝ} (ha : ∀ i, 0 < a i) {s : ℝ} (hs : 0 < s) :
    (of fun i j => powerKernel (fun x => resolvent x s) (a i) (a j)).PosSemidef := by
  let u := fun i => (a i + s)⁻¹
  let v := fun i => a i / (a i + s)
  have he : (of fun i j => powerKernel (fun x => resolvent x s) (a i) (a j)) =
      s • gram u + (2 : ℝ) • (gram v ⊙ cauchy a) := by
    ext i j
    have hi := ha i
    have hj := ha j
    simp only [powerKernel, resolvent, u, v, gram, cauchy, of_apply, hadamard_apply,
      Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    field_simp
    ring
  rw [he]
  exact ((gram_psd u).smul hs.le).add (((gram_psd v).hadamard (cauchy_psd ha)).smul (by norm_num))

/-- Weighting by reciprocal eigenvalue sums gives a positive comparison kernel. -/
lemma resolvent_gap_psd {a : α → ℝ} (ha : ∀ i, 0 < a i) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    (of fun i j => gapKernel (fun x => resolvent x s) (diffKernel s) k (a i) (a j)).PosSemidef := by
  let u := fun i => ((a i + k) * (a i + s))⁻¹
  let v := fun i => a i / ((a i + k) * (a i + s))
  have he : (of fun i j => gapKernel (fun x => resolvent x s) (diffKernel s) k (a i) (a j)) =
      (2 * k / (k + s)) • gram v + (2 * s * k ^ 2 / (k + s)) • gram u +
        (4 * k) • (gram v ⊙ cauchy a) := by
    ext i j
    have hi := ha i
    have hj := ha j
    simp only [gapKernel, diffKernel, powerKernel, resolvent, u, v, gram, cauchy, of_apply,
      hadamard_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    field_simp
    ring
  rw [he]
  exact (((gram_psd v).smul (by positivity)).add ((gram_psd u).smul (by positivity))).add
    (((gram_psd v).hadamard (cauchy_psd ha)).smul (by positivity))

lemma weight_nonneg {p s : ℝ} (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) :
    0 ≤ weight p s := by
  unfold weight
  exact div_nonneg (Real.rpow_nonneg hs.le _) (normalization_pos hp hp').le

lemma weight_diff_integrable {p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s => weight p s * diffKernel s a b) (Ioi 0) := by
  have hi := (weight_resolvent_integrable hp hp' ha).div_const a
  refine hi.mono' ?_ ?_
  · have hm : Measurable (fun s => weight p s * diffKernel s a b) := by
      unfold weight diffKernel
      fun_prop
    exact hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  have hw := weight_nonneg hp hp' hs'
  rw [Real.norm_of_nonneg (mul_nonneg hw (by unfold diffKernel; positivity))]
  unfold diffKernel resolvent
  rw [show weight p s * (a / (a + s)) / a = weight p s * (1 / (a + s)) by
    field_simp]
  apply mul_le_mul_of_nonneg_left _ hw
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

noncomputable def powerDiff (p a b : ℝ) : ℝ :=
  if p = 0 then 0 else ∫ s : ℝ in Ioi 0, weight p s * diffKernel s a b

lemma powerDiff_zero : powerDiff 0 = (fun _ _ => 0) := by
  funext a b
  simp [powerDiff]

lemma powerDiff_symm (p a b : ℝ) : powerDiff p a b = powerDiff p b a := by
  simp only [powerDiff, diffKernel, mul_comm (a + _) (b + _)]

lemma powerDiff_mul {p a b : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (ha : 0 < a) (hb : 0 < b) :
    powerDiff p a b * (a - b) = a ^ p - b ^ p := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, powerDiff]
  rw [powerDiff, if_neg h.ne', ← integral_mul_const]
  rw [← weight_resolvent_eq h hp' ha, ← weight_resolvent_eq h hp' hb,
    ← integral_sub (weight_resolvent_integrable h hp' ha) (weight_resolvent_integrable h hp' hb)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  unfold diffKernel resolvent
  field_simp
  ring

lemma weight_power_integrable {p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s => weight p s * powerKernel (fun x => resolvent x s) a b) (Ioi 0) := by
  change Integrable _ (volume.restrict (Ioi 0))
  convert ((weight_resolvent_integrable hp hp' ha).add
    (weight_resolvent_integrable hp hp' hb)).div_const (a + b) using 1
  ext s
  simp only [powerKernel, Pi.add_apply]
  ring

lemma weight_power_eq {p a b : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (hb : 0 < b) :
    (∫ s : ℝ in Ioi 0, weight p s * powerKernel (fun x => resolvent x s) a b) =
      powerKernel (fun x => x ^ p) a b := by
  simp only [powerKernel]
  let f : ℝ → ℝ := fun s => weight p s * resolvent a s
  let g : ℝ → ℝ := fun s => weight p s * resolvent b s
  have hfg : (fun s => weight p s * ((resolvent a s + resolvent b s) / (a + b))) =
      (fun s => (f + g) s / (a + b)) := by
    funext s
    simp only [f, g, Pi.add_apply]
    ring
  have hf : IntegrableOn f (Ioi 0) := weight_resolvent_integrable hp hp' ha
  have hg : IntegrableOn g (Ioi 0) := weight_resolvent_integrable hp hp' hb
  rw [hfg, integral_div]
  have he : (∫ s : ℝ in Ioi 0, (f + g) s) = (∫ s : ℝ in Ioi 0, f s) + ∫ s : ℝ in Ioi 0, g s :=
    integral_add hf hg
  rw [he]
  change ((∫ s : ℝ in Ioi 0, weight p s * resolvent a s) +
      (∫ s : ℝ in Ioi 0, weight p s * resolvent b s)) / (a + b) = _
  rw [weight_resolvent_eq hp hp' ha, weight_resolvent_eq hp hp' hb]

lemma power_psd {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) {a : α → ℝ} (ha : ∀ i, 0 < a i) :
    (of fun i j => powerKernel (fun x => x ^ p) (a i) (a j)).PosSemidef := by
  rcases hp.eq_or_lt with h | h
  · convert (cauchy_psd ha).smul (show (0 : ℝ) ≤ 2 by norm_num) using 1
    ext i j
    simp [cauchy, powerKernel, ← h]
    ring
  have hF := integral_psd (fun s => weight p s •
    (of fun i j => powerKernel (fun x => resolvent x s) (a i) (a j)))
    (fun s hs => (resolvent_power_psd ha hs).smul (weight_nonneg h hp' hs))
    (fun i j => weight_power_integrable h hp' (ha i) (ha j))
  convert hF using 1
  ext i j
  simp only [of_apply, Matrix.smul_apply, smul_eq_mul]
  exact (weight_power_eq h hp' (ha i) (ha j)).symm

lemma const_gap_identity {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    gapKernel (fun _ => 1) (fun _ _ => 0) k a b =
      (1 / (a + k)) * (1 / (b + k)) * (2 + 4 * k * (1 / (a + b))) := by
  unfold gapKernel powerKernel
  field_simp
  ring

lemma gap_psd {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) {a : α → ℝ} (ha : ∀ i, 0 < a i)
    {k : ℝ} (hk : 0 < k) :
    (of fun i j => gapKernel (fun x => x ^ p) (powerDiff p) k (a i) (a j)).PosSemidef := by
  rcases hp.eq_or_lt with h | h
  · let u := fun i => 1 / (a i + k)
    have he : (of fun i j => gapKernel (fun x => x ^ p) (powerDiff p) k (a i) (a j)) =
        (2 : ℝ) • gram u + (4 * k) • (gram u ⊙ cauchy a) := by
      ext i j
      simp only [of_apply, ← h, Real.rpow_zero, powerDiff_zero]
      rw [const_gap_identity (ha i) (ha j) hk]
      simp only [gram, u, cauchy, of_apply, hadamard_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, vecMulVec_apply]
      ring
    rw [he]
    exact ((gram_psd u).smul (by norm_num)).add
      (((gram_psd u).hadamard (cauchy_psd ha)).smul (by positivity))
  let F := fun s => weight p s •
    (of fun i j => gapKernel (fun x => resolvent x s) (diffKernel s) k (a i) (a j))
  let A := fun i j : α => (1 / (a i + k) + 1 / (a j + k))
  let B := fun i : α => 1 / (a i + k)
  have hi (i j : α) :
      IntegrableOn (fun s => F s i j) (Ioi 0) := by
    change Integrable _ (volume.restrict (Ioi 0))
    convert (((weight_power_integrable h hp' (ha i) (ha j)).const_mul (A i j)).sub
      ((weight_diff_integrable h hp' (ha j) hk).const_mul (B i))).sub
      ((weight_diff_integrable h hp' (ha i) hk).const_mul (B j)) using 1
    ext s
    change weight p s * gapKernel (fun x => resolvent x s) (diffKernel s) k (a i) (a j) = _
    simp only [gapKernel, A, B, Pi.sub_apply]
    ring
  have hF := integral_psd F (fun s hs =>
    (resolvent_gap_psd ha hk hs).smul (weight_nonneg h hp' hs)) hi
  convert hF using 1
  ext i j
  simp only [of_apply]
  symm
  change (∫ s : ℝ in Ioi 0, weight p s *
    gapKernel (fun x => resolvent x s) (diffKernel s) k (a i) (a j)) = _
  let f : ℝ → ℝ := fun s => A i j * (weight p s * powerKernel (fun x => resolvent x s) (a i) (a j))
  let g : ℝ → ℝ := fun s => B i * (weight p s * diffKernel s (a j) k)
  let l : ℝ → ℝ := fun s => B j * (weight p s * diffKernel s (a i) k)
  have hfg : (fun s => weight p s *
      gapKernel (fun x => resolvent x s) (diffKernel s) k (a i) (a j)) = f - g - l := by
    funext s
    simp only [f, g, l, Pi.sub_apply, gapKernel, A, B]
    ring
  have hf : IntegrableOn f (Ioi 0) := (weight_power_integrable h hp' (ha i) (ha j)).const_mul (A i j)
  have hg : IntegrableOn g (Ioi 0) := (weight_diff_integrable h hp' (ha j) hk).const_mul (B i)
  have hl : IntegrableOn l (Ioi 0) := (weight_diff_integrable h hp' (ha i) hk).const_mul (B j)
  rw [hfg]
  calc
    _ = (∫ s : ℝ in Ioi 0, (f - g) s) - ∫ s : ℝ in Ioi 0, l s :=
      integral_sub (hf.sub hg) hl
    _ = ((∫ s : ℝ in Ioi 0, f s) - ∫ s : ℝ in Ioi 0, g s) - ∫ s : ℝ in Ioi 0, l s :=
      congrArg (fun v : ℝ => v - ∫ s : ℝ in Ioi 0, l s) (integral_sub hf hg)
    _ = _ := by
      simp only [f, g, l, integral_const_mul, weight_power_eq h hp' (ha i) (ha j),
        gapKernel, powerDiff, if_neg h.ne', A, B]

lemma const_gap_quad_pos {a : α → ℝ} (ha : ∀ i, 0 < a i) {k : ℝ} (hk : 0 < k)
    {C : Matrix α α ℝ} (hC : C.PosDef) {u : α → ℝ} (hu : u ≠ 0) :
    0 < quad (C ⊙ (of fun i j => gapKernel (fun _ => 1) (fun _ _ => 0) k (a i) (a j))) u := by
  let v := fun i => u i / (a i + k)
  have hv : v ≠ 0 := by
    intro h
    apply hu
    ext i
    have he : u i / (a i + k) = 0 := congrFun h i
    exact (div_eq_zero_iff.mp he).resolve_right (by have := ha i; positivity)
  have h1 := quad_pos hC hv
  have h2 := quad_nonneg (hC.posSemidef.hadamard (cauchy_psd ha)) v
  have he : quad (C ⊙ (of fun i j => gapKernel (fun _ => 1) (fun _ _ => 0) k (a i) (a j))) u =
      2 * quad C v + (4 * k) * quad (C ⊙ cauchy a) v := by
    simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hadamard_apply, of_apply, cauchy, v]
    rw [const_gap_identity (ha i) (ha j) hk]
    ring
  rw [he]
  positivity

end MatrixDescartes

namespace MatrixDescartes
open Matrix
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def mixed (U V : unitaryGroup α ℝ) (A : Matrix α α ℝ) : Matrix α α ℝ :=
  star (U : Matrix α α ℝ) * A * (V : Matrix α α ℝ)

lemma unitary_left (U : unitaryGroup α ℝ) :
    star (U : Matrix α α ℝ) * (U : Matrix α α ℝ) = 1 :=
  Unitary.coe_star_mul_self U

lemma unitary_right (U : unitaryGroup α ℝ) :
    (U : Matrix α α ℝ) * star (U : Matrix α α ℝ) = 1 :=
  Unitary.mul_star_self_of_mem U.property

lemma mixed_mul (U V W : unitaryGroup α ℝ) (A B : Matrix α α ℝ) :
    mixed U W (A * B) = mixed U V A * mixed V W B := by
  unfold mixed
  calc
    _ = star (U : Matrix α α ℝ) * A *
        ((V : Matrix α α ℝ) * star (V : Matrix α α ℝ)) * B * (W : Matrix α α ℝ) := by
      simp only [unitary_right, mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma mixed_one (U : unitaryGroup α ℝ) : mixed U U 1 = 1 := by
  unfold mixed
  rw [mul_one, unitary_left]

lemma mixed_pow (U : unitaryGroup α ℝ) (A : Matrix α α ℝ) (k : ℕ) :
    mixed U U (A ^ k) = mixed U U A ^ k := by
  induction k with
  | zero => simp [mixed_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih, mixed_mul U U U]

lemma mixed_smul (U V : unitaryGroup α ℝ) (r : ℝ) (A : Matrix α α ℝ) :
    mixed U V (r • A) = r • mixed U V A := by
  unfold mixed
  simp only [Matrix.mul_smul, Matrix.smul_mul]

lemma mixed_add (U V : unitaryGroup α ℝ) (A B : Matrix α α ℝ) :
    mixed U V (A + B) = mixed U V A + mixed U V B := by
  unfold mixed
  simp only [Matrix.mul_add, Matrix.add_mul]

lemma mixed_sub (U V : unitaryGroup α ℝ) (A B : Matrix α α ℝ) :
    mixed U V (A - B) = mixed U V A - mixed U V B := by
  unfold mixed
  simp only [Matrix.mul_sub, Matrix.sub_mul]

lemma mixed_zero (U V : unitaryGroup α ℝ) : mixed U V 0 = 0 := by
  simp [mixed]

lemma mixed_sum {ι : Type*} (U V : unitaryGroup α ℝ) (S : Finset ι)
    (A : ι → Matrix α α ℝ) :
    mixed U V (∑ i ∈ S, A i) = ∑ i ∈ S, mixed U V (A i) := by
  unfold mixed
  rw [Matrix.mul_sum, Matrix.sum_mul]

lemma mixed_cancel (U V : unitaryGroup α ℝ) (A : Matrix α α ℝ) :
    (U : Matrix α α ℝ) * mixed U V A * star (V : Matrix α α ℝ) = A := by
  unfold mixed
  calc
    _ = ((U : Matrix α α ℝ) * star (U : Matrix α α ℝ)) * A *
        ((V : Matrix α α ℝ) * star (V : Matrix α α ℝ)) := by simp only [Matrix.mul_assoc]
    _ = A := by simp only [unitary_right, one_mul, mul_one]

lemma mixed_injective (U V : unitaryGroup α ℝ) : Function.Injective (mixed U V) := by
  intro A B h
  have h' := congrArg (fun X => (U : Matrix α α ℝ) * X * star (V : Matrix α α ℝ)) h
  simpa only [mixed_cancel] using h'

lemma unitary_mulVec_injective (U : unitaryGroup α ℝ) :
    Function.Injective (U : Matrix α α ℝ).mulVec := by
  intro x y h
  have h' := congrArg (fun z => (star (U : Matrix α α ℝ)) *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, unitary_left, Matrix.one_mulVec] using h'

lemma mixed_posDef (U : unitaryGroup α ℝ) {A : Matrix α α ℝ} (hA : A.PosDef) :
    (mixed U U A).PosDef :=
  hA.conjTranspose_mul_mul_same (unitary_mulVec_injective U)

lemma mixed_posSemidef (U : unitaryGroup α ℝ) {A : Matrix α α ℝ} (hA : A.PosSemidef) :
    (mixed U U A).PosSemidef :=
  hA.conjTranspose_mul_mul_same _

lemma mixed_spectral {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    mixed hA.eigenvectorUnitary hA.eigenvectorUnitary A = diagonal hA.eigenvalues := by
  let U := hA.eigenvectorUnitary
  have he : A = (U : Matrix α α ℝ) * diagonal hA.eigenvalues * star (U : Matrix α α ℝ) := by
    simpa only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using hA.spectral_theorem
  change mixed U U A = _
  unfold mixed
  calc
    _ = star (U : Matrix α α ℝ) * ((U : Matrix α α ℝ) * diagonal hA.eigenvalues * star (U : Matrix α α ℝ)) * U :=
      congrArg (fun M => star (U : Matrix α α ℝ) * M * U) he
    _ = (star (U : Matrix α α ℝ) * (U : Matrix α α ℝ)) * diagonal hA.eigenvalues *
        (star (U : Matrix α α ℝ) * (U : Matrix α α ℝ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp

lemma mixed_diag_pow {X : Matrix α α ℝ} {U : unitaryGroup α ℝ} {x : α → ℝ}
    (hX : mixed U U X = diagonal x) (k : ℕ) :
    mixed U U (X ^ k) = diagonal (fun i => x i ^ k) := by
  rw [mixed_pow, hX, diagonal_pow]
  rfl

lemma mixed_pow_sub_apply {X Y : Matrix α α ℝ} {U V : unitaryGroup α ℝ}
    {x y : α → ℝ} (hX : mixed U U X = diagonal x) (hY : mixed V V Y = diagonal y)
    (k : ℕ) (i j : α) :
    mixed U V (X ^ k - Y ^ k) i j =
      (x i ^ k - y j ^ k) * mixed U V 1 i j := by
  rw [mixed_sub, ← mul_one (X ^ k), mixed_mul U U V, mixed_diag_pow hX,
    ← one_mul (Y ^ k), mixed_mul U V V, mixed_diag_pow hY]
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

lemma posDef_pow_injective {X Y : Matrix α α ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    {n : ℕ} (hn : 0 < n) (h : X ^ n = Y ^ n) : X = Y := by
  let U := hX.isHermitian.eigenvectorUnitary
  let V := hY.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  have hx : mixed U U X = diagonal x := mixed_spectral hX.isHermitian
  have hy : mixed V V Y = diagonal y := mixed_spectral hY.isHermitian
  apply sub_eq_zero.mp
  apply mixed_injective U V
  ext i j
  rw [mixed_zero, Matrix.zero_apply]
  have h1 : mixed U V (X - Y) i j = (x i - y j) * mixed U V 1 i j := by
    simpa only [pow_one] using mixed_pow_sub_apply hx hy 1 i j
  rw [h1]
  have hzero := mixed_pow_sub_apply hx hy n i j
  rw [h, sub_self, mixed_zero, Matrix.zero_apply] at hzero
  rcases mul_eq_zero.mp hzero.symm with h' | h'
  · have he := (pow_left_inj₀ (hX.eigenvalues_pos i).le (hY.eigenvalues_pos j).le hn.ne').mp
      (sub_eq_zero.mp h')
    have hxy : x i = y j := he
    rw [hxy, sub_self, zero_mul]
  · rw [h', mul_zero]

end MatrixDescartes

namespace MatrixDescartes
open Matrix
open scoped BigOperators

variable {α : Type*} [Fintype α]

noncomputable def pk (a : α → ℝ) (p : ℝ) : Matrix α α ℝ :=
  of fun i j => powerKernel (fun t => t ^ p) (a i) (a j)

noncomputable def dk (a b : α → ℝ) (p : ℝ) : Matrix α α ℝ :=
  of fun i j => powerDiff p (a i) (b j)

noncomputable def leftGap (a b : α → ℝ) (p : ℝ) (A H : Matrix α α ℝ) : Matrix α α ℝ :=
  (A ⊙ pk a p) * H - A * (dk a b p ⊙ H)

noncomputable def rightGap (a b : α → ℝ) (p : ℝ) (B H : Matrix α α ℝ) : Matrix α α ℝ :=
  H * (B ⊙ pk b p) - (dk a b p ⊙ H) * B

noncomputable def score (a b : α → ℝ) (H K : Matrix α α ℝ) : ℝ :=
  ∑ j, ∑ i, H i j / (a i + b j) * K i j

lemma score_zero (a b : α → ℝ) (H : Matrix α α ℝ) : score a b H 0 = 0 := by
  simp [score]

lemma score_sum {ι : Type*} (S : Finset ι) (a b : α → ℝ) (H : Matrix α α ℝ)
    (K : ι → Matrix α α ℝ) :
    score a b H (∑ l ∈ S, K l) = ∑ l ∈ S, score a b H (K l) := by
  simp only [score, Matrix.sum_apply, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => Finset.sum_comm)) Finset.sum_comm

lemma score_add (a b : α → ℝ) (H K L : Matrix α α ℝ) :
    score a b H (K + L) = score a b H K + score a b H L := by
  simp only [score, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma score_transpose (a b : α → ℝ) (H K : Matrix α α ℝ) :
    score b a Hᵀ Kᵀ = score a b H K := by
  unfold score
  simp only [transpose_apply, add_comm (b _) (a _)]
  exact Finset.sum_comm

lemma score_left (a b : α → ℝ) (p : ℝ) {A : Matrix α α ℝ}
    (hA : A.IsHermitian) (H : Matrix α α ℝ) :
    score a b H (leftGap a b p A H) =
      (1 / 2) * ∑ j, quad
        (A ⊙ (of fun i k => gapKernel (fun x => x ^ p) (powerDiff p) (b j) (a i) (a k)))
        (fun i => H i j) := by
  unfold score
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let v : α → ℝ := fun i => H i j
  let F : α → α → ℝ := fun i k =>
    v i / (a i + b j) * (A i k * powerKernel (fun x => x ^ p) (a i) (a k) * v k -
      A i k * (powerDiff p (a k) (b j) * v k))
  have he : (∑ i, H i j / (a i + b j) * leftGap a b p A H i j) = ∑ i, ∑ k, F i k := by
    simp only [leftGap, Matrix.sub_apply, mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rfl
  rw [he]
  have hswap : (∑ i, ∑ k, F k i) = ∑ i, ∑ k, F i k := Finset.sum_comm
  have havg : (∑ i, ∑ k, F i k) = (1 / 2 : ℝ) * ∑ i, ∑ k, (F i k + F k i) := by
    simp only [Finset.sum_add_distrib, hswap]
    ring
  rw [havg]
  congr 1
  unfold quad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hs : A k i = A i k := by simpa only [star_trivial] using hA.apply i k
  have ht : powerKernel (fun x => x ^ p) (a k) (a i) =
      powerKernel (fun x => x ^ p) (a i) (a k) := by simp [powerKernel, add_comm]
  simp only [F, v, hadamard_apply, of_apply, hs, ht, gapKernel]
  ring

lemma transpose_rightGap (a b : α → ℝ) (p : ℝ) {B : Matrix α α ℝ}
    (hB : B.IsHermitian) (H : Matrix α α ℝ) :
    (rightGap a b p B H)ᵀ = leftGap b a p B Hᵀ := by
  have hT : (B ⊙ pk b p)ᵀ = B ⊙ pk b p := by
    ext i j
    have hs : B j i = B i j := by simpa only [star_trivial] using hB.apply i j
    simp [pk, powerKernel, hs, add_comm]
  have hB' : Bᵀ = B := by
    ext i j
    simpa only [transpose_apply, star_trivial] using hB.apply i j
  have hQ : (dk a b p ⊙ H)ᵀ = dk b a p ⊙ Hᵀ := by
    ext i j
    simp only [transpose_apply, hadamard_apply, dk, of_apply]
    rw [powerDiff_symm p (a j) (b i)]
  simp only [rightGap, leftGap, transpose_sub, transpose_mul, hT, hB', hQ]

lemma score_left_nonneg {a b : α → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) {A : Matrix α α ℝ} (hA : A.PosSemidef)
    (H : Matrix α α ℝ) : 0 ≤ score a b H (leftGap a b p A H) := by
  rw [score_left a b p hA.isHermitian]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
  exact quad_nonneg (hA.hadamard (gap_psd hp hp' ha (hb j))) _

lemma score_right_nonneg {a b : α → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) {B : Matrix α α ℝ} (hB : B.PosSemidef)
    (H : Matrix α α ℝ) : 0 ≤ score a b H (rightGap a b p B H) := by
  rw [← score_transpose, transpose_rightGap a b p hB.isHermitian]
  exact score_left_nonneg hb ha hp hp' hB _

lemma score_left_pos {a b : α → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {A : Matrix α α ℝ} (hA : A.PosDef) {H : Matrix α α ℝ} (hH : H ≠ 0) :
    0 < score a b H (leftGap a b 0 A H) := by
  rw [score_left a b 0 hA.isHermitian]
  apply mul_pos (by norm_num)
  obtain ⟨j, hj⟩ : ∃ j, (fun i => H i j) ≠ 0 := by
    by_contra! h
    apply hH
    ext i j
    exact congrFun (h j) i
  refine Finset.sum_pos' ?_ ⟨j, Finset.mem_univ j, ?_⟩
  · intro k _
    exact quad_nonneg (hA.posSemidef.hadamard (gap_psd le_rfl zero_lt_one ha (hb k))) _
  · simpa only [Real.rpow_zero, powerDiff_zero] using const_gap_quad_pos ha (hb j) hA hj

end MatrixDescartes

namespace MatrixDescartes
open Matrix OMA.S_mo_104645
open scoped BigOperators

noncomputable def frac (n l : ℕ) : ℝ := (l : ℝ) / (n : ℝ)

lemma frac_nonneg (n l : ℕ) : 0 ≤ frac n l := by
  unfold frac
  positivity

lemma frac_lt {n l : ℕ} (hl : l < n) : frac n l < 1 := by
  unfold frac
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le l).trans_lt hl
  exact (div_lt_one hn).2 (by exact_mod_cast hl)

lemma pow_frac {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) (l : ℕ) :
    (x ^ n) ^ frac n l = x ^ l := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * frac n l = (l : ℝ) by unfold frac; field_simp]
  exact Real.rpow_natCast x l

variable {d n : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def coefficientSum (C : Fin n → Mat d) (X : Mat d) : Mat d :=
  ∑ l : Fin n, (C l * X ^ l.val + X ^ l.val * C l)

lemma root_equation {C : Fin n → Mat d} {X : Mat d} (hX : G C X = 0) :
    X ^ n = coefficientSum C X := sub_eq_zero.mp hX

lemma root_normalized (hn : 0 < n) {C : Fin n → Mat d} {X : Mat d}
    {U : unitaryGroup (Fin d) ℝ} {x : Fin d → ℝ} (hpos : ∀ i, 0 < x i)
    (hx : mixed U U X = diagonal x) (hX : G C X = 0) :
    ∑ l : Fin n, mixed U U (C l) ⊙ pk (fun i => x i ^ n) (frac n l) =
      (1 / 2 : ℝ) • (1 : Mat d) := by
  have he := congrArg (mixed U U) (root_equation hX)
  rw [mixed_diag_pow hx] at he
  simp only [coefficientSum, mixed_sum, mixed_add] at he
  simp_rw [mixed_mul U U U, mixed_diag_pow hx] at he
  ext i j
  have hi : 0 < x i ^ n := pow_pos (hpos i) _
  have hj : 0 < x j ^ n := pow_pos (hpos j) _
  have he' := congrArg (fun M : Mat d => M i j) he
  simp only [Matrix.sum_apply, Matrix.add_apply, mul_diagonal, diagonal_mul] at he'
  simp only [Matrix.sum_apply, hadamard_apply, pk, of_apply, powerKernel, Matrix.smul_apply,
    smul_eq_mul, pow_frac (hpos i).le hn, pow_frac (hpos j).le hn, ← mul_div_assoc, ← Finset.sum_div]
  have hfactor :
      (∑ l : Fin n, mixed U U (C l) i j * (x i ^ l.val + x j ^ l.val)) =
        diagonal (fun i => x i ^ n) i j := by
    rw [he']
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hfactor]
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq, one_apply_eq]
    field_simp
    ring
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

lemma coeff_sub {C : Fin n → Mat d} (X Y : Mat d) :
    coefficientSum C X - coefficientSum C Y =
      ∑ l : Fin n, (C l * (X ^ l.val - Y ^ l.val) + (X ^ l.val - Y ^ l.val) * C l) := by
  unfold coefficientSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Compare the powers of two roots in their mixed eigenbases. The constant coefficient
    makes the weighted quadratic comparison strict when their powers differ. -/
lemma unique_root (hn : 0 < n) {C : Fin n → Mat d} (hC : ∀ i, (C i).PosDef)
    {X Y : Mat d} (hX : X.PosDef) (hY : Y.PosDef) (hGX : G C X = 0) (hGY : G C Y = 0) :
    X = Y := by
  let U := hX.isHermitian.eigenvectorUnitary
  let V := hY.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  let a := fun i => x i ^ n
  let b := fun i => y i ^ n
  let A := fun l : Fin n => mixed U U (C l)
  let B := fun l : Fin n => mixed V V (C l)
  let H := mixed U V (X ^ n - Y ^ n)
  have hx : mixed U U X = diagonal x := mixed_spectral hX.isHermitian
  have hy : mixed V V Y = diagonal y := mixed_spectral hY.isHermitian
  have hxp : ∀ i, 0 < x i := hX.eigenvalues_pos
  have hyp : ∀ i, 0 < y i := hY.eigenvalues_pos
  have ha (i : Fin d) : 0 < a i := pow_pos (hxp i) _
  have hb (i : Fin d) : 0 < b i := pow_pos (hyp i) _
  have hA (l : Fin n) : (A l).PosDef := mixed_posDef U (hC l)
  have hB (l : Fin n) : (B l).PosDef := mixed_posDef V (hC l)
  have hnormA : ∑ l : Fin n, A l ⊙ pk a (frac n l) = (1 / 2 : ℝ) • (1 : Mat d) :=
    root_normalized hn hxp hx hGX
  have hnormB : ∑ l : Fin n, B l ⊙ pk b (frac n l) = (1 / 2 : ℝ) • (1 : Mat d) :=
    root_normalized hn hyp hy hGY
  have hdiff (l : Fin n) : mixed U V (X ^ l.val - Y ^ l.val) = dk a b (frac n l) ⊙ H := by
    ext i j
    simp only [dk, of_apply, hadamard_apply, H, mixed_pow_sub_apply hx hy]
    rw [← mul_assoc, powerDiff_mul (frac_nonneg _ _) (frac_lt l.isLt) (ha i) (hb j)]
    simp only [a, b, pow_frac (hxp i).le hn, pow_frac (hyp j).le hn]
  have hH : H = ∑ l : Fin n,
      (A l * (dk a b (frac n l) ⊙ H) + (dk a b (frac n l) ⊙ H) * B l) := by
    have he : X ^ n - Y ^ n = coefficientSum C X - coefficientSum C Y := by
      rw [root_equation hGX, root_equation hGY]
    change mixed U V (X ^ n - Y ^ n) = _
    rw [he, coeff_sub, mixed_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mixed_add, mixed_mul U U V (C l), mixed_mul U V V (X ^ l.val - Y ^ l.val), hdiff]
  have hz : (∑ l : Fin n, (leftGap a b (frac n l) (A l) H +
      rightGap a b (frac n l) (B l) H)) = 0 := by
    have hsplit : (∑ l : Fin n, (leftGap a b (frac n l) (A l) H +
      rightGap a b (frac n l) (B l) H)) =
        (∑ l : Fin n, A l ⊙ pk a (frac n l)) * H +
          H * (∑ l : Fin n, B l ⊙ pk b (frac n l)) -
          (∑ l : Fin n, (A l * (dk a b (frac n l) ⊙ H) + (dk a b (frac n l) ⊙ H) * B l)) := by
      simp only [leftGap, rightGap, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      abel
    rw [hsplit, hnormA, hnormB, ← hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    module
  have hz' := congrArg (score a b H) hz
  simp only [score_sum, score_add, score_zero] at hz'
  apply posDef_pow_injective hX hY hn
  have hHz : H = 0 := by
    by_contra hne
    have hnon (l : Fin n) :
        0 ≤ score a b H (leftGap a b (frac n l) (A l) H) +
          score a b H (rightGap a b (frac n l) (B l) H) :=
      add_nonneg
        (score_left_nonneg ha hb (frac_nonneg _ _) (frac_lt l.isLt) (hA l).posSemidef H)
        (score_right_nonneg ha hb (frac_nonneg _ _) (frac_lt l.isLt) (hB l).posSemidef H)
    let l₀ : Fin n := ⟨0, hn⟩
    have hp0 : frac n l₀ = 0 := by simp [frac, l₀]
    have hstr : 0 < score a b H (leftGap a b (frac n l₀) (A l₀) H) := by
      rw [hp0]
      exact score_left_pos ha hb (hA l₀) hne
    have hs := Finset.sum_pos' (fun l (_ : l ∈ Finset.univ) => hnon l)
      ⟨l₀, Finset.mem_univ _, add_pos_of_pos_of_nonneg hstr
        (score_right_nonneg ha hb (frac_nonneg _ _) (frac_lt l₀.isLt) (hB l₀).posSemidef H)⟩
    rw [hz'] at hs
    exact (lt_irrefl 0) hs
  apply sub_eq_zero.mp
  apply mixed_injective U V
  rwa [mixed_zero]

end MatrixDescartes

namespace MatrixDescartes
open Matrix Set
open scoped BigOperators Matrix.Norms.Elementwise

variable {d : ℕ}

def scalarId (d : ℕ) (r : ℝ) : Mat d := r • (1 : Mat d)

lemma scalarId_diag (r : ℝ) : scalarId d r = Matrix.diagonal (fun _ : Fin d => r) := by
  ext i j
  by_cases hij : i = j <;> simp [scalarId, hij]

lemma scalarId_psd {r : ℝ} (hr : 0 ≤ r) : (scalarId d r).PosSemidef :=
  PosSemidef.one.smul hr

lemma scalarId_sub (r s : ℝ) : scalarId d r - scalarId d s = scalarId d (r - s) := by
  unfold scalarId
  rw [sub_smul]

lemma mixed_scalarId (U : unitaryGroup (Fin d) ℝ) (r : ℝ) :
    mixed U U (scalarId d r) = scalarId d r := by
  simp [scalarId, mixed_smul, mixed_one]

lemma mixed_star_basis (U : unitaryGroup (Fin d) ℝ) (A : Mat d) :
    mixed U U (mixed (star U) (star U) A) = A := by
  unfold mixed
  simp only [Unitary.coe_star, star_star]
  calc
    _ = (star (U : Mat d) * (U : Mat d)) * A * (star (U : Mat d) * (U : Mat d)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [unitary_left, one_mul, mul_one]

lemma mixed_psd_iff (U : unitaryGroup (Fin d) ℝ) (A : Mat d) :
    (mixed U U A).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h => ?_, mixed_posSemidef U⟩
  have hh := mixed_posSemidef (star U) h
  have he : mixed (star U) (star U) (mixed U U A) = A := by
    simpa only [star_star] using mixed_star_basis (star U) A
  rwa [he] at hh

lemma psd_diag_sub_scalar {x : Fin d → ℝ} {r : ℝ} :
    (diagonal x - scalarId d r).PosSemidef ↔ ∀ i, r ≤ x i := by
  rw [scalarId_diag, diagonal_sub]
  constructor
  · intro h i
    have hh := h.diag_nonneg (i := i)
    simpa [Matrix.diag, sub_nonneg] using hh
  · intro h
    exact PosSemidef.diagonal (fun i => sub_nonneg.mpr (h i))

lemma psd_scalar_sub_diag {x : Fin d → ℝ} {r : ℝ} :
    (scalarId d r - diagonal x).PosSemidef ↔ ∀ i, x i ≤ r := by
  rw [scalarId_diag, diagonal_sub]
  constructor
  · intro h i
    have hh := h.diag_nonneg (i := i)
    simpa [Matrix.diag, sub_nonneg] using hh
  · intro h
    exact PosSemidef.diagonal (fun i => sub_nonneg.mpr (h i))

def band (d : ℕ) (m M : ℝ) : Set (Mat d) :=
  {A | (A - scalarId d m).PosSemidef ∧ (scalarId d M - A).PosSemidef}

lemma band_psd {m M : ℝ} (hm : 0 ≤ m) {A : Mat d} (hA : A ∈ band d m M) : A.PosSemidef := by
  have hA' := hA.1.add (scalarId_psd hm)
  rwa [sub_add_cancel] at hA'

lemma band_posDef {m M : ℝ} (hm : 0 < m) {A : Mat d} (hA : A ∈ band d m M) : A.PosDef := by
  have hA' := PosDef.posSemidef_add hA.1 (PosDef.one.smul hm)
  change (A - scalarId d m + scalarId d m).PosDef at hA'
  rwa [sub_add_cancel] at hA'

lemma band_eigs {m M : ℝ} (U : unitaryGroup (Fin d) ℝ) (A : Mat d) {x : Fin d → ℝ}
    (hdiag : mixed U U A = diagonal x) : A ∈ band d m M ↔ ∀ i, m ≤ x i ∧ x i ≤ M := by
  change ((A - scalarId d m).PosSemidef ∧ (scalarId d M - A).PosSemidef) ↔ _
  rw [← mixed_psd_iff U (A - _), ← mixed_psd_iff U (_ - A),
    mixed_sub, mixed_sub, mixed_scalarId, mixed_scalarId, hdiag,
    psd_diag_sub_scalar, psd_scalar_sub_diag]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma scalar_mem_band {m M : ℝ} (h : m ≤ M) : scalarId d m ∈ band d m M := by
  refine ⟨?_, ?_⟩
  · simpa only [sub_self] using (PosSemidef.zero : (0 : Mat d).PosSemidef)
  · rw [scalarId_sub]
    exact scalarId_psd (sub_nonneg.mpr h)

lemma psd_closed (d : ℕ) : IsClosed {A : Mat d | A.PosSemidef} := by
  have hset : {A : Mat d | A.PosSemidef} =
      {A : Mat d | Aᴴ = A} ∩ ⋂ u : Fin d → ℝ, {A : Mat d | 0 ≤ quad A u} := by
    ext A
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h => ⟨h.isHermitian.eq, quad_nonneg h⟩, fun h =>
      PosSemidef.of_dotProduct_mulVec_nonneg h.1 (fun u => by rw [← quad_eq]; exact h.2 u)⟩
  rw [hset]
  refine IsClosed.inter (isClosed_eq ?_ continuous_id) (isClosed_iInter fun u => ?_)
  · apply continuous_matrix
    intro i j
    simpa only [conjTranspose_apply, star_trivial, Function.comp_def] using
      (continuous_apply i).comp (continuous_apply j)
  · apply isClosed_le continuous_const
    unfold quad
    fun_prop

lemma band_closed (m M : ℝ) : IsClosed (band d m M) := by
  exact (IsClosed.preimage (continuous_id.sub continuous_const) (psd_closed d)).inter
    (IsClosed.preimage (continuous_const.sub continuous_id) (psd_closed d))

lemma band_convex (m M : ℝ) : Convex ℝ (band d m M) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hp := (hX.1.smul ha).add (hY.1.smul hb)
    convert hp using 1
    have he : a • scalarId d m + b • scalarId d m = scalarId d m := by
      rw [← add_smul, hab, one_smul]
    have he' := he.symm
    calc
      _ = _ := congrArg (fun z : Mat d => a • X + b • Y - z) he'
      _ = _ := by rw [smul_sub, smul_sub]; abel
  · have hp := (hX.2.smul ha).add (hY.2.smul hb)
    convert hp using 1
    have he : a • scalarId d M + b • scalarId d M = scalarId d M := by
      rw [← add_smul, hab, one_smul]
    calc
      _ = _ := congrArg (fun z : Mat d => z - (a • X + b • Y)) he.symm
      _ = _ := by rw [smul_sub, smul_sub]; abel

lemma psd_two {A : Mat d} (i j : Fin d) (t : ℝ) :
    quad A (Pi.single i 1 + Pi.single j t) =
      A i i + t * A i j + t * A j i + t ^ 2 * A j j := by
  rw [quad_eq]
  simp [mulVec_add, Matrix.mulVec_single, dotProduct_add, dotProduct_comm, smul_eq_mul, mul_add]
  ring

lemma band_abs_entry {m M : ℝ} (hm : 0 ≤ m)
    {A : Mat d} (hA : A ∈ band d m M) (i j : Fin d) : |A i j| ≤ M := by
  have hp := band_psd hm hA
  have hdiag (k : Fin d) : A k k ≤ M := by
    have h := hA.2.diag_nonneg (i := k)
    simpa [scalarId, Matrix.diag, sub_nonneg] using h
  have hsym : A j i = A i j := by simpa only [star_trivial] using hp.isHermitian.apply i j
  have h₁ := quad_nonneg hp (Pi.single i 1 + Pi.single j 1)
  have h₂ := quad_nonneg hp (Pi.single i 1 + Pi.single j (-1))
  rw [psd_two, hsym] at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith [hdiag i, hdiag j]

lemma band_compact {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) :
    IsCompact (band d m M) := by
  refine (isCompact_closedBall (0 : Mat d) M).of_isClosed_subset (band_closed m M) ?_
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hM]
  intro i j
  exact band_abs_entry hm hA i j

lemma psd_sum {ι : Type*} (S : Finset ι) {A : ι → Mat d} (hA : ∀ i ∈ S, (A i).PosSemidef) :
    (∑ i ∈ S, A i).PosSemidef := by
  classical
  induction S using Finset.induction with
  | empty => simp [PosSemidef.zero]
  | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact (hA i (Finset.mem_insert_self _ _)).add
        (ih (fun l hl => hA l (Finset.mem_insert_of_mem hl)))

lemma band_pow_root {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) {n : ℕ} (hn : 0 < n)
    {Y : Mat d} (hY : Y ∈ band d (m ^ n) (M ^ n)) :
    ∃ X ∈ band d m M, X ^ n = Y := by
  have hy := band_posDef (pow_pos hm n) hY
  let U := hy.isHermitian.eigenvectorUnitary
  let y := hy.isHermitian.eigenvalues
  let x := fun i => (y i) ^ ((n : ℝ)⁻¹)
  let X := mixed (star U) (star U) (diagonal x)
  have hd : mixed U U Y = diagonal y := mixed_spectral hy.isHermitian
  have hX : mixed U U X = diagonal x := mixed_star_basis U _
  have hb := (band_eigs U Y hd).mp hY
  have hn' : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  refine ⟨X, (band_eigs U X hX).mpr (fun i => ?_), ?_⟩
  · constructor
    · have he := Real.rpow_le_rpow (pow_nonneg hm.le n) (hb i).1 hn'
      rwa [Real.pow_rpow_inv_natCast hm.le hn.ne'] at he
    · have he := Real.rpow_le_rpow (hy.eigenvalues_pos i).le (hb i).2 hn'
      rwa [Real.pow_rpow_inv_natCast hM hn.ne'] at he
  · apply mixed_injective U U
    rw [mixed_diag_pow hX, hd]
    congr 1
    funext i
    exact Real.rpow_inv_natCast_pow (hy.eigenvalues_pos i).le hn.ne'

end MatrixDescartes

namespace MatrixDescartes
open Matrix Set OMA.S_mo_104645
open scoped BigOperators Matrix.Norms.Elementwise

variable {d n : ℕ}

lemma scalarId_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∑ l ∈ S, scalarId d (f l) = scalarId d (∑ l ∈ S, f l) := by
  unfold scalarId
  rw [Finset.sum_smul]

lemma eigen_lower_bound (hd : 0 < d) {C : Mat d} (hC : C.PosDef) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ (C - scalarId d m).PosSemidef := by
  let e := hC.isHermitian.eigenvalues
  let U := hC.isHermitian.eigenvectorUnitary
  have he : mixed U U C = diagonal e := mixed_spectral hC.isHermitian
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image _ e hne
  have hi0 : 0 < e i := hC.eigenvalues_pos i
  refine ⟨min 1 (e i), lt_min one_pos hi0, min_le_left _ _, ?_⟩
  rw [← mixed_psd_iff U (C - _), mixed_sub, mixed_scalarId, he, psd_diag_sub_scalar]
  intro j
  exact (min_le_right _ _).trans (hi j (Finset.mem_univ j))

lemma eigen_upper_bounds {C : Fin n → Mat d} (hC : ∀ l, (C l).PosDef) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l, (scalarId d B - C l).PosSemidef := by
  let e : Fin n → Fin d → ℝ := fun l => (hC l).isHermitian.eigenvalues
  let B := ∑ l : Fin n, ∑ i : Fin d, e l i
  have he (l : Fin n) (i : Fin d) : 0 ≤ e l i := (hC l).eigenvalues_pos i |>.le
  refine ⟨B, Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => he l i, ?_⟩
  intro l
  let U := (hC l).isHermitian.eigenvectorUnitary
  have hdiag : mixed U U (C l) = diagonal (e l) := mixed_spectral (hC l).isHermitian
  rw [← mixed_psd_iff U (scalarId d B - C l), mixed_sub, mixed_scalarId, hdiag, psd_scalar_sub_diag]
  intro i
  exact (Finset.single_le_sum (fun j _ => he l j) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => he j k) (Finset.mem_univ l))

/-- Apply the inverse Sylvester map twice and multiply by the two eigenvalues.
    This kernel takes positive semidefinite coefficients to positive semidefinite terms. -/
noncomputable def flowKernel (a : Fin d → ℝ) (p : ℝ) : Mat d :=
  (4 : ℝ) • ((gram a ⊙ cauchy a) ⊙ pk a p)

lemma flowKernel_psd {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    (flowKernel a p).PosSemidef :=
  (((gram_psd a).hadamard (cauchy_psd ha)).hadamard (power_psd hp hp' ha)).smul (by norm_num)

lemma flowKernel_apply (a : Fin d → ℝ) (p : ℝ) (i j : Fin d) :
    flowKernel a p i j = (4 * a i * a j / (a i + a j)^2) * ((a i)^p + (a j)^p) := by
  simp only [flowKernel, Matrix.smul_apply, smul_eq_mul, hadamard_apply, gram, vecMulVec_apply,
    cauchy, pk, powerKernel, of_apply, div_eq_mul_inv, pow_two, _root_.mul_inv_rev]
  ring

lemma scalar_flowKernel {x : Fin d → ℝ} (hx : ∀ i, 0 < x i)
    (hn : 0 < n) (l : Fin n) (r : ℝ) :
    scalarId d r ⊙ flowKernel (fun i => x i ^ n) (frac n l) =
      diagonal (fun i => 2 * r * x i ^ l.val) := by
  ext i j
  rw [scalarId_diag, hadamard_apply, flowKernel_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [diagonal_apply_eq, pow_frac (hx i).le hn]
    have hi : 0 < x i ^ n := pow_pos (hx i) _
    field_simp
    ring
  · simp [diagonal_apply_ne _ hij]

noncomputable def flow (C : Fin n → Mat d) (U : unitaryGroup (Fin d) ℝ) (x : Fin d → ℝ) : Mat d :=
  ∑ l : Fin n, mixed U U (C l) ⊙ flowKernel (fun i => x i ^ n) (frac n l)

lemma hadamard_sub_left (A B K : Mat d) : (A - B) ⊙ K = A ⊙ K - B ⊙ K := by
  ext i j
  simp only [hadamard_apply, Matrix.sub_apply, sub_mul]

lemma flow_lower {C : Fin n → Mat d} (hC : ∀ l, (C l).PosDef)
    (hn : 0 < n) (U : unitaryGroup (Fin d) ℝ) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hC0 : (C ⟨0, hn⟩ - scalarId d m).PosSemidef) :
    (flow C U x - scalarId d (m ^ n)).PosSemidef := by
  let a := fun i => x i ^ n
  let A := fun l : Fin n => mixed U U (C l)
  let K := fun l : Fin n => flowKernel a (frac n l)
  let zeroIdx : Fin n := ⟨0, hn⟩
  let lo := fun l : Fin n => if l = zeroIdx then m ^ n else 0
  have hK (l : Fin n) : (K l).PosSemidef :=
    flowKernel_psd (fun i => pow_pos (hx i) _) (frac_nonneg _ _) (frac_lt l.isLt)
  have hsum : (∑ l : Fin n, (A l ⊙ K l - scalarId d (lo l))).PosSemidef := by
    apply psd_sum
    intro l _
    by_cases hl : l = zeroIdx
    · subst l
      have hml : m ^ n ≤ m := by
        simpa only [pow_one] using pow_le_pow_of_le_one hm.le hm1 (show 1 ≤ n by omega)
      have hbound : (A zeroIdx - scalarId d m).PosSemidef := by
        have h := mixed_posSemidef U hC0
        simpa only [mixed_sub, mixed_scalarId, A, zeroIdx] using h
      have hres : (scalarId d m ⊙ K zeroIdx - scalarId d (m ^ n)).PosSemidef := by
        change (scalarId d m ⊙ flowKernel (fun i => x i ^ n) (frac n zeroIdx) -
          scalarId d (m ^ n)).PosSemidef
        rw [scalar_flowKernel hx hn]
        apply psd_diag_sub_scalar.mpr
        intro i
        change m ^ n ≤ 2 * m * x i ^ (0 : ℕ)
        rw [pow_zero, mul_one]
        linarith
      have h := (hbound.hadamard (hK zeroIdx)).add hres
      rw [hadamard_sub_left] at h
      have he : (A zeroIdx ⊙ K zeroIdx - scalarId d (lo zeroIdx)) =
          (A zeroIdx ⊙ K zeroIdx - scalarId d m ⊙ K zeroIdx) +
            (scalarId d m ⊙ K zeroIdx - scalarId d (m ^ n)) := by
        simp only [lo, if_pos rfl]
        abel
      rwa [he]
    · simpa only [lo, if_neg hl, scalarId, zero_smul, sub_zero] using
        (mixed_posSemidef U (hC l).posSemidef).hadamard (hK l)
  rw [Finset.sum_sub_distrib, scalarId_sum] at hsum
  have hlo : ∑ l : Fin n, lo l = m ^ n := by simp [lo]
  rwa [hlo] at hsum

lemma flow_upper {C : Fin n → Mat d} (hn : 0 < n)
    (U : unitaryGroup (Fin d) ℝ) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 1 ≤ M) (hM' : 2 * B * n ≤ M)
    (hxM : ∀ i, x i ≤ M) (hCB : ∀ l, (scalarId d B - C l).PosSemidef) :
    (scalarId d (M ^ n) - flow C U x).PosSemidef := by
  let a := fun i => x i ^ n
  let A := fun l : Fin n => mixed U U (C l)
  let K := fun l : Fin n => flowKernel a (frac n l)
  let γ := 2 * B * M ^ (n - 1)
  have hK (l : Fin n) : (K l).PosSemidef :=
    flowKernel_psd (fun i => pow_pos (hx i) _) (frac_nonneg _ _) (frac_lt l.isLt)
  have hsum : (∑ l : Fin n, (scalarId d γ - A l ⊙ K l)).PosSemidef := by
    apply psd_sum
    intro l _
    have hbound : (scalarId d B - A l).PosSemidef := by
      simpa only [mixed_sub, mixed_scalarId, A] using mixed_posSemidef U (hCB l)
    have hres : (scalarId d γ - scalarId d B ⊙ K l).PosSemidef := by
      change (scalarId d γ - scalarId d B ⊙ flowKernel (fun i => x i ^ n) (frac n l)).PosSemidef
      rw [scalar_flowKernel hx hn]
      apply psd_scalar_sub_diag.mpr
      intro i
      have h₁ := pow_le_pow_left₀ (hx i).le (hxM i) l.val
      have h₂ := pow_le_pow_right₀ hM (Nat.le_pred_of_lt l.isLt)
      exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)
    have h := hres.add ((hbound.hadamard (hK l)))
    rw [hadamard_sub_left] at h
    have he : (scalarId d γ - A l ⊙ K l) =
        (scalarId d γ - scalarId d B ⊙ K l) +
          (scalarId d B ⊙ K l - A l ⊙ K l) := by abel
    rwa [he]
  rw [Finset.sum_sub_distrib, scalarId_sum] at hsum
  have hγ : (∑ _ : Fin n, γ) ≤ M ^ n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, γ]
    calc
      (n : ℝ) * (2 * B * M ^ (n - 1)) = (2 * B * n) * M ^ (n - 1) := by ring
      _ ≤ M * M ^ (n - 1) := mul_le_mul_of_nonneg_right hM' (by positivity)
      _ = M ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h := (scalarId_psd (d := d) (sub_nonneg.mpr hγ)).add hsum
  rw [← scalarId_sub] at h
  have he : scalarId d (M ^ n) - flow C U x =
      (scalarId d (M ^ n) - scalarId d (∑ _ : Fin n, γ)) +
        (scalarId d (∑ _ : Fin n, γ) - ∑ l : Fin n, A l ⊙ K l) := by
    change _ - (∑ l : Fin n, A l ⊙ K l) = _
    abel
  rwa [he]

end MatrixDescartes

namespace MatrixDescartes
open Matrix Set OMA.S_mo_104645
open scoped BigOperators Matrix.Norms.Elementwise

variable {d n : ℕ}

lemma flow_apply (hn : 0 < n) {C : Fin n → Mat d} {X : Mat d}
    {U : unitaryGroup (Fin d) ℝ} {x : Fin d → ℝ} (hx : ∀ i, 0 < x i)
    (hdiag : mixed U U X = diagonal x) (i j : Fin d) :
    flow C U x i j =
      (4 * x i ^ n * x j ^ n / (x i ^ n + x j ^ n)^2) *
        mixed U U (coefficientSum C X) i j := by
  simp only [flow, Matrix.sum_apply, hadamard_apply, flowKernel_apply, pow_frac (hx i).le hn,
    pow_frac (hx j).le hn, coefficientSum, mixed_sum, mixed_add, mixed_mul U U U,
    mixed_diag_pow hdiag, Matrix.add_apply, mul_diagonal, diagonal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

def lyap (P A : Mat d) : Mat d := P * A + A * P

/-- A polynomial equation for the graph of the fixed-point update. -/
def updateRel (C : Fin n → Mat d) (X Z : Mat d) : Prop :=
  lyap (X ^ n) (lyap (X ^ n) (Z ^ n)) =
    (4 : ℝ) • (X ^ n * coefficientSum C X * X ^ n)

lemma update_entries {C : Fin n → Mat d} {X Z : Mat d}
    {U : unitaryGroup (Fin d) ℝ} {x : Fin d → ℝ}
    (hd : mixed U U X = diagonal x) :
    updateRel C X Z ↔ ∀ i j,
      (x i ^ n + x j ^ n)^2 * mixed U U (Z ^ n) i j =
        4 * x i ^ n * x j ^ n * mixed U U (coefficientSum C X) i j := by
  have hl (i j : Fin d) :
      mixed U U (lyap (X ^ n) (lyap (X ^ n) (Z ^ n))) i j =
        (x i ^ n + x j ^ n)^2 * mixed U U (Z ^ n) i j := by
    simp only [lyap, mixed_add, mixed_mul U U U, mixed_diag_pow hd,
      Matrix.add_apply, mul_diagonal, diagonal_mul]
    ring
  have hr (i j : Fin d) :
      mixed U U ((4 : ℝ) • (X ^ n * coefficientSum C X * X ^ n)) i j =
        4 * x i ^ n * x j ^ n * mixed U U (coefficientSum C X) i j := by
    simp only [mixed_smul, mixed_mul U U U, mixed_diag_pow hd, Matrix.smul_apply,
      smul_eq_mul, mul_diagonal, diagonal_mul]
    ring
  unfold updateRel
  constructor
  · intro he i j
    rw [← hl i j, ← hr i j, he]
  · intro he
    apply mixed_injective U U
    ext i j
    rw [hl, hr, he i j]

lemma update_iff_flow (hn : 0 < n) {C : Fin n → Mat d} {X Z : Mat d}
    {U : unitaryGroup (Fin d) ℝ} {x : Fin d → ℝ} (hx : ∀ i, 0 < x i)
    (hd : mixed U U X = diagonal x) :
    updateRel C X Z ↔ mixed U U (Z ^ n) = flow C U x := by
  have hs (i j : Fin d) : 0 < x i ^ n + x j ^ n :=
    add_pos (pow_pos (hx i) _) (pow_pos (hx j) _)
  have hflow (i j : Fin d) :
      (x i ^ n + x j ^ n)^2 * flow C U x i j =
        4 * x i ^ n * x j ^ n * mixed U U (coefficientSum C X) i j := by
    rw [flow_apply hn hx hd]
    field_simp [(hs i j).ne']
  rw [update_entries hd]
  constructor
  · intro he
    ext i j
    exact mul_left_cancel₀ (pow_ne_zero _ (hs i j).ne') ((he i j).trans (hflow i j).symm)
  · intro he i j
    rw [he, hflow]

lemma band_mix_iff {m M : ℝ} (U : unitaryGroup (Fin d) ℝ) (A : Mat d) :
    mixed U U A ∈ band d m M ↔ A ∈ band d m M := by
  change ((mixed U U A - scalarId d m).PosSemidef ∧ (scalarId d M - mixed U U A).PosSemidef) ↔ _
  rw [← mixed_scalarId U m, ← mixed_scalarId U M, ← mixed_sub, ← mixed_sub,
    mixed_psd_iff, mixed_psd_iff]
  rfl

lemma update_exists_unique {C : Fin n → Mat d} (hC : ∀ l, (C l).PosDef)
    (hn : 0 < n) {m B M : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 0 ≤ B)
    (hM : 1 ≤ M) (hM' : 2 * B * n ≤ M)
    (hC0 : (C ⟨0, hn⟩ - scalarId d m).PosSemidef)
    (hCB : ∀ l, (scalarId d B - C l).PosSemidef) (X : band d m M) :
    ∃! Z : band d m M, updateRel C X.val Z.val := by
  have hX := band_posDef hm X.property
  let U := hX.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  have hx : ∀ i, 0 < x i := hX.eigenvalues_pos
  have hxd : mixed U U X.val = diagonal x := mixed_spectral hX.isHermitian
  have hxe := (band_eigs U X.val hxd).mp X.property
  have hflow : flow C U x ∈ band d (m ^ n) (M ^ n) :=
    ⟨flow_lower hC hn U hx hm hm1 hC0, flow_upper hn U hx hB hM hM' (fun i => (hxe i).2) hCB⟩
  obtain ⟨Z', hZ', he⟩ := band_pow_root hm (zero_le_one.trans hM) hn hflow
  let Z := mixed (star U) (star U) Z'
  have hZ : Z ∈ band d m M := (band_mix_iff (star U) Z').2 hZ'
  have hz : mixed U U Z = Z' := mixed_star_basis U Z'
  have hzp : mixed U U (Z ^ n) = flow C U x := by rw [mixed_pow, hz, he]
  refine ⟨⟨Z, hZ⟩, (update_iff_flow hn hx hxd).2 hzp, ?_⟩
  intro W hW
  apply Subtype.ext
  apply posDef_pow_injective (band_posDef hm W.property) (band_posDef hm hZ) hn
  apply mixed_injective U U
  exact ((update_iff_flow hn hx hxd).1 hW).trans hzp.symm

lemma update_closed (C : Fin n → Mat d) (m M : ℝ) :
    IsClosed {p : (band d m M) × (band d m M) | updateRel C p.1.val p.2.val} := by
  unfold updateRel lyap coefficientSum
  apply isClosed_eq
  · fun_prop
  · fun_prop

lemma continuous_of_relation {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {R : K → K → Prop} (hR : IsClosed {p : K × K | R p.1 p.2})
    {f : K → K} (hf : ∀ x y, R x y ↔ y = f x) :
    Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have hc : IsClosed ({p : K × K | R p.1 p.2} ∩ Prod.snd ⁻¹' s) :=
    hR.inter (hs.preimage continuous_snd)
  have he : Prod.fst '' ({p : K × K | R p.1 p.2} ∩ Prod.snd ⁻¹' s) = f ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨⟨v, w⟩, ⟨hr, hw⟩, hx⟩
      have hwf : w = f v := (hf v w).mp hr
      change w ∈ s at hw
      simpa only [mem_preimage, ← hx, ← hwf] using hw
    · intro hx
      exact ⟨(x, f x), ⟨(hf x (f x)).2 rfl, hx⟩, rfl⟩
  rw [← he]
  exact (hc.isCompact.image continuous_fst).isClosed

lemma root_of_fixed_update {C : Fin n → Mat d} {X : Mat d} (hX : X.PosDef)
    (hrel : updateRel C X X) : G C X = 0 := by
  let U := hX.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  have hd : mixed U U X = diagonal x := mixed_spectral hX.isHermitian
  have he := (update_entries hd).1 hrel
  apply sub_eq_zero.mpr
  apply mixed_injective U U
  ext i j
  have hi := pow_pos (hX.eigenvalues_pos i) n
  have hj := pow_pos (hX.eigenvalues_pos j) n
  have h := he i j
  have hpow (k l : Fin d) :
      (x k ^ n + x l ^ n)^2 * mixed U U (X ^ n) k l =
        4 * x k ^ n * x l ^ n * mixed U U (X ^ n) k l := by
    rw [mixed_diag_pow hd]
    rcases eq_or_ne k l with rfl | hkl
    · rw [diagonal_apply_eq]
      ring
    · rw [diagonal_apply_ne _ hkl, mul_zero, mul_zero]
  apply mul_left_cancel₀ (a := 4 * x i ^ n * x j ^ n) (by positivity)
  exact (hpow i j).symm.trans h

lemma exists_root (hd : 0 < d) (hn : 0 < n) {C : Fin n → Mat d} (hC : ∀ l, (C l).PosDef) :
    ∃ X : Mat d, X.PosDef ∧ G C X = 0 := by
  obtain ⟨m, hm, hm1, hC0⟩ := eigen_lower_bound hd (hC ⟨0, hn⟩)
  obtain ⟨B, hB, hCB⟩ := eigen_upper_bounds hC
  let M := 1 + 2 * B * n
  have hM' : 2 * B * n ≤ M := by unfold M; linarith
  have hM : 1 ≤ M := by
    have h₀ : 0 ≤ 2 * B * (n : ℝ) := by positivity
    unfold M
    linarith
  have hc : IsCompact (band d m M) := band_compact hm.le (zero_le_one.trans hM)
  have hne : (band d m M).Nonempty := ⟨scalarId d m, scalar_mem_band (hm1.trans hM)⟩
  let _ : CompactSpace (band d m M) := isCompact_iff_compactSpace.mp hc
  have he := update_exists_unique hC hn hm hm1 hB hM hM' hC0 hCB
  let f : band d m M → band d m M := fun X => Classical.choose (he X)
  have hf (X Z : band d m M) : updateRel C X.val Z.val ↔ Z = f X := by
    have h := Classical.choose_spec (he X)
    exact ⟨h.2 Z, fun hz => hz ▸ h.1⟩
  have hcont : Continuous f := continuous_of_relation (update_closed C m M) hf
  let F : C(band d m M, band d m M) := ⟨f, hcont⟩
  obtain ⟨X, hX⟩ := MatrixDescartesBrouwer.brouwer_fixed_point (band d m M)
    (band_convex m M) hc hne F
  have hX' := band_posDef hm X.property
  exact ⟨X.val, hX', root_of_fixed_update hX' ((hf X X).2 hX.symm)⟩

end MatrixDescartes

theorem OMA.solution : type_of% @OMA.S_mo_104645.main := by
  intro d n hd hn C hC
  obtain ⟨X, hX, hG⟩ := MatrixDescartes.exists_root hd hn hC
  refine ⟨X, ⟨hX, hG⟩, ?_⟩
  intro Y hY
  exact MatrixDescartes.unique_root hn hC hY.1 hX hY.2 hG
