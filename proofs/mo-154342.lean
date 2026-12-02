import OMAStatements.S_mo_154342
/- References:
A. A. Albert, Quasigroups. I, Theorem 2 and its corollary (1943), https://doi.org/10.1090/S0002-9947-1943-0009962-7
-/

namespace OMA.Mo154342

open OMA.S_mo_154342

-- Equating two such constraints with a shared right side identifies two operations.
def copyEquation (i j : ℕ) : Constraint :=
  .eqn (.app 8 (.app i (.var 0) (.var 1)) (.var 2))
    (.app 9 (.app j (.var 0) (.var 1)) (.var 2))

-- Symbols 0, 2 and 3 are copies of multiplication.
-- Symbols 1, 4 and 5 are copies of left division.
def rightUnit : Constraint :=
  .eqn (.app 2 (.app 3 (.var 0) (.app 1 (.var 1) (.var 1))) (.app 4 (.var 1) (.var 1)))
    (.app 0 (.var 0) (.app 5 (.var 1) (.var 1)))

def leftUnit : Constraint :=
  .eqn (.app 2 (.app 4 (.var 1) (.var 1)) (.app 3 (.app 1 (.var 1) (.var 1)) (.var 0)))
    (.app 0 (.app 5 (.var 1) (.var 1)) (.var 0))

def leftDivision : Constraint :=
  .eqn (.app 0 (.var 0) (.app 1 (.var 0) (.var 1)))
    (.app 2 (.app 4 (.var 0) (.var 0)) (.var 1))

def forbidCompletion : Constraint := .noCompletion 0 1 2

def constraints : List Constraint :=
  [copyEquation 0 6, copyEquation 2 6, copyEquation 3 6,
    copyEquation 1 7, copyEquation 4 7, copyEquation 5 7,
    rightUnit, leftUnit, leftDivision, forbidCompletion]

theorem constraints_valid : ∀ c ∈ constraints, c.Valid := by
  intro c hc
  simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Constraint.Valid, copyEquation, rightUnit, leftUnit, leftDivision, forbidCompletion]
    decide

theorem group_isotope_assoc {S : Type} {q : Op S} {e : S}
    (hl : ∀ x, q e x = x) (hr : ∀ x, q x e = x)
    (h : GroupIsotope q) : ∀ x y z, q (q x y) z = q x (q y z) := by
  obtain ⟨g, a, b, c, hc⟩ := h
  let _ : Group S := g
  change ∀ x y, c (q x y) = a x * b y at hc
  have hm (x y : S) : c (q x y) = c x * (b e)⁻¹ * (a e)⁻¹ * c y := by
    calc
      c (q x y) = a x * b y := hc x y
      _ = (a x * b e) * (b e)⁻¹ * (a e)⁻¹ * (a e * b y) := by group
      _ = _ := by rw [← hc x e, ← hc e y, hr, hl]
  intro x y z
  apply c.injective
  simp only [hm]
  group

def assignment {S : Type} (x y z : S) (i : ℕ) : S :=
  if i = 0 then x else if i = 1 then y else z

theorem operations_agree {S : Type} {q : ℕ → Op S} {i j k : ℕ} (p : S)
    (latin : Latin (q 8)) (hi : (copyEquation i k).Holds q)
    (hj : (copyEquation j k).Holds q) : q i = q j := by
  funext x y
  exact (latin.2 p).1 ((hi (assignment x y p)).trans (hj (assignment x y p)).symm)

theorem forced {S : Type} {q : ℕ → Op S} (model : Models constraints q) :
    ¬ GroupIsotope (q 0) := by
  intro hGroup
  obtain ⟨⟨p⟩, latin, holds⟩ := model
  have hMul (i : ℕ) (hi : copyEquation i 6 ∈ constraints) : q i = q 0 :=
    operations_agree p (latin 8) (holds _ hi) (holds _ (by simp [constraints]))
  have hDivision (i : ℕ) (hi : copyEquation i 7 ∈ constraints) : q i = q 1 :=
    operations_agree p (latin 8) (holds _ hi) (holds _ (by simp [constraints]))
  have h2 := hMul 2 (by simp [constraints])
  have h3 := hMul 3 (by simp [constraints])
  have h4 := hDivision 4 (by simp [constraints])
  have h5 := hDivision 5 (by simp [constraints])

  have hRight (x y : S) : q 0 x (q 1 y y) = x := by
    have h : q 2 (q 3 x (q 1 y y)) (q 4 y y) = q 0 x (q 5 y y) :=
      holds rightUnit (by simp [constraints]) (assignment x y p)
    rw [h2, h3, h4, h5] at h
    exact ((latin 0).2 (q 1 y y)).1 h
  have hLeft (x y : S) : q 0 (q 1 y y) x = x := by
    have h : q 2 (q 4 y y) (q 3 (q 1 y y) x) = q 0 (q 5 y y) x :=
      holds leftUnit (by simp [constraints]) (assignment x y p)
    rw [h2, h3, h4, h5] at h
    exact ((latin 0).1 (q 1 y y)).1 h
  have hDiv (x y : S) : q 0 x (q 1 x y) = y := by
    have h : q 0 x (q 1 x y) = q 2 (q 4 x x) y :=
      holds leftDivision (by simp [constraints]) (assignment x y p)
    rwa [h2, h4, hLeft] at h

  have hAssoc := group_isotope_assoc (fun x => hLeft x p) (fun x => hRight x p) hGroup
  apply holds forbidCompletion (by simp [constraints])
  refine ⟨q 0, latin 0, ?_⟩
  intro x y z
  rw [h2, hAssoc, hDiv]

def mulTable (x y : Fin 5) : Fin 5 :=
  ![![0, 1, 2, 3, 4],
    ![1, 0, 3, 4, 2],
    ![2, 3, 4, 0, 1],
    ![3, 4, 1, 2, 0],
    ![4, 2, 0, 1, 3]] x y

def divTable (x y : Fin 5) : Fin 5 :=
  ![![0, 1, 2, 3, 4],
    ![1, 0, 4, 2, 3],
    ![3, 4, 0, 1, 2],
    ![4, 2, 3, 0, 1],
    ![2, 3, 1, 4, 0]] x y

def tableOps (i : ℕ) : Op (Fin 5) :=
  if i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 7 then divTable else mulTable

theorem latin_of_injective {f : Op (Fin 5)}
    (row : ∀ x y z, f x y = f x z → y = z)
    (col : ∀ x y z, f y x = f z x → y = z) : Latin f :=
  ⟨fun x => ⟨row x, Finite.surjective_of_injective (row x)⟩,
    fun x => ⟨col x, Finite.surjective_of_injective (col x)⟩⟩

theorem table_latin (i : ℕ) : Latin (tableOps i) := by
  unfold tableOps
  split <;> exact latin_of_injective (by decide) (by decide)

theorem table_copy {i j : ℕ} (h : tableOps i = tableOps j) :
    (copyEquation i j).Holds tableOps := by
  intro v
  change mulTable (tableOps i (v 0) (v 1)) (v 2) = mulTable (tableOps j (v 0) (v 1)) (v 2)
  rw [h]

theorem table_no_completion : forbidCompletion.Holds tableOps := by
  rintro ⟨h, _, hh⟩
  change ∀ x y z, h (mulTable x y) (divTable y z) = mulTable x z at hh
  have hRight : ∀ x : Fin 5, mulTable x 0 = x := by decide
  have hDiv : ∀ z : Fin 5, divTable 0 z = z := by decide
  have hAgrees (x z : Fin 5) : h x z = mulTable x z := by
    simpa only [hRight, hDiv] using hh x 0 z
  have hNonassoc : mulTable (mulTable 1 1) 2 ≠ mulTable 1 (mulTable 1 2) := by decide
  have hValue : divTable 1 (mulTable 1 2) = 2 := by decide
  apply hNonassoc
  simpa only [hValue, hAgrees] using hh 1 1 (mulTable 1 2)

theorem table_model : Models constraints tableOps := by
  refine ⟨⟨0⟩, table_latin, ?_⟩
  intro c hc
  simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hDiagonal : ∀ x : Fin 5, divTable x x = 0 := by decide
  have hLeft : ∀ x : Fin 5, mulTable 0 x = x := by decide
  have hRight : ∀ x : Fin 5, mulTable x 0 = x := by decide
  have hDiv : ∀ x y : Fin 5, mulTable x (divTable x y) = y := by decide
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact table_copy rfl
  · intro v
    change mulTable (mulTable (v 0) (divTable (v 1) (v 1))) (divTable (v 1) (v 1)) =
      mulTable (v 0) (divTable (v 1) (v 1))
    rw [hDiagonal, hRight]
  · intro v
    change mulTable (divTable (v 1) (v 1)) (mulTable (divTable (v 1) (v 1)) (v 0)) =
      mulTable (divTable (v 1) (v 1)) (v 0)
    rw [hDiagonal, hLeft]
  · intro v
    change mulTable (v 0) (divTable (v 0) (v 1)) = mulTable (divTable (v 0) (v 0)) (v 1)
    rw [hDiagonal, hLeft, hDiv]
  · exact table_no_completion

end OMA.Mo154342

open OMA.Mo154342 in
theorem OMA.solution : type_of% @OMA.S_mo_154342.main := by
  refine ⟨constraints, constraints_valid, ⟨Fin 5, tableOps, table_model⟩, ?_⟩
  intro S q model
  exact ⟨forbidCompletion, by simp [constraints], 0, by decide, forced model⟩
