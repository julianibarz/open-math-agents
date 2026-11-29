import OMAStatements.S_mo_244098

-- Problem: Integrability property of polynomials in several variables
-- Upstream: formal-conjectures statements/mo-244098.lean:0 (declaration OMA.S_mo_244098.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Real closed field quantifier elimination adapted from
-- proofs/TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.lean.

namespace TarskiProof

open FirstOrder

/- Section 1: Signs, IntPair, MPoly, UPoly -/

noncomputable def realSign (x : ℝ) : ℕ :=
  if x = 0 then 0 else if 0 < x then 1 else 2

def negSign (s : ℕ) : ℕ :=
  if s = 1 then 2 else if s = 2 then 1 else 0

lemma realSign_eq_zero_iff (x : ℝ) : realSign x = 0 ↔ x = 0 := by
  unfold realSign
  split_ifs <;> simp_all

lemma realSign_eq_one_iff (x : ℝ) : realSign x = 1 ↔ 0 < x := by
  unfold realSign
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h2]

lemma realSign_eq_two_iff (x : ℝ) : realSign x = 2 ↔ x < 0 := by
  unfold realSign
  split_ifs with h1 h2
  · simp [h1]
  · exact ⟨fun h => (by cases h), fun h => absurd (lt_trans h h2) (lt_irrefl _)⟩
  · constructor
    · intro _; exact lt_of_le_of_ne (not_lt.mp h2) h1
    · intro _; rfl

lemma realSign_lt_three (x : ℝ) : realSign x < 3 := by
  unfold realSign; split_ifs <;> omega

lemma realSign_neg (x : ℝ) : realSign (-x) = negSign (realSign x) := by
  unfold realSign negSign
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h1 : -x ≠ 0 := by linarith
    have h2 : 0 < -x := by linarith
    have h3 : x ≠ 0 := ne_of_lt h
    have h4 : ¬ (0 < x) := not_lt.mpr (le_of_lt h)
    simp [h1, h2, h3, h4]
  · simp
  · have h1 : -x ≠ 0 := by linarith
    have h2 : ¬ (0 < -x) := by linarith
    have h3 : x ≠ 0 := ne_of_gt h
    simp [h1, h2, h3, h]

lemma realSign_mul_pos {a x : ℝ} (ha : 0 < a) : realSign (a * x) = realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [(realSign_eq_two_iff _).2 (mul_neg_of_pos_of_neg ha hx), (realSign_eq_two_iff _).2 hx]
  · simp [realSign]
  · rw [(realSign_eq_one_iff _).2 (mul_pos ha hx), (realSign_eq_one_iff _).2 hx]

lemma realSign_mul_neg {a x : ℝ} (ha : a < 0) : realSign (a * x) = negSign (realSign x) := by
  have : a * x = (-a) * (-x) := by ring
  rw [this, realSign_mul_pos (by linarith), realSign_neg]

lemma realSign_eq_of_eq_sign {x y : ℝ} (h : realSign x = realSign y) :
    (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← realSign_eq_zero_iff, ← realSign_eq_zero_iff, h]
  · rw [← realSign_eq_one_iff, ← realSign_eq_one_iff, h]
  · rw [← realSign_eq_two_iff, ← realSign_eq_two_iff, h]

abbrev IntPair := ℕ × ℕ

def addZ (z₁ z₂ : IntPair) : IntPair := (z₁.1 + z₂.1, z₁.2 + z₂.2)
def negZ (z : IntPair) : IntPair := (z.2, z.1)
def mulZ (z₁ z₂ : IntPair) : IntPair :=
  (z₁.1 * z₂.1 + z₁.2 * z₂.2, z₁.1 * z₂.2 + z₁.2 * z₂.1)
def scaleNatZ (k : ℕ) (z : IntPair) : IntPair := (k * z.1, k * z.2)
def signZ (z : IntPair) : ℕ :=
  if z.1 = z.2 then 0 else if z.2 < z.1 then 1 else 2

noncomputable def evalZ (z : IntPair) : ℝ := (z.1 : ℝ) - (z.2 : ℝ)

@[simp] lemma evalZ_add (z₁ z₂ : IntPair) : evalZ (addZ z₁ z₂) = evalZ z₁ + evalZ z₂ := by
  simp [evalZ, addZ]; ring

@[simp] lemma evalZ_neg (z : IntPair) : evalZ (negZ z) = -evalZ z := by
  simp [evalZ, negZ]

@[simp] lemma evalZ_mul (z₁ z₂ : IntPair) : evalZ (mulZ z₁ z₂) = evalZ z₁ * evalZ z₂ := by
  simp [evalZ, mulZ]; ring

@[simp] lemma evalZ_scaleNat (k : ℕ) (z : IntPair) :
    evalZ (scaleNatZ k z) = (k : ℝ) * evalZ z := by
  simp [evalZ, scaleNatZ]; ring

lemma signZ_eq_realSign (z : IntPair) : signZ z = realSign (evalZ z) := by
  unfold signZ realSign evalZ
  by_cases h1 : z.1 = z.2
  · simp [h1]
  · have h1r : (z.1 : ℝ) - (z.2 : ℝ) ≠ 0 := by
      intro h; apply h1; exact Nat.cast_injective (sub_eq_zero.mp h)
    by_cases h2 : z.2 < z.1
    · have h2r : (0 : ℝ) < (z.1 : ℝ) - (z.2 : ℝ) := by
        have : (z.2 : ℝ) < (z.1 : ℝ) := Nat.cast_lt.mpr h2
        linarith
      simp [h1, h2, h1r, h2r]
    · have h2r : ¬ ((0 : ℝ) < (z.1 : ℝ) - (z.2 : ℝ)) := by
        have : (z.1 : ℝ) ≤ (z.2 : ℝ) := Nat.cast_le.mpr (not_lt.mp h2)
        linarith
      simp [h1, h2, h1r, h2r]

/- Multivariate Polynomials `MPoly` -/

abbrev MPoly := List (List ℕ × IntPair)

def addExps (e₁ e₂ : List ℕ) : List ℕ :=
  (List.range (max e₁.length e₂.length)).map fun i => e₁.getD i 0 + e₂.getD i 0

def zeroM : MPoly := []
def oneM : MPoly := [([], (1, 0))]
def varM (v : ℕ) : MPoly := [((List.range (v + 1)).map fun i => if i = v then 1 else 0, (1, 0))]
def addM (p q : MPoly) : MPoly := p ++ q
def negM (p : MPoly) : MPoly := p.map fun t => (t.1, negZ t.2)
def subM (p q : MPoly) : MPoly := addM p (negM q)
def mulM (p q : MPoly) : MPoly :=
  p.flatMap fun t₁ => q.map fun t₂ => (addExps t₁.1 t₂.1, mulZ t₁.2 t₂.2)
def scaleNatM (k : ℕ) (p : MPoly) : MPoly :=
  p.map fun t => (t.1, scaleNatZ k t.2)

def evalZeroZ (p : MPoly) : IntPair :=
  p.foldl (fun acc t => if t.1.all (fun e => e == 0) then addZ acc t.2 else acc) (0, 0)

def evalZeroSign (p : MPoly) : ℕ := signZ (evalZeroZ p)

noncomputable def evalMon (e : List ℕ) (ρ : ℕ → ℝ) : ℝ :=
  ∏ i ∈ Finset.range e.length, (ρ i) ^ (e.getD i 0)

noncomputable def evalM (p : MPoly) (ρ : ℕ → ℝ) : ℝ :=
  (p.map fun t => evalZ t.2 * evalMon t.1 ρ).sum

@[simp] lemma evalM_nil (ρ : ℕ → ℝ) : evalM [] ρ = 0 := by simp [evalM]
@[simp] lemma evalM_zero (ρ : ℕ → ℝ) : evalM zeroM ρ = 0 := by simp [evalM, zeroM]

@[simp] lemma evalM_one (ρ : ℕ → ℝ) : evalM oneM ρ = 1 := by
  simp [evalM, oneM, evalZ, evalMon]

lemma evalMon_eq_range (e : List ℕ) (ρ : ℕ → ℝ) {M : ℕ} (hM : e.length ≤ M) :
    evalMon e ρ = ∏ i ∈ Finset.range M, (ρ i) ^ (e.getD i 0) := by
  unfold evalMon
  apply Finset.prod_subset (Finset.range_mono hM)
  intro i _ hi
  simp only [Finset.mem_range, not_lt] at hi
  have hget : e.getD i 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rw [hget, pow_zero]

lemma evalMon_addExps (e₁ e₂ : List ℕ) (ρ : ℕ → ℝ) :
    evalMon (addExps e₁ e₂) ρ = evalMon e₁ ρ * evalMon e₂ ρ := by
  set M := max e₁.length e₂.length
  have hlen : (addExps e₁ e₂).length = M := by simp [addExps, M]
  rw [evalMon_eq_range e₁ ρ (le_max_left _ _), evalMon_eq_range e₂ ρ (le_max_right _ _),
    ← Finset.prod_mul_distrib]
  unfold evalMon
  rw [hlen]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hget : (addExps e₁ e₂).getD i 0 = e₁.getD i 0 + e₂.getD i 0 := by
    simp [addExps, List.getD_eq_getElem?_getD, hi, M]
  rw [hget, pow_add]

@[simp] lemma evalM_var (v : ℕ) (ρ : ℕ → ℝ) : evalM (varM v) ρ = ρ v := by
  simp only [evalM, varM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    evalZ, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]
  unfold evalMon
  have hlen : ((List.range (v + 1)).map fun i => if i = v then 1 else 0).length = v + 1 := by simp
  rw [hlen, Finset.prod_eq_single v]
  · have hget : ((List.range (v + 1)).map fun i => if i = v then 1 else 0).getD v 0 = 1 := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget, pow_one]
  · intro i hi hiv
    rw [Finset.mem_range] at hi
    have hget : ((List.range (v + 1)).map fun i => if i = v then 1 else 0).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hi, hiv]
    rw [hget, pow_zero]
  · intro hv; simp at hv

@[simp] lemma evalM_add (p q : MPoly) (ρ : ℕ → ℝ) :
    evalM (addM p q) ρ = evalM p ρ + evalM q ρ := by
  simp [evalM, addM, List.map_append, List.sum_append]

@[simp] lemma evalM_neg (p : MPoly) (ρ : ℕ → ℝ) :
    evalM (negM p) ρ = -evalM p ρ := by
  induction p with
  | nil => simp [evalM, negM]
  | cons t ts ih =>
    simp only [evalM, negM, List.map_cons, List.sum_cons, evalZ_neg, neg_mul] at ih ⊢
    linarith

@[simp] lemma evalM_sub (p q : MPoly) (ρ : ℕ → ℝ) :
    evalM (subM p q) ρ = evalM p ρ - evalM q ρ := by
  simp [subM, sub_eq_add_neg]

@[simp] lemma evalM_scaleNat (k : ℕ) (p : MPoly) (ρ : ℕ → ℝ) :
    evalM (scaleNatM k p) ρ = (k : ℝ) * evalM p ρ := by
  induction p with
  | nil => simp [evalM, scaleNatM]
  | cons t ts ih =>
    simp only [evalM, scaleNatM, List.map_cons, List.sum_cons, evalZ_scaleNat] at ih ⊢
    linarith

@[simp] lemma evalM_mul (p q : MPoly) (ρ : ℕ → ℝ) :
    evalM (mulM p q) ρ = evalM p ρ * evalM q ρ := by
  have hsingle : ∀ (t₁ : List ℕ × IntPair) (l : MPoly),
      (List.map (fun t => evalZ t.2 * evalMon t.1 ρ)
        (l.map fun t₂ => (addExps t₁.1 t₂.1, mulZ t₁.2 t₂.2))).sum =
      (evalZ t₁.2 * evalMon t₁.1 ρ) * (l.map fun t => evalZ t.2 * evalMon t.1 ρ).sum := by
    intro t₁ l
    induction l with
    | nil => simp
    | cons t₂ ls ihl =>
      simp only [List.map_cons, List.sum_cons, evalZ_mul, evalMon_addExps] at ihl ⊢
      rw [ihl]; ring
  induction p with
  | nil => simp [evalM, mulM]
  | cons t₁ ts ih =>
    simp only [evalM, mulM, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hsingle t₁ q]; ring

lemma evalMon_zero (e : List ℕ) :
    evalMon e (fun _ => (0 : ℝ)) = if e.all (fun x => x == 0) then 1 else 0 := by
  unfold evalMon
  by_cases hall : e.all (fun x => x == 0) = true
  · rw [if_pos hall]
    apply Finset.prod_eq_one
    intro i hi
    rw [Finset.mem_range] at hi
    rw [List.all_eq_true] at hall
    have h0 : e[i] = 0 := beq_iff_eq.mp (hall e[i] (List.getElem_mem hi))
    have hget : e.getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, hi, h0]
    rw [hget, pow_zero]
  · rw [if_neg hall]
    have hall' : ¬ ∀ x ∈ e, x = 0 := by
      intro h; apply hall; rw [List.all_eq_true]; intro x hx; exact beq_iff_eq.mpr (h x hx)
    push Not at hall'
    obtain ⟨x, hx, hne⟩ := hall'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
    have hget : e.getD i 0 = e[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget, zero_pow hne]

lemma evalZ_evalZeroZ (p : MPoly) : evalZ (evalZeroZ p) = evalM p (fun _ => 0) := by
  unfold evalZeroZ
  have key : ∀ (l : MPoly) (init : IntPair),
      evalZ (l.foldl (fun acc t => if t.1.all (fun e => e == 0) then addZ acc t.2 else acc) init) =
        evalZ init + evalM l (fun _ => 0) := by
    intro l
    induction l with
    | nil => intro init; simp [evalM]
    | cons t ts ih =>
      intro init
      simp only [List.foldl_cons, ih, evalM, List.map_cons, List.sum_cons, evalMon_zero]
      split_ifs
      · simp; ring
      · simp
  simpa [evalZ] using key p (0, 0)

lemma evalZeroSign_eq (p : MPoly) : evalZeroSign p = realSign (evalM p (fun _ => 0)) := by
  rw [evalZeroSign, signZ_eq_realSign, evalZ_evalZeroZ]

/- Variable independence and Univariate Polynomials `UPoly` -/

def IndepOf (v : ℕ) (p : MPoly) : Prop := ∀ t ∈ p, t.1.getD v 0 = 0

lemma evalMon_update_of_getD_zero {v : ℕ} {e : List ℕ} (he : e.getD v 0 = 0)
    (ρ : ℕ → ℝ) (x : ℝ) :
    evalMon e (Function.update ρ v x) = evalMon e ρ := by
  unfold evalMon
  apply Finset.prod_congr rfl
  intro i _
  by_cases hiv : i = v
  · subst hiv; rw [he, pow_zero, pow_zero]
  · rw [Function.update_of_ne hiv]

lemma evalM_update_of_indepOf {v : ℕ} {p : MPoly} (hp : IndepOf v p) (ρ : ℕ → ℝ) (x : ℝ) :
    evalM p (Function.update ρ v x) = evalM p ρ := by
  induction p with
  | nil => simp [evalM]
  | cons t ts ih =>
    simp only [evalM, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalMon_update_of_getD_zero (hp t (List.mem_cons_self ..)),
      ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))]

lemma indepOf_zero (v : ℕ) : IndepOf v zeroM := by intro t ht; cases ht

lemma indepOf_add {v : ℕ} {p q : MPoly} (hp : IndepOf v p) (hq : IndepOf v q) :
    IndepOf v (addM p q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

lemma indepOf_neg {v : ℕ} {p : MPoly} (hp : IndepOf v p) : IndepOf v (negM p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

lemma indepOf_scaleNat {v k : ℕ} {p : MPoly} (hp : IndepOf v p) : IndepOf v (scaleNatM k p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

lemma indepOf_mul {v : ℕ} {p q : MPoly} (hp : IndepOf v p) (hq : IndepOf v q) :
    IndepOf v (mulM p q) := by
  intro t ht
  obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.mp ht
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht'
  dsimp only
  have h1 : t₁.1.getD v 0 = 0 := hp t₁ ht₁
  have h2 : t₂.1.getD v 0 = 0 := hq t₂ ht₂
  unfold addExps
  by_cases hv : v < max t₁.1.length t₂.1.length
  · rw [List.getD_eq_getElem _ _ (by simp [hv])]
    simp only [List.getElem_map, List.getElem_range]
    rw [h1, h2]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

abbrev UPoly := List MPoly

def IndepOfU (v : ℕ) (u : UPoly) : Prop := ∀ c ∈ u, IndepOf v c

def degAt (v : ℕ) (p : MPoly) : ℕ :=
  p.foldl (fun acc t => max acc (t.1.getD v 0)) 0

def zeroAt (v : ℕ) (e : List ℕ) : List ℕ :=
  (List.range e.length).map fun i => if i = v then 0 else e.getD i 0

def toUPoly (v : ℕ) (p : MPoly) : UPoly :=
  (List.range (degAt v p + 1)).map fun d =>
    (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2)

def lcU (u : UPoly) : MPoly := u.getD (u.length - 1) []
def redU (u : UPoly) : UPoly := (List.range (u.length - 1)).map fun i => u.getD i []
def derivU (u : UPoly) : UPoly :=
  (List.range (u.length - 1)).map fun i => scaleNatM (i + 1) (u.getD (i + 1) [])

def premStep (p q : UPoly) : UPoly :=
  let a := lcU p
  let b := lcU q
  let b2 := mulM b b
  let ba := mulM b a
  let sh := p.length - q.length
  (List.range (p.length - 1)).map fun i =>
    addM (mulM b2 (p.getD i []))
      (negM (if i < sh then [] else mulM ba (q.getD (i - sh) [])))

def prem2 (p q : UPoly) : UPoly :=
  (fun r => premStep r q)^[p.length - q.length + 1] p

noncomputable def evalU (u : UPoly) (ρ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range u.length, evalM (u.getD i []) ρ * x ^ i

lemma degAt_ge {v : ℕ} {p : MPoly} {t : List ℕ × IntPair} (ht : t ∈ p) :
    t.1.getD v 0 ≤ degAt v p := by
  unfold degAt
  have key : ∀ (l : MPoly) (init : ℕ),
      init ≤ l.foldl (fun acc s => max acc (s.1.getD v 0)) init ∧
      ∀ s ∈ l, s.1.getD v 0 ≤ l.foldl (fun acc s => max acc (s.1.getD v 0)) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a ls ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (a.1.getD v 0))
      refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 s hs'
  exact (key p 0).2 t ht

lemma getD_zeroAt (v : ℕ) (e : List ℕ) (i : ℕ) :
    (zeroAt v e).getD i 0 = if i = v then 0 else e.getD i 0 := by
  unfold zeroAt
  by_cases hi : i < e.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi])]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [List.getD_eq_default e 0 (by omega)]
    split_ifs <;> rfl

lemma evalMon_update_eq_zeroAt (v : ℕ) (e : List ℕ) (ρ : ℕ → ℝ) (x : ℝ) :
    evalMon e (Function.update ρ v x) = evalMon (zeroAt v e) ρ * x ^ (e.getD v 0) := by
  set M := max e.length (v + 1)
  have hze_len : (zeroAt v e).length = e.length := by simp [zeroAt]
  have hle1 : e.length ≤ M := le_max_left _ _
  have hle2 : (zeroAt v e).length ≤ M := by rw [hze_len]; exact hle1
  rw [evalMon_eq_range e _ hle1, evalMon_eq_range (zeroAt v e) ρ hle2]
  have hvM : v ∈ Finset.range M :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self v) (le_max_right _ _))
  rw [← Finset.mul_prod_erase _ _ hvM, ← Finset.mul_prod_erase _ _ hvM]
  rw [Function.update_self, getD_zeroAt, if_pos rfl, pow_zero, one_mul, mul_comm (x ^ _)]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
  rw [Function.update_of_ne hiv, getD_zeroAt, if_neg hiv]

lemma indepOfU_toUPoly (v : ℕ) (p : MPoly) : IndepOfU v (toUPoly v p) := by
  intro c hc
  unfold toUPoly at hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  intro t ht
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
  rw [getD_zeroAt, if_pos rfl]

lemma evalU_toUPoly (v : ℕ) (p : MPoly) (ρ : ℕ → ℝ) (x : ℝ) :
    evalU (toUPoly v p) ρ x = evalM p (Function.update ρ v x) := by
  unfold evalU toUPoly
  have hlen : ((List.range (degAt v p + 1)).map fun d =>
      (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2)).length =
      degAt v p + 1 := by simp
  rw [hlen]
  have hterm : ∀ d ∈ Finset.range (degAt v p + 1),
      evalM (((List.range (degAt v p + 1)).map fun d =>
        (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2)).getD d []) ρ * x ^ d =
      ((p.filter fun t => t.1.getD v 0 == d).map
        fun t => evalZ t.2 * evalMon t.1 (Function.update ρ v x)).sum := by
    intro d hd
    rw [Finset.mem_range] at hd
    have hget : ((List.range (degAt v p + 1)).map fun d =>
        (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2)).getD d [] =
        (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2) := by
      rw [List.getD_eq_getElem _ _ (by simp [hd])]; simp [hd]
    rw [hget]
    unfold evalM
    have hfilt : ∀ l : MPoly, (∀ t ∈ l, t.1.getD v 0 = d) →
        (List.map (fun t => evalZ t.2 * evalMon t.1 ρ)
          (l.map fun t => (zeroAt v t.1, t.2))).sum * x ^ d =
        (l.map fun t => evalZ t.2 * evalMon t.1 (Function.update ρ v x)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
        have htd := hl t (List.mem_cons_self ..)
        rw [evalMon_update_eq_zeroAt v t.1 ρ x, htd]; ring
    exact hfilt _ (fun t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2)
  rw [Finset.sum_congr rfl hterm]
  have hsum_all : ∀ (l : MPoly), (∀ t ∈ l, t.1.getD v 0 ≤ degAt v p) →
      ∑ d ∈ Finset.range (degAt v p + 1),
        ((l.filter fun t => t.1.getD v 0 == d).map
          fun t => evalZ t.2 * evalMon t.1 (Function.update ρ v x)).sum =
      evalM l (Function.update ρ v x) := by
    intro l hl
    induction l with
    | nil => simp [evalM]
    | cons t ts ih =>
      simp only [List.filter_cons, evalM, List.map_cons, List.sum_cons] at ih ⊢
      have hsplit : ∀ d,
          ((if (t.1.getD v 0 == d) = true then t :: ts.filter (fun s => s.1.getD v 0 == d)
            else ts.filter (fun s => s.1.getD v 0 == d)).map
              fun s => evalZ s.2 * evalMon s.1 (Function.update ρ v x)).sum =
          (if t.1.getD v 0 = d then evalZ t.2 * evalMon t.1 (Function.update ρ v x) else 0) +
          ((ts.filter fun s => s.1.getD v 0 == d).map
            fun s => evalZ s.2 * evalMon s.1 (Function.update ρ v x)).sum := by
        intro d
        by_cases hd : t.1.getD v 0 = d
        · rw [if_pos (beq_iff_eq.mpr hd), if_pos hd, List.map_cons, List.sum_cons]
        · rw [if_neg (by intro h; exact hd (beq_iff_eq.mp h)), if_neg hd, zero_add]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
      congr 1
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl t (List.mem_cons_self ..))))]
  exact hsum_all p (fun t ht => degAt_ge ht)

lemma indepOfU_lcU {v : ℕ} {u : UPoly} (hu : IndepOfU v u) : IndepOf v (lcU u) := by
  unfold lcU
  by_cases h : u.length - 1 < u.length
  · rw [List.getD_eq_getElem _ _ h]; exact hu _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]; exact indepOf_zero v

lemma indepOfU_redU {v : ℕ} {u : UPoly} (hu : IndepOfU v u) : IndepOfU v (redU u) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_range] at hi
  have hil : i < u.length := by omega
  rw [List.getD_eq_getElem _ _ hil]
  exact hu _ (List.getElem_mem hil)

lemma indepOfU_derivU {v : ℕ} {u : UPoly} (hu : IndepOfU v u) : IndepOfU v (derivU u) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_range] at hi
  have hil : i + 1 < u.length := by omega
  rw [List.getD_eq_getElem _ _ hil]
  exact indepOf_scaleNat (hu _ (List.getElem_mem hil))

lemma indepOfU_premStep {v : ℕ} {p q : UPoly} (hp : IndepOfU v p) (hq : IndepOfU v q) :
    IndepOfU v (premStep p q) := by
  intro c hc
  unfold premStep at hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  have hlp := indepOfU_lcU hp
  have hlq := indepOfU_lcU hq
  have get_ind : ∀ (w : UPoly), IndepOfU v w → ∀ j, IndepOf v (w.getD j []) := by
    intro w hw j
    by_cases hj : j < w.length
    · rw [List.getD_eq_getElem _ _ hj]; exact hw _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; exact indepOf_zero v
  refine indepOf_add (indepOf_mul (indepOf_mul hlq hlq) (get_ind p hp i)) (indepOf_neg ?_)
  split_ifs
  · exact indepOf_zero v
  · exact indepOf_mul (indepOf_mul hlq hlp) (get_ind q hq _)

lemma indepOfU_prem2 {v : ℕ} {p q : UPoly} (hp : IndepOfU v p) (hq : IndepOfU v q) :
    IndepOfU v (prem2 p q) := by
  unfold prem2
  generalize p.length - q.length + 1 = k
  induction k generalizing p with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact indepOfU_premStep (ih hp) hq

lemma length_redU (u : UPoly) : (redU u).length = u.length - 1 := by simp [redU]
lemma length_derivU (u : UPoly) : (derivU u).length = u.length - 1 := by simp [derivU]
lemma length_premStep (p q : UPoly) : (premStep p q).length = p.length - 1 := by simp [premStep]

lemma length_prem2 {p q : UPoly} (hq : 2 ≤ q.length) (hpq : q.length ≤ p.length) :
    (prem2 p q).length = q.length - 1 := by
  unfold prem2
  have key : ∀ (k : ℕ) (r : UPoly), k ≤ r.length →
      ((fun w => premStep w q)^[k] r).length = r.length - k := by
    intro k
    induction k with
    | zero => intro r _; simp
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply', length_premStep, ih r (by omega)]
      omega
  rw [key (p.length - q.length + 1) p (by omega)]
  omega

lemma evalU_eq_const {u : UPoly} (hu : u.length ≤ 1) (ρ : ℕ → ℝ) (x : ℝ) :
    evalU u ρ x = evalM (u.getD 0 []) ρ := by
  unfold evalU
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h0 | h1
  · rw [h0, List.length_eq_zero_iff.mp h0]; simp
  · rw [h1]; simp

lemma evalU_redU_of_lc_zero {u : UPoly} (hu : 1 ≤ u.length) {ρ : ℕ → ℝ}
    (hlc : evalM (lcU u) ρ = 0) (x : ℝ) :
    evalU (redU u) ρ x = evalU u ρ x := by
  unfold evalU
  rw [length_redU]
  have hsplit : u.length = (u.length - 1) + 1 := by omega
  conv_rhs => rw [hsplit, Finset.sum_range_succ]
  have hlast : evalM (u.getD (u.length - 1) []) ρ = 0 := hlc
  rw [hlast, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hget : (redU u).getD i [] = u.getD i [] := by
    rw [redU, List.getD_eq_getElem _ _ (by simp [hi])]; simp [hi]
  rw [hget]

lemma hasDerivAt_evalU (u : UPoly) (ρ : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun t => evalU u ρ t) (evalU (derivU u) ρ x) x := by
  unfold evalU
  have h1 : HasDerivAt (fun t => ∑ i ∈ Finset.range u.length, evalM (u.getD i []) ρ * t ^ i)
      (∑ i ∈ Finset.range u.length, evalM (u.getD i []) ρ * (i * x ^ (i - 1))) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_pow i x).const_mul (evalM (u.getD i []) ρ)
  convert h1 using 1
  rw [length_derivU]
  cases hlen : u.length with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero,
      add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hget : (derivU u).getD i [] = scaleNatM (i + 1) (u.getD (i + 1) []) := by
      rw [derivU, List.getD_eq_getElem _ _ (by simp [hlen, hi])]; simp [hlen, hi]
    rw [hget, evalM_scaleNat]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

lemma continuous_evalU (u : UPoly) (ρ : ℕ → ℝ) : Continuous (fun t => evalU u ρ t) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_evalU u ρ x).continuousAt

lemma evalU_premStep {p q : UPoly} (hq : 1 ≤ q.length) (hpq : q.length ≤ p.length)
    (ρ : ℕ → ℝ) (x : ℝ) :
    evalU (premStep p q) ρ x =
      (evalM (lcU q) ρ) ^ 2 * evalU p ρ x -
      evalM (lcU q) ρ * evalM (lcU p) ρ * x ^ (p.length - q.length) * evalU q ρ x := by
  set a := evalM (lcU p) ρ
  set b := evalM (lcU q) ρ
  set sh := p.length - q.length
  set np := p.length - 1
  set nq := q.length - 1
  have hp_eq : p.length = np + 1 := by omega
  have hq_eq : q.length = nq + 1 := by omega
  have hlen : (premStep p q).length = np := length_premStep p q
  unfold evalU
  rw [hlen]
  have hstep_sum :
      ∑ i ∈ Finset.range np, evalM ((premStep p q).getD i []) ρ * x ^ i =
      ∑ i ∈ Finset.range np,
        (b ^ 2 * evalM (p.getD i []) ρ * x ^ i -
         (if i < sh then 0 else b * a * evalM (q.getD (i - sh) []) ρ * x ^ i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hget : (premStep p q).getD i [] =
        addM (mulM (mulM (lcU q) (lcU q)) (p.getD i []))
          (negM (if i < sh then [] else mulM (mulM (lcU q) (lcU p)) (q.getD (i - sh) []))) := by
      rw [premStep, List.getD_eq_getElem _ _ (by simp [hi, np])]
      simp [hi, np, sh]
    rw [hget, evalM_add, evalM_mul, evalM_mul, evalM_neg]
    split_ifs
    · simp only [evalM_nil]; dsimp only [b]; ring
    · rw [evalM_mul, evalM_mul]; dsimp only [a, b]; ring
  rw [hstep_sum, Finset.sum_sub_distrib]
  have hsum_p :
      ∑ i ∈ Finset.range np, b ^ 2 * evalM (p.getD i []) ρ * x ^ i =
      b ^ 2 * (∑ i ∈ Finset.range p.length, evalM (p.getD i []) ρ * x ^ i) -
        b ^ 2 * a * x ^ np := by
    have hsp : ∑ i ∈ Finset.range p.length, evalM (p.getD i []) ρ * x ^ i =
        (∑ i ∈ Finset.range np, evalM (p.getD i []) ρ * x ^ i) + a * x ^ np := by
      rw [hp_eq, Finset.sum_range_succ]; rfl
    rw [hsp]
    have h1 : ∑ i ∈ Finset.range np, b ^ 2 * evalM (p.getD i []) ρ * x ^ i =
        b ^ 2 * ∑ i ∈ Finset.range np, evalM (p.getD i []) ρ * x ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1]; ring
  have hsum_q :
      ∑ i ∈ Finset.range np,
        (if i < sh then (0 : ℝ) else b * a * evalM (q.getD (i - sh) []) ρ * x ^ i) =
      b * a * x ^ sh * (∑ j ∈ Finset.range q.length, evalM (q.getD j []) ρ * x ^ j) -
        b ^ 2 * a * x ^ np := by
    have hshift : np = sh + nq := by omega
    rw [hshift, Finset.sum_range_add]
    have hleft : ∑ i ∈ Finset.range sh,
        (if i < sh then (0 : ℝ) else b * a * evalM (q.getD (i - sh) []) ρ * x ^ i) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; rw [if_pos (Finset.mem_range.mp hi)]
    rw [hleft, zero_add]
    have hright : ∑ j ∈ Finset.range nq,
        (if sh + j < sh then (0 : ℝ)
         else b * a * evalM (q.getD (sh + j - sh) []) ρ * x ^ (sh + j)) =
        b * a * x ^ sh * ∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add]; ring
    rw [hright]
    have hsq : ∑ j ∈ Finset.range q.length, evalM (q.getD j []) ρ * x ^ j =
        (∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j) + b * x ^ nq := by
      rw [hq_eq, Finset.sum_range_succ]; rfl
    rw [hsq]
    calc b * a * x ^ sh * ∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j
        = b * a * x ^ sh * ((∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j) + b * x ^ nq) -
          b ^ 2 * a * (x ^ sh * x ^ nq) := by ring
      _ = b * a * x ^ sh * ((∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j) + b * x ^ nq) -
          b ^ 2 * a * x ^ (sh + nq) := by rw [← pow_add]
  rw [hsum_p, hsum_q]; ring

lemma evalU_prem2_root {p q : UPoly} (hq : 2 ≤ q.length) (hpq : q.length ≤ p.length)
    {ρ : ℕ → ℝ} (hlq : evalM (lcU q) ρ ≠ 0) {r : ℝ} (hr : evalU q ρ r = 0) :
    realSign (evalU (prem2 p q) ρ r) = realSign (evalU p ρ r) := by
  unfold prem2
  have key : ∀ (k : ℕ) (u : UPoly), q.length ≤ u.length - k + 1 →
      realSign (evalU ((fun w => premStep w q)^[k] u) ρ r) = realSign (evalU u ρ r) := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      have hlen_k : ((fun w => premStep w q)^[k] u).length = u.length - k := by
        have hlen : ∀ (m : ℕ) (w : UPoly), m ≤ w.length →
            ((fun z => premStep z q)^[m] w).length = w.length - m := by
          intro m; induction m with
          | zero => intro w _; simp
          | succ m ihm =>
            intro w hw; rw [Function.iterate_succ_apply', length_premStep, ihm w (by omega)]; omega
        exact hlen k u (by omega)
      rw [Function.iterate_succ_apply',
        evalU_premStep (by omega) (by rw [hlen_k]; omega) ρ r, hr, mul_zero, sub_zero,
        realSign_mul_pos (sq_pos_of_ne_zero hlq)]
      exact ih u (by omega)
  exact key (p.length - q.length + 1) p (by omega)

lemma evalU_sign_atTop {u : UPoly} (hu : 2 ≤ u.length) {ρ : ℕ → ℝ}
    (hlc : evalM (lcU u) ρ ≠ 0) :
    ∃ M : ℝ, ∀ x : ℝ, M < x → realSign (evalU u ρ x) = realSign (evalM (lcU u) ρ) := by
  set d := u.length - 1
  have hd : 1 ≤ d := by omega
  set c := evalM (lcU u) ρ
  set B := ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ|
  refine ⟨max 1 (B / |c| + 1), fun x hx => ?_⟩
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hxB : B / |c| + 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hc_pos : 0 < |c| := abs_pos.mpr hlc
  have hdom : |∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i| < |c * x ^ d| := by
    calc |∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i|
        ≤ ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ| * x ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow, abs_of_pos hx0]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_of_lt hx1) (by rw [Finset.mem_range] at hi; omega))
            (abs_nonneg _)
      _ = B * x ^ (d - 1) := by rw [← Finset.sum_mul]
      _ < |c| * x * x ^ (d - 1) := by
          have hBx : B < |c| * x := by
            have : B / |c| < x := by linarith
            exact (div_lt_iff₀ hc_pos).mp this |> fun h => by linarith
          exact mul_lt_mul_of_pos_right hBx (pow_pos hx0 _)
      _ = |c * x ^ d| := by
          rw [abs_mul, abs_pow, abs_of_pos hx0, mul_assoc, ← pow_succ']
          congr 2; omega
  have hsplit : evalU u ρ x =
      (∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i) + c * x ^ d := by
    unfold evalU
    have hlen : u.length = d + 1 := by omega
    rw [hlen, Finset.sum_range_succ]; rfl
  rw [hsplit]
  set rest := ∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i
  rcases lt_or_gt_of_ne hlc with hcn | hcp
  · have hlead : c * x ^ d < 0 := mul_neg_of_neg_of_pos hcn (pow_pos hx0 _)
    rw [abs_of_neg hlead] at hdom
    have htot : rest + c * x ^ d < 0 := by linarith [le_abs_self rest]
    rw [(realSign_eq_two_iff _).2 htot, (realSign_eq_two_iff _).2 hcn]
  · have hlead : 0 < c * x ^ d := mul_pos hcp (pow_pos hx0 _)
    rw [abs_of_pos hlead] at hdom
    have htot : 0 < rest + c * x ^ d := by linarith [neg_abs_le rest]
    rw [(realSign_eq_one_iff _).2 htot, (realSign_eq_one_iff _).2 hcp]

def negInfSign (len s : ℕ) : ℕ :=
  if (len - 1) % 2 = 0 then s else negSign s

lemma evalU_sign_atBot {u : UPoly} (hu : 2 ≤ u.length) {ρ : ℕ → ℝ}
    (hlc : evalM (lcU u) ρ ≠ 0) :
    ∃ M : ℝ, ∀ x : ℝ, x < -M →
      realSign (evalU u ρ x) = negInfSign u.length (realSign (evalM (lcU u) ρ)) := by
  set d := u.length - 1
  have hd : 1 ≤ d := by omega
  set c := evalM (lcU u) ρ
  set B := ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ|
  refine ⟨max 1 (B / |c| + 1), fun x hx => ?_⟩
  set y := -x
  have hy : max 1 (B / |c| + 1) < y := by linarith
  have hy1 : 1 < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hy0 : 0 < y := by linarith
  have hc_pos : 0 < |c| := abs_pos.mpr hlc
  have hdom : |∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i| < |c * x ^ d| := by
    calc |∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i|
        ≤ ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ| * y ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow, show |x| = y from abs_of_neg (by linarith)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_of_lt hy1) (by rw [Finset.mem_range] at hi; omega))
            (abs_nonneg _)
      _ = B * y ^ (d - 1) := by rw [← Finset.sum_mul]
      _ < |c| * y * y ^ (d - 1) := by
          have hBy : B < |c| * y := by
            have : B / |c| < y := by linarith [le_max_right (1 : ℝ) (B / |c| + 1)]
            exact (div_lt_iff₀ hc_pos).mp this |> fun h => by linarith
          exact mul_lt_mul_of_pos_right hBy (pow_pos hy0 _)
      _ = |c * x ^ d| := by
          rw [abs_mul, abs_pow, show |x| = y from abs_of_neg (by linarith), mul_assoc, ← pow_succ']
          congr 2; omega
  have hsplit : evalU u ρ x =
      (∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i) + c * x ^ d := by
    unfold evalU
    have hlen : u.length = d + 1 := by omega
    rw [hlen, Finset.sum_range_succ]; rfl
  rw [hsplit]
  set rest := ∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i
  have hx_pow : x ^ d = (-1 : ℝ) ^ d * y ^ d := by
    rw [← mul_pow]; congr 1; simp [y]
  unfold negInfSign
  by_cases hev : d % 2 = 0
  · rw [if_pos hev]
    have hneg1 : (-1 : ℝ) ^ d = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
    have hxd_pos : 0 < x ^ d := by rw [hx_pow, hneg1, one_mul]; exact pow_pos hy0 _
    rcases lt_or_gt_of_ne hlc with hcn | hcp
    · have hlead : c * x ^ d < 0 := mul_neg_of_neg_of_pos hcn hxd_pos
      rw [abs_of_neg hlead] at hdom
      rw [(realSign_eq_two_iff _).2 (by linarith [le_abs_self rest]), (realSign_eq_two_iff _).2 hcn]
    · have hlead : 0 < c * x ^ d := mul_pos hcp hxd_pos
      rw [abs_of_pos hlead] at hdom
      rw [(realSign_eq_one_iff _).2 (by linarith [neg_abs_le rest]), (realSign_eq_one_iff _).2 hcp]
  · rw [if_neg hev]
    have hodd : Odd d := Nat.odd_iff.mpr (by omega)
    have hneg1 : (-1 : ℝ) ^ d = -1 := Odd.neg_one_pow hodd
    have hxd_neg : x ^ d < 0 := by rw [hx_pow, hneg1, neg_one_mul]; linarith [pow_pos hy0 d]
    rcases lt_or_gt_of_ne hlc with hcn | hcp
    · have hlead : 0 < c * x ^ d := mul_pos_of_neg_of_neg hcn hxd_neg
      rw [abs_of_pos hlead] at hdom
      rw [(realSign_eq_one_iff _).2 (by linarith [neg_abs_le rest]), (realSign_eq_two_iff _).2 hcn]
      rfl
    · have hlead : c * x ^ d < 0 := mul_neg_of_pos_of_neg hcp hxd_neg
      rw [abs_of_neg hlead] at hdom
      rw [(realSign_eq_two_iff _).2 (by linarith [le_abs_self rest]), (realSign_eq_one_iff _).2 hcp]
      rfl

/- Monotonicity and Root Uniqueness on Open Intervals -/

lemma evalU_strictMono_or_strictAnti {u : UPoly} {ρ : ℕ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (hnd : ∀ x ∈ I, evalU (derivU u) ρ x ≠ 0) :
    StrictMonoOn (fun x => evalU u ρ x) I ∨ StrictAntiOn (fun x => evalU u ρ x) I := by
  have hcont : ContinuousOn (fun x => evalU (derivU u) ρ x) I :=
    (continuous_evalU (derivU u) ρ).continuousOn
  by_cases hpos : ∃ x₀ ∈ I, 0 < evalU (derivU u) ρ x₀
  · left
    obtain ⟨x₀, hx₀, hpx₀⟩ := hpos
    have hall : ∀ x ∈ I, 0 < evalU (derivU u) ρ x := by
      intro x hx
      by_contra hle
      push Not at hle
      have hlt : evalU (derivU u) ρ x < 0 := lt_of_le_of_ne hle (hnd x hx)
      have h0 : (0 : ℝ) ∈ (fun t => evalU (derivU u) ρ t) '' I :=
        hconv.isPreconnected.image _ hcont |>.Icc_subset
          ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨le_of_lt hlt, le_of_lt hpx₀⟩
      obtain ⟨c, hcI, hc0⟩ := h0
      exact hnd c hcI hc0
    exact strictMonoOn_of_deriv_pos hconv (continuous_evalU u ρ).continuousOn
      (fun x hx => by
        rw [(hasDerivAt_evalU u ρ x).deriv]
        exact hall x (interior_subset hx))
  · right
    push Not at hpos
    have hall : ∀ x ∈ I, evalU (derivU u) ρ x < 0 := fun x hx =>
      lt_of_le_of_ne (hpos x hx) (hnd x hx)
    exact strictAntiOn_of_deriv_neg hconv (continuous_evalU u ρ).continuousOn
      (fun x hx => by
        rw [(hasDerivAt_evalU u ρ x).deriv]
        exact hall x (interior_subset hx))

lemma evalU_deriv_ne_zero_of_lc_ne_zero {u : UPoly} (hu : 2 ≤ u.length)
    {ρ : ℕ → ℝ} (hlc : evalM (lcU u) ρ ≠ 0) :
    ∃ x : ℝ, evalU (derivU u) ρ x ≠ 0 := by
  by_contra hall
  push Not at hall
  set P : Polynomial ℝ := ∑ i ∈ Finset.range (u.length - 1),
      Polynomial.C (evalM ((derivU u).getD i []) ρ) * Polynomial.X ^ i
  have hpoly : ∀ x : ℝ, P.eval x = 0 := by
    intro x
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simpa [evalU, length_derivU] using hall x
  have hP0 : P = 0 := Polynomial.funext fun x => by rw [hpoly x, Polynomial.eval_zero]
  have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff (u.length - 2)) hP0
  simp only [Polynomial.coeff_zero, P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single (u.length - 2)] at hcoeff
  · simp only [↓reduceIte, mul_one] at hcoeff
    have hidx : u.length - 2 < u.length - 1 := by omega
    have hget : (derivU u).getD (u.length - 2) [] =
        scaleNatM (u.length - 1) (u.getD (u.length - 1) []) := by
      rw [derivU, List.getD_eq_getElem _ _ (by simp [hidx])]
      simp [hidx, show u.length - 2 + 1 = u.length - 1 by omega]
    rw [hget, evalM_scaleNat] at hcoeff
    have hne : ((u.length - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_ne_zero hne hlc) hcoeff
  · intro i _ hi; simp [hi.symm]
  · intro h; simp at h; omega

/- Section 2: Cohen-Hormander Closure and Sign Table Lifting -/

def maxLen (L : List UPoly) : ℕ :=
  L.foldl (fun acc u => max acc u.length) 0

def closeStep (k : ℕ) (CL : List UPoly) : List UPoly :=
  let Ck := CL.filter (fun u => u.length == k)
  let Cgt := CL.filter (fun u => decide (k < u.length))
  let added1 := Ck.flatMap (fun p => [ [lcU p], redU p, derivU p ])
  let added2 := Ck.flatMap (fun p => Ck.map (fun q => prem2 p q))
  let added3 := Cgt.flatMap (fun p => Ck.map (fun q => prem2 p q))
  CL ++ added1 ++ added2 ++ added3

def closeUPolys (L : List UPoly) : List UPoly :=
  let D := maxLen L
  D.rec (motive := fun _ => List UPoly) L (fun m acc =>
    if 2 ≤ D - m then closeStep (D - m) acc else acc)

def oppSign (a b : ℕ) : Bool :=
  (a == 1 && b == 2) || (a == 2 && b == 1)

/- Lifting helpers packed cleanly over `Ctx := (List UPoly × ℕ) × List (List ℕ)` -/

abbrev LiftCtx := (List UPoly × ℕ) × List (List ℕ)

def ctxLprev (c : LiftCtx) : List UPoly := c.1.1.filter (fun u => decide (u.length < c.1.2))
def ctxLcurr (c : LiftCtx) : List UPoly := c.1.1.filter (fun u => decide (u.length ≤ c.1.2))
def ctxRow0 (c : LiftCtx) : List ℕ := c.2.getD 0 []
def ctxNumRoots (c : LiftCtx) : ℕ := c.2.length / 2

def lookupPrev (c : LiftCtx) (row : List ℕ) (u : UPoly) : ℕ :=
  row.getD ((ctxLprev c).findIdx (fun w => decide (w = u))) 0

def witnessRoot (c : LiftCtx) (j : ℕ) : UPoly :=
  let rRow := c.2.getD (2 * j + 1) []
  let row0 := ctxRow0 c
  ((ctxLprev c).filter (fun q =>
    decide (2 ≤ q.length) && (lookupPrev c row0 [lcU q] != 0) &&
      (lookupPrev c rRow q == 0))).headD []

def signAtRoot (c : LiftCtx) (j : ℕ) (p : UPoly) : ℕ :=
  let rRow := c.2.getD (2 * j + 1) []
  if p.length < c.1.2 then lookupPrev c rRow p
  else if lookupPrev c (ctxRow0 c) [lcU p] = 0 then lookupPrev c rRow (redU p)
  else lookupPrev c rRow (prem2 p (witnessRoot c j))

def rootRowNew (c : LiftCtx) (j : ℕ) : List ℕ :=
  (ctxLcurr c).map (signAtRoot c j)

def sL (c : LiftCtx) (j : ℕ) (p : UPoly) : ℕ :=
  if j = 0 then negInfSign c.1.2 (lookupPrev c (ctxRow0 c) [lcU p])
  else signAtRoot c (j - 1) p

def sR (c : LiftCtx) (j : ℕ) (p : UPoly) : ℕ :=
  if j = ctxNumRoots c then lookupPrev c (ctxRow0 c) [lcU p]
  else signAtRoot c j p

def isActive (c : LiftCtx) (j : ℕ) (p : UPoly) : Bool :=
  (p.length == c.1.2) && (lookupPrev c (ctxRow0 c) [lcU p] != 0) &&
    oppSign (sL c j p) (sR c j p)

def activeList (c : LiftCtx) (j : ℕ) : List UPoly :=
  (ctxLcurr c).filter (isActive c j)

def ltRoot (c : LiftCtx) (j : ℕ) (p₁ p₂ : UPoly) : Bool :=
  lookupPrev c (c.2.getD (2 * j) []) (prem2 p₁ p₂) == sR c j p₁

def rootRank (c : LiftCtx) (j : ℕ) (p : UPoly) : ℕ :=
  ((activeList c j).filter (fun q => ltRoot c j q p)).length

def activeRanks (c : LiftCtx) (j : ℕ) : List ℕ :=
  let act := activeList c j
  (List.range act.length).filter (fun r => act.any (fun p => rootRank c j p == r))

def signOnSubInt (c : LiftCtx) (j u : ℕ) (p : UPoly) : ℕ :=
  let iRow := c.2.getD (2 * j) []
  if p.length < c.1.2 then lookupPrev c iRow p
  else if lookupPrev c (ctxRow0 c) [lcU p] = 0 then lookupPrev c iRow (redU p)
  else if !(oppSign (sL c j p) (sR c j p)) then
    if sL c j p != 0 then sL c j p else sR c j p
  else if u = 0 then sL c j p
  else if rootRank c j p ≤ (activeRanks c j).getD (u - 1) 0 then sR c j p
  else sL c j p

def signAtNewRoot (c : LiftCtx) (j u : ℕ) (p : UPoly) : ℕ :=
  let iRow := c.2.getD (2 * j) []
  if p.length < c.1.2 then lookupPrev c iRow p
  else if lookupPrev c (ctxRow0 c) [lcU p] = 0 then lookupPrev c iRow (redU p)
  else if !(oppSign (sL c j p) (sR c j p)) then
    if sL c j p != 0 then sL c j p else sR c j p
  else
    let rk := rootRank c j p
    let target := (activeRanks c j).getD u 0
    if rk < target then sR c j p else if rk = target then 0 else sL c j p

def expandInterval (c : LiftCtx) (j : ℕ) : List (List ℕ) :=
  let ranks := activeRanks c j
  (List.range ranks.length).flatMap (fun u =>
    [(ctxLcurr c).map (signOnSubInt c j u), (ctxLcurr c).map (signAtNewRoot c j u)]) ++
    [(ctxLcurr c).map (signOnSubInt c j ranks.length)]

def liftTable (CL : List UPoly) (k : ℕ) (M : List (List ℕ)) : List (List ℕ) :=
  let c : LiftCtx := ((CL, k), M)
  (List.range (ctxNumRoots c)).flatMap (fun j => expandInterval c j ++ [rootRowNew c j]) ++
    expandInterval c (ctxNumRoots c)

def buildSignTable (CL : List UPoly) (σ : List ℕ) : List (List ℕ) :=
  let D := maxLen CL
  (D - 1).rec (motive := fun _ => List (List ℕ)) [σ] (fun m acc => liftTable CL (m + 2) acc)

/- Section 2B: Correctness of closeUPolys, liftTable, and buildSignTable -/

lemma le_maxLen {u : UPoly} {L : List UPoly} (hu : u ∈ L) : u.length ≤ maxLen L := by
  unfold maxLen
  have key : ∀ (l : List UPoly) (init : ℕ),
      init ≤ l.foldl (fun acc w => max acc w.length) init ∧
      ∀ w ∈ l, w.length ≤ l.foldl (fun acc w => max acc w.length) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a ls ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init a.length)
      refine ⟨le_trans (le_max_left _ _) h1, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 w hw'
  exact (key L 0).2 u hu

structure IsClosed (CL : List UPoly) : Prop where
  mem_lc : ∀ p ∈ CL, 2 ≤ p.length → [lcU p] ∈ CL
  mem_red : ∀ p ∈ CL, 2 ≤ p.length → redU p ∈ CL
  mem_deriv : ∀ p ∈ CL, 2 ≤ p.length → derivU p ∈ CL
  mem_prem2 : ∀ p ∈ CL, ∀ q ∈ CL, 2 ≤ q.length → q.length ≤ p.length → prem2 p q ∈ CL

lemma mem_closeStep_of_mem {k : ℕ} {CL : List UPoly} {u : UPoly} (hu : u ∈ CL) :
    u ∈ closeStep k CL := by
  unfold closeStep
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))

lemma closeStep_new_lt {k : ℕ} (hk : 2 ≤ k) {CL : List UPoly} {u : UPoly}
    (hu : u ∈ closeStep k CL) (hnot : u ∉ CL) : u.length < k := by
  unfold closeStep at hu
  rcases List.mem_append.mp hu with h12 | h3
  · rcases List.mem_append.mp h12 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · exact absurd h0 hnot
      · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h1
        have hplen : p.length = k := beq_iff_eq.mp (List.mem_filter.mp hp).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with rfl | rfl | rfl
        · simp; omega
        · rw [length_redU, hplen]; omega
        · rw [length_derivU, hplen]; omega
    · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h2
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu'
      have hplen : p.length = k := beq_iff_eq.mp (List.mem_filter.mp hp).2
      have hqlen : q.length = k := beq_iff_eq.mp (List.mem_filter.mp hq).2
      rw [length_prem2 (by omega) (by omega)]; omega
  · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h3
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu'
    have hplen : k < p.length := of_decide_eq_true (List.mem_filter.mp hp).2
    have hqlen : q.length = k := beq_iff_eq.mp (List.mem_filter.mp hq).2
    rw [length_prem2 (by omega) (by omega)]; omega

lemma indepOfU_closeStep {v k : ℕ} {CL : List UPoly} (h : ∀ u ∈ CL, IndepOfU v u) :
    ∀ u ∈ closeStep k CL, IndepOfU v u := by
  intro u hu
  unfold closeStep at hu
  rcases List.mem_append.mp hu with h12 | h3
  · rcases List.mem_append.mp h12 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · exact h u h0
      · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h1
        have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with rfl | rfl | rfl
        · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact indepOfU_lcU (h p hpCL)
        · exact indepOfU_redU (h p hpCL)
        · exact indepOfU_derivU (h p hpCL)
    · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h2
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu'
      exact indepOfU_prem2 (h p (List.mem_filter.mp hp).1) (h q (List.mem_filter.mp hq).1)
  · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h3
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu'
    exact indepOfU_prem2 (h p (List.mem_filter.mp hp).1) (h q (List.mem_filter.mp hq).1)

lemma closeUPolys_spec (v : ℕ) (L : List UPoly) :
    (∀ u ∈ L, u ∈ closeUPolys L) ∧
    (∀ u ∈ closeUPolys L, u.length ≤ maxLen L) ∧
    IsClosed (closeUPolys L) ∧
    ((∀ u ∈ L, IndepOfU v u) → ∀ u ∈ closeUPolys L, IndepOfU v u) := by
  set D := maxLen L
  let F : ℕ → List UPoly := fun n =>
    n.rec (motive := fun _ => List UPoly) L (fun m acc =>
      if 2 ≤ D - m then closeStep (D - m) acc else acc)
  have hF : ∀ n, n ≤ D →
      (∀ u ∈ L, u ∈ F n) ∧
      (∀ u ∈ F n, u.length ≤ D) ∧
      (∀ p ∈ F n, max 2 (D - n + 1) ≤ p.length →
        [lcU p] ∈ F n ∧ redU p ∈ F n ∧ derivU p ∈ F n) ∧
      (∀ p ∈ F n, ∀ q ∈ F n, max 2 (D - n + 1) ≤ q.length → q.length ≤ p.length →
        prem2 p q ∈ F n) ∧
      ((∀ u ∈ L, IndepOfU v u) → ∀ u ∈ F n, IndepOfU v u) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ h => h, fun u hu => le_maxLen hu, ?_, ?_, fun h => h⟩
      · intro p hp hge
        have hle : p.length ≤ D := le_maxLen hp
        omega
      · intro p _ q hq hge _
        have hle : q.length ≤ D := le_maxLen hq
        omega
    | succ n ih =>
      intro hn
      obtain ⟨hsub, hlen, h1, h2, hind⟩ := ih (by omega)
      have hFn : F (n + 1) = if 2 ≤ D - n then closeStep (D - n) (F n) else F n := rfl
      by_cases hk : 2 ≤ D - n
      · rw [hFn, if_pos hk]
        set k := D - n
        have hsub' : ∀ u ∈ F n, u ∈ closeStep k (F n) := fun u hu => mem_closeStep_of_mem hu
        have hlen' : ∀ u ∈ closeStep k (F n), u.length ≤ D := by
          intro u hu
          by_cases hu' : u ∈ F n
          · exact hlen u hu'
          · have hlt := closeStep_new_lt hk hu hu'
            omega
        have hge_old : ∀ u ∈ closeStep k (F n), k ≤ u.length → u ∈ F n := by
          intro u hu hge
          by_contra hnot
          have hlt := closeStep_new_lt hk hu hnot
          omega
        refine ⟨fun u hu => hsub' u (hsub u hu), hlen', ?_, ?_,
          fun hL => indepOfU_closeStep (hind hL)⟩
        · intro p hp hge
          have hp_old : p ∈ F n := hge_old p hp (by omega)
          by_cases hpk : p.length = k
          · have hpCk : p ∈ (F n).filter (fun u => u.length == k) :=
              List.mem_filter.mpr ⟨hp_old, beq_iff_eq.mpr hpk⟩
            unfold closeStep
            have hin1 : ∀ w ∈ [ [lcU p], redU p, derivU p ],
                w ∈ ((F n).filter (fun u => u.length == k)).flatMap
                  (fun p => [ [lcU p], redU p, derivU p ]) := fun w hw =>
              List.mem_flatMap.mpr ⟨p, hpCk, hw⟩
            refine ⟨?_, ?_, ?_⟩
            · exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (hin1 _ (by simp))))
            · exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (hin1 _ (by simp))))
            · exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (hin1 _ (by simp))))
          · have hge' : max 2 (D - n + 1) ≤ p.length := by omega
            obtain ⟨ha, hb, hc⟩ := h1 p hp_old hge'
            exact ⟨hsub' _ ha, hsub' _ hb, hsub' _ hc⟩
        · intro p hp q hq hge hpq
          have hp_old : p ∈ F n := hge_old p hp (by omega)
          have hq_old : q ∈ F n := hge_old q hq (by omega)
          by_cases hqk : q.length = k
          · have hqCk : q ∈ (F n).filter (fun u => u.length == k) :=
              List.mem_filter.mpr ⟨hq_old, beq_iff_eq.mpr hqk⟩
            unfold closeStep
            by_cases hpk : p.length = k
            · have hpCk : p ∈ (F n).filter (fun u => u.length == k) :=
                List.mem_filter.mpr ⟨hp_old, beq_iff_eq.mpr hpk⟩
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨p, hpCk, List.mem_map.mpr ⟨q, hqCk, rfl⟩⟩))
            · have hpCgt : p ∈ (F n).filter (fun u => decide (k < u.length)) :=
                List.mem_filter.mpr ⟨hp_old, decide_eq_true (by omega)⟩
              exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨p, hpCgt, List.mem_map.mpr ⟨q, hqCk, rfl⟩⟩)
          · exact hsub' _ (h2 p hp_old q hq_old (by omega) hpq)
      · rw [hFn, if_neg hk]
        refine ⟨hsub, hlen, ?_, ?_, hind⟩
        · intro p hp hge
          exact h1 p hp (by omega)
        · intro p hp q hq hge hpq
          exact h2 p hp q hq (by omega) hpq
  obtain ⟨hsub, hlen, h1, h2, hind⟩ := hF D le_rfl
  refine ⟨hsub, hlen, ⟨?_, ?_, ?_, ?_⟩, hind⟩
  · intro p hp hge; exact (h1 p hp (by omega)).1
  · intro p hp hge; exact (h1 p hp (by omega)).2.1
  · intro p hp hge; exact (h1 p hp (by omega)).2.2
  · intro p hp q hq hge hpq; exact h2 p hp q hq (by omega) hpq

/- Sign Table Invariant -/

structure IsSignTable (L : List UPoly) (ρ : ℕ → ℝ) (roots : List ℝ) (M : List (List ℕ)) : Prop where
  roots_sorted : roots.Pairwise (· < ·)
  roots_complete : ∀ p ∈ L, (∃ x, evalU p ρ x ≠ 0) → ∀ x, evalU p ρ x = 0 → x ∈ roots
  roots_sound : ∀ r ∈ roots, ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0
  rows_len : M.length = 2 * roots.length + 1
  row_width : ∀ row ∈ M, row.length = L.length
  at_root : ∀ (j : ℕ) (hj : j < roots.length) (i : ℕ) (hi : i < L.length),
    (M.getD (2 * j + 1) []).getD i 0 = realSign (evalU (L[i]'hi) ρ (roots[j]'hj))
  on_interval : ∀ (j : ℕ) (hj : j ≤ roots.length) (x : ℝ),
    (∀ (h : 0 < j), roots[j - 1]'(by omega) < x) →
    (∀ (h : j < roots.length), x < roots[j]'h) →
    ∀ (i : ℕ) (hi : i < L.length),
      (M.getD (2 * j) []).getD i 0 = realSign (evalU (L[i]'hi) ρ x)

lemma pairwise_lt_getElem {rs : List ℝ} (hs : rs.Pairwise (· < ·))
    {i j : ℕ} (hi : i < rs.length) (hj : j < rs.length) (hij : i < j) :
    rs[i]'hi < rs[j]'hj :=
  (List.pairwise_iff_getElem.mp hs) i j hi hj hij

lemma pairwise_lt_iff {rs : List ℝ} (hs : rs.Pairwise (· < ·))
    {i j : ℕ} (hi : i < rs.length) (hj : j < rs.length) :
    rs[i]'hi < rs[j]'hj ↔ i < j := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hji
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (pairwise_lt_getElem hs hj hi hji)
  · exact pairwise_lt_getElem hs hi hj

lemma exists_in_interval (rs : List ℝ) (hs : rs.Pairwise (· < ·)) (j : ℕ) (hj : j ≤ rs.length) :
    ∃ x : ℝ, (∀ (h : 0 < j), rs[j - 1]'(by omega) < x) ∧
      (∀ (h : j < rs.length), x < rs[j]'h) := by
  by_cases h0 : j = 0
  · subst h0
    by_cases he : rs.length = 0
    · exact ⟨0, fun h => by omega, fun h => by omega⟩
    · refine ⟨rs[0]'(by omega) - 1, fun h => by omega, fun h => ?_⟩
      linarith
  · by_cases hend : j = rs.length
    · subst hend
      refine ⟨rs[rs.length - 1]'(by omega) + 1, fun h => ?_, fun h => by omega⟩
      linarith
    · have hlt : rs[j - 1]'(by omega) < rs[j]'(by omega) :=
        pairwise_lt_getElem hs (by omega) (by omega) (by omega)
      refine ⟨(rs[j - 1]'(by omega) + rs[j]'(by omega)) / 2, fun _ => ?_, fun _ => ?_⟩
      · linarith
      · linarith

lemma findIdx_eq_spec {α : Type*} [DecidableEq α] {L : List α} {a : α} (ha : a ∈ L) :
    L.findIdx (fun w => decide (w = a)) < L.length ∧
    L[L.findIdx (fun w => decide (w = a))]'(List.findIdx_lt_length.mpr ⟨a, ha, decide_eq_true rfl⟩) = a := by
  have hlt : L.findIdx (fun w => decide (w = a)) < L.length :=
    List.findIdx_lt_length.mpr ⟨a, ha, decide_eq_true rfl⟩
  have hsat := List.findIdx_getElem (w := hlt)
  exact ⟨hlt, of_decide_eq_true hsat⟩

lemma lookupPrev_at_root {c : LiftCtx} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hM : IsSignTable (ctxLprev c) ρ roots c.2)
    {j : ℕ} (hj : j < roots.length) {u : UPoly} (hu : u ∈ ctxLprev c) :
    lookupPrev c (c.2.getD (2 * j + 1) []) u = realSign (evalU u ρ (roots[j]'hj)) := by
  unfold lookupPrev
  obtain ⟨hlt, heq⟩ := findIdx_eq_spec hu
  rw [hM.at_root j hj _ hlt, heq]

lemma lookupPrev_on_interval {c : LiftCtx} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hM : IsSignTable (ctxLprev c) ρ roots c.2)
    {j : ℕ} (hj : j ≤ roots.length) {x : ℝ}
    (hxL : ∀ (h : 0 < j), roots[j - 1]'(by omega) < x)
    (hxR : ∀ (h : j < roots.length), x < roots[j]'h)
    {u : UPoly} (hu : u ∈ ctxLprev c) :
    lookupPrev c (c.2.getD (2 * j) []) u = realSign (evalU u ρ x) := by
  unfold lookupPrev
  obtain ⟨hlt, heq⟩ := findIdx_eq_spec hu
  rw [hM.on_interval j hj x hxL hxR _ hlt, heq]

lemma lookupPrev_row0_const {c : LiftCtx} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hM : IsSignTable (ctxLprev c) ρ roots c.2)
    {mp : MPoly} (hmp : [mp] ∈ ctxLprev c) :
    lookupPrev c (ctxRow0 c) [mp] = realSign (evalM mp ρ) := by
  obtain ⟨x, hxL, hxR⟩ := exists_in_interval roots hM.roots_sorted 0 (Nat.zero_le _)
  have h := lookupPrev_on_interval hM (Nat.zero_le _) hxL hxR hmp
  simpa [ctxRow0, evalU] using h

lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hi, ← List.getD_eq_getElem _ _ hi]

lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h : i < (l₁ ++ l₂).length
  · rw [List.getD_eq_getElem _ _ h, List.getElem_append_right hi,
      ← List.getD_eq_getElem _ _ (by rw [List.length_append] at h; omega)]
  · rw [List.getD_eq_default _ _ (not_lt.mp h),
      List.getD_eq_default _ _ (by rw [List.length_append] at h; omega)]

lemma witnessRoot_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j < roots.length) :
    witnessRoot ((CL, k), M) j ∈ ctxLprev ((CL, k), M) ∧
    2 ≤ (witnessRoot ((CL, k), M) j).length ∧
    evalM (lcU (witnessRoot ((CL, k), M) j)) ρ ≠ 0 ∧
    evalU (witnessRoot ((CL, k), M) j) ρ (roots[j]'hj) = 0 := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hfilt_ne : ((ctxLprev c).filter (fun q =>
      decide (2 ≤ q.length) && (lookupPrev c (ctxRow0 c) [lcU q] != 0) &&
        (lookupPrev c (c.2.getD (2 * j + 1) []) q == 0))) ≠ [] := by
    have hex : ∃ n, ∃ q ∈ ctxLprev c, q.length = n ∧ (∃ x, evalU q ρ x ≠ 0) ∧
        evalU q ρ (roots[j]'hj) = 0 := by
      obtain ⟨q, hq, hnz, hroot⟩ := hM.roots_sound (roots[j]'hj) (List.getElem_mem hj)
      exact ⟨q.length, q, hq, rfl, hnz, hroot⟩
    classical
    let n₀ := Nat.find hex
    obtain ⟨q, hq, hqlen, hnz, hroot⟩ := Nat.find_spec hex
    have hq2 : 2 ≤ q.length := by
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hx⟩ := hnz
      have h1 : evalU q ρ x = evalM (q.getD 0 []) ρ := evalU_eq_const (by omega) ρ x
      have h2 : evalU q ρ (roots[j]'hj) = evalM (q.getD 0 []) ρ :=
        evalU_eq_const (by omega) ρ (roots[j]'hj)
      rw [h1, ← h2, hroot] at hx
      exact hx rfl
    have hqCL : q ∈ CL := (List.mem_filter.mp hq).1
    have hqlt : q.length < k := of_decide_eq_true (List.mem_filter.mp hq).2
    have hlc_ne : evalM (lcU q) ρ ≠ 0 := by
      intro hlc0
      have hredCL : redU q ∈ CL := hCL.mem_red q hqCL hq2
      have hred_prev : redU q ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hredCL, decide_eq_true (by rw [length_redU, hck]; omega)⟩
      have hred_eq : ∀ x, evalU (redU q) ρ x = evalU q ρ x :=
        evalU_redU_of_lc_zero (by omega) hlc0
      have hless : (redU q).length < n₀ := by rw [length_redU]; omega
      exact Nat.find_min hex hless ⟨redU q, hred_prev, rfl,
        by obtain ⟨x, hx⟩ := hnz; exact ⟨x, by rw [hred_eq]; exact hx⟩,
        by rw [hred_eq]; exact hroot⟩
    have hlc_prev : [lcU q] ∈ ctxLprev c :=
      List.mem_filter.mpr ⟨hCL.mem_lc q hqCL hq2, decide_eq_true (by simp [hck]; omega)⟩
    have hq_in : q ∈ (ctxLprev c).filter (fun q =>
        decide (2 ≤ q.length) && (lookupPrev c (ctxRow0 c) [lcU q] != 0) &&
          (lookupPrev c (c.2.getD (2 * j + 1) []) q == 0)) := by
      rw [List.mem_filter]
      refine ⟨hq, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
      refine ⟨⟨hq2, ?_⟩, ?_⟩
      · rw [lookupPrev_row0_const hM hlc_prev]
        intro h0; exact hlc_ne ((realSign_eq_zero_iff _).mp h0)
      · rw [lookupPrev_at_root hM hj hq, hroot, realSign_eq_zero_iff]
    exact List.ne_nil_of_mem hq_in
  unfold witnessRoot
  dsimp only
  set flist := (ctxLprev c).filter (fun q =>
      decide (2 ≤ q.length) && (lookupPrev c (ctxRow0 c) [lcU q] != 0) &&
        (lookupPrev c (c.2.getD (2 * j + 1) []) q == 0))
  have hmem : flist.headD [] ∈ flist := by
    cases hf : flist with
    | nil => exact absurd hf hfilt_ne
    | cons q rest => exact List.mem_cons_self ..
  obtain ⟨hqprev, hqpred⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hqpred
  obtain ⟨⟨hq2, hlc_s⟩, hroot_s⟩ := hqpred
  have hqCL : flist.headD [] ∈ CL := (List.mem_filter.mp hqprev).1
  have hlc_prev : [lcU (flist.headD [])] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc _ hqCL hq2, decide_eq_true (by simp [hck]; omega)⟩
  rw [lookupPrev_row0_const hM hlc_prev] at hlc_s
  rw [lookupPrev_at_root hM hj hqprev] at hroot_s
  exact ⟨hqprev, hq2, fun h => hlc_s ((realSign_eq_zero_iff _).mpr h),
    (realSign_eq_zero_iff _).mp hroot_s⟩

lemma signAtRoot_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j < roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M)) :
    signAtRoot ((CL, k), M) j p = realSign (evalU p ρ (roots[j]'hj)) := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
  unfold signAtRoot
  by_cases hlt : p.length < k
  · rw [if_pos hlt]
    have hp_prev : p ∈ ctxLprev c := List.mem_filter.mpr ⟨hpCL, decide_eq_true (by rw [hck]; exact hlt)⟩
    exact lookupPrev_at_root hM hj hp_prev
  · rw [if_neg hlt]
    have hpeq : p.length = k := by omega
    have hlc_prev : [lcU p] ∈ ctxLprev c :=
      List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
    rw [lookupPrev_row0_const hM hlc_prev]
    by_cases hlc0 : realSign (evalM (lcU p) ρ) = 0
    · rw [if_pos hlc0]
      have hred_prev : redU p ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_red p hpCL (by omega),
          decide_eq_true (by rw [length_redU, hck]; omega)⟩
      rw [lookupPrev_at_root hM hj hred_prev,
        evalU_redU_of_lc_zero (by omega) ((realSign_eq_zero_iff _).mp hlc0)]
    · rw [if_neg hlc0]
      obtain ⟨hq_prev, hq2, hqlc, hqroot⟩ := witnessRoot_spec hCL hk hM hj
      have hqw : witnessRoot ((CL, k), M) j = witnessRoot c j := rfl
      rw [hqw] at hq_prev hq2 hqlc hqroot
      have hqCL : witnessRoot c j ∈ CL := (List.mem_filter.mp hq_prev).1
      have hqlt : (witnessRoot c j).length < k := of_decide_eq_true (List.mem_filter.mp hq_prev).2
      have hprem_prev : prem2 p (witnessRoot c j) ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_prem2 p hpCL _ hqCL hq2 (by omega),
          decide_eq_true (by rw [length_prem2 hq2 (by omega), hck]; omega)⟩
      rw [lookupPrev_at_root hM hj hprem_prev, evalU_prem2_root hq2 (by omega) hqlc hqroot]

lemma oppSign_iff (a b : ℕ) : oppSign a b = true ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  unfold oppSign
  simp [Bool.or_eq_true, Bool.and_eq_true]

def OpenInt (roots : List ℝ) (j : ℕ) : Set ℝ :=
  {x : ℝ | (∀ (h : 0 < j), roots.getD (j - 1) 0 < x) ∧
           (∀ (h : j < roots.length), x < roots[j]'h)}

def ClosedInt (roots : List ℝ) (j : ℕ) : Set ℝ :=
  {x : ℝ | (∀ (h : 0 < j), roots.getD (j - 1) 0 ≤ x) ∧
           (∀ (h : j < roots.length), x ≤ roots[j]'h)}

lemma openInt_left {roots : List ℝ} {j : ℕ} (hj : j ≤ roots.length) {x : ℝ}
    (hx : x ∈ OpenInt roots j) (h : 0 < j) : roots[j - 1]'(by omega) < x := by
  have := hx.1 h
  rwa [List.getD_eq_getElem _ _ (by omega)] at this

lemma openInt_mk {roots : List ℝ} {j : ℕ} (hj : j ≤ roots.length) {x : ℝ}
    (hL : ∀ (h : 0 < j), roots[j - 1]'(by omega) < x)
    (hR : ∀ (h : j < roots.length), x < roots[j]'h) : x ∈ OpenInt roots j :=
  ⟨fun h => by rw [List.getD_eq_getElem _ _ (by omega)]; exact hL h, hR⟩

lemma openInt_convex (roots : List ℝ) (j : ℕ) : Convex ℝ (OpenInt roots j) := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := hx.1 h; have h2 := hy.1 h
    have hlt : a * roots.getD (j - 1) 0 + b * roots.getD (j - 1) 0 < a * x + b * y := by
      rcases eq_or_lt_of_le ha with rfl | hap
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · nlinarith
    have heq : a * roots.getD (j - 1) 0 + b * roots.getD (j - 1) 0 = roots.getD (j - 1) 0 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := hx.2 h; have h2 := hy.2 h
    have hlt : a * x + b * y < a * roots[j]'h + b * roots[j]'h := by
      rcases eq_or_lt_of_le ha with rfl | hap
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · nlinarith
    have heq : a * roots[j]'h + b * roots[j]'h = roots[j]'h := by
      rw [← add_mul, hab, one_mul]
    linarith

lemma closedInt_convex (roots : List ℝ) (j : ℕ) : Convex ℝ (ClosedInt roots j) := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := hx.1 h; have h2 := hy.1 h
    have heq : a * roots.getD (j - 1) 0 + b * roots.getD (j - 1) 0 = roots.getD (j - 1) 0 := by
      rw [← add_mul, hab, one_mul]
    nlinarith
  · have h1 := hx.2 h; have h2 := hy.2 h
    have heq : a * roots[j]'h + b * roots[j]'h = roots[j]'h := by
      rw [← add_mul, hab, one_mul]
    nlinarith

lemma interior_closedInt_subset_openInt (roots : List ℝ) (j : ℕ) :
    interior (ClosedInt roots j) ⊆ OpenInt roots j := by
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmem : x - ε / 2 ∈ ClosedInt roots j :=
      hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    linarith [hmem.1 h]
  · have hmem : x + ε / 2 ∈ ClosedInt roots j :=
      hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    linarith [hmem.2 h]

lemma evalU_strictMono_or_strictAnti_closedInt {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0) :
    StrictMonoOn (fun x => evalU p ρ x) (ClosedInt roots j) ∨
    StrictAntiOn (fun x => evalU p ρ x) (ClosedInt roots j) := by
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hdp_prev : derivU p ∈ ctxLprev ((CL, k), M) :=
    List.mem_filter.mpr ⟨hCL.mem_deriv p hpCL (by omega),
      decide_eq_true (by rw [length_derivU]; dsimp only; omega)⟩
  have hdp_nz : ∃ x, evalU (derivU p) ρ x ≠ 0 :=
    evalU_deriv_ne_zero_of_lc_ne_zero (by omega) hlc
  have hnd : ∀ x ∈ OpenInt roots j, evalU (derivU p) ρ x ≠ 0 := by
    intro x hx h0
    have hmem := hM.roots_complete (derivU p) hdp_prev hdp_nz x h0
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
    by_cases hmj : m < j
    · have h1 := openInt_left hj hx (by omega)
      have h2 : roots[m]'hm ≤ roots[j - 1]'(by omega) := by
        rcases eq_or_lt_of_le (show m ≤ j - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (pairwise_lt_getElem hM.roots_sorted hm (by omega) hlt)
      linarith
    · have h1 := hx.2 (by omega)
      have h2 : roots[j]'(by omega) ≤ roots[m]'hm := by
        rcases eq_or_lt_of_le (show j ≤ m by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) hm hlt)
      linarith
  have hcont_d : ContinuousOn (fun x => evalU (derivU p) ρ x) (OpenInt roots j) :=
    (continuous_evalU (derivU p) ρ).continuousOn
  have hconv_o := openInt_convex roots j
  have hconv_c := closedInt_convex roots j
  have hinter := interior_closedInt_subset_openInt roots j
  by_cases hpos : ∃ x₀ ∈ OpenInt roots j, 0 < evalU (derivU p) ρ x₀
  · left
    obtain ⟨x₀, hx₀, hpx₀⟩ := hpos
    have hall : ∀ x ∈ OpenInt roots j, 0 < evalU (derivU p) ρ x := by
      intro x hx
      by_contra hle
      push Not at hle
      have hlt : evalU (derivU p) ρ x < 0 := lt_of_le_of_ne hle (hnd x hx)
      have h0 : (0 : ℝ) ∈ (fun t => evalU (derivU p) ρ t) '' OpenInt roots j :=
        hconv_o.isPreconnected.image _ hcont_d |>.Icc_subset
          ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨le_of_lt hlt, le_of_lt hpx₀⟩
      obtain ⟨c, hcI, hc0⟩ := h0
      exact hnd c hcI hc0
    exact strictMonoOn_of_deriv_pos hconv_c (continuous_evalU p ρ).continuousOn
      (fun x hx => by rw [(hasDerivAt_evalU p ρ x).deriv]; exact hall x (hinter hx))
  · right
    push Not at hpos
    have hall : ∀ x ∈ OpenInt roots j, evalU (derivU p) ρ x < 0 := fun x hx =>
      lt_of_le_of_ne (hpos x hx) (hnd x hx)
    exact strictAntiOn_of_deriv_neg hconv_c (continuous_evalU p ρ).continuousOn
      (fun x hx => by rw [(hasDerivAt_evalU p ρ x).deriv]; exact hall x (hinter hx))

lemma exists_near_left_endpoint {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0)
    (hsL_ne : sL ((CL, k), M) j p ≠ 0) :
    ∀ y ∈ OpenInt roots j, ∃ x ∈ OpenInt roots j, x < y ∧
      realSign (evalU p ρ x) = sL ((CL, k), M) j p := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hlc_prev : [lcU p] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  intro y hy
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨B, hB⟩ := evalU_sign_atBot (u := p) (by omega) hlc
    refine ⟨min (y - 1) (-B - 1), ?_, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    · exact openInt_mk hj (fun h => by omega)
        (fun h => lt_trans (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (hy.2 h))
    · rw [hB _ (lt_of_le_of_lt (min_le_right _ _) (by linarith))]
      simp only [sL, ↓reduceIte, lookupPrev_row0_const hM hlc_prev, hck, hpeq]
  · have hpos_j : 0 < j := by omega
    set a := roots[j - 1]'(by omega)
    have hay : a < y := openInt_left hj hy hpos_j
    have hsa : realSign (evalU p ρ a) = sL c j p := by
      simp only [sL, if_neg hj0]
      exact (signAtRoot_spec hCL hk hM (j := j - 1) (by omega) hp).symm
    have hfa_ne : evalU p ρ a ≠ 0 := by
      intro h0; apply hsL_ne; rw [← hsa, h0, realSign_eq_zero_iff]
    have hcont : ContinuousAt (fun t => evalU p ρ t) a := (continuous_evalU p ρ).continuousAt
    have hnhds : {t : ℝ | realSign (evalU p ρ t) = realSign (evalU p ρ a)} ∈ nhds a := by
      rcases lt_or_gt_of_ne hfa_ne with hneg | hpos
      · have h1 : {t : ℝ | evalU p ρ t < 0} ∈ nhds a := hcont.preimage_mem_nhds (Iio_mem_nhds hneg)
        filter_upwards [h1] with t ht
        rw [(realSign_eq_two_iff _).2 ht, (realSign_eq_two_iff _).2 hneg]
      · have h1 : {t : ℝ | 0 < evalU p ρ t} ∈ nhds a := hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
        filter_upwards [h1] with t ht
        rw [(realSign_eq_one_iff _).2 ht, (realSign_eq_one_iff _).2 hpos]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set x := a + min (δ / 2) ((y - a) / 2)
    have hx_gt : a < x := by
      have : 0 < min (δ / 2) ((y - a) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hx_lt : x < y := by
      have : min (δ / 2) ((y - a) / 2) ≤ (y - a) / 2 := min_le_right _ _
      linarith
    have hx_ball : x ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq, show x - a = min (δ / 2) ((y - a) / 2) by ring,
        abs_of_pos (lt_min (by linarith) (by linarith))]
      linarith [min_le_left (δ / 2) ((y - a) / 2)]
    refine ⟨x, openInt_mk hj (fun _ => hx_gt) (fun h => lt_trans hx_lt (hy.2 h)), hx_lt, ?_⟩
    rw [← hsa]
    exact hball hx_ball

lemma exists_near_right_endpoint {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0)
    (hsR_ne : sR ((CL, k), M) j p ≠ 0) :
    ∀ y ∈ OpenInt roots j, ∃ x ∈ OpenInt roots j, y < x ∧
      realSign (evalU p ρ x) = sR ((CL, k), M) j p := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hlc_prev : [lcU p] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  have hnr : ctxNumRoots c = roots.length := by
    unfold ctxNumRoots; rw [hM.rows_len]; omega
  intro y hy
  by_cases hjend : j = roots.length
  · subst hjend
    obtain ⟨B, hB⟩ := evalU_sign_atTop (u := p) (by omega) hlc
    refine ⟨max (y + 1) (B + 1), ?_, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    · exact openInt_mk hj
        (fun h => lt_trans (openInt_left hj hy h) (lt_of_lt_of_le (by linarith) (le_max_left _ _)))
        (fun h => by omega)
    · rw [hB _ (lt_of_lt_of_le (by linarith) (le_max_right _ _))]
      simp only [sR, hnr, ↓reduceIte, lookupPrev_row0_const hM hlc_prev]
  · have hlt_j : j < roots.length := by omega
    set b := roots[j]'hlt_j
    have hyb : y < b := hy.2 hlt_j
    have hsb : realSign (evalU p ρ b) = sR c j p := by
      simp only [sR, hnr, if_neg hjend]
      exact (signAtRoot_spec hCL hk hM hlt_j hp).symm
    have hfb_ne : evalU p ρ b ≠ 0 := by
      intro h0; apply hsR_ne; rw [← hsb, h0, realSign_eq_zero_iff]
    have hcont : ContinuousAt (fun t => evalU p ρ t) b := (continuous_evalU p ρ).continuousAt
    have hnhds : {t : ℝ | realSign (evalU p ρ t) = realSign (evalU p ρ b)} ∈ nhds b := by
      rcases lt_or_gt_of_ne hfb_ne with hneg | hpos
      · have h1 : {t : ℝ | evalU p ρ t < 0} ∈ nhds b := hcont.preimage_mem_nhds (Iio_mem_nhds hneg)
        filter_upwards [h1] with t ht
        rw [(realSign_eq_two_iff _).2 ht, (realSign_eq_two_iff _).2 hneg]
      · have h1 : {t : ℝ | 0 < evalU p ρ t} ∈ nhds b := hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
        filter_upwards [h1] with t ht
        rw [(realSign_eq_one_iff _).2 ht, (realSign_eq_one_iff _).2 hpos]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set x := b - min (δ / 2) ((b - y) / 2)
    have hx_lt : x < b := by
      have : 0 < min (δ / 2) ((b - y) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hx_gt : y < x := by
      have : min (δ / 2) ((b - y) / 2) ≤ (b - y) / 2 := min_le_right _ _
      linarith
    have hx_ball : x ∈ Metric.ball b δ := by
      rw [Metric.mem_ball, Real.dist_eq, show x - b = -(min (δ / 2) ((b - y) / 2)) by ring,
        abs_neg, abs_of_pos (lt_min (by linarith) (by linarith))]
      linarith [min_le_left (δ / 2) ((b - y) / 2)]
    refine ⟨x, openInt_mk hj (fun h => lt_trans (openInt_left hj hy h) hx_gt) (fun _ => hx_lt), hx_gt, ?_⟩
    rw [← hsb]
    exact hball hx_ball

lemma active_unique_root {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0)
    (hopp : oppSign (sL ((CL, k), M) j p) (sR ((CL, k), M) j p) = true) :
    ∃ α ∈ OpenInt roots j, evalU p ρ α = 0 ∧
      (∀ x ∈ OpenInt roots j, x < α → realSign (evalU p ρ x) = sL ((CL, k), M) j p) ∧
      (∀ x ∈ OpenInt roots j, α < x → realSign (evalU p ρ x) = sR ((CL, k), M) j p) := by
  set c : LiftCtx := ((CL, k), M)
  have hopp' := (oppSign_iff _ _).mp hopp
  have hsL_ne : sL c j p ≠ 0 := by rcases hopp' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hsR_ne : sR c j p ≠ 0 := by rcases hopp' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  obtain ⟨y₀, hy₀L, hy₀R⟩ := exists_in_interval roots hM.roots_sorted j hj
  have hy₀ : y₀ ∈ OpenInt roots j := openInt_mk hj hy₀L hy₀R
  obtain ⟨xL, hxL, hxLy, hsignL⟩ := exists_near_left_endpoint hCL hk hM hj hp hpeq hlc hsL_ne y₀ hy₀
  obtain ⟨xR, hxR, hyxR, hsignR⟩ := exists_near_right_endpoint hCL hk hM hj hp hpeq hlc hsR_ne y₀ hy₀
  have hxLR : xL < xR := lt_trans hxLy hyxR
  have hmono_or_anti := evalU_strictMono_or_strictAnti_closedInt hCL hk hM hj hp hpeq hlc
  have hopen_sub : OpenInt roots j ⊆ ClosedInt roots j :=
    fun z hz => ⟨fun h => le_of_lt (hz.1 h), fun h => le_of_lt (hz.2 h)⟩
  rcases hopp' with ⟨hL1, hR2⟩ | ⟨hL2, hR1⟩
  · have hfL : 0 < evalU p ρ xL := (realSign_eq_one_iff _).mp (hsignL.trans hL1)
    have hfR : evalU p ρ xR < 0 := (realSign_eq_two_iff _).mp (hsignR.trans hR2)
    have hanti : StrictAntiOn (fun x => evalU p ρ x) (ClosedInt roots j) := by
      rcases hmono_or_anti with hmono | hanti
      · have := hmono (hopen_sub hxL) (hopen_sub hxR) hxLR; linarith
      · exact hanti
    have h0mem : (0 : ℝ) ∈ (fun t => evalU p ρ t) '' Set.Icc xL xR :=
      intermediate_value_Icc' (le_of_lt hxLR) (continuous_evalU p ρ).continuousOn ⟨le_of_lt hfR, le_of_lt hfL⟩
    obtain ⟨α, ⟨hLα, hαR⟩, hα0⟩ := h0mem
    have hαI : α ∈ OpenInt roots j :=
      ⟨fun h => lt_of_lt_of_le (hxL.1 h) hLα, fun h => lt_of_le_of_lt hαR (hxR.2 h)⟩
    refine ⟨α, hαI, hα0, fun x hx hxα => ?_, fun x hx hαx => ?_⟩
    · have hgt : 0 < evalU p ρ x := by
        rw [← hα0]; exact hanti (hopen_sub hx) (hopen_sub hαI) hxα
      rw [(realSign_eq_one_iff _).2 hgt, hL1]
    · have hlt : evalU p ρ x < 0 := by
        rw [← hα0]; exact hanti (hopen_sub hαI) (hopen_sub hx) hαx
      rw [(realSign_eq_two_iff _).2 hlt, hR2]
  · have hfL : evalU p ρ xL < 0 := (realSign_eq_two_iff _).mp (hsignL.trans hL2)
    have hfR : 0 < evalU p ρ xR := (realSign_eq_one_iff _).mp (hsignR.trans hR1)
    have hmono : StrictMonoOn (fun x => evalU p ρ x) (ClosedInt roots j) := by
      rcases hmono_or_anti with hmono | hanti
      · exact hmono
      · have := hanti (hopen_sub hxL) (hopen_sub hxR) hxLR; linarith
    have h0mem : (0 : ℝ) ∈ (fun t => evalU p ρ t) '' Set.Icc xL xR :=
      intermediate_value_Icc (le_of_lt hxLR) (continuous_evalU p ρ).continuousOn ⟨le_of_lt hfL, le_of_lt hfR⟩
    obtain ⟨α, ⟨hLα, hαR⟩, hα0⟩ := h0mem
    have hαI : α ∈ OpenInt roots j :=
      ⟨fun h => lt_of_lt_of_le (hxL.1 h) hLα, fun h => lt_of_le_of_lt hαR (hxR.2 h)⟩
    refine ⟨α, hαI, hα0, fun x hx hxα => ?_, fun x hx hαx => ?_⟩
    · have hlt : evalU p ρ x < 0 := by
        rw [← hα0]; exact hmono (hopen_sub hx) (hopen_sub hαI) hxα
      rw [(realSign_eq_two_iff _).2 hlt, hL2]
    · have hgt : 0 < evalU p ρ x := by
        rw [← hα0]; exact hmono (hopen_sub hαI) (hopen_sub hx) hαx
      rw [(realSign_eq_one_iff _).2 hgt, hR1]

lemma nonactive_constant_sign {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0)
    (hnopp : oppSign (sL ((CL, k), M) j p) (sR ((CL, k), M) j p) = false) :
    ∀ x ∈ OpenInt roots j,
      realSign (evalU p ρ x) =
        (if (sL ((CL, k), M) j p != 0) = true then sL ((CL, k), M) j p else sR ((CL, k), M) j p) ∧
      evalU p ρ x ≠ 0 := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hlc_prev : [lcU p] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  have hnr : ctxNumRoots c = roots.length := by
    unfold ctxNumRoots; rw [hM.rows_len]; omega
  have hmono_or_anti := evalU_strictMono_or_strictAnti_closedInt hCL hk hM hj hp hpeq hlc
  have hopen_sub : OpenInt roots j ⊆ ClosedInt roots j :=
    fun z hz => ⟨fun h => le_of_lt (hz.1 h), fun h => le_of_lt (hz.2 h)⟩
  have hno_root : ∀ α ∈ OpenInt roots j, evalU p ρ α ≠ 0 := by
    intro α hα hα0
    have hsL_eq : ∀ s : ℕ, (∀ x ∈ OpenInt roots j, x < α → realSign (evalU p ρ x) = s) →
        s = 1 ∨ s = 2 → sL c j p = s := by
      intro s hs _
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨B, hB⟩ := evalU_sign_atBot (u := p) (by omega) hlc
        set x := min (α - 1) (-B - 1)
        have hxI : x ∈ OpenInt roots 0 :=
          openInt_mk hj (fun h => by omega)
            (fun h => lt_trans (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (hα.2 h))
        have hxα : x < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have h1 := hs x hxI hxα
        have h2 := hB x (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        simp only [sL, ↓reduceIte, lookupPrev_row0_const hM hlc_prev, hck, ← hpeq]
        rw [← h2, h1]
      · have hpos_j : 0 < j := by omega
        set a := roots[j - 1]'(by omega)
        have haC : a ∈ ClosedInt roots j :=
          ⟨fun _ => by rw [List.getD_eq_getElem _ _ (by omega)],
           fun h => le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) h (by omega))⟩
        have haα : a < α := openInt_left hj hα hpos_j
        have hsa : sL c j p = realSign (evalU p ρ a) := by
          simp only [sL, if_neg hj0]
          exact signAtRoot_spec hCL hk hM (j := j - 1) (by omega) hp
        rw [hsa]
        set x := (a + α) / 2
        have hax : a < x := by dsimp only [x]; linarith
        have hxα : x < α := by dsimp only [x]; linarith
        have hxI : x ∈ OpenInt roots j :=
          openInt_mk hj (fun _ => hax) (fun h => lt_trans hxα (hα.2 h))
        have hxs := hs x hxI hxα
        rcases hmono_or_anti with hmono | hanti
        · have hfx : evalU p ρ x < 0 := by rw [← hα0]; exact hmono (hopen_sub hxI) (hopen_sub hα) hxα
          have hfa : evalU p ρ a < 0 := lt_trans (hmono haC (hopen_sub hxI) hax) hfx
          rw [(realSign_eq_two_iff _).2 hfa, ← hxs, (realSign_eq_two_iff _).2 hfx]
        · have hfx : 0 < evalU p ρ x := by rw [← hα0]; exact hanti (hopen_sub hxI) (hopen_sub hα) hxα
          have hfa : 0 < evalU p ρ a := lt_trans hfx (hanti haC (hopen_sub hxI) hax)
          rw [(realSign_eq_one_iff _).2 hfa, ← hxs, (realSign_eq_one_iff _).2 hfx]
    have hsR_eq : ∀ s : ℕ, (∀ x ∈ OpenInt roots j, α < x → realSign (evalU p ρ x) = s) →
        s = 1 ∨ s = 2 → sR c j p = s := by
      intro s hs _
      by_cases hjend : j = roots.length
      · subst hjend
        obtain ⟨B, hB⟩ := evalU_sign_atTop (u := p) (by omega) hlc
        set x := max (α + 1) (B + 1)
        have hxI : x ∈ OpenInt roots roots.length :=
          openInt_mk hj
            (fun h => lt_trans (openInt_left hj hα h) (lt_of_lt_of_le (by linarith) (le_max_left _ _)))
            (fun h => by omega)
        have hαx : α < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have h1 := hs x hxI hαx
        have h2 := hB x (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        simp only [sR, hnr, ↓reduceIte, lookupPrev_row0_const hM hlc_prev]
        rw [← h2, h1]
      · have hlt_j : j < roots.length := by omega
        set b := roots[j]'hlt_j
        have hbC : b ∈ ClosedInt roots j :=
          ⟨fun h => by rw [List.getD_eq_getElem _ _ (by omega)]; exact le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) hlt_j (by omega)),
           fun _ => le_rfl⟩
        have hαb : α < b := hα.2 hlt_j
        have hsb : sR c j p = realSign (evalU p ρ b) := by
          simp only [sR, hnr, if_neg hjend]
          exact signAtRoot_spec hCL hk hM hlt_j hp
        rw [hsb]
        set x := (α + b) / 2
        have hαx : α < x := by dsimp only [x]; linarith
        have hxb : x < b := by dsimp only [x]; linarith
        have hxI : x ∈ OpenInt roots j :=
          openInt_mk hj (fun h => lt_trans (openInt_left hj hα h) hαx) (fun _ => hxb)
        have hxs := hs x hxI hαx
        rcases hmono_or_anti with hmono | hanti
        · have hfx : 0 < evalU p ρ x := by rw [← hα0]; exact hmono (hopen_sub hα) (hopen_sub hxI) hαx
          have hfb : 0 < evalU p ρ b := lt_trans hfx (hmono (hopen_sub hxI) hbC hxb)
          rw [(realSign_eq_one_iff _).2 hfb, ← hxs, (realSign_eq_one_iff _).2 hfx]
        · have hfx : evalU p ρ x < 0 := by rw [← hα0]; exact hanti (hopen_sub hα) (hopen_sub hxI) hαx
          have hfb : evalU p ρ b < 0 := lt_trans (hanti (hopen_sub hxI) hbC hxb) hfx
          rw [(realSign_eq_two_iff _).2 hfb, ← hxs, (realSign_eq_two_iff _).2 hfx]
    rcases hmono_or_anti with hmono | hanti
    · have hL2 : sL c j p = 2 := hsL_eq 2 (fun x hx hxα =>
        (realSign_eq_two_iff _).2 (by rw [← hα0]; exact hmono (hopen_sub hx) (hopen_sub hα) hxα)) (Or.inr rfl)
      have hR1 : sR c j p = 1 := hsR_eq 1 (fun x hx hαx =>
        (realSign_eq_one_iff _).2 (by rw [← hα0]; exact hmono (hopen_sub hα) (hopen_sub hx) hαx)) (Or.inl rfl)
      have : oppSign (sL c j p) (sR c j p) = true := (oppSign_iff _ _).2 (Or.inr ⟨hL2, hR1⟩)
      rw [hnopp] at this; cases this
    · have hL1 : sL c j p = 1 := hsL_eq 1 (fun x hx hxα =>
        (realSign_eq_one_iff _).2 (by rw [← hα0]; exact hanti (hopen_sub hx) (hopen_sub hα) hxα)) (Or.inl rfl)
      have hR2 : sR c j p = 2 := hsR_eq 2 (fun x hx hαx =>
        (realSign_eq_two_iff _).2 (by rw [← hα0]; exact hanti (hopen_sub hα) (hopen_sub hx) hαx)) (Or.inr rfl)
      have : oppSign (sL c j p) (sR c j p) = true := (oppSign_iff _ _).2 (Or.inl ⟨hL1, hR2⟩)
      rw [hnopp] at this; cases this
  have hconst_sign : ∀ x y : ℝ, x ∈ OpenInt roots j → y ∈ OpenInt roots j →
      realSign (evalU p ρ x) = realSign (evalU p ρ y) := by
    intro x y hx hy
    have hfx := hno_root x hx
    have hfy := hno_root y hy
    rcases lt_or_gt_of_ne hfx with hxn | hxp
    · rcases lt_or_gt_of_ne hfy with hyn | hyp
      · rw [(realSign_eq_two_iff _).2 hxn, (realSign_eq_two_iff _).2 hyn]
      · exfalso
        have h0 : (0 : ℝ) ∈ (fun t => evalU p ρ t) '' OpenInt roots j :=
          (openInt_convex roots j).isPreconnected.image _ (continuous_evalU p ρ).continuousOn
            |>.Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨le_of_lt hxn, le_of_lt hyp⟩
        obtain ⟨z, hz, hz0⟩ := h0
        exact hno_root z hz hz0
    · rcases lt_or_gt_of_ne hfy with hyn | hyp
      · exfalso
        have h0 : (0 : ℝ) ∈ (fun t => evalU p ρ t) '' OpenInt roots j :=
          (openInt_convex roots j).isPreconnected.image _ (continuous_evalU p ρ).continuousOn
            |>.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨le_of_lt hyn, le_of_lt hxp⟩
        obtain ⟨z, hz, hz0⟩ := h0
        exact hno_root z hz hz0
      · rw [(realSign_eq_one_iff _).2 hxp, (realSign_eq_one_iff _).2 hyp]
  intro x hx
  refine ⟨?_, hno_root x hx⟩
  by_cases hsL : sL c j p = 0
  · have hcond : (sL c j p != 0) = false := by simp [hsL]
    rw [if_neg (by simp [hcond])]
    have hsR_ne : sR c j p ≠ 0 := by
      intro hsR
      have hj0 : j ≠ 0 := by
        intro h0; subst h0
        simp only [sL, ↓reduceIte, lookupPrev_row0_const hM hlc_prev] at hsL
        unfold negInfSign at hsL
        split_ifs at hsL
        · exact hlc ((realSign_eq_zero_iff _).mp hsL)
        · unfold negSign at hsL
          rcases lt_or_gt_of_ne hlc with hcn | hcp
          · rw [(realSign_eq_two_iff _).2 hcn] at hsL; simp at hsL
          · rw [(realSign_eq_one_iff _).2 hcp] at hsL; simp at hsL
      have hjend : j ≠ roots.length := by
        intro hend; subst hend
        simp only [sR, hnr, ↓reduceIte, lookupPrev_row0_const hM hlc_prev] at hsR
        exact hlc ((realSign_eq_zero_iff _).mp hsR)
      have ha0 : evalU p ρ (roots[j - 1]'(by omega)) = 0 := by
        simp only [sL, if_neg hj0] at hsL
        rw [signAtRoot_spec hCL hk hM (j := j - 1) (by omega) hp] at hsL
        exact (realSign_eq_zero_iff _).mp hsL
      have hb0 : evalU p ρ (roots[j]'(by omega)) = 0 := by
        simp only [sR, hnr, if_neg hjend] at hsR
        rw [signAtRoot_spec hCL hk hM (by omega) hp] at hsR
        exact (realSign_eq_zero_iff _).mp hsR
      have hab : roots[j - 1]'(by omega) < roots[j]'(by omega) :=
        pairwise_lt_getElem hM.roots_sorted (by omega) (by omega) (by omega)
      have haC : roots[j - 1]'(by omega) ∈ ClosedInt roots j :=
        ⟨fun _ => by rw [List.getD_eq_getElem _ _ (by omega)],
         fun h => le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) h (by omega))⟩
      have hbC : roots[j]'(by omega) ∈ ClosedInt roots j :=
        ⟨fun h => by rw [List.getD_eq_getElem _ _ (by omega)]; exact le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) (by omega) (by omega)),
         fun _ => le_rfl⟩
      rcases hmono_or_anti with hmono | hanti
      · have := hmono haC hbC hab; linarith
      · have := hanti haC hbC hab; linarith
    obtain ⟨y, hy, _, hyR⟩ := exists_near_right_endpoint hCL hk hM hj hp hpeq hlc hsR_ne x hx
    rw [hconst_sign x y hx hy, hyR]
  · have hcond : (sL c j p != 0) = true := bne_iff_ne.mpr hsL
    rw [if_pos hcond]
    obtain ⟨y, hy, _, hyL⟩ := exists_near_left_endpoint hCL hk hM hj hp hpeq hlc hsL x hx
    rw [hconst_sign x y hx hy, hyL]

/- Extracting the unique root of an active polynomial and proving expandInterval & liftTable -/

noncomputable def activeRoot (c : LiftCtx) (ρ : ℕ → ℝ) (roots : List ℝ) (j : ℕ) (p : UPoly) : ℝ :=
  Classical.epsilon (fun α : ℝ => α ∈ OpenInt roots j ∧ evalU p ρ α = 0)

lemma activeRoot_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ activeList ((CL, k), M) j) :
    activeRoot ((CL, k), M) ρ roots j p ∈ OpenInt roots j ∧
    evalU p ρ (activeRoot ((CL, k), M) ρ roots j p) = 0 ∧
      (∀ x ∈ OpenInt roots j, x < activeRoot ((CL, k), M) ρ roots j p →
        realSign (evalU p ρ x) = sL ((CL, k), M) j p) ∧
      (∀ x ∈ OpenInt roots j, activeRoot ((CL, k), M) ρ roots j p < x →
        realSign (evalU p ρ x) = sR ((CL, k), M) j p) := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  set α := activeRoot c ρ roots j p
  have hp_mem : p ∈ ctxLcurr c := (List.mem_filter.mp hp).1
  have hp_act : isActive c j p = true := (List.mem_filter.mp hp).2
  unfold isActive at hp_act
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hck] at hp_act
  obtain ⟨⟨hpeq, hlc_s⟩, hopp⟩ := hp_act
  have hpCL : p ∈ CL := (List.mem_filter.mp hp_mem).1
  have hlc_prev : [lcU p] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  rw [lookupPrev_row0_const hM hlc_prev] at hlc_s
  have hlc : evalM (lcU p) ρ ≠ 0 := fun h => hlc_s ((realSign_eq_zero_iff _).mpr h)
  obtain ⟨α₀, hα₀I, hα₀0, hL, hR⟩ := active_unique_root hCL hk hM hj hp_mem hpeq hlc hopp
  have hex : ∃ β : ℝ, β ∈ OpenInt roots j ∧ evalU p ρ β = 0 := ⟨α₀, hα₀I, hα₀0⟩
  have hspec : α ∈ OpenInt roots j ∧ evalU p ρ α = 0 := Classical.epsilon_spec hex
  have heq : α = α₀ := by
    have hopp' := (oppSign_iff _ _).mp hopp
    have hsL_c : sL ((CL, k), M) j p = sL c j p := rfl
    have hsR_c : sR ((CL, k), M) j p = sR c j p := rfl
    rcases lt_trichotomy α α₀ with hlt | heq | hgt
    · have hs := hL α hspec.1 hlt
      rw [hspec.2, (realSign_eq_zero_iff _).2 rfl, hsL_c] at hs
      rcases hopp' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · exact heq
    · have hs := hR α hspec.1 hgt
      rw [hspec.2, (realSign_eq_zero_iff _).2 rfl, hsR_c] at hs
      rcases hopp' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  change α ∈ OpenInt roots j ∧ evalU p ρ α = 0 ∧
    (∀ x ∈ OpenInt roots j, x < α → realSign (evalU p ρ x) = sL c j p) ∧
    (∀ x ∈ OpenInt roots j, α < x → realSign (evalU p ρ x) = sR c j p)
  rw [heq]
  exact ⟨hα₀I, hα₀0, hL, hR⟩

lemma ltRoot_iff {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length)
    {p₁ p₂ : UPoly} (hp₁ : p₁ ∈ activeList ((CL, k), M) j) (hp₂ : p₂ ∈ activeList ((CL, k), M) j) :
    ltRoot ((CL, k), M) j p₁ p₂ = true ↔
      activeRoot ((CL, k), M) ρ roots j p₁ < activeRoot ((CL, k), M) ρ roots j p₂ := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  obtain ⟨hα₁I, hα₁0, hL₁, hR₁⟩ := activeRoot_spec hCL hk hM hj hp₁
  obtain ⟨hα₂I, hα₂0, _, _⟩ := activeRoot_spec hCL hk hM hj hp₂
  have hact₁ := (List.mem_filter.mp hp₁).2
  have hact₂ := (List.mem_filter.mp hp₂).2
  unfold isActive at hact₁ hact₂
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hck] at hact₁ hact₂
  have hp₁CL : p₁ ∈ CL := (List.mem_filter.mp (List.mem_filter.mp hp₁).1).1
  have hp₂CL : p₂ ∈ CL := (List.mem_filter.mp (List.mem_filter.mp hp₂).1).1
  have hlc₂_prev : [lcU p₂] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p₂ hp₂CL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  have hlc₂ : evalM (lcU p₂) ρ ≠ 0 := by
    intro h0; exact hact₂.1.2 (by rw [lookupPrev_row0_const hM hlc₂_prev, h0, realSign_eq_zero_iff])
  have hprem_prev : prem2 p₁ p₂ ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_prem2 p₁ hp₁CL p₂ hp₂CL (by omega) (by omega),
      decide_eq_true (by rw [length_prem2 (by omega) (by omega), hck]; omega)⟩
  unfold ltRoot
  rw [beq_iff_eq, lookupPrev_on_interval hM hj (openInt_left hj hα₂I) hα₂I.2 hprem_prev,
    evalU_prem2_root (by omega) (by omega) hlc₂ hα₂0]
  have hopp₁ := (oppSign_iff _ _).mp hact₁.2
  have hsL_c : sL ((CL, k), M) j p₁ = sL c j p₁ := rfl
  have hsR_c : sR ((CL, k), M) j p₁ = sR c j p₁ := rfl
  constructor
  · intro hsign
    rcases lt_trichotomy (activeRoot c ρ roots j p₁) (activeRoot c ρ roots j p₂) with hlt | heq | hgt
    · exact hlt
    · rw [← heq, hα₁0, (realSign_eq_zero_iff _).2 rfl, hsR_c] at hsign
      rcases hopp₁ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · rw [hL₁ _ hα₂I hgt, hsL_c, hsR_c] at hsign
      rcases hopp₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro hlt
    exact hR₁ _ hα₂I hlt

lemma rootRank_lt_iff {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length)
    {p₁ p₂ : UPoly} (hp₁ : p₁ ∈ activeList ((CL, k), M) j) (hp₂ : p₂ ∈ activeList ((CL, k), M) j) :
    (rootRank ((CL, k), M) j p₁ < rootRank ((CL, k), M) j p₂ ↔
      activeRoot ((CL, k), M) ρ roots j p₁ < activeRoot ((CL, k), M) ρ roots j p₂) ∧
    (rootRank ((CL, k), M) j p₁ = rootRank ((CL, k), M) j p₂ ↔
      activeRoot ((CL, k), M) ρ roots j p₁ = activeRoot ((CL, k), M) ρ roots j p₂) := by
  set c : LiftCtx := ((CL, k), M)
  set act := activeList c j
  have hlt_imp : ∀ a b, a ∈ act → b ∈ act →
      activeRoot c ρ roots j a < activeRoot c ρ roots j b →
      rootRank c j a < rootRank c j b := by
    intro a b ha hb hab
    unfold rootRank
    have hsub : ∀ l : List UPoly, (∀ q ∈ l, q ∈ act) →
        (l.filter (fun q => ltRoot c j q a)).length ≤ (l.filter (fun q => ltRoot c j q b)).length ∧
        (a ∈ l → (l.filter (fun q => ltRoot c j q a)).length < (l.filter (fun q => ltRoot c j q b)).length) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨le_rfl, fun h => (by cases h)⟩
      | cons q ls ih =>
        intro hl
        obtain ⟨hle, hlt⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
        have hq : q ∈ act := hl q (List.mem_cons_self ..)
        simp only [List.filter_cons]
        by_cases hqa : ltRoot c j q a = true
        · have hqab : activeRoot c ρ roots j q < activeRoot c ρ roots j b :=
            lt_trans ((ltRoot_iff hCL hk hM hj hq ha).mp hqa) hab
          have hqb : ltRoot c j q b = true := (ltRoot_iff hCL hk hM hj hq hb).mpr hqab
          rw [if_pos hqa, if_pos hqb, List.length_cons, List.length_cons]
          refine ⟨Nat.add_le_add_right hle 1, fun ha' => ?_⟩
          rcases List.mem_cons.mp ha' with rfl | hmem
          · exact absurd ((ltRoot_iff hCL hk hM hj ha ha).mp hqa) (lt_irrefl _)
          · exact Nat.add_lt_add_right (hlt hmem) 1
        · rw [if_neg hqa]
          by_cases hqb : ltRoot c j q b = true
          · rw [if_pos hqb, List.length_cons]
            exact ⟨Nat.le_succ_of_le hle, fun _ => Nat.lt_succ_of_le hle⟩
          · rw [if_neg hqb]
            refine ⟨hle, fun ha' => ?_⟩
            rcases List.mem_cons.mp ha' with rfl | hmem
            · exact absurd ((ltRoot_iff hCL hk hM hj ha hb).mpr hab) hqb
            · exact hlt hmem
    exact (hsub act (fun _ h => h)).2 ha
  have heq_imp : activeRoot c ρ roots j p₁ = activeRoot c ρ roots j p₂ →
      rootRank c j p₁ = rootRank c j p₂ := by
    intro heq
    unfold rootRank
    congr 1
    apply List.filter_congr
    intro q hq
    rw [Bool.eq_iff_iff, ltRoot_iff hCL hk hM hj hq hp₁, ltRoot_iff hCL hk hM hj hq hp₂, heq]
  constructor
  · constructor
    · intro hlt
      rcases lt_trichotomy (activeRoot c ρ roots j p₁) (activeRoot c ρ roots j p₂) with h | h | h
      · exact h
      · rw [heq_imp h] at hlt; omega
      · have := hlt_imp p₂ p₁ hp₂ hp₁ h; omega
    · exact hlt_imp p₁ p₂ hp₁ hp₂
  · constructor
    · intro heq
      rcases lt_trichotomy (activeRoot c ρ roots j p₁) (activeRoot c ρ roots j p₂) with h | h | h
      · have := hlt_imp p₁ p₂ hp₁ hp₂ h; omega
      · exact h
      · have := hlt_imp p₂ p₁ hp₂ hp₁ h; omega
    · exact heq_imp

lemma rootRank_lt_length {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length)
    {p : UPoly} (hp : p ∈ activeList ((CL, k), M) j) :
    rootRank ((CL, k), M) j p < (activeList ((CL, k), M) j).length := by
  set c : LiftCtx := ((CL, k), M)
  unfold rootRank
  have hnot : ltRoot c j p p = false := by
    by_contra h
    have h' : ltRoot c j p p = true := by cases hlt : ltRoot c j p p <;> simp_all
    exact lt_irrefl _ ((ltRoot_iff hCL hk hM hj hp hp).mp h')
  have key : ∀ l : List UPoly, p ∈ l → (l.filter (fun q => ltRoot c j q p)).length < l.length := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons q ls ih =>
      intro hmem
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · split_ifs
        · rw [List.length_cons]; exact Nat.add_lt_add_right (ih hmem') 1
        · exact Nat.lt_succ_of_le (le_of_lt (ih hmem'))
  exact key (activeList c j) hp

noncomputable def newRootsInterval (c : LiftCtx) (ρ : ℕ → ℝ) (roots : List ℝ) (j : ℕ) : List ℝ :=
  (activeRanks c j).map fun r =>
    activeRoot c ρ roots j (((activeList c j).filter (fun p => rootRank c j p == r)).headD [])

lemma activeRanks_pairwise_lt (c : LiftCtx) (j : ℕ) : (activeRanks c j).Pairwise (· < ·) := by
  unfold activeRanks
  exact List.Pairwise.filter _ List.pairwise_lt_range

lemma newRootsInterval_length (c : LiftCtx) (ρ : ℕ → ℝ) (roots : List ℝ) (j : ℕ) :
    (newRootsInterval c ρ roots j).length = (activeRanks c j).length := by
  simp [newRootsInterval]

lemma newRootsInterval_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) :
    (newRootsInterval ((CL, k), M) ρ roots j).length = (activeRanks ((CL, k), M) j).length ∧
    (newRootsInterval ((CL, k), M) ρ roots j).Pairwise (· < ·) ∧
    (∀ x ∈ newRootsInterval ((CL, k), M) ρ roots j, x ∈ OpenInt roots j) ∧
    (∀ u (hu : u < (newRootsInterval ((CL, k), M) ρ roots j).length),
      ∃ p ∈ activeList ((CL, k), M) j,
        rootRank ((CL, k), M) j p = (activeRanks ((CL, k), M) j)[u]'(by rwa [← newRootsInterval_length]) ∧
        activeRoot ((CL, k), M) ρ roots j p = (newRootsInterval ((CL, k), M) ρ roots j)[u]'hu) ∧
    (∀ p ∈ activeList ((CL, k), M) j,
      ∃ u, ∃ hu : u < (newRootsInterval ((CL, k), M) ρ roots j).length,
        (activeRanks ((CL, k), M) j)[u]'(by rwa [← newRootsInterval_length]) = rootRank ((CL, k), M) j p ∧
        (newRootsInterval ((CL, k), M) ρ roots j)[u]'hu = activeRoot ((CL, k), M) ρ roots j p) := by
  set c : LiftCtx := ((CL, k), M)
  set nr := newRootsInterval c ρ roots j
  set rks := activeRanks c j
  have hlen : nr.length = rks.length := newRootsInterval_length c ρ roots j
  have hrep : ∀ r ∈ rks,
      let p := ((activeList c j).filter (fun p => rootRank c j p == r)).headD []
      p ∈ activeList c j ∧ rootRank c j p = r := by
    intro r hr
    have hany := (List.mem_filter.mp hr).2
    rw [List.any_eq_true] at hany
    obtain ⟨p₀, hp₀, hr₀⟩ := hany
    have hne : ((activeList c j).filter (fun p => rootRank c j p == r)) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp₀, hr₀⟩)
    cases hf : ((activeList c j).filter (fun p => rootRank c j p == r)) with
    | nil => exact absurd hf hne
    | cons p rest =>
      simp only [List.headD_cons]
      have hpmem : p ∈ (activeList c j).filter (fun p => rootRank c j p == r) := by
        rw [hf]; exact List.mem_cons_self ..
      exact ⟨(List.mem_filter.mp hpmem).1, beq_iff_eq.mp (List.mem_filter.mp hpmem).2⟩
  have hsorted : nr.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro u₁ u₂ hu₁ hu₂ hlt
    have hu₁' : u₁ < rks.length := by omega
    have hu₂' : u₂ < rks.length := by omega
    simp only [nr, newRootsInterval, List.getElem_map]
    obtain ⟨hp₁, hrk₁⟩ := hrep rks[u₁] (List.getElem_mem hu₁')
    obtain ⟨hp₂, hrk₂⟩ := hrep rks[u₂] (List.getElem_mem hu₂')
    rw [← (rootRank_lt_iff hCL hk hM hj hp₁ hp₂).1, hrk₁, hrk₂]
    exact (List.pairwise_iff_getElem.mp (activeRanks_pairwise_lt c j)) u₁ u₂ hu₁' hu₂' hlt
  have hinI : ∀ x ∈ nr, x ∈ OpenInt roots j := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp, _⟩ := hrep r hr
    exact (activeRoot_spec hCL hk hM hj hp).1
  have hforU : ∀ u (hu : u < nr.length), ∃ p ∈ activeList c j,
      rootRank c j p = rks[u]'(by omega) ∧ activeRoot c ρ roots j p = nr[u]'hu := by
    intro u hu
    have hu' : u < rks.length := by omega
    obtain ⟨hp, hrk⟩ := hrep rks[u] (List.getElem_mem hu')
    refine ⟨_, hp, hrk, ?_⟩
    simp [nr, newRootsInterval, rks]
  have hforP : ∀ p ∈ activeList c j, ∃ u, ∃ hu : u < nr.length,
      rks[u]'(by omega) = rootRank c j p ∧ nr[u]'hu = activeRoot c ρ roots j p := by
    intro p hp
    have hrk_mem : rootRank c j p ∈ rks := by
      unfold rks activeRanks
      rw [List.mem_filter, List.mem_range, List.any_eq_true]
      exact ⟨rootRank_lt_length hCL hk hM hj hp, ⟨p, hp, beq_iff_eq.mpr rfl⟩⟩
    obtain ⟨u, hu', hrku⟩ := List.getElem_of_mem hrk_mem
    have hu : u < nr.length := by omega
    obtain ⟨q, hq, hrkq, hαq⟩ := hforU u hu
    refine ⟨u, hu, hrku, ?_⟩
    rw [← hαq]
    exact (rootRank_lt_iff hCL hk hM hj hq hp).2.mp (hrkq.trans hrku)
  exact ⟨hlen, hsorted, hinI, hforU, hforP⟩

lemma expandInterval_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) :
    (expandInterval ((CL, k), M) j).length = 2 * (newRootsInterval ((CL, k), M) ρ roots j).length + 1 ∧
    (∀ row ∈ expandInterval ((CL, k), M) j, row.length = (ctxLcurr ((CL, k), M)).length) ∧
    (∀ u (hu : u < (newRootsInterval ((CL, k), M) ρ roots j).length) (i : ℕ)
      (hi : i < (ctxLcurr ((CL, k), M)).length),
      ((expandInterval ((CL, k), M) j).getD (2 * u + 1) []).getD i 0 =
        realSign (evalU ((ctxLcurr ((CL, k), M))[i]'hi) ρ ((newRootsInterval ((CL, k), M) ρ roots j)[u]'hu))) ∧
    (∀ u (hu : u ≤ (newRootsInterval ((CL, k), M) ρ roots j).length) (x : ℝ), x ∈ OpenInt roots j →
      (∀ (h : 0 < u), (newRootsInterval ((CL, k), M) ρ roots j)[u - 1]'(by omega) < x) →
      (∀ (h : u < (newRootsInterval ((CL, k), M) ρ roots j).length),
        x < (newRootsInterval ((CL, k), M) ρ roots j)[u]'h) →
      ∀ (i : ℕ) (hi : i < (ctxLcurr ((CL, k), M)).length),
        ((expandInterval ((CL, k), M) j).getD (2 * u) []).getD i 0 =
          realSign (evalU ((ctxLcurr ((CL, k), M))[i]'hi) ρ x)) := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  set nr := newRootsInterval c ρ roots j
  set rows := expandInterval c j
  obtain ⟨hnr_len', hnr_sorted', hnr_inI', hforU', hforP'⟩ := newRootsInterval_spec hCL hk hM hj
  set rks := activeRanks c j
  have hnr_len : nr.length = rks.length := hnr_len'
  have hnr_sorted : nr.Pairwise (· < ·) := hnr_sorted'
  have hnr_inI : ∀ x ∈ nr, x ∈ OpenInt roots j := hnr_inI'
  have hforU : ∀ u (hu : u < nr.length), ∃ p ∈ activeList c j,
      rootRank c j p = rks[u]'(by omega) ∧ activeRoot c ρ roots j p = nr[u]'hu := hforU'
  have hforP : ∀ p ∈ activeList c j, ∃ u, ∃ hu : u < nr.length,
      rks[u]'(by omega) = rootRank c j p ∧ nr[u]'hu = activeRoot c ρ roots j p := hforP'
  have hflat_len : ∀ n (f : ℕ → List (List ℕ)), (∀ u < n, (f u).length = 2) →
      ((List.range n).flatMap f).length = 2 * n := by
    intro n f hf
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        ih (fun u hu => hf u (by omega)), hf n (Nat.lt_succ_self n)]
      omega
  have hflat_get : ∀ n (f : ℕ → List (List ℕ)), (∀ u < n, (f u).length = 2) →
      ∀ u (hu : u < n),
        (((List.range n).flatMap f).getD (2 * u) [] = (f u).getD 0 []) ∧
        (((List.range n).flatMap f).getD (2 * u + 1) [] = (f u).getD 1 []) := by
    intro n f hf
    induction n with
    | zero => intro u hu; omega
    | succ n ih =>
      intro u hu
      have hlen_pre : ((List.range n).flatMap f).length = 2 * n :=
        hflat_len n f (fun m hm => hf m (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hun : u < n
      · obtain ⟨h0, h1⟩ := ih (fun m hm => hf m (by omega)) u hun
        exact ⟨by rw [getD_append_left _ _ _ (by omega), h0],
               by rw [getD_append_left _ _ _ (by omega), h1]⟩
      · have h_eq : u = n := by omega
        subst h_eq
        exact ⟨by rw [getD_append_right _ _ _ (by omega), hlen_pre, Nat.sub_self],
               by rw [getD_append_right _ _ _ (by omega), hlen_pre, show 2 * u + 1 - 2 * u = 1 by omega]⟩
  set f : ℕ → List (List ℕ) := fun u =>
    [(ctxLcurr c).map (signOnSubInt c j u), (ctxLcurr c).map (signAtNewRoot c j u)]
  have hf2 : ∀ u < rks.length, (f u).length = 2 := fun _ _ => rfl
  have hrows_len : rows.length = 2 * nr.length + 1 := by
    unfold rows expandInterval
    rw [List.length_append, hflat_len rks.length f hf2, List.length_singleton, hnr_len]
  have hrows_width : ∀ row ∈ rows, row.length = (ctxLcurr c).length := by
    intro row hrow
    unfold rows expandInterval at hrow
    rcases List.mem_append.mp hrow with h1 | h2
    · obtain ⟨u, _, hrow'⟩ := List.mem_flatMap.mp h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow'
      rcases hrow' with rfl | rfl <;> simp
    · simp only [List.mem_singleton] at h2; subst h2; simp
  have hget_odd : ∀ u (hu : u < nr.length),
      rows.getD (2 * u + 1) [] = (ctxLcurr c).map (signAtNewRoot c j u) := by
    intro u hu
    have hu' : u < rks.length := by omega
    have hfl : ((List.range rks.length).flatMap f).length = 2 * rks.length := hflat_len _ f hf2
    change ((List.range rks.length).flatMap f ++ [(ctxLcurr c).map (signOnSubInt c j rks.length)]).getD (2 * u + 1) [] = _
    rw [getD_append_left _ _ _ (by omega), (hflat_get rks.length f hf2 u hu').2]
    rfl
  have hget_even : ∀ u (hu : u ≤ nr.length),
      rows.getD (2 * u) [] = (ctxLcurr c).map (signOnSubInt c j u) := by
    intro u hu
    have hfl : ((List.range rks.length).flatMap f).length = 2 * rks.length := hflat_len _ f hf2
    change ((List.range rks.length).flatMap f ++ [(ctxLcurr c).map (signOnSubInt c j rks.length)]).getD (2 * u) [] = _
    by_cases hlt : u < rks.length
    · rw [getD_append_left _ _ _ (by omega), (hflat_get rks.length f hf2 u hlt).1]
      rfl
    · have hueq : u = rks.length := by omega
      subst hueq
      rw [getD_append_right _ _ _ (by omega), hfl, Nat.sub_self]
      rfl
  have hcommon : ∀ (x : ℝ) (hx : x ∈ OpenInt roots j) (p : UPoly) (hp : p ∈ ctxLcurr c),
      (p.length < k → lookupPrev c (c.2.getD (2 * j) []) p = realSign (evalU p ρ x)) ∧
      (¬ p.length < k → lookupPrev c (ctxRow0 c) [lcU p] = 0 →
        lookupPrev c (c.2.getD (2 * j) []) (redU p) = realSign (evalU p ρ x)) ∧
      (¬ p.length < k → lookupPrev c (ctxRow0 c) [lcU p] ≠ 0 →
        oppSign (sL c j p) (sR c j p) = false →
        (if (sL c j p != 0) = true then sL c j p else sR c j p) = realSign (evalU p ρ x)) := by
    intro x hx p hp
    have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
    have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      exact lookupPrev_on_interval hM hj (openInt_left hj hx) hx.2
        (List.mem_filter.mpr ⟨hpCL, decide_eq_true (by rw [hck]; exact hlt)⟩)
    · intro hge hlc0
      have hpeq : p.length = k := by omega
      have hlc_prev : [lcU p] ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
      rw [lookupPrev_row0_const hM hlc_prev] at hlc0
      have hred_prev : redU p ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_red p hpCL (by omega),
          decide_eq_true (by rw [length_redU, hck]; omega)⟩
      rw [lookupPrev_on_interval hM hj (openInt_left hj hx) hx.2 hred_prev,
        evalU_redU_of_lc_zero (by omega) ((realSign_eq_zero_iff _).mp hlc0)]
    · intro hge hlc_ne hnopp
      have hpeq : p.length = k := by omega
      have hlc_prev : [lcU p] ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
      rw [lookupPrev_row0_const hM hlc_prev] at hlc_ne
      have hlc : evalM (lcU p) ρ ≠ 0 := fun h => hlc_ne ((realSign_eq_zero_iff _).mpr h)
      exact (nonactive_constant_sign hCL hk hM hj hp hpeq hlc hnopp x hx).1.symm
  refine ⟨hrows_len, hrows_width, ?_, ?_⟩
  · intro u hu i hi
    change (rows.getD (2 * u + 1) []).getD i 0 = realSign (evalU ((ctxLcurr c)[i]'hi) ρ (nr[u]'hu))
    rw [hget_odd u hu, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
    set p := (ctxLcurr c)[i]'hi
    have hp : p ∈ ctxLcurr c := List.getElem_mem hi
    have hnrI : nr[u]'hu ∈ OpenInt roots j := hnr_inI _ (List.getElem_mem hu)
    obtain ⟨hc1, hc2, hc3⟩ := hcommon (nr[u]'hu) hnrI p hp
    unfold signAtNewRoot
    by_cases hlt : p.length < k
    · rw [if_pos (by rw [hck]; exact hlt)]; exact hc1 hlt
    · rw [if_neg (by rw [hck]; exact hlt)]
      by_cases hlc0 : lookupPrev c (ctxRow0 c) [lcU p] = 0
      · rw [if_pos hlc0]; exact hc2 hlt hlc0
      · rw [if_neg hlc0]
        by_cases hopp : oppSign (sL c j p) (sR c j p) = true
        · rw [if_neg (by simp [hopp])]
          have hp_act : p ∈ activeList c j := by
            rw [activeList, List.mem_filter]
            have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
            refine ⟨hp, ?_⟩
            unfold isActive
            simp [hck, show p.length = k by omega, hlc0, hopp]
          obtain ⟨q, hq_act, hqrk, hqα⟩ := hforU u hu
          have htarget : rks.getD u 0 = rks[u]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          dsimp only
          change (if rootRank c j p < rks.getD u 0 then sR c j p
            else if rootRank c j p = rks.getD u 0 then 0 else sL c j p) =
            realSign (evalU p ρ (nr[u]'hu))
          rw [htarget, ← hqrk, ← hqα]
          obtain ⟨_, hαp0, hLp, hRp⟩ := activeRoot_spec hCL hk hM hj hp_act
          obtain ⟨hαqI, _, _, _⟩ := activeRoot_spec hCL hk hM hj hq_act
          obtain ⟨hrk_lt, hrk_eq⟩ := rootRank_lt_iff hCL hk hM hj hp_act hq_act
          by_cases h1 : rootRank c j p < rootRank c j q
          · rw [if_pos h1]
            exact (hRp _ hαqI (hrk_lt.mp h1)).symm
          · rw [if_neg h1]
            by_cases h2 : rootRank c j p = rootRank c j q
            · rw [if_pos h2, ← hrk_eq.mp h2, hαp0, (realSign_eq_zero_iff _).2 rfl]
            · rw [if_neg h2]
              have h3 : activeRoot c ρ roots j q < activeRoot c ρ roots j p :=
                (rootRank_lt_iff hCL hk hM hj hq_act hp_act).1.mp (by change rootRank c j q < rootRank c j p; omega)
              exact (hLp _ hαqI h3).symm
        · have hnopp : oppSign (sL c j p) (sR c j p) = false := by
            cases h : oppSign (sL c j p) (sR c j p) <;> simp_all
          rw [if_pos (by simp [hnopp])]
          exact hc3 hlt hlc0 hnopp
  · intro u hu x hx hxL hxR i hi
    change (rows.getD (2 * u) []).getD i 0 = realSign (evalU ((ctxLcurr c)[i]'hi) ρ x)
    rw [hget_even u hu, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
    set p := (ctxLcurr c)[i]'hi
    have hp : p ∈ ctxLcurr c := List.getElem_mem hi
    obtain ⟨hc1, hc2, hc3⟩ := hcommon x hx p hp
    unfold signOnSubInt
    by_cases hlt : p.length < k
    · rw [if_pos (by rw [hck]; exact hlt)]; exact hc1 hlt
    · rw [if_neg (by rw [hck]; exact hlt)]
      by_cases hlc0 : lookupPrev c (ctxRow0 c) [lcU p] = 0
      · rw [if_pos hlc0]; exact hc2 hlt hlc0
      · rw [if_neg hlc0]
        by_cases hopp : oppSign (sL c j p) (sR c j p) = true
        · rw [if_neg (by simp [hopp])]
          have hp_act : p ∈ activeList c j := by
            rw [activeList, List.mem_filter]
            have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
            refine ⟨hp, ?_⟩
            unfold isActive
            simp [hck, show p.length = k by omega, hlc0, hopp]
          obtain ⟨_, _, hLp, hRp⟩ := activeRoot_spec hCL hk hM hj hp_act
          obtain ⟨up, hup, hrkup, hαup⟩ := hforP p hp_act
          by_cases hu0 : u = 0
          · subst hu0
            rw [if_pos rfl]
            have hx_lt_nr0 : x < nr[0]'(by omega) := hxR (by omega)
            have hnr0_le : nr[0]'(by omega) ≤ nr[up]'hup := by
              rcases Nat.eq_zero_or_pos up with rfl | hpos
              · exact le_rfl
              · exact le_of_lt (pairwise_lt_getElem hnr_sorted (by omega) hup hpos)
            rw [hαup] at hnr0_le
            exact (hLp x hx (lt_of_lt_of_le hx_lt_nr0 hnr0_le)).symm
          · rw [if_neg hu0]
            have htarget : rks.getD (u - 1) 0 = rks[u - 1]'(by omega) :=
              List.getD_eq_getElem _ _ (by omega)
            have hrks_pw : rks.Pairwise (· < ·) := activeRanks_pairwise_lt c j
            change (if rootRank c j p ≤ rks.getD (u - 1) 0 then sR c j p else sL c j p) =
              realSign (evalU p ρ x)
            rw [htarget, ← hrkup]
            by_cases hle : rks[up]'(by omega) ≤ rks[u - 1]'(by omega)
            · rw [if_pos hle]
              have hup_le : up ≤ u - 1 := by
                by_contra hgt; push Not at hgt
                have := (List.pairwise_iff_getElem.mp hrks_pw)
                  (u - 1) up (by omega) (by omega) hgt
                omega
              have hα_le : nr[up]'hup ≤ nr[u - 1]'(by omega) := by
                rcases eq_or_lt_of_le hup_le with rfl | hlt'
                · exact le_rfl
                · exact le_of_lt (pairwise_lt_getElem hnr_sorted hup (by omega) hlt')
              have hx_gt : nr[u - 1]'(by omega) < x := hxL (by omega)
              rw [hαup] at hα_le
              exact (hRp x hx (lt_of_le_of_lt hα_le hx_gt)).symm
            · rw [if_neg hle]
              have hu_le_up : u ≤ up := by
                by_contra hlt'; push Not at hlt'
                have hup_le : up ≤ u - 1 := by omega
                rcases eq_or_lt_of_le hup_le with rfl | hlt''
                · exact hle le_rfl
                · exact hle (le_of_lt ((List.pairwise_iff_getElem.mp hrks_pw)
                    up (u - 1) (by omega) (by omega) hlt''))
              have hx_lt : x < nr[u]'(by omega) := hxR (by omega)
              have hnr_le : nr[u]'(by omega) ≤ nr[up]'hup := by
                rcases eq_or_lt_of_le hu_le_up with rfl | hlt'
                · exact le_rfl
                · exact le_of_lt (pairwise_lt_getElem hnr_sorted (by omega) hup hlt')
              rw [hαup] at hnr_le
              exact (hLp x hx (lt_of_lt_of_le hx_lt hnr_le)).symm
        · have hnopp : oppSign (sL c j p) (sR c j p) = false := by
            cases h : oppSign (sL c j p) (sR c j p) <;> simp_all
          rw [if_pos (by simp [hnopp])]
          exact hc3 hlt hlc0 hnopp

/- Stitch all expanded intervals and old roots together into liftTable_spec -/

lemma stitch_sign_table {L : List UPoly} {ρ : ℕ → ℝ}
    {oldRoots : List ℝ} (hold_sorted : oldRoots.Pairwise (· < ·))
    {newR : ℕ → List ℝ} {expM : ℕ → List (List ℕ)} {oldRow : ℕ → List ℕ}
    (hnew_sorted : ∀ j ≤ oldRoots.length, (newR j).Pairwise (· < ·))
    (hnew_inI : ∀ j ≤ oldRoots.length, ∀ x ∈ newR j, x ∈ OpenInt oldRoots j)
    (hexp_len : ∀ j ≤ oldRoots.length, (expM j).length = 2 * (newR j).length + 1)
    (hexp_w : ∀ j ≤ oldRoots.length, ∀ row ∈ expM j, row.length = L.length)
    (hold_w : ∀ j < oldRoots.length, (oldRow j).length = L.length)
    (hexp_root : ∀ j ≤ oldRoots.length, ∀ u (hu : u < (newR j).length) i (hi : i < L.length),
      ((expM j).getD (2 * u + 1) []).getD i 0 = realSign (evalU (L[i]'hi) ρ ((newR j)[u]'hu)))
    (hexp_int : ∀ j ≤ oldRoots.length, ∀ u (hu : u ≤ (newR j).length) (x : ℝ),
      x ∈ OpenInt oldRoots j →
      (∀ (h : 0 < u), (newR j)[u - 1]'(by omega) < x) →
      (∀ (h : u < (newR j).length), x < (newR j)[u]'h) →
      ∀ i (hi : i < L.length), ((expM j).getD (2 * u) []).getD i 0 = realSign (evalU (L[i]'hi) ρ x))
    (hold_root : ∀ j (hj : j < oldRoots.length) i (hi : i < L.length),
      (oldRow j).getD i 0 = realSign (evalU (L[i]'hi) ρ (oldRoots[j]'hj)))
    (hcomp : ∀ p ∈ L, (∃ x, evalU p ρ x ≠ 0) → ∀ x, evalU p ρ x = 0 →
      x ∈ oldRoots ∨ ∃ j ≤ oldRoots.length, x ∈ newR j)
    (hsound_old : ∀ r ∈ oldRoots, ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0)
    (hsound_new : ∀ j ≤ oldRoots.length, ∀ r ∈ newR j,
      ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0) :
    let allR := (List.range oldRoots.length).flatMap
      (fun j => newR j ++ [oldRoots.getD j 0]) ++ newR oldRoots.length
    let allM := (List.range oldRoots.length).flatMap
      (fun j => expM j ++ [oldRow j]) ++ expM oldRoots.length
    IsSignTable L ρ allR allM := by
  intro allR allM
  -- Helper: prefix up to k ≤ oldRoots.length
  let prefR : ℕ → List ℝ := fun m =>
    (List.range m).flatMap (fun j => newR j ++ [oldRoots.getD j 0])
  let prefM : ℕ → List (List ℕ) := fun m =>
    (List.range m).flatMap (fun j => expM j ++ [oldRow j])
  have hpref : ∀ m, (hm : m ≤ oldRoots.length) →
      (prefR m).Pairwise (· < ·) ∧
      (∀ x ∈ prefR m, ∀ (hm : m < oldRoots.length), x < oldRoots[m]'hm) ∧
      (∀ x ∈ prefR m, ∀ y ∈ newR m, x < y) ∧
      (prefM m).length = 2 * (prefR m).length ∧
      (∀ row ∈ prefM m, row.length = L.length) ∧
      (∀ r ∈ prefR m, ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0) ∧
      (∀ (j : ℕ) (hj : j < (prefR m).length) (i : ℕ) (hi : i < L.length),
        ((prefM m).getD (2 * j + 1) []).getD i 0 =
          realSign (evalU (L[i]'hi) ρ ((prefR m)[j]'hj))) ∧
      (∀ (j : ℕ) (hj : j < (prefR m).length) (x : ℝ),
        (∀ (h : 0 < j), (prefR m)[j - 1]'(by omega) < x) →
        x < (prefR m)[j]'hj →
        ∀ (i : ℕ) (hi : i < L.length),
          ((prefM m).getD (2 * j) []).getD i 0 = realSign (evalU (L[i]'hi) ρ x)) ∧
      (∀ (x : ℝ), x ∈ prefR m ↔
        (∃ j, ∃ (_ : j < m), x = oldRoots[j]'(by omega) ∨ x ∈ newR j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨List.Pairwise.nil, fun _ h => (by cases h), fun _ h => (by cases h),
        rfl, fun _ h => (by cases h), fun _ h => (by cases h),
        fun _ h => by simp [prefR] at h, fun _ h => by simp [prefR] at h,
        fun _ => by simp [prefR]⟩
    | succ m ih =>
      intro hm
      obtain ⟨hsort, hlt_old, hlt_new, hlenM, hwM, hsound, hat_r, hon_i, hmem⟩ := ih (by omega)
      have hR_eq : prefR (m + 1) = prefR m ++ (newR m ++ [oldRoots[m]'(by omega)]) := by
        simp only [prefR, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [List.getD_eq_getElem _ _ (by omega)]
      have hM_eq : prefM (m + 1) = prefM m ++ (expM m ++ [oldRow m]) := by
        simp only [prefM, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hnr_lt_old : ∀ y ∈ newR m, y < oldRoots[m]'(by omega) :=
        fun y hy => (hnew_inI m (by omega) y hy).2 (by omega)
      have hsort_tail : (newR m ++ [oldRoots[m]'(by omega)]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        exact ⟨hnew_sorted m (by omega), List.pairwise_singleton _ _,
          fun y hy z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hnr_lt_old y hy⟩
      have hsort' : (prefR (m + 1)).Pairwise (· < ·) := by
        rw [hR_eq, List.pairwise_append]
        refine ⟨hsort, hsort_tail, fun x hx y hy => ?_⟩
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hlt_new x hx y hy1
        · simp only [List.mem_singleton] at hy2; subst hy2; exact hlt_old x hx (by omega)
      have hlt_old' : ∀ x ∈ prefR (m + 1), ∀ (hm' : m + 1 < oldRoots.length),
          x < oldRoots[m + 1]'hm' := by
        intro x hx hm'
        have hstep : oldRoots[m]'(by omega) < oldRoots[m + 1]'hm' :=
          pairwise_lt_getElem hold_sorted (by omega) hm' (by omega)
        rw [hR_eq] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact lt_trans (hlt_old x h1 (by omega)) hstep
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact lt_trans (hnr_lt_old x h2a) hstep
          · simp only [List.mem_singleton] at h2b; subst h2b; exact hstep
      have hlt_new' : ∀ x ∈ prefR (m + 1), ∀ y ∈ newR (m + 1), x < y := by
        intro x hx y hy
        have hy_gt : oldRoots[m]'(by omega) < y := openInt_left hm (hnew_inI (m + 1) hm y hy) (by omega)
        rw [hR_eq] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact lt_trans (hlt_old x h1 (by omega)) hy_gt
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact lt_trans (hnr_lt_old x h2a) hy_gt
          · simp only [List.mem_singleton] at h2b; subst h2b; exact hy_gt
      have hlenM' : (prefM (m + 1)).length = 2 * (prefR (m + 1)).length := by
        rw [hM_eq, hR_eq, List.length_append, List.length_append, List.length_append,
          List.length_append, List.length_singleton, List.length_singleton,
          hlenM, hexp_len m (by omega)]
        omega
      have hwM' : ∀ row ∈ prefM (m + 1), row.length = L.length := by
        intro row hrow
        rw [hM_eq] at hrow
        rcases List.mem_append.mp hrow with h1 | h2
        · exact hwM row h1
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact hexp_w m (by omega) row h2a
          · simp only [List.mem_singleton] at h2b; subst h2b; exact hold_w m (by omega)
      have hsound' : ∀ r ∈ prefR (m + 1), ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0 := by
        intro r hr
        rw [hR_eq] at hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact hsound r h1
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact hsound_new m (by omega) r h2a
          · simp only [List.mem_singleton] at h2b; subst h2b
            exact hsound_old _ (List.getElem_mem (by omega))
      have hmem' : ∀ x, x ∈ prefR (m + 1) ↔
          ∃ j, ∃ (_ : j < m + 1), x = oldRoots[j]'(by omega) ∨ x ∈ newR j := by
        intro x
        rw [hR_eq, List.mem_append, List.mem_append, List.mem_singleton, hmem]
        constructor
        · rintro (⟨j, hj, h⟩ | (h | rfl))
          · exact ⟨j, by omega, h⟩
          · exact ⟨m, Nat.lt_succ_self m, Or.inr h⟩
          · exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
        · rintro ⟨j, hj, h⟩
          by_cases hjm : j < m
          · exact Or.inl ⟨j, hjm, h⟩
          · have : j = m := by omega
            subst this
            rcases h with rfl | h
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl h)
      -- Helper for last element of prefR m when m > 0:
      have hlast_pref : ∀ (hpos : 0 < m), ∃ hne : 0 < (prefR m).length,
          (prefR m)[(prefR m).length - 1]'(by omega) = oldRoots[m - 1]'(by omega) := by
        intro hpos
        have hm' : m = (m - 1) + 1 := by omega
        have hEq : prefR m = prefR (m - 1) ++ (newR (m - 1) ++ [oldRoots[m - 1]'(by omega)]) := by
          conv_lhs => rw [hm']
          simp only [prefR, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          rw [List.getD_eq_getElem _ _ (by omega)]
        have hlen_pos : 0 < (prefR m).length := by rw [hEq]; simp
        refine ⟨hlen_pos, ?_⟩
        have hidx : (prefR m).length - 1 = (prefR (m - 1)).length + (newR (m - 1)).length := by
          rw [hEq]; simp
        have hge1 : (prefR (m - 1)).length ≤ (prefR m).length - 1 := by omega
        have hge1 : (prefR (m - 1)).length ≤ (prefR m).length - 1 := by omega
        have hcast : (prefR m)[(prefR m).length - 1]'(by omega) =
            (prefR (m - 1) ++ (newR (m - 1) ++ [oldRoots[m - 1]'(by omega)]))[(prefR m).length - 1]'(by rw [← hEq]; omega) := by
          congr 1
        rw [hcast, List.getElem_append_right hge1]
        have hsub : (prefR m).length - 1 - (prefR (m - 1)).length = (newR (m - 1)).length := by omega
        simp [hsub]
      -- Now verify hat_r' and hon_i':
      set P := (prefR m).length
      set N := (newR m).length
      have hlenR' : (prefR (m + 1)).length = P + N + 1 := by
        rw [hR_eq]; simp [P, N]; omega
      have hgetR_lt : ∀ j (hj : j < P), (prefR (m + 1))[j]'(by omega) = (prefR m)[j]'hj := by
        intro j hj
        have h1 : (prefR (m + 1)).getD j 0 = (prefR m).getD j 0 := by
          rw [hR_eq, getD_append_left _ _ _ hj]
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj] at h1
      have hgetR_mid : ∀ u (hu : u < N),
          (prefR (m + 1))[P + u]'(by omega) = (newR m)[u]'hu := by
        intro u hu
        have h1 : (prefR (m + 1)).getD (P + u) 0 = (newR m).getD u 0 := by
          rw [hR_eq, getD_append_right _ _ _ (by omega), show P + u - P = u by omega,
            getD_append_left _ _ _ hu]
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hu] at h1
      have hgetR_end : (prefR (m + 1))[P + N]'(by omega) = oldRoots[m]'(by omega) := by
        have h1 : (prefR (m + 1)).getD (P + N) 0 = oldRoots[m]'(by omega) := by
          rw [hR_eq, getD_append_right _ _ _ (by omega), show P + N - P = N by omega,
            getD_append_right _ _ _ (le_refl N), Nat.sub_self]; rfl
        rwa [List.getD_eq_getElem _ _ (by omega)] at h1
      have hgetM_lt : ∀ t (ht : t < 2 * P), (prefM (m + 1)).getD t [] = (prefM m).getD t [] := by
        intro t ht
        rw [hM_eq, getD_append_left _ _ _ (by omega)]
      have hgetM_mid : ∀ t (ht : t < 2 * N + 1),
          (prefM (m + 1)).getD (2 * P + t) [] = (expM m).getD t [] := by
        intro t ht
        have hexp_l := hexp_len m (by omega)
        rw [hM_eq, getD_append_right _ _ _ (by omega), hlenM,
          show 2 * P + t - 2 * P = t by omega, getD_append_left _ _ _ (by omega)]
      have hgetM_end : (prefM (m + 1)).getD (2 * (P + N) + 1) [] = oldRow m := by
        have hexp_l := hexp_len m (by omega)
        rw [hM_eq, getD_append_right _ _ _ (by omega), hlenM,
          show 2 * (P + N) + 1 - 2 * P = 2 * N + 1 by omega,
          getD_append_right _ _ _ (by omega), hexp_l, Nat.sub_self]; rfl
      refine ⟨hsort', hlt_old', hlt_new', hlenM', hwM', hsound', ?_, ?_, hmem'⟩
      · intro j hj i hi
        by_cases hjP : j < P
        · rw [hgetM_lt (2 * j + 1) (by omega), hgetR_lt j hjP]
          exact hat_r j hjP i hi
        · by_cases hjPN : j < P + N
          · set u := j - P
            have hj_eq : j = P + u := by omega
            have hu : u < N := by omega
            have h2j : 2 * j + 1 = 2 * P + (2 * u + 1) := by omega
            rw [h2j, hgetM_mid (2 * u + 1) (by omega)]
            have hr_eq : (prefR (m + 1))[j]'hj = (newR m)[u]'hu := by
              have h1 : (prefR (m + 1))[j]'hj = (prefR (m + 1))[P + u]'(by omega) := by congr 1
              rw [h1]; exact hgetR_mid u hu
            rw [hr_eq]
            exact hexp_root m (by omega) u hu i hi
          · have hjeq : j = P + N := by omega
            have h2j : 2 * j + 1 = 2 * (P + N) + 1 := by omega
            rw [h2j, hgetM_end]
            have hr_eq : (prefR (m + 1))[j]'hj = oldRoots[m]'(by omega) := by
              have h1 : (prefR (m + 1))[j]'hj = (prefR (m + 1))[P + N]'(by omega) := by congr 1
              rw [h1]; exact hgetR_end
            rw [hr_eq]
            exact hold_root m (by omega) i hi
      · intro j hj x hxL hxR i hi
        by_cases hjP : j < P
        · rw [hgetM_lt (2 * j) (by omega)]
          apply hon_i j hjP x
          · intro hpos
            have := hxL hpos
            rwa [hgetR_lt (j - 1) (by omega)] at this
          · rwa [hgetR_lt j hjP] at hxR
        · set u := j - P
          have hj_eq : j = P + u := by omega
          have hu : u ≤ N := by omega
          have hx_inI : x ∈ OpenInt oldRoots m := by
            apply openInt_mk (by omega)
            · intro hm_pos
              obtain ⟨hPpos, hlast⟩ := hlast_pref hm_pos
              have hlt1 : (prefR (m + 1))[P - 1]'(by omega) ≤ (prefR (m + 1))[j - 1]'(by omega) := by
                rcases eq_or_lt_of_le (show P - 1 ≤ j - 1 by omega) with heq | hlt
                · simp [heq]
                · exact le_of_lt (pairwise_lt_getElem hsort' (by omega) (by omega) hlt)
              have hlt2 : (prefR (m + 1))[j - 1]'(by omega) < x := hxL (by omega)
              rw [hgetR_lt (P - 1) (by omega), hlast] at hlt1
              linarith
            · intro _
              have hle1 : (prefR (m + 1))[j]'hj ≤ (prefR (m + 1))[P + N]'(by omega) := by
                rcases eq_or_lt_of_le (show j ≤ P + N by omega) with heq | hlt
                · simp [heq]
                · exact le_of_lt (pairwise_lt_getElem hsort' hj (by omega) hlt)
              rw [hgetR_end] at hle1
              linarith
          have h2j : 2 * j = 2 * P + 2 * u := by omega
          rw [h2j, hgetM_mid (2 * u) (by omega)]
          apply hexp_int m (by omega) u hu x hx_inI
          · intro hu_pos
            have := hxL (by omega)
            have hidx : j - 1 = P + (u - 1) := by omega
            have hr_eq : (prefR (m + 1))[j - 1]'(by omega) = (newR m)[u - 1]'(by omega) := by
              have h1 : (prefR (m + 1))[j - 1]'(by omega) = (prefR (m + 1))[P + (u - 1)]'(by omega) := by
                congr 1
              rw [h1]; exact hgetR_mid (u - 1) (by omega)
            rwa [hr_eq] at this
          · intro hu_lt
            have hr_eq : (prefR (m + 1))[j]'hj = (newR m)[u]'hu_lt := by
              have h1 : (prefR (m + 1))[j]'hj = (prefR (m + 1))[P + u]'(by omega) := by congr 1
              rw [h1]; exact hgetR_mid u hu_lt
            rwa [hr_eq] at hxR
  -- Now append the final interval m = oldRoots.length!
  set M₀ := oldRoots.length
  obtain ⟨hsort, _, hlt_new, hlenM, hwM, hsound, hat_r, hon_i, hmem⟩ := hpref M₀ le_rfl
  set P := (prefR M₀).length
  set N := (newR M₀).length
  have hallR_eq : allR = prefR M₀ ++ newR M₀ := rfl
  have hallM_eq : allM = prefM M₀ ++ expM M₀ := rfl
  have hsort_all : allR.Pairwise (· < ·) := by
    rw [hallR_eq, List.pairwise_append]
    exact ⟨hsort, hnew_sorted M₀ le_rfl, hlt_new⟩
  have hrows_len : allM.length = 2 * allR.length + 1 := by
    rw [hallM_eq, hallR_eq, List.length_append, List.length_append, hlenM, hexp_len M₀ le_rfl]
    omega
  have hrow_w : ∀ row ∈ allM, row.length = L.length := by
    intro row hrow
    rw [hallM_eq] at hrow
    rcases List.mem_append.mp hrow with h1 | h2
    · exact hwM row h1
    · exact hexp_w M₀ le_rfl row h2
  have hcomp_all : ∀ p ∈ L, (∃ x, evalU p ρ x ≠ 0) → ∀ x, evalU p ρ x = 0 → x ∈ allR := by
    intro p hp hnz x hx
    rw [hallR_eq, List.mem_append, hmem]
    rcases hcomp p hp hnz x hx with hold | ⟨j, hj, hnew⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hold
      exact Or.inl ⟨j, hj, Or.inl rfl⟩
    · by_cases hjm : j < M₀
      · exact Or.inl ⟨j, hjm, Or.inr hnew⟩
      · have : j = M₀ := by omega
        subst this; exact Or.inr hnew
  have hsound_all : ∀ r ∈ allR, ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0 := by
    intro r hr
    rw [hallR_eq] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hsound r h1
    · exact hsound_new M₀ le_rfl r h2
  have hlast_M0 : ∀ (hpos : 0 < M₀), ∃ hne : 0 < P,
      (prefR M₀)[P - 1]'(by omega) = oldRoots[M₀ - 1]'(by omega) := by
    intro hpos
    have hm' : M₀ = (M₀ - 1) + 1 := by omega
    have hEq : prefR M₀ = prefR (M₀ - 1) ++ (newR (M₀ - 1) ++ [oldRoots[M₀ - 1]'(by omega)]) := by
      conv_lhs => rw [hm']
      simp only [prefR, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [List.getD_eq_getElem _ _ (by omega)]
    have hlen_pos : 0 < P := by dsimp only [P]; rw [hEq]; simp
    refine ⟨hlen_pos, ?_⟩
    have hidx : P - 1 = (prefR (M₀ - 1)).length + (newR (M₀ - 1)).length := by
      dsimp only [P]; rw [hEq]; simp
    have hge1 : (prefR (M₀ - 1)).length ≤ P - 1 := by omega
    have hcast : (prefR M₀)[P - 1]'(by omega) =
        (prefR (M₀ - 1) ++ (newR (M₀ - 1) ++ [oldRoots[M₀ - 1]'(by omega)]))[P - 1]'(by rw [← hEq]; omega) := by
      congr 1
    rw [hcast, List.getElem_append_right hge1]
    have hsub : P - 1 - (prefR (M₀ - 1)).length = (newR (M₀ - 1)).length := by omega
    simp [hsub]
  have hallR_get_lt : ∀ j (hj : j < P), allR[j]'(by rw [hallR_eq, List.length_append]; omega) = (prefR M₀)[j]'hj := by
    intro j hj
    have h1 : allR.getD j 0 = (prefR M₀).getD j 0 := by rw [hallR_eq, getD_append_left _ _ _ hj]
    rwa [List.getD_eq_getElem _ _ (by rw [hallR_eq, List.length_append]; omega),
      List.getD_eq_getElem _ _ hj] at h1
  have hallR_get_ge : ∀ j (hj : P ≤ j) (hj' : j < P + N),
      allR[j]'(by rw [hallR_eq, List.length_append]; omega) = (newR M₀)[j - P]'(by omega) := by
    intro j hj hj'
    have h1 : allR.getD j 0 = (newR M₀).getD (j - P) 0 := by
      rw [hallR_eq, getD_append_right _ _ _ hj]
    rwa [List.getD_eq_getElem _ _ (by rw [hallR_eq, List.length_append]; omega),
      List.getD_eq_getElem _ _ (by omega)] at h1
  refine ⟨hsort_all, hcomp_all, hsound_all, hrows_len, hrow_w, ?_, ?_⟩
  · intro j hj i hi
    have hj_len : allR.length = P + N := by rw [hallR_eq, List.length_append]
    by_cases hjP : j < P
    · have hgetM : allM.getD (2 * j + 1) [] = (prefM M₀).getD (2 * j + 1) [] := by
        rw [hallM_eq, getD_append_left _ _ _ (by omega)]
      rw [hgetM, hallR_get_lt j hjP]
      exact hat_r j hjP i hi
    · set u := j - P
      have hu : u < N := by omega
      have hgetM : allM.getD (2 * j + 1) [] = (expM M₀).getD (2 * u + 1) [] := by
        rw [hallM_eq, getD_append_right _ _ _ (by omega), hlenM,
          show 2 * j + 1 - 2 * P = 2 * u + 1 by omega]
      rw [hgetM, hallR_get_ge j (by omega) (by omega)]
      exact hexp_root M₀ le_rfl u hu i hi
  · intro j hj x hxL hxR i hi
    have hj_len : allR.length = P + N := by rw [hallR_eq, List.length_append]
    by_cases hjP : j < P
    · have hgetM : allM.getD (2 * j) [] = (prefM M₀).getD (2 * j) [] := by
        rw [hallM_eq, getD_append_left _ _ _ (by omega)]
      rw [hgetM]
      apply hon_i j hjP x
      · intro hpos
        have := hxL hpos
        rwa [hallR_get_lt (j - 1) (by omega)] at this
      · have := hxR (by omega)
        rwa [hallR_get_lt j hjP] at this
    · set u := j - P
      have hu : u ≤ N := by omega
      have hgetM : allM.getD (2 * j) [] = (expM M₀).getD (2 * u) [] := by
        rw [hallM_eq, getD_append_right _ _ _ (by omega), hlenM,
          show 2 * j - 2 * P = 2 * u by omega]
      rw [hgetM]
      have hx_inI : x ∈ OpenInt oldRoots M₀ := by
        apply openInt_mk le_rfl
        · intro hpos
          obtain ⟨hPpos, hlast⟩ := hlast_M0 hpos
          have hle1 : allR[P - 1]'(by omega) ≤ allR[j - 1]'(by omega) := by
            rcases eq_or_lt_of_le (show P - 1 ≤ j - 1 by omega) with heq | hlt
            · simp [heq]
            · exact le_of_lt (pairwise_lt_getElem hsort_all (by omega) (by omega) hlt)
          have hlt2 : allR[j - 1]'(by omega) < x := hxL (by omega)
          rw [hallR_get_lt (P - 1) (by omega), hlast] at hle1
          linarith
        · intro h; omega
      apply hexp_int M₀ le_rfl u hu x hx_inI
      · intro hpos
        have := hxL (by omega)
        rw [hallR_get_ge (j - 1) (by omega) (by omega)] at this
        have hsub : j - 1 - P = u - 1 := by omega
        have heq : (newR M₀)[j - 1 - P]'(by omega) = (newR M₀)[u - 1]'(by omega) := by congr 1
        rwa [heq] at this
      · intro hlt
        have := hxR (by omega)
        rwa [hallR_get_ge j (by omega) (by omega)] at this

lemma liftTable_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M) :
    ∃ roots' : List ℝ, IsSignTable (ctxLcurr ((CL, k), M)) ρ roots' (liftTable CL k M) := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hnr : ctxNumRoots c = roots.length := by
    unfold ctxNumRoots; rw [hM.rows_len]; omega
  refine ⟨(List.range roots.length).flatMap
      (fun j => newRootsInterval c ρ roots j ++ [roots.getD j 0]) ++
      newRootsInterval c ρ roots roots.length, ?_⟩
  unfold liftTable
  change IsSignTable (ctxLcurr c) ρ _
    ((List.range (ctxNumRoots c)).flatMap (fun j => expandInterval c j ++ [rootRowNew c j]) ++
      expandInterval c (ctxNumRoots c))
  rw [hnr]
  apply stitch_sign_table hM.roots_sorted
    (newR := newRootsInterval c ρ roots)
    (expM := expandInterval c)
    (oldRow := rootRowNew c)
  · intro j hj; exact (newRootsInterval_spec hCL hk hM hj).2.1
  · intro j hj; exact (newRootsInterval_spec hCL hk hM hj).2.2.1
  · intro j hj; exact (expandInterval_spec hCL hk hM hj).1
  · intro j hj; exact (expandInterval_spec hCL hk hM hj).2.1
  · intro j _; simp [rootRowNew]
  · intro j hj; exact (expandInterval_spec hCL hk hM hj).2.2.1
  · intro j hj; exact (expandInterval_spec hCL hk hM hj).2.2.2
  · intro j hj i hi
    simp only [rootRowNew]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    exact signAtRoot_spec hCL hk hM hj (List.getElem_mem hi)
  · intro p hp hnz x hx
    by_cases hmem : x ∈ roots
    · exact Or.inl hmem
    · right
      set j := (roots.filter (fun r => decide (r < x))).length
      have hj : j ≤ roots.length := List.length_filter_le _ _
      have hfilt_prefix : ∀ (rs : List ℝ), rs.Pairwise (· < ·) → x ∉ rs →
          let m := (rs.filter (fun r => decide (r < x))).length
          (∀ i (hi : i < rs.length), i < m → rs[i]'hi < x) ∧
          (∀ i (hi : i < rs.length), m ≤ i → x < rs[i]'hi) := by
        intro rs hrs hxnot
        induction rs with
        | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
        | cons r ts ih =>
          have hts := (List.pairwise_cons.mp hrs).2
          have hrall := (List.pairwise_cons.mp hrs).1
          have hxts : x ∉ ts := fun h => hxnot (List.mem_cons_of_mem _ h)
          have hxr : r ≠ x := fun h => hxnot (h ▸ List.mem_cons_self ..)
          obtain ⟨ihL, ihR⟩ := ih hts hxts
          rcases lt_or_gt_of_ne hxr with hlt | hgt
          · have hm_eq : ((r :: ts).filter (fun w => decide (w < x))).length =
                (ts.filter (fun w => decide (w < x))).length + 1 := by
              simp [List.filter_cons, hlt]
            constructor
            · intro i hi him
              rw [hm_eq] at him
              cases i with
              | zero => exact hlt
              | succ i' => exact ihL i' (by simpa using hi) (by omega)
            · intro i hi him
              rw [hm_eq] at him
              cases i with
              | zero => omega
              | succ i' => exact ihR i' (by simpa using hi) (by omega)
          · have hm_eq : ((r :: ts).filter (fun w => decide (w < x))).length = 0 := by
              have hnone : ts.filter (fun w => decide (w < x)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro w hw
                simp [not_lt.mpr (le_of_lt (lt_trans hgt (hrall w hw)))]
              simp [List.filter_cons, not_lt.mpr (le_of_lt hgt), hnone]
            constructor
            · intro i _ him; rw [hm_eq] at him; omega
            · intro i hi _
              cases i with
              | zero => exact hgt
              | succ i' => exact lt_trans hgt (hrall _ (List.getElem_mem (by simpa using hi)))
      obtain ⟨hL, hR⟩ := hfilt_prefix roots hM.roots_sorted hmem
      have hxI : x ∈ OpenInt roots j :=
        openInt_mk hj (fun h => hL (j - 1) (by omega) (by omega)) (fun h => hR j h le_rfl)
      refine ⟨j, hj, ?_⟩
      have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
      have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
      by_cases hplt : p.length < k
      · exfalso
        exact hmem (hM.roots_complete p
          (List.mem_filter.mpr ⟨hpCL, decide_eq_true (by rw [hck]; exact hplt)⟩) hnz x hx)
      · have hpeq : p.length = k := by omega
        by_cases hlc0 : evalM (lcU p) ρ = 0
        · exfalso
          have hred_prev : redU p ∈ ctxLprev c :=
            List.mem_filter.mpr ⟨hCL.mem_red p hpCL (by omega),
              decide_eq_true (by rw [length_redU, hck]; omega)⟩
          have heq := evalU_redU_of_lc_zero (u := p) (by omega) hlc0
          exact hmem (hM.roots_complete (redU p) hred_prev
            (by obtain ⟨y, hy⟩ := hnz; exact ⟨y, by rw [heq]; exact hy⟩)
            x (by rw [heq]; exact hx))
        · by_cases hopp : oppSign (sL c j p) (sR c j p) = true
          · have hp_act : p ∈ activeList c j := by
              rw [activeList, List.mem_filter]
              have hlc_prev : [lcU p] ∈ ctxLprev c :=
                List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega),
                  decide_eq_true (by simp [hck]; omega)⟩
              refine ⟨hp, ?_⟩
              unfold isActive
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hck]
              refine ⟨⟨hpeq, ?_⟩, hopp⟩
              rw [lookupPrev_row0_const hM hlc_prev]
              intro h0; exact hlc0 ((realSign_eq_zero_iff _).mp h0)
            obtain ⟨u, hu, _, hαu⟩ := (newRootsInterval_spec hCL hk hM hj).2.2.2.2 p hp_act
            obtain ⟨_, _, hLp, hRp⟩ := activeRoot_spec hCL hk hM hj hp_act
            have hx_eq : x = activeRoot c ρ roots j p := by
              have hsL_c : sL ((CL, k), M) j p = sL c j p := rfl
              have hsR_c : sR ((CL, k), M) j p = sR c j p := rfl
              rcases lt_trichotomy x (activeRoot c ρ roots j p) with hlt | heq | hgt
              · have hs := hLp x hxI hlt
                rw [hx, (realSign_eq_zero_iff _).2 rfl, hsL_c] at hs
                rcases (oppSign_iff _ _).mp hopp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
              · exact heq
              · have hs := hRp x hxI hgt
                rw [hx, (realSign_eq_zero_iff _).2 rfl, hsR_c] at hs
                rcases (oppSign_iff _ _).mp hopp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
            rw [hx_eq, ← hαu]
            exact List.getElem_mem hu
          · exfalso
            have hnopp : oppSign (sL c j p) (sR c j p) = false := by
              cases h : oppSign (sL c j p) (sR c j p) <;> simp_all
            exact (nonactive_constant_sign hCL hk hM hj hp hpeq hlc0 hnopp x hxI).2 hx
  · intro r hr
    obtain ⟨p, hp_prev, hnz, hroot⟩ := hM.roots_sound r hr
    have hpCL : p ∈ CL := (List.mem_filter.mp hp_prev).1
    have hplt : p.length < k := of_decide_eq_true (List.mem_filter.mp hp_prev).2
    exact ⟨p, List.mem_filter.mpr ⟨hpCL, decide_eq_true (by rw [hck]; omega)⟩, hnz, hroot⟩
  · intro j hj r hr
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨p, hp_act, _, hαp⟩ := (newRootsInterval_spec hCL hk hM hj).2.2.2.1 u hu
    obtain ⟨_, hroot, _, _⟩ := activeRoot_spec hCL hk hM hj hp_act
    have hp_curr : p ∈ ctxLcurr c := (List.mem_filter.mp hp_act).1
    have hact := (List.mem_filter.mp hp_act).2
    unfold isActive at hact
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hck] at hact
    have hpCL : p ∈ CL := (List.mem_filter.mp hp_curr).1
    have hlc_prev : [lcU p] ∈ ctxLprev c :=
      List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
    have hlc : evalM (lcU p) ρ ≠ 0 := by
      intro h0; exact hact.1.2 (by rw [lookupPrev_row0_const hM hlc_prev, h0, realSign_eq_zero_iff])
    obtain ⟨B, hB⟩ := evalU_sign_atTop (u := p) (by omega) hlc
    refine ⟨p, hp_curr, ⟨B + 1, ?_⟩, hαp ▸ hroot⟩
    intro h0
    have hs := hB (B + 1) (by linarith)
    rw [h0, (realSign_eq_zero_iff _).2 rfl] at hs
    exact hlc ((realSign_eq_zero_iff _).mp hs.symm)

lemma buildSignTable_spec {CL : List UPoly} (hCL : IsClosed CL) (ρ : ℕ → ℝ) :
    let consts := CL.filter (fun u => decide (u.length ≤ 1))
    let σ := consts.map (fun u => realSign (evalM (u.getD 0 []) ρ))
    ∃ roots : List ℝ, IsSignTable CL ρ roots (buildSignTable CL σ) := by
  intro consts σ
  have hstep : ∀ n : ℕ,
      ∃ roots : List ℝ,
        IsSignTable (CL.filter (fun u => decide (u.length ≤ n + 1))) ρ roots
          (n.rec (motive := fun _ => List (List ℕ)) [σ] (fun m acc => liftTable CL (m + 2) acc)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨[], ⟨List.Pairwise.nil, ?_, fun _ h => (by cases h), rfl, ?_, fun _ h => (by cases h), ?_⟩⟩
      · intro p hp hnz x hx
        have hle : p.length ≤ 1 := of_decide_eq_true (List.mem_filter.mp hp).2
        obtain ⟨y, hy⟩ := hnz
        rw [evalU_eq_const hle ρ y, ← evalU_eq_const hle ρ x, hx] at hy
        exact absurd rfl hy
      · intro row hrow
        change row ∈ [σ] at hrow
        simp only [List.mem_singleton] at hrow
        subst hrow
        simp only [σ, consts, List.length_map]
      · intro j hj x _ _ i hi
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        change ([σ].getD (2 * 0) []).getD i 0 = _
        simp only [Nat.mul_zero, List.getD_cons_zero]
        have hi' : i < consts.length := hi
        rw [List.getD_eq_getElem _ _ (by simp [σ, hi'])]
        simp only [σ, List.getElem_map]
        have hle : consts[i].length ≤ 1 :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi')).2
        rw [evalU_eq_const hle ρ x]
    | succ n ih =>
      obtain ⟨roots, hM⟩ := ih
      have hprev_eq : ctxLprev ((CL, n + 2),
          n.rec (motive := fun _ => List (List ℕ)) [σ] (fun m acc => liftTable CL (m + 2) acc)) =
          CL.filter (fun u => decide (u.length ≤ n + 1)) := by
        unfold ctxLprev
        apply List.filter_congr
        intro u _
        simp only [decide_eq_decide]
        omega
      rw [← hprev_eq] at hM
      obtain ⟨roots', hM'⟩ := liftTable_spec hCL (by omega) hM
      exact ⟨roots', hM'⟩
  obtain ⟨roots, hM⟩ := hstep (maxLen CL - 1)
  have hfilt_all : CL.filter (fun u => decide (u.length ≤ (maxLen CL - 1) + 1)) = CL := by
    rw [List.filter_eq_self]
    intro u hu
    have hle := le_maxLen hu
    exact decide_eq_true (by omega)
  rw [hfilt_all] at hM
  exact ⟨roots, hM⟩

/- Section 3: DNF Operations, Quantifier Elimination, and Correctness -/

abbrev Lit := MPoly × ℕ
abbrev Clause := List Lit
abbrev DNF := List Clause

def evalLit (l : Lit) (ρ : ℕ → ℝ) : Prop := realSign (evalM l.1 ρ) = l.2
def evalClause (c : Clause) (ρ : ℕ → ℝ) : Prop := ∀ l ∈ c, evalLit l ρ
def evalDNF (d : DNF) (ρ : ℕ → ℝ) : Prop := ∃ c ∈ d, evalClause c ρ

def botDNF : DNF := []
def topDNF : DNF := [ [] ]
def eq0DNF (p : MPoly) : DNF := [ [(p, 0)] ]
def le0DNF (p : MPoly) : DNF := [ [(p, 0)], [(p, 2)] ]
def orDNF (d₁ d₂ : DNF) : DNF := d₁ ++ d₂
def andDNF (d₁ d₂ : DNF) : DNF := d₁.flatMap fun c₁ => d₂.map fun c₂ => c₁ ++ c₂

def notLit (l : Lit) : DNF :=
  if l.2 = 0 then [ [(l.1, 1)], [(l.1, 2)] ]
  else if l.2 = 1 then [ [(l.1, 0)], [(l.1, 2)] ]
  else if l.2 = 2 then [ [(l.1, 0)], [(l.1, 1)] ]
  else [ [] ]

def notClause (c : Clause) : DNF :=
  c.foldl (fun acc l => orDNF acc (notLit l)) []

def notDNF (d : DNF) : DNF :=
  d.foldl (fun acc c => andDNF acc (notClause c)) [ [] ]

def impDNF (d₁ d₂ : DNF) : DNF := orDNF (notDNF d₁) d₂

def allSigns (n : ℕ) : List (List ℕ) :=
  n.rec (motive := fun _ => List (List ℕ)) [ [] ]
    (fun _ acc => acc.flatMap fun s => [0 :: s, 1 :: s, 2 :: s])

def evalDNFRow (v : ℕ) (CL : List UPoly) (row : List ℕ) (d : DNF) : Bool :=
  d.any fun c => c.all fun l =>
    row.getD (CL.findIdx (fun w => decide (w = toUPoly v l.1))) 0 == l.2

def elimExists (v : ℕ) (d : DNF) : DNF :=
  let polys := d.flatten.map (fun l => toUPoly v l.1)
  let CL := closeUPolys polys
  let consts := (CL.filter (fun u => decide (u.length ≤ 1))).map (fun u => u.getD 0 [])
  let good := (allSigns consts.length).filter (fun σ =>
    (buildSignTable CL σ).any (fun row => evalDNFRow v CL row d))
  good.map (fun σ => (List.range consts.length).map (fun i => (consts.getD i [], σ.getD i 0)))

def elimForall (v : ℕ) (d : DNF) : DNF := notDNF (elimExists v (notDNF d))

def evalClosedDNF (d : DNF) : Bool :=
  d.any fun c => c.all fun l => evalZeroSign l.1 == l.2

/- Semantics of DNF connectives and Quantifier Elimination -/

lemma evalDNF_bot (ρ : ℕ → ℝ) : evalDNF botDNF ρ ↔ False := by simp [evalDNF, botDNF]

lemma evalDNF_top (ρ : ℕ → ℝ) : evalDNF topDNF ρ ↔ True := by
  simp [evalDNF, topDNF, evalClause]

lemma evalDNF_eq0 (p : MPoly) (ρ : ℕ → ℝ) : evalDNF (eq0DNF p) ρ ↔ evalM p ρ = 0 := by
  simp [evalDNF, eq0DNF, evalClause, evalLit, realSign_eq_zero_iff]

lemma evalDNF_le0 (p : MPoly) (ρ : ℕ → ℝ) : evalDNF (le0DNF p) ρ ↔ evalM p ρ ≤ 0 := by
  simp only [evalDNF, le0DNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, evalClause, List.mem_singleton, forall_eq, evalLit, realSign_eq_zero_iff,
    realSign_eq_two_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; rcases eq_or_lt_of_le h with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr hlt

lemma evalDNF_or (d₁ d₂ : DNF) (ρ : ℕ → ℝ) :
    evalDNF (orDNF d₁ d₂) ρ ↔ evalDNF d₁ ρ ∨ evalDNF d₂ ρ := by
  simp only [evalDNF, orDNF, List.mem_append]
  constructor
  · rintro ⟨c, hc | hc, h⟩
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, Or.inl hc, h⟩
    · exact ⟨c, Or.inr hc, h⟩

lemma evalDNF_and (d₁ d₂ : DNF) (ρ : ℕ → ℝ) :
    evalDNF (andDNF d₁ d₂) ρ ↔ evalDNF d₁ ρ ∧ evalDNF d₂ ρ := by
  simp only [evalDNF, andDNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hc⟩
    exact ⟨⟨c₁, hc₁, fun l hl => hc l (List.mem_append_left _ hl)⟩,
           ⟨c₂, hc₂, fun l hl => hc l (List.mem_append_right _ hl)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with h | h
    · exact h₁ l h
    · exact h₂ l h

lemma evalDNF_notLit (l : Lit) (ρ : ℕ → ℝ) : evalDNF (notLit l) ρ ↔ ¬ evalLit l ρ := by
  unfold notLit evalLit
  have hlt := realSign_lt_three (evalM l.1 ρ)
  by_cases h0 : l.2 = 0
  · rw [if_pos h0, h0]
    simp only [evalDNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, evalClause, List.mem_singleton, forall_eq, evalLit]
    omega
  · rw [if_neg h0]
    by_cases h1 : l.2 = 1
    · rw [if_pos h1, h1]
      simp only [evalDNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, evalClause, List.mem_singleton, forall_eq, evalLit]
      omega
    · rw [if_neg h1]
      by_cases h2 : l.2 = 2
      · rw [if_pos h2, h2]
        simp only [evalDNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, evalClause, List.mem_singleton, forall_eq, evalLit]
        omega
      · rw [if_neg h2]
        simp only [evalDNF, List.mem_singleton, exists_eq_left, evalClause, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, true_iff]
        omega

lemma evalDNF_notClause (c : Clause) (ρ : ℕ → ℝ) : evalDNF (notClause c) ρ ↔ ¬ evalClause c ρ := by
  unfold notClause
  have key : ∀ (l : Clause) (init : DNF),
      evalDNF (l.foldl (fun acc x => orDNF acc (notLit x)) init) ρ ↔
        evalDNF init ρ ∨ ¬ evalClause l ρ := by
    intro l
    induction l with
    | nil => intro init; simp [evalClause]
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, ih, evalDNF_or, evalDNF_notLit]
      simp only [evalClause, List.mem_cons, forall_eq_or_imp, not_and_or, or_assoc]
  simpa [evalDNF] using key c []

lemma evalDNF_not (d : DNF) (ρ : ℕ → ℝ) : evalDNF (notDNF d) ρ ↔ ¬ evalDNF d ρ := by
  unfold notDNF
  have key : ∀ (l : DNF) (init : DNF),
      evalDNF (l.foldl (fun acc c => andDNF acc (notClause c)) init) ρ ↔
        evalDNF init ρ ∧ ¬ evalDNF l ρ := by
    intro l
    induction l with
    | nil => intro init; simp [evalDNF]
    | cons c cs ih =>
      intro init
      rw [List.foldl_cons, ih, evalDNF_and, evalDNF_notClause]
      simp only [evalDNF, List.mem_cons, exists_eq_or_imp, not_or, and_assoc]
  simpa [evalDNF, evalClause] using key d [ [] ]

lemma evalDNF_imp (d₁ d₂ : DNF) (ρ : ℕ → ℝ) :
    evalDNF (impDNF d₁ d₂) ρ ↔ (evalDNF d₁ ρ → evalDNF d₂ ρ) := by
  rw [impDNF, evalDNF_or, evalDNF_not, imp_iff_not_or]

lemma mem_allSigns_iff (n : ℕ) (σ : List ℕ) :
    σ ∈ allSigns n ↔ σ.length = n ∧ ∀ s ∈ σ, s < 3 := by
  induction n generalizing σ with
  | zero =>
    change σ ∈ [ [] ] ↔ _
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => (by cases h)⟩
    · rintro ⟨h0, _⟩; exact List.length_eq_zero_iff.mp h0
  | succ n ih =>
    change σ ∈ (allSigns n).flatMap (fun s => [0 :: s, 1 :: s, 2 :: s]) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨s, hs, hσ⟩
      obtain ⟨hslen, hsbnd⟩ := (ih s).mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl <;>
        refine ⟨by simp [hslen], fun a ha => ?_⟩ <;>
        rcases List.mem_cons.mp ha with rfl | ha' <;> first | omega | exact hsbnd a ha'
    · rintro ⟨hσlen, hσbnd⟩
      cases σ with
      | nil => simp at hσlen
      | cons a s =>
        have ha3 : a < 3 := hσbnd a (List.mem_cons_self ..)
        have hs : s ∈ allSigns n := (ih s).mpr ⟨by simpa using hσlen,
          fun b hb => hσbnd b (List.mem_cons_of_mem _ hb)⟩
        refine ⟨s, hs, ?_⟩
        have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp

lemma evalDNF_elimExists (v : ℕ) (d : DNF) (ρ : ℕ → ℝ) :
    evalDNF (elimExists v d) ρ ↔ ∃ x : ℝ, evalDNF d (Function.update ρ v x) := by
  set polys := d.flatten.map (fun l => toUPoly v l.1)
  set CL := closeUPolys polys
  set constsU := CL.filter (fun u => decide (u.length ≤ 1))
  set consts := constsU.map (fun u => u.getD 0 [])
  set σ_ρ := constsU.map (fun u => realSign (evalM (u.getD 0 []) ρ))
  obtain ⟨hsubCL, _, hCL_closed, _⟩ := closeUPolys_spec v polys
  have hσ_len : σ_ρ.length = consts.length := by simp [σ_ρ, consts]
  have hσ_mem : σ_ρ ∈ allSigns consts.length := by
    rw [mem_allSigns_iff]
    refine ⟨hσ_len, fun s hs => ?_⟩
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
    exact realSign_lt_three _
  -- Step 1: A clause built from σ holds at ρ iff σ = σ_ρ
  have hclause_iff : ∀ σ ∈ allSigns consts.length,
      evalClause ((List.range consts.length).map (fun i => (consts.getD i [], σ.getD i 0))) ρ ↔
      σ = σ_ρ := by
    intro σ hσ
    obtain ⟨hσl, _⟩ := (mem_allSigns_iff _ _).mp hσ
    constructor
    · intro hcl
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      have hi : i < consts.length := by omega
      have hlit := hcl (consts.getD i [], σ.getD i 0)
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      unfold evalLit at hlit
      have h1 : σ.getD i 0 = σ[i]'hi1 := List.getD_eq_getElem _ _ hi1
      have h2 : consts.getD i [] = (constsU[i]'(by simpa [consts] using hi)).getD 0 [] := by
        rw [List.getD_eq_getElem _ _ hi]; simp [consts]
      rw [h1, h2] at hlit
      simp only [σ_ρ, List.getElem_map]
      exact hlit.symm
    · rintro rfl l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      rw [List.mem_range] at hi
      unfold evalLit
      have h1 : σ_ρ.getD i 0 = realSign (evalM ((constsU[i]'(by simpa [consts] using hi)).getD 0 []) ρ) := by
        rw [List.getD_eq_getElem _ _ (by omega)]; simp [σ_ρ]
      have h2 : consts.getD i [] = (constsU[i]'(by simpa [consts] using hi)).getD 0 [] := by
        rw [List.getD_eq_getElem _ _ hi]; simp [consts]
      rw [h1, h2]
  -- Step 2: Simplify LHS to existence of a row in buildSignTable CL σ_ρ satisfying evalDNFRow
  have hlhs : evalDNF (elimExists v d) ρ ↔
      (buildSignTable CL σ_ρ).any (fun row => evalDNFRow v CL row d) = true := by
    unfold elimExists evalDNF
    change (∃ cl ∈ ((allSigns consts.length).filter (fun σ =>
        (buildSignTable CL σ).any (fun row => evalDNFRow v CL row d))).map
        (fun σ => (List.range consts.length).map (fun i => (consts.getD i [], σ.getD i 0))),
      evalClause cl ρ) ↔ _
    constructor
    · rintro ⟨cl, hcl_mem, hcl⟩
      obtain ⟨σ, hσ_filt, rfl⟩ := List.mem_map.mp hcl_mem
      obtain ⟨hσ_all, hσ_ok⟩ := List.mem_filter.mp hσ_filt
      have heq := (hclause_iff σ hσ_all).mp hcl
      rwa [heq] at hσ_ok
    · intro hok
      refine ⟨(List.range consts.length).map (fun i => (consts.getD i [], σ_ρ.getD i 0)),
        List.mem_map.mpr ⟨σ_ρ, List.mem_filter.mpr ⟨hσ_mem, hok⟩, rfl⟩,
        (hclause_iff σ_ρ hσ_mem).mpr rfl⟩
  rw [hlhs]
  -- Step 3: Use buildSignTable_spec to match rows with real points x : ℝ!
  obtain ⟨roots, hM⟩ := buildSignTable_spec hCL_closed ρ
  set M := buildSignTable CL σ_ρ
  have hrow_match : ∀ (row : List ℕ) (x : ℝ),
      (∀ (i : ℕ) (hi : i < CL.length), row.getD i 0 = realSign (evalU (CL[i]'hi) ρ x)) →
      (evalDNFRow v CL row d = true ↔ evalDNF d (Function.update ρ v x)) := by
    intro row x hrow
    unfold evalDNFRow evalDNF
    rw [List.any_eq_true]
    constructor
    · rintro ⟨c, hc, hall⟩
      rw [List.all_eq_true] at hall
      refine ⟨c, hc, fun l hl => ?_⟩
      have hu_in : toUPoly v l.1 ∈ CL :=
        hsubCL _ (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩)
      obtain ⟨hlt, heq⟩ := findIdx_eq_spec hu_in
      have hsat := beq_iff_eq.mp (hall l hl)
      rw [hrow _ hlt, heq, evalU_toUPoly] at hsat
      exact hsat
    · rintro ⟨c, hc, hcl⟩
      refine ⟨c, hc, ?_⟩
      rw [List.all_eq_true]
      intro l hl
      have hu_in : toUPoly v l.1 ∈ CL :=
        hsubCL _ (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩)
      obtain ⟨hlt, heq⟩ := findIdx_eq_spec hu_in
      rw [beq_iff_eq, hrow _ hlt, heq, evalU_toUPoly]
      exact hcl l hl
  rw [List.any_eq_true]
  constructor
  · rintro ⟨row, hrow_mem, hok⟩
    obtain ⟨rIdx, hrIdx, rfl⟩ := List.getElem_of_mem hrow_mem
    have hget : M[rIdx]'hrIdx = M.getD rIdx [] := (List.getD_eq_getElem _ _ hrIdx).symm
    rw [hget] at hok
    by_cases hev : rIdx % 2 = 0
    · set j := rIdx / 2
      have hrIdx_eq : rIdx = 2 * j := by omega
      have hj : j ≤ roots.length := by have := hM.rows_len; omega
      obtain ⟨x, hxL, hxR⟩ := exists_in_interval roots hM.roots_sorted j hj
      refine ⟨x, (hrow_match (M.getD rIdx []) x ?_).mp hok⟩
      rw [hrIdx_eq]
      exact hM.on_interval j hj x hxL hxR
    · set j := rIdx / 2
      have hrIdx_eq : rIdx = 2 * j + 1 := by omega
      have hj : j < roots.length := by have := hM.rows_len; omega
      refine ⟨roots[j]'hj, (hrow_match (M.getD rIdx []) (roots[j]'hj) ?_).mp hok⟩
      rw [hrIdx_eq]
      exact hM.at_root j hj
  · rintro ⟨x, hx⟩
    by_cases hmem : x ∈ roots
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      have hrIdx : 2 * j + 1 < M.length := by rw [hM.rows_len]; omega
      refine ⟨M[2 * j + 1]'hrIdx, List.getElem_mem hrIdx, ?_⟩
      rw [← List.getD_eq_getElem _ [] hrIdx]
      exact (hrow_match _ _ (hM.at_root j hj)).mpr hx
    · set j := (roots.filter (fun r => decide (r < x))).length
      have hj : j ≤ roots.length := List.length_filter_le _ _
      have hfilt_prefix : ∀ (rs : List ℝ), rs.Pairwise (· < ·) → x ∉ rs →
          let m := (rs.filter (fun r => decide (r < x))).length
          (∀ i (hi : i < rs.length), i < m → rs[i]'hi < x) ∧
          (∀ i (hi : i < rs.length), m ≤ i → x < rs[i]'hi) := by
        intro rs hrs hxnot
        induction rs with
        | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
        | cons r ts ih =>
          have hts := (List.pairwise_cons.mp hrs).2
          have hrall := (List.pairwise_cons.mp hrs).1
          have hxts : x ∉ ts := fun h => hxnot (List.mem_cons_of_mem _ h)
          have hxr : r ≠ x := fun h => hxnot (h ▸ List.mem_cons_self ..)
          obtain ⟨ihL, ihR⟩ := ih hts hxts
          rcases lt_or_gt_of_ne hxr with hlt | hgt
          · have hm_eq : ((r :: ts).filter (fun w => decide (w < x))).length =
                (ts.filter (fun w => decide (w < x))).length + 1 := by simp [hlt]
            constructor
            · intro i hi him; rw [hm_eq] at him
              cases i with
              | zero => exact hlt
              | succ i' => exact ihL i' (by simpa using hi) (by omega)
            · intro i hi him; rw [hm_eq] at him
              cases i with
              | zero => omega
              | succ i' => exact ihR i' (by simpa using hi) (by omega)
          · have hm_eq : ((r :: ts).filter (fun w => decide (w < x))).length = 0 := by
              have hnone : ts.filter (fun w => decide (w < x)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro w hw; simp [not_lt.mpr (le_of_lt (lt_trans hgt (hrall w hw)))]
              simp [not_lt.mpr (le_of_lt hgt), hnone]
            constructor
            · intro i _ him; rw [hm_eq] at him; omega
            · intro i hi _
              cases i with
              | zero => exact hgt
              | succ i' => exact lt_trans hgt (hrall _ (List.getElem_mem (by simpa using hi)))
      obtain ⟨hL, hR⟩ := hfilt_prefix roots hM.roots_sorted hmem
      have hrIdx : 2 * j < M.length := by rw [hM.rows_len]; omega
      refine ⟨M[2 * j]'hrIdx, List.getElem_mem hrIdx, ?_⟩
      rw [← List.getD_eq_getElem _ [] hrIdx]
      exact (hrow_match _ _ (hM.on_interval j hj x
        (fun h => hL (j - 1) (by omega) (by omega)) (fun h => hR j h le_rfl))).mpr hx

lemma evalDNF_elimForall (v : ℕ) (d : DNF) (ρ : ℕ → ℝ) :
    evalDNF (elimForall v d) ρ ↔ ∀ x : ℝ, evalDNF d (Function.update ρ v x) := by
  unfold elimForall
  rw [evalDNF_not, evalDNF_elimExists]
  simp only [evalDNF_not, not_exists, not_not]


end TarskiProof


open Set MeasureTheory
open scoped ENNReal BigOperators

namespace Mo244098

noncomputable def rootInterval (S : Set ℝ) (p : ℝ × ℝ) : Set ℝ := by
  classical
  exact if Ioo p.1 p.2 ⊆ S then Ioo p.1 p.2 else ∅

theorem covered_by_root_intervals (A : Finset ℝ) {S : Set ℝ}
    (hs : S ⊆ Icc (-2 : ℝ) 2) (hl : (-2 : ℝ) ∈ A) (hr : (2 : ℝ) ∈ A)
    (hconstant : ∀ a b : ℝ, (∀ x ∈ Ioo a b, x ∉ A) →
      ∀ x ∈ Ioo a b, x ∈ S → Ioo a b ⊆ S) :
    S ⊆ (A : Set ℝ) ∪ ⋃ p ∈ A ×ˢ A, rootInterval S p := by
  classical
  intro x hx
  by_cases h : x ∈ A
  · exact Or.inl h
  · right
    have hxl : -2 < x := lt_of_le_of_ne (hs hx).1 (fun h' => h (h' ▸ hl))
    have hxr : x < 2 := lt_of_le_of_ne (hs hx).2 (fun h' => h (h'.symm ▸ hr))
    let L := A.filter (fun a => a < x)
    let U := A.filter (fun b => x < b)
    have hL : L.Nonempty := ⟨-2, Finset.mem_filter.mpr ⟨hl,hxl⟩⟩
    have hU : U.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨hr,hxr⟩⟩
    let a := L.max' hL
    let b := U.min' hU
    have ha := Finset.mem_filter.mp (Finset.max'_mem L hL)
    have hb := Finset.mem_filter.mp (Finset.min'_mem U hU)
    have hnoroots : ∀ z ∈ Ioo a b, z ∉ A := by
      intro z hz hzA
      rcases lt_trichotomy z x with hzlt | rfl | hzgt
      · exact (not_lt_of_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨hzA,hzlt⟩))) hz.1
      · exact h hzA
      · exact (not_lt_of_ge (Finset.min'_le U z (Finset.mem_filter.mpr ⟨hzA,hzgt⟩))) hz.2
    have hi : Ioo a b ⊆ S := hconstant a b hnoroots x ⟨ha.2,hb.2⟩ hx
    exact mem_iUnion₂.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha.1,hb.1⟩,
      by simpa only [rootInterval, if_pos hi] using (show x ∈ Ioo a b from ⟨ha.2,hb.2⟩)⟩

theorem volume_le_root_count_sq_mul (A : Finset ℝ) {S : Set ℝ}
    (hs : S ⊆ Icc (-2 : ℝ) 2) (hl : (-2 : ℝ) ∈ A) (hr : (2 : ℝ) ∈ A)
    (hconstant : ∀ a b : ℝ, (∀ x ∈ Ioo a b, x ∉ A) →
      ∀ x ∈ Ioo a b, x ∈ S → Ioo a b ⊆ S)
    {y : ℝ} (hnarrow : ∀ a b : ℝ, Ioo a b ⊆ S → b-a ≤ y) :
    volume S ≤ ENNReal.ofReal (((A.card : ℝ) ^ 2) * y) := by
  classical
  let D := rootInterval S
  calc
    volume S ≤ volume ((A : Set ℝ) ∪ ⋃ p ∈ A ×ˢ A, D p) :=
      measure_mono (covered_by_root_intervals A hs hl hr hconstant)
    _ ≤ volume (A : Set ℝ) + volume (⋃ p ∈ A ×ˢ A, D p) := measure_union_le _ _
    _ = volume (⋃ p ∈ A ×ˢ A, D p) := by rw [A.finite_toSet.measure_zero volume, zero_add]
    _ ≤ ∑ p ∈ A ×ˢ A, volume (D p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ A ×ˢ A, ENNReal.ofReal y := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      by_cases h : Ioo p.1 p.2 ⊆ S
      · simp only [D, rootInterval, if_pos h, Real.volume_Ioo]
        exact ENNReal.ofReal_le_ofReal (hnarrow _ _ h)
      · simp [D, rootInterval, h]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, ← pow_two,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast, Nat.cast_pow]

theorem signs_const_on_rootfree_interval {p : Polynomial ℝ} {a b : ℝ}
    (hroot : ∀ x ∈ Ioo a b, p.eval x ≠ 0) {x z : ℝ}
    (hx : x ∈ Ioo a b) (hz : z ∈ Ioo a b) :
    (0 < p.eval x ↔ 0 < p.eval z) ∧ (p.eval x < 0 ↔ p.eval z < 0) := by
  have hno (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
      (hn : p.eval u < 0) (hp : 0 < p.eval v) : False := by
    by_cases h : u ≤ v
    · obtain ⟨t, ht, ht0⟩ := (intermediate_value_Ioo h p.continuous.continuousOn)
        (show 0 ∈ Ioo (p.eval u) (p.eval v) from ⟨hn,hp⟩)
      exact hroot t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩ ht0
    · obtain ⟨t, ht, ht0⟩ :=
        (intermediate_value_Ioo (le_of_not_ge h) p.continuous.neg.continuousOn)
          (show 0 ∈ Ioo (-p.eval v) (-p.eval u) from ⟨neg_neg_of_pos hp, neg_pos.mpr hn⟩)
      exact hroot t ⟨hv.1.trans ht.1, ht.2.trans hu.2⟩ (by simpa using ht0)
  exact ⟨⟨fun hp => lt_of_not_ge fun hn =>
      hno z x hz hx (lt_of_le_of_ne hn (hroot z hz)) hp,
    fun hp => lt_of_not_ge fun hn =>
      hno x z hx hz (lt_of_le_of_ne hn (hroot x hx)) hp⟩,
    ⟨fun hn => lt_of_not_ge fun hp =>
      hno x z hx hz hn (lt_of_le_of_ne hp (hroot z hz).symm),
     fun hn => lt_of_not_ge fun hp =>
      hno z x hz hx hn (lt_of_le_of_ne hp (hroot x hx).symm)⟩⟩

theorem interval_of_large_polynomial_sign_set {ι : Type*}
    (p : ι → Polynomial ℝ) (P : Polynomial ℝ) (hP : P ≠ 0)
    (hl : P.eval (-2) = 0) (hr : P.eval 2 = 0)
    (hsub : ∀ i x, p i ≠ 0 → (p i).eval x = 0 → P.eval x = 0)
    {S : Set ℝ} (hs : S ⊆ Icc (-2 : ℝ) 2)
    (hsign : ∀ x z : ℝ, (∀ i, (0 < (p i).eval x ↔ 0 < (p i).eval z) ∧
      ((p i).eval x < 0 ↔ (p i).eval z < 0)) → x ∈ S → z ∈ S)
    {y : ℝ} (hy : 0 ≤ y)
    (hwide : ENNReal.ofReal (((P.natDegree : ℝ) ^ 2) * y) < volume S) :
    ∃ a b : ℝ, y < b-a ∧ Ioo a b ⊆ S := by
  classical
  let A := P.roots.toFinset
  have hroot (x : ℝ) : x ∈ A ↔ P.eval x = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  have hcard : A.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  by_contra hn
  have hlen (a b : ℝ) (hab : Ioo a b ⊆ S) : b-a ≤ y :=
    le_of_not_gt (fun h => hn ⟨a,b,h,hab⟩)
  apply (not_lt_of_ge ?_) hwide
  apply le_trans (volume_le_root_count_sq_mul A hs ((hroot _).mpr hl) ((hroot _).mpr hr) ?_ hlen)
  · apply ENNReal.ofReal_le_ofReal
    have hc : (A.card : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) hy
  · intro a b hab x hx hxS z hz
    apply hsign x z _ hxS
    intro i
    by_cases hp : p i = 0
    · simp [hp]
    · exact signs_const_on_rootfree_interval
        (fun t ht h => hab t ht ((hroot _).mpr (hsub i t hp h))) hx hz

end Mo244098
-- Encode polynomial families as first-order real formulas.
namespace Mo244098

open TarskiProof
open scoped BigOperators

inductive PolynomialFormula
  | atom : MPoly → ℕ → PolynomialFormula
  | falsum : PolynomialFormula
  | and : PolynomialFormula → PolynomialFormula → PolynomialFormula
  | not : PolynomialFormula → PolynomialFormula
  | existsVar : ℕ → PolynomialFormula → PolynomialFormula

def PolynomialFormula.holds : PolynomialFormula → (ℕ → ℝ) → Prop
  | .atom p s, ρ => realSign (evalM p ρ) = s
  | .falsum, _ => False
  | .and f g, ρ => f.holds ρ ∧ g.holds ρ
  | .not f, ρ => ¬ f.holds ρ
  | .existsVar i f, ρ => ∃ x, f.holds (Function.update ρ i x)

def PolynomialFormula.compile : PolynomialFormula → DNF
  | .atom p s => [[(p,s)]]
  | .falsum => botDNF
  | .and f g => andDNF f.compile g.compile
  | .not f => notDNF f.compile
  | .existsVar i f => elimExists i f.compile

theorem PolynomialFormula.compile_correct (f : PolynomialFormula) (ρ : ℕ → ℝ) :
    evalDNF f.compile ρ ↔ f.holds ρ := by
  induction f generalizing ρ with
  | atom p s => simp [PolynomialFormula.compile, PolynomialFormula.holds, evalDNF, evalClause, evalLit]
  | falsum => exact evalDNF_bot ρ
  | and f g hf hg =>
    rw [PolynomialFormula.compile, evalDNF_and, hf, hg]
    rfl
  | not f hf =>
    rw [PolynomialFormula.compile, evalDNF_not, hf]
    rfl
  | existsVar i f hf =>
    rw [PolynomialFormula.compile, evalDNF_elimExists]
    exact exists_congr fun x => hf (Function.update ρ i x)

def extendAssignment {n : ℕ} (ρ : ℕ → ℝ) (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i,h⟩ else ρ i

noncomputable def specializedPolynomial (n : ℕ) (ρ : ℕ → ℝ) (p : MPoly) :
    MvPolynomial (Fin n) ℝ :=
  (p.map fun t => MvPolynomial.C (evalZ t.2) *
    ∏ i ∈ Finset.range t.1.length,
      (if h : i < n then MvPolynomial.X ⟨i,h⟩ else MvPolynomial.C (ρ i)) ^ t.1.getD i 0).sum

theorem eval_specializedPolynomial {n : ℕ} (ρ : ℕ → ℝ) (p : MPoly) (x : Fin n → ℝ) :
    MvPolynomial.eval x (specializedPolynomial n ρ p) =
      evalM p (extendAssignment ρ x) := by
  simp only [specializedPolynomial, evalM, map_list_sum, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  unfold evalMon
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  by_cases hi : i < n <;> simp [hi, extendAssignment]

theorem evalDNF_congr_signs (d : DNF) (ρ σ : ℕ → ℝ)
    (hs : ∀ l ∈ d.flatten, realSign (evalM l.1 ρ) = realSign (evalM l.1 σ)) :
    evalDNF d ρ ↔ evalDNF d σ := by
  constructor
  · rintro ⟨c,hc,ha⟩
    exact ⟨c,hc, fun l hl => (hs l (List.mem_flatten.mpr ⟨c,hc,hl⟩)).symm.trans (ha l hl)⟩
  · rintro ⟨c,hc,ha⟩
    exact ⟨c,hc, fun l hl => (hs l (List.mem_flatten.mpr ⟨c,hc,hl⟩)).trans (ha l hl)⟩

theorem formula_has_finite_sign_presentation (n : ℕ) (f : PolynomialFormula) (ρ : ℕ → ℝ) :
    ∃ S : Finset (MvPolynomial (Fin n) ℝ), ∀ x y : Fin n → ℝ,
      (∀ p ∈ S, realSign (MvPolynomial.eval x p) = realSign (MvPolynomial.eval y p)) →
      (f.holds (extendAssignment ρ x) ↔ f.holds (extendAssignment ρ y)) := by
  classical
  refine ⟨(f.compile.flatten.map (fun l => specializedPolynomial n ρ l.1)).toFinset, ?_⟩
  intro x y h
  rw [← PolynomialFormula.compile_correct, ← PolynomialFormula.compile_correct]
  refine evalDNF_congr_signs _ _ _ (fun l hl => ?_)
  simpa only [eval_specializedPolynomial] using
    h (specializedPolynomial n ρ l.1) (List.mem_toFinset.mpr (List.mem_map_of_mem hl))

def PolynomialFormula.lt (p q : MPoly) : PolynomialFormula := .atom (subM q p) 1

def PolynomialFormula.impl (f g : PolynomialFormula) : PolynomialFormula :=
  .not (.and f (.not g))

def PolynomialFormula.all (i : ℕ) (f : PolynomialFormula) : PolynomialFormula :=
  .not (.existsVar i (.not f))

@[simp] theorem PolynomialFormula.holds_lt (p q : MPoly) (ρ : ℕ → ℝ) :
    (PolynomialFormula.lt p q).holds ρ ↔ evalM p ρ < evalM q ρ := by
  simp [PolynomialFormula.lt, PolynomialFormula.holds, realSign_eq_one_iff, sub_pos]

@[simp] theorem PolynomialFormula.holds_impl (f g : PolynomialFormula) (ρ : ℕ → ℝ) :
    (f.impl g).holds ρ ↔ (f.holds ρ → g.holds ρ) := by
  classical
  change (¬ (f.holds ρ ∧ ¬ g.holds ρ)) ↔ (f.holds ρ → g.holds ρ)
  tauto

@[simp] theorem PolynomialFormula.holds_all (i : ℕ) (f : PolynomialFormula) (ρ : ℕ → ℝ) :
    (f.all i).holds ρ ↔ ∀ r : ℝ, f.holds (Function.update ρ i r) := by
  classical
  simp [PolynomialFormula.all, PolynomialFormula.holds, not_exists]

def widthFormula (coord lo hi width : ℕ) (f : PolynomialFormula) : PolynomialFormula :=
  .and (.lt zeroM (varM width)) (.existsVar lo (.existsVar hi
    (.and (.lt (varM width) (subM (varM hi) (varM lo)))
      (.all coord (.impl (.and (.lt (varM lo) (varM coord)) (.lt (varM coord) (varM hi))) f)))))

theorem widthFormula_correct {coord lo hi width : ℕ} (f : PolynomialFormula) (ρ : ℕ → ℝ)
    (hlohi : lo ≠ hi) (hloc : lo ≠ coord) (hhic : hi ≠ coord)
    (hwlo : width ≠ lo) (hwhi : width ≠ hi) :
    (widthFormula coord lo hi width f).holds ρ ↔
      0 < ρ width ∧ ∃ a b : ℝ, ρ width < b-a ∧
        ∀ x ∈ Set.Ioo a b, f.holds
          (Function.update (Function.update (Function.update ρ lo a) hi b) coord x) := by
  simp [widthFormula, PolynomialFormula.holds, PolynomialFormula.holds_all,
    PolynomialFormula.holds_impl, PolynomialFormula.holds_lt, Set.mem_Ioo,
    Function.update_of_ne, hlohi, hloc, hhic, hwlo, hwhi]

noncomputable def realPolynomialOfU (u : UPoly) (ρ : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range u.length, Polynomial.monomial i (evalM (u.getD i []) ρ)

theorem eval_realPolynomialOfU (u : UPoly) (ρ : ℕ → ℝ) (x : ℝ) :
    (realPolynomialOfU u ρ).eval x = evalU u ρ x := by
  simp only [realPolynomialOfU, evalU, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem degree_realPolynomialOfU (u : UPoly) (ρ : ℕ → ℝ) :
    (realPolynomialOfU u ρ).natDegree ≤ u.length := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range.mp hi).le

theorem formula_same_univariate_signs (f : PolynomialFormula) (v : ℕ) (ρ : ℕ → ℝ) (x y : ℝ)
    (hsign : ∀ l ∈ f.compile.flatten,
      realSign ((realPolynomialOfU (toUPoly v l.1) ρ).eval x) =
        realSign ((realPolynomialOfU (toUPoly v l.1) ρ).eval y)) :
    f.holds (Function.update ρ v x) ↔ f.holds (Function.update ρ v y) := by
  rw [← PolynomialFormula.compile_correct, ← PolynomialFormula.compile_correct]
  apply evalDNF_congr_signs
  intro l hl
  simpa only [eval_realPolynomialOfU, evalU_toUPoly] using hsign l hl

def powCode (p : MPoly) : ℕ → MPoly
  | 0 => oneM
  | n+1 => mulM (powCode p n) p

def prodCodes : List MPoly → MPoly
  | [] => oneM
  | p :: ps => mulM p (prodCodes ps)

def sumCodes : List MPoly → MPoly
  | [] => zeroM
  | p :: ps => addM p (sumCodes ps)

@[simp] theorem eval_powCode (p : MPoly) (n : ℕ) (ρ : ℕ → ℝ) :
    evalM (powCode p n) ρ = (evalM p ρ) ^ n := by
  induction n <;> simp [powCode, pow_succ, *]

@[simp] theorem eval_prodCodes (ps : List MPoly) (ρ : ℕ → ℝ) :
    evalM (prodCodes ps) ρ = (ps.map (fun p => evalM p ρ)).prod := by
  induction ps <;> simp [prodCodes, *]

@[simp] theorem eval_sumCodes (ps : List MPoly) (ρ : ℕ → ℝ) :
    evalM (sumCodes ps) ρ = (ps.map (fun p => evalM p ρ)).sum := by
  induction ps <;> simp [sumCodes, *]

noncomputable def codeRealPolynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (coeffSlot : (Fin n →₀ ℕ) → ℕ) (x : Fin n → MPoly) :
    MPoly :=
  sumCodes (p.support.toList.map (fun d =>
    mulM (varM (coeffSlot d)) (prodCodes (List.ofFn (fun i => powCode (x i) (d i))))))

theorem eval_codeRealPolynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (coeffSlot : (Fin n →₀ ℕ) → ℕ) (x : Fin n → MPoly)
    (ρ : ℕ → ℝ) (hρ : ∀ d ∈ p.support, ρ (coeffSlot d) = p.coeff d) :
    evalM (codeRealPolynomial p coeffSlot x) ρ = MvPolynomial.eval (fun i => evalM (x i) ρ) p := by
  classical
  simp only [codeRealPolynomial, eval_sumCodes, List.map_map, Function.comp_def, evalM_mul,
    evalM_var, eval_prodCodes, List.map_ofFn, eval_powCode, List.prod_ofFn, Finset.sum_map_toList]
  change _ = MvPolynomial.eval₂ (RingHom.id ℝ) (fun i => evalM (x i) ρ) p
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hρ d hd]
  simp only [RingHom.id_apply]
  change (_ * ∏ i : Fin n, evalM (x i) ρ ^ d i) =
    (_ * d.prod (fun i m => evalM (x i) ρ ^ m))
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

def squaredRadiusCode {n : ℕ} (coordSlot : Fin n → ℕ) : MPoly :=
  sumCodes (List.ofFn fun i => powCode (varM (coordSlot i)) 2)

@[simp] theorem eval_squaredRadiusCode {n : ℕ} (coordSlot : Fin n → ℕ) (ρ : ℕ → ℝ) :
    evalM (squaredRadiusCode coordSlot) ρ = ∑ i, ρ (coordSlot i) ^ 2 := by
  simp [squaredRadiusCode, List.map_ofFn, List.sum_ofFn]

noncomputable def codeNormalizedShell {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (rSlot tSlot : ℕ) (coordSlot : Fin n → ℕ) (coeffSlot : (Fin n →₀ ℕ) → ℕ) :
    PolynomialFormula :=
  let a := squaredRadiusCode coordSlot
  let four := scaleNatM 4 oneM
  let value := codeRealPolynomial p coeffSlot (fun i => mulM (varM rSlot) (varM (coordSlot i)))
  .and (.not (.lt a oneM)) (.and (.lt a four) (.not (.lt value (negM (varM tSlot)))))

theorem codeNormalizedShell_correct {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (rSlot tSlot : ℕ) (coordSlot : Fin n → ℕ) (coeffSlot : (Fin n →₀ ℕ) → ℕ)
    (ρ : ℕ → ℝ) (hρ : ∀ d ∈ p.support, ρ (coeffSlot d) = p.coeff d) :
    (codeNormalizedShell p rSlot tSlot coordSlot coeffSlot).holds ρ ↔
      1 ≤ (∑ i, ρ (coordSlot i) ^ 2) ∧ (∑ i, ρ (coordSlot i) ^ 2) < 4 ∧
      -ρ tSlot ≤ MvPolynomial.eval (fun i => ρ rSlot * ρ (coordSlot i)) p := by
  simp [codeNormalizedShell, PolynomialFormula.holds, PolynomialFormula.holds_lt,
    eval_codeRealPolynomial _ _ _ _ hρ, not_lt]

open Set MeasureTheory
open scoped ENNReal

theorem continuous_evalM_of_coordinates {X : Type*} [TopologicalSpace X]
    (p : MPoly) (ρ : X → ℕ → ℝ) (hc : ∀ i, Continuous (fun x => ρ x i)) :
    Continuous (fun x => evalM p (ρ x)) := by
  have hmon (e : List ℕ) : Continuous (fun x => evalMon e (ρ x)) :=
    continuous_finsetProd _ (fun i _ => (hc i).pow _)
  induction p with
  | nil => simpa only [evalM_nil] using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | cons t ts ih =>
    exact (continuous_const.mul (hmon t.1)).add ih

theorem measurableSet_evalLit_of_coordinates {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (l : Lit) (ρ : X → ℕ → ℝ)
    (hc : ∀ i, Continuous (fun x => ρ x i)) :
    MeasurableSet {x | evalLit l (ρ x)} := by
  obtain ⟨p,s⟩ := l
  have h := (continuous_evalM_of_coordinates p ρ hc).measurable
  rcases Nat.lt_or_ge s 3 with hs | hs
  · interval_cases s
    · simpa only [evalLit, realSign_eq_zero_iff] using measurableSet_eq_fun h measurable_const
    · simpa only [evalLit, realSign_eq_one_iff] using measurableSet_lt measurable_const h
    · simpa only [evalLit, realSign_eq_two_iff] using measurableSet_lt h measurable_const
  · have he : {x | evalLit (p,s) (ρ x)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have heq : realSign (evalM p (ρ x)) = s := hx
      have hlt := realSign_lt_three (evalM p (ρ x))
      omega
    rw [he]
    exact MeasurableSet.empty

theorem measurableSet_evalClause_of_coordinates {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (c : Clause) (ρ : X → ℕ → ℝ)
    (hc : ∀ i, Continuous (fun x => ρ x i)) :
    MeasurableSet {x | evalClause c (ρ x)} := by
  induction c with
  | nil => simpa [evalClause] using (MeasurableSet.univ : MeasurableSet (univ : Set X))
  | cons l c ih =>
    have he : {x | evalClause (l::c) (ρ x)} =
        {x | evalLit l (ρ x)} ∩ {x | evalClause c (ρ x)} := by
      ext x
      simp [evalClause]
    rw [he]
    exact (measurableSet_evalLit_of_coordinates l ρ hc).inter ih

theorem measurableSet_holds_of_coordinates {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : PolynomialFormula) (ρ : X → ℕ → ℝ)
    (hc : ∀ i, Continuous (fun x => ρ x i)) :
    MeasurableSet {x | f.holds (ρ x)} := by
  have he : {x | f.holds (ρ x)} = {x | evalDNF f.compile (ρ x)} := by
    ext x
    exact (f.compile_correct _).symm
  rw [he]
  generalize hd : f.compile = d
  clear he hd f
  induction d with
  | nil => simpa [evalDNF] using (MeasurableSet.empty : MeasurableSet (∅ : Set X))
  | cons c d ih =>
    have he' : {x | evalDNF (c::d) (ρ x)} =
        {x | evalClause c (ρ x)} ∪ {x | evalDNF d (ρ x)} := by
      ext x
      simp [evalDNF]
    rw [he']
    exact (measurableSet_evalClause_of_coordinates c ρ hc).union ih

theorem realSign_eq_of_order_tests {x z : ℝ} (h : (0 < x ↔ 0 < z) ∧ (x < 0 ↔ z < 0)) :
    realSign x = realSign z := by
  rcases lt_trichotomy x 0 with hn | hz | hp
  · rw [(realSign_eq_two_iff _).mpr hn, (realSign_eq_two_iff _).mpr (h.2.mp hn)]
  · have h0 : z = 0 := by
      apply le_antisymm
      · by_contra! hh
        have := h.1.mpr hh
        linarith
      · by_contra! hh
        have := h.2.mpr hh
        linarith
    rw [hz,h0]
  · rw [(realSign_eq_one_iff _).mpr hp, (realSign_eq_one_iff _).mpr (h.1.mp hp)]

theorem uniform_interval_of_formula_volume (f : PolynomialFormula) (v : ℕ) :
    ∃ N : ℝ, 0 < N ∧ ∀ (ρ : ℕ → ℝ) (y : ℝ),
      let S : Set ℝ := {t | f.holds (Function.update ρ v t)}
      S ⊆ Icc (-2 : ℝ) 2 → 0 ≤ y → ENNReal.ofReal (N*y) < volume S →
        ∃ a b : ℝ, y < b-a ∧ Ioo a b ⊆ S := by
  classical
  let D := f.compile.flatten.toFinset
  let u (l : Lit) := toUPoly v l.1
  let n := 2 + ∑ l ∈ D, (u l).length
  refine ⟨(n : ℝ)^2, by positivity, fun ρ y => ?_⟩
  dsimp only
  intro hs hy hvol
  let S : Set ℝ := {t | f.holds (Function.update ρ v t)}
  let p (l : Lit) := realPolynomialOfU (u l) ρ
  let D₀ := D.filter (fun l => p l ≠ 0)
  let L : Polynomial ℝ := Polynomial.X + Polynomial.C 2
  let U : Polynomial ℝ := Polynomial.X - Polynomial.C 2
  let P : Polynomial ℝ := L * U * ∏ l ∈ D₀, p l
  have hP0 : P ≠ 0 := by
    have hL : L ≠ 0 := (Polynomial.monic_X_add_C (2 : ℝ)).ne_zero
    have hU : U ≠ 0 := (Polynomial.monic_X_sub_C (2 : ℝ)).ne_zero
    have hprod : (∏ l ∈ D₀, p l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun l hl => (Finset.mem_filter.mp hl).2)
    exact mul_ne_zero (mul_ne_zero hL hU) hprod
  have hPneg : P.eval (-2) = 0 := by simp [P,L,U]
  have hPpos : P.eval 2 = 0 := by simp [P,L,U]
  have hpdeg : P.natDegree ≤ n := by
    calc
      _ ≤ (L * U).natDegree + (∏ l ∈ D₀, p l).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (L.natDegree + U.natDegree) + ∑ l ∈ D₀, (p l).natDegree :=
        add_le_add Polynomial.natDegree_mul_le (Polynomial.natDegree_prod_le _ _)
      _ ≤ n := by
        have hsum : (∑ l ∈ D₀, (p l).natDegree) ≤ ∑ l ∈ D, (u l).length :=
          (Finset.sum_le_sum (fun l _ => degree_realPolynomialOfU _ _)).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        simpa [n,L,U] using add_le_add_left hsum 2
  have hsub (l : D) (t : ℝ) (hl : p l ≠ 0) (hroot : (p l).eval t = 0) :
      P.eval t = 0 := by
    have hmem : (l : Lit) ∈ D₀ := Finset.mem_filter.mpr ⟨l.property,hl⟩
    have hprod : (∏ j ∈ D₀, (p j).eval t) = 0 :=
      Finset.prod_eq_zero hmem hroot
    simp only [P, Polynomial.eval_mul, Polynomial.eval_prod, hprod, mul_zero]
  have hsign (x z : ℝ)
      (h : ∀ l : D, (0 < (p l).eval x ↔ 0 < (p l).eval z) ∧
        ((p l).eval x < 0 ↔ (p l).eval z < 0)) (hx : x ∈ S) : z ∈ S := by
    apply (formula_same_univariate_signs f v ρ x z _).mp hx
    intro l hl
    exact realSign_eq_of_order_tests (h ⟨l,List.mem_toFinset.mpr hl⟩)
  apply interval_of_large_polynomial_sign_set (fun l : D => p l) P hP0 hPneg hPpos hsub hs hsign hy
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hvol
  have hd : (P.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpdeg
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd _) hy

end Mo244098

open Set MeasureTheory Filter
open scoped ENNReal BigOperators

namespace Mo244098

abbrev Coordinates (n : ℕ) := Fin n → ℝ

noncomputable def putFirst {n : ℕ} (t : ℝ) (x : Coordinates n) : Coordinates (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm (t, x)

def fiber {n : ℕ} (S : Set (Coordinates (n+1))) (x : Coordinates n) : Set ℝ :=
  {t | putFirst t x ∈ S}

def wide {n : ℕ} (S : Set (Coordinates (n+1))) (y : ℝ) : Set (Coordinates n) :=
  {x | ∃ a b : ℝ, y < b-a ∧ Ioo a b ⊆ fiber S x}

def feasible : (n : ℕ) → Set (Coordinates n) → (Fin n → ℝ) → Prop
  | 0, S, _ => S.Nonempty
  | n+1, S, t => 0 < t 0 ∧ feasible n (wide S (t 0)) (fun i => t i.succ)

def allMeasurable : (n : ℕ) → Set (Coordinates n) → Prop
  | 0, S => MeasurableSet S
  | n+1, S => MeasurableSet S ∧ ∀ y > 0, allMeasurable n (wide S y)

theorem volume_fiber_lintegral {n : ℕ} {S : Set (Coordinates (n+1))}
    (hS : MeasurableSet S) : volume S = ∫⁻ x, volume (fiber S x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have hm : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Coordinates n)))
      volume := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => volume) 0).symm
  rw [← hm.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (hS.preimage hm.measurable)]
  rfl

theorem measurable_fiber_measure {n : ℕ} {S : Set (Coordinates (n+1))}
    (hS : MeasurableSet S) : Measurable (fun x => volume (fiber S x)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  exact measurable_measure_prodMk_right (hS.preimage e.measurable)

theorem wide_fiber_lower {n : ℕ} {S : Set (Coordinates (n+1))} {y : ℝ} {x : Coordinates n}
    (hx : x ∈ wide S y) : ENNReal.ofReal y ≤ volume (fiber S x) := by
  obtain ⟨a, b, hy, hab⟩ := hx
  calc
    ENNReal.ofReal y ≤ ENNReal.ofReal (b-a) := ENNReal.ofReal_le_ofReal hy.le
    _ = volume (Ioo a b) := Real.volume_Ioo.symm
    _ ≤ volume (fiber S x) := measure_mono hab

theorem wide_volume_lower {n : ℕ} {S : Set (Coordinates (n+1))}
    (hS : MeasurableSet S) {y : ℝ} (hwide : MeasurableSet (wide S y)) :
    ENNReal.ofReal y * volume (wide S y) ≤ volume S := by
  rw [volume_fiber_lintegral hS]
  calc
    _ = ∫⁻ x in wide S y, ENNReal.ofReal y := by
      simp only [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := by
      rw [← lintegral_indicator hwide]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ wide S y
      · rw [indicator_of_mem hx]
        exact wide_fiber_lower hx
      · simp [indicator_of_notMem hx]

theorem feasible_lower (n : ℕ) {S : Set (Coordinates n)} (hm : allMeasurable n S)
    {t : Fin n → ℝ} (ht : feasible n S t) :
    ENNReal.ofReal (∏ i, t i) ≤ volume S := by
  induction n with
  | zero =>
    have hS : S = univ := by
      obtain ⟨x, hx⟩ := ht
      exact eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    rw [hS, Fin.prod_univ_zero, ENNReal.ofReal_one, volume_pi, Measure.pi_univ]
    simp
  | succ n ih =>
    obtain ⟨ht0, ht'⟩ := ht
    obtain ⟨hS, hwide⟩ := hm
    rw [Fin.prod_univ_succ, ENNReal.ofReal_mul ht0.le]
    have hw := hwide (t 0) ht0
    have hw' : MeasurableSet (wide S (t 0)) := by
      cases n with
      | zero => exact hw
      | succ n => exact hw.1
    exact (mul_le_mul_right (ih hw ht') _).trans (wide_volume_lower hS hw')

def fiberControls (M : ℕ → ℝ) : (n : ℕ) → Set (Coordinates n) → Prop
  | 0, S => MeasurableSet S
  | n+1, S =>
    MeasurableSet S ∧
    (∀ x, volume (fiber S x) ≤ 4) ∧
    (∀ x y, 0 < y → ENNReal.ofReal (M n * y) < volume (fiber S x) → x ∈ wide S y) ∧
    (∀ y > 0, fiberControls M n (wide S y))

noncomputable def powerIntegral (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioc (0 : ℝ) 4, ENNReal.ofReal (y ^ (-θ))

noncomputable def proxyConstant (M : ℕ → ℝ) (θ : ℝ) : ℕ → ℝ≥0∞
  | 0 => 1
  | n+1 => (proxyConstant M θ n * ENNReal.ofReal (M n ^ θ)) * powerIntegral θ

theorem volume_upper_of_bounds {θ : ℝ} (hθ : 0 < θ) (M : ℕ → ℝ)
    (hM : ∀ n, 0 < M n) (n : ℕ) {S : Set (Coordinates n)} (hS : fiberControls M n S)
    {H : ℝ} (hH : 0 ≤ H) (hfeasible : ∀ t, feasible n S t → (∏ i, t i) ≤ H) :
    volume S ≤ proxyConstant M θ n * ENNReal.ofReal (H ^ θ) := by
  induction n generalizing H with
  | zero =>
    classical
    by_cases hs : S.Nonempty
    · have hh : 1 ≤ H := by simpa using hfeasible (fun i => Fin.elim0 i) hs
      calc
        volume S ≤ volume (univ : Set (Coordinates 0)) := measure_mono (subset_univ _)
        _ = 1 := by rw [volume_pi, Measure.pi_univ]; simp
        _ ≤ _ := by
          simp only [proxyConstant, one_mul]
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by
            simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hh hθ.le)
    · rw [not_nonempty_iff_eq_empty.mp hs, measure_empty]
      exact bot_le
  | succ n ih =>
    obtain ⟨hS0, hlength, hcontrols, hnext⟩ := hS
    let F : Coordinates n → ℝ := fun x => (volume (fiber S x)).toReal
    have hF (x : Coordinates n) : ENNReal.ofReal (F x) = volume (fiber S x) :=
      ENNReal.ofReal_toReal (ne_of_lt ((hlength x).trans_lt (by simp)))
    have hF0 (x : Coordinates n) : 0 ≤ F x := ENNReal.toReal_nonneg
    have hFm : Measurable F := ENNReal.measurable_toReal.comp (measurable_fiber_measure hS0)
    have hF4 (x : Coordinates n) : F x ≤ 4 := by
      simpa [F] using ENNReal.toReal_mono (by simp : (4 : ℝ≥0∞) ≠ ⊤) (hlength x)
    have hpred (y : ℝ) (hy : 0 < y) :
        {x | y < F x} ⊆ wide S (y / M n) := by
      intro x hx
      have heq : M n * (y / M n) = y := mul_div_cancel₀ _ (hM n).ne'
      apply hcontrols x _ (div_pos hy (hM n))
      rw [heq, ← hF x]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hy hx)).mpr hx
    have hbound (y : ℝ) (hy : 0 < y) :
        volume {x | y < F x} ≤
          (proxyConstant M θ n * ENNReal.ofReal (M n ^ θ)) *
            ENNReal.ofReal (H ^ θ) * ENNReal.ofReal (y ^ (-θ)) := by
      let w := y / M n
      have hw : 0 < w := div_pos hy (hM n)
      have hf' (t : Fin n → ℝ) (ht : feasible n (wide S w) t) :
          (∏ i, t i) ≤ H / w := by
        let tt : Fin (n+1) → ℝ := Fin.cons w t
        have hh : feasible (n+1) S tt := by
          change 0 < tt 0 ∧ feasible n (wide S (tt 0)) (fun i => tt i.succ)
          simpa only [tt, Fin.cons_zero, Fin.cons_succ] using And.intro hw ht
        have hh' := hfeasible tt hh
        dsimp only [tt] at hh' 
        rw [Fin.prod_univ_succ, Fin.cons_zero] at hh'
        simp only [Fin.cons_succ] at hh'
        exact (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hh')
      calc
        _ ≤ volume (wide S w) := measure_mono (hpred y hy)
        _ ≤ proxyConstant M θ n * ENNReal.ofReal ((H / w) ^ θ) :=
          ih (hnext w hw) (div_nonneg hH hw.le) hf'
        _ = _ := by
          have hr : H / w = (M n * H) * y⁻¹ := by
            dsimp [w]
            field_simp [hy.ne', (hM n).ne']
          have hinv : (y⁻¹) ^ θ = y ^ (-θ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul hy.le, neg_one_mul]
          rw [hr, Real.mul_rpow (mul_nonneg (hM n).le hH) (inv_nonneg.mpr hy.le),
            Real.mul_rpow (hM n).le hH, hinv]
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hM n).le _) (Real.rpow_nonneg hH _)),
            ENNReal.ofReal_mul (Real.rpow_nonneg (hM n).le _)]
          ac_rfl
    calc
      volume S = ∫⁻ x, ENNReal.ofReal (F x) := by
        rw [volume_fiber_lintegral hS0]
        simp_rw [hF]
      _ = ∫⁻ y in Ioi (0 : ℝ), volume {x | y < F x} :=
        lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall hF0) hFm.aemeasurable
      _ ≤ ∫⁻ y in Ioc (0 : ℝ) 4,
            (proxyConstant M θ n * ENNReal.ofReal (M n ^ θ)) *
              ENNReal.ofReal (H ^ θ) * ENNReal.ofReal (y ^ (-θ)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        apply lintegral_mono
        intro y
        by_cases hy : 0 < y
        · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
          by_cases hy4 : y ≤ 4
          · rw [indicator_of_mem (show y ∈ Ioc (0 : ℝ) 4 from ⟨hy, hy4⟩)]
            exact hbound y hy
          · have he : {x | y < F x} = ∅ := by
              exact eq_empty_iff_forall_notMem.mpr (fun x hx => hy4 (hx.le.trans (hF4 x)))
            simp only [he, measure_empty, zero_le]
        · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
          exact bot_le
      _ = _ := by
        have hm : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ (-θ))) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        rw [lintegral_const_mul _ hm, proxyConstant, powerIntegral]
        ac_rfl

theorem powerIntegral_ne_top {θ : ℝ} (hθ : θ < 1) :
    powerIntegral θ ≠ ⊤ := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 4)
    (r := -θ) (by linarith)).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 4)] (fun y : ℝ => y ^ (-θ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    exact Real.rpow_nonneg hy.1.le _
  rw [powerIntegral, ← ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact ENNReal.ofReal_ne_top

theorem proxyConstant_ne_top {θ : ℝ} (hθ : θ < 1) (M : ℕ → ℝ) (n : ℕ) :
    proxyConstant M θ n ≠ ⊤ := by
  induction n with
  | zero => simp [proxyConstant]
  | succ n ih =>
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ih ENNReal.ofReal_ne_top)
      (powerIntegral_ne_top hθ)

theorem fiberControls_allMeasurable (M : ℕ → ℝ) (n : ℕ) {S : Set (Coordinates n)}
    (hS : fiberControls M n S) : allMeasurable n S := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    exact ⟨hS.1, fun y hy => ih (hS.2.2.2 y hy)⟩

theorem feasible_product_pos (n : ℕ) {S : Set (Coordinates n)} {t : Fin n → ℝ}
    (ht : feasible n S t) : 0 < ∏ i, t i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h⟩ := ht
    rw [Fin.prod_univ_succ]
    exact mul_pos h0 (ih h)

def feasibleValues (n : ℕ) (S : Set (Coordinates n)) : Set ℝ :=
  insert 0 {v | ∃ t : Fin n → ℝ, feasible n S t ∧ (∏ i, t i) = v}

noncomputable def volumeProxy (n : ℕ) (S : Set (Coordinates n)) : ℝ :=
  sSup (feasibleValues n S)

theorem feasibleValues_le (n : ℕ) {S : Set (Coordinates n)} (hS : allMeasurable n S)
    (hfin : volume S ≠ ⊤) {v : ℝ} (hv : v ∈ feasibleValues n S) : v ≤ volume.real S := by
  rcases mem_insert_iff.mp hv with rfl | hv
  · exact ENNReal.toReal_nonneg
  · obtain ⟨t,ht,rfl⟩ := hv
    have h := ENNReal.toReal_mono hfin (feasible_lower n hS ht)
    change (∏ i, t i) ≤ (volume S).toReal
    simpa only [ENNReal.toReal_ofReal (feasible_product_pos n ht).le] using h

theorem volumeProxy_spec (n : ℕ) {S : Set (Coordinates n)} (hS : allMeasurable n S)
    (hfin : volume S ≠ ⊤) :
    0 ≤ volumeProxy n S ∧ volumeProxy n S ≤ volume.real S ∧
      ∀ z : ℝ, 0 ≤ z →
        (volumeProxy n S ≤ z ↔ ∀ t, feasible n S t → (∏ i, t i) ≤ z) := by
  have h0 : (0 : ℝ) ∈ feasibleValues n S := mem_insert _ _
  have hb : BddAbove (feasibleValues n S) :=
    ⟨volume.real S, fun v hv => feasibleValues_le n hS hfin hv⟩
  refine ⟨le_csSup hb h0, csSup_le ⟨0,h0⟩ (fun v hv => feasibleValues_le n hS hfin hv),
    fun z hz => ⟨fun h t ht => (le_csSup hb (mem_insert_of_mem _ ⟨t,ht,rfl⟩)).trans h, ?_⟩⟩
  intro h
  refine csSup_le ⟨0,h0⟩ (fun v hv => ?_)
  rcases mem_insert_iff.mp hv with rfl | hv
  · exact hz
  · obtain ⟨t,ht,rfl⟩ := hv
    exact h t ht

theorem measure_le_volumeProxy_power {θ : ℝ} (hθ : 0 < θ) (M : ℕ → ℝ)
    (hM : ∀ j, 0 < M j) (n : ℕ) {S : Set (Coordinates n)}
    (hS : fiberControls M n S) (hfin : volume S ≠ ⊤) :
    volume S ≤ proxyConstant M θ n * ENNReal.ofReal (volumeProxy n S ^ θ) := by
  have h := volumeProxy_spec n (fiberControls_allMeasurable M n hS) hfin
  exact volume_upper_of_bounds hθ M hM n hS h.1 ((h.2.2 _ h.1).mp le_rfl)

end Mo244098
-- Uniform fiber bounds and admissible width tuples for a polynomial family.
namespace Mo244098

open Set MeasureTheory TarskiProof
open scoped ENNReal BigOperators

def DependsBelow (f : PolynomialFormula) (K : ℕ) : Prop :=
  ∀ ρ σ : ℕ → ℝ, (∀ i < K, ρ i = σ i) → (f.holds ρ ↔ f.holds σ)

theorem exists_eval_dependency_bound (p : MPoly) :
    ∃ K : ℕ, ∀ ρ σ : ℕ → ℝ, (∀ i < K, ρ i = σ i) → evalM p ρ = evalM p σ := by
  classical
  let K := p.toFinset.sup (fun t => t.1.length)
  refine ⟨K, fun ρ σ he => ?_⟩
  unfold evalM
  congr 1
  apply List.map_congr_left
  intro t ht
  have hK : t.1.length ≤ K := Finset.le_sup (f := fun t => t.1.length)
    (List.mem_toFinset.mpr ht)
  congr 1
  unfold evalMon
  apply Finset.prod_congr rfl
  intro i hi
  rw [he i ((Finset.mem_range.mp hi).trans_le hK)]

theorem exists_dependency_bound (f : PolynomialFormula) : ∃ K, DependsBelow f K := by
  classical
  induction f with
  | atom p s =>
    obtain ⟨K,hK⟩ := exists_eval_dependency_bound p
    exact ⟨K, fun ρ σ he => by simp [PolynomialFormula.holds,hK ρ σ he]⟩
  | falsum => exact ⟨0, fun _ _ _ => Iff.rfl⟩
  | and f g hf hg =>
    obtain ⟨K,hK⟩ := hf
    obtain ⟨L,hL⟩ := hg
    refine ⟨max K L, fun ρ σ he => ?_⟩
    exact and_congr (hK ρ σ (fun i hi => he i (hi.trans_le (le_max_left _ _))))
      (hL ρ σ (fun i hi => he i (hi.trans_le (le_max_right _ _))))
  | not f hf =>
    obtain ⟨K,hK⟩ := hf
    exact ⟨K,fun ρ σ he => not_congr (hK ρ σ he)⟩
  | existsVar i f hf =>
    obtain ⟨K,hK⟩ := hf
    refine ⟨K, fun ρ σ he => ?_⟩
    change (∃ r, f.holds (Function.update ρ i r)) ↔ ∃ r, f.holds (Function.update σ i r)
    apply exists_congr
    intro r
    apply hK
    intro j hj
    by_cases hji : j = i <;> simp [hji, Function.update_of_ne, he j hj]

def coordinateAssignment : (n : ℕ) → (Fin n → ℕ) → (ℕ → ℝ) → (Fin n → ℝ) → ℕ → ℝ
  | 0, _, ρ, _ => ρ
  | n+1, idx, ρ, x => Function.update
      (coordinateAssignment n (fun i => idx i.succ) ρ (fun i => x i.succ)) (idx 0) (x 0)

theorem coordinateAssignment_parameter (n : ℕ) (idx : Fin n → ℕ) (ρ : ℕ → ℝ)
    (x : Fin n → ℝ) (j : ℕ) (hj : ∀ i, idx i ≠ j) :
    coordinateAssignment n idx ρ x j = ρ j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coordinateAssignment, Function.update_of_ne (hj 0).symm]
    exact ih _ _ (fun i => hj i.succ)

theorem coordinateAssignment_update (n : ℕ) (idx : Fin n → ℕ) (ρ : ℕ → ℝ)
    (x : Fin n → ℝ) (j : ℕ) (r : ℝ) (hj : ∀ i, idx i ≠ j) :
    coordinateAssignment n idx (Function.update ρ j r) x =
      Function.update (coordinateAssignment n idx ρ x) j r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coordinateAssignment, coordinateAssignment, ih _ _ (fun i => hj i.succ)]
    exact Function.update_comm (hj 0).symm _ _ _

theorem continuous_coordinateAssignment (n : ℕ) (idx : Fin n → ℕ) (ρ : ℕ → ℝ) (j : ℕ) :
    Continuous (fun x : Fin n → ℝ => coordinateAssignment n idx ρ x j) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    by_cases h : j = idx 0
    · subst j
      simp only [coordinateAssignment, Function.update_self]
      exact continuous_apply 0
    · simp only [coordinateAssignment, Function.update_of_ne h]
      exact (ih (fun i => idx i.succ)).comp (continuous_pi fun i => continuous_apply i.succ)

@[simp] theorem putFirst_zero {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    putFirst t x 0 = t := by
  simp [putFirst, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same]

@[simp] theorem putFirst_succ {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    putFirst t x i.succ = x i := by
  rw [← Fin.succAbove_zero]
  simp [putFirst, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]

theorem coordinateAssignment_putFirst {n : ℕ} (idx : Fin (n+1) → ℕ)
    (ρ : ℕ → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    coordinateAssignment (n+1) idx ρ (putFirst t x) =
      Function.update (coordinateAssignment n (fun i => idx i.succ) ρ x) (idx 0) t := by
  simp [coordinateAssignment]

def formulaFamily {n : ℕ} (f : PolynomialFormula) (idx : Fin n → ℕ) (ρ : ℕ → ℝ) :
    Set (Coordinates n) :=
  {x | f.holds (coordinateAssignment n idx ρ x)}

theorem formulaFamily_measurable {n : ℕ} (f : PolynomialFormula)
    (idx : Fin n → ℕ) (ρ : ℕ → ℝ) :
    MeasurableSet (formulaFamily f idx ρ) :=
  measurableSet_holds_of_coordinates f (coordinateAssignment n idx ρ)
    (continuous_coordinateAssignment n idx ρ)

def coordinateBox (n : ℕ) : Set (Coordinates n) :=
  {x | ∀ i, x i ∈ Icc (-2 : ℝ) 2}

theorem fiber_formulaFamily {n : ℕ} (f : PolynomialFormula)
    (idx : Fin (n+1) → ℕ) (ρ : ℕ → ℝ) (x : Coordinates n) :
    fiber (formulaFamily f idx ρ) x =
      {t | f.holds (Function.update (coordinateAssignment n (fun i => idx i.succ) ρ x) (idx 0) t)} := by
  ext t
  simp [fiber, formulaFamily, coordinateAssignment_putFirst]

theorem wide_subset_coordinateBox {n : ℕ} {A : Set (Coordinates (n+1))}
    (hA : A ⊆ coordinateBox (n+1)) {y : ℝ} (hy : 0 < y) :
    wide A y ⊆ coordinateBox n := by
  intro x hx i
  obtain ⟨a,b,hyb,hi⟩ := hx
  have ht : (a+b)/2 ∈ Ioo a b := by
    constructor <;> linarith only [hy,hyb]
  have hf := hA (hi ht) i.succ
  simpa only [putFirst_succ] using hf

theorem widthFormula_family_eq {n : ℕ} (f : PolynomialFormula)
    (idx : Fin (n+1) → ℕ) (ρ : ℕ → ℝ) {K lo hi w : ℕ}
    (hK : DependsBelow f K) (hlo : K ≤ lo) (hhi : K ≤ hi) (hw : K ≤ w)
    (hlohi : lo ≠ hi) (hloc : lo ≠ idx 0) (hhic : hi ≠ idx 0) (hwc : w ≠ idx 0)
    (hwlo : w ≠ lo) (hwhi : w ≠ hi) (hwi : ∀ i, idx i ≠ w)
    {y : ℝ} (hy : 0 < y) :
    formulaFamily (widthFormula (idx 0) lo hi w f) (fun i => idx i.succ)
      (Function.update ρ w y) = wide (formulaFamily f idx ρ) y := by
  ext x
  let σ := coordinateAssignment n (fun i => idx i.succ) ρ x
  change (widthFormula (idx 0) lo hi w f).holds
      (coordinateAssignment n (fun i => idx i.succ) (Function.update ρ w y) x) ↔ _
  rw [coordinateAssignment_update _ _ _ _ _ _ (fun i => hwi i.succ),
    widthFormula_correct f _ hlohi hloc hhic hwlo hwhi, Function.update_self]
  simp only [hy,true_and]
  change (∃ a b : ℝ, y < b-a ∧ ∀ t ∈ Ioo a b, f.holds
      (Function.update (Function.update (Function.update (Function.update σ w y) lo a) hi b)
        (idx 0) t)) ↔ _
  simp only [wide, Set.mem_setOf_eq, fiber_formulaFamily]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  refine and_congr_right (fun _ => ?_)
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  apply hK
  intro j hj
  by_cases hc : j = idx 0
  · subst j
    simp [Function.update_self]
  · have hwl : j ≠ w := (hj.trans_le hw).ne
    have hll : j ≠ lo := (hj.trans_le hlo).ne
    have hhl : j ≠ hi := (hj.trans_le hhi).ne
    simp [Function.update_of_ne,hc,hwl,hll,hhl,σ]

theorem widthFormula_family_bounded {n : ℕ} (f : PolynomialFormula)
    (idx : Fin (n+1) → ℕ) {K lo hi w : ℕ}
    (hb : ∀ ρ, formulaFamily f idx ρ ⊆ coordinateBox (n+1))
    (hK : DependsBelow f K) (hlo : K ≤ lo) (hhi : K ≤ hi) (hw : K ≤ w)
    (hlohi : lo ≠ hi) (hloc : lo ≠ idx 0) (hhic : hi ≠ idx 0) (hwc : w ≠ idx 0)
    (hwlo : w ≠ lo) (hwhi : w ≠ hi) (hwi : ∀ i, idx i ≠ w) (ρ : ℕ → ℝ) :
    formulaFamily (widthFormula (idx 0) lo hi w f) (fun i => idx i.succ) ρ ⊆ coordinateBox n := by
  intro x hx
  obtain ⟨hpos,_⟩ := (widthFormula_correct f _ hlohi hloc hhic hwlo hwhi).mp hx
  rw [coordinateAssignment_parameter _ _ _ _ _ (fun i => hwi i.succ)] at hpos
  have he := widthFormula_family_eq f idx ρ hK hlo hhi hw hlohi hloc hhic hwc hwlo hwhi hwi hpos
  rw [Function.update_eq_self] at he
  exact wide_subset_coordinateBox (hb ρ) hpos (he ▸ hx)

theorem fiberControls_congr {n : ℕ} {M N : ℕ → ℝ} {S : Set (Coordinates n)}
    (h : ∀ k < n, M k = N k) : fiberControls M n S ↔ fiberControls N n S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : M n = N n := h n (Nat.lt_succ_self _)
    simp only [fiberControls, hn]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall_congr' fun y => imp_congr_right (fun _ => ih (fun k hk => h k (hk.trans (Nat.lt_succ_self _))))

theorem formulaFamily_has_uniform_controls (n : ℕ) (f : PolynomialFormula) (idx : Fin n → ℕ)
    (hb : ∀ ρ, formulaFamily f idx ρ ⊆ coordinateBox n) :
    ∃ M : ℕ → ℝ, (∀ k, 0 < M k) ∧ ∀ ρ, fiberControls M n (formulaFamily f idx ρ) := by
  induction n generalizing f with
  | zero =>
    exact ⟨fun _ => 1,fun _ => zero_lt_one,fun ρ => formulaFamily_measurable f idx ρ⟩
  | succ n ih =>
    obtain ⟨N,hN,hinterval⟩ := uniform_interval_of_formula_volume f (idx 0)
    obtain ⟨K,hK⟩ := exists_dependency_bound f
    let B := K + Finset.univ.sup idx + 1
    have hB (i : Fin (n+1)) : idx i < B := by
      have hi := Finset.le_sup (f := idx) (Finset.mem_univ i)
      dsimp [B]
      omega
    let lo := B
    let hi := B+1
    let w := B+2
    have hlo : K ≤ lo := by dsimp [lo,B]; omega
    have hhi : K ≤ hi := by dsimp [hi,B]; omega
    have hw : K ≤ w := by dsimp [w,B]; omega
    have hlohi : lo ≠ hi := by dsimp [lo,hi]; omega
    have hloc : lo ≠ idx 0 := (hB 0).ne'
    have hhic : hi ≠ idx 0 := ((hB 0).trans (Nat.lt_succ_self _)).ne'
    have hwi (i : Fin (n+1)) : idx i ≠ w := ((hB i).trans (by dsimp [w]; omega)).ne
    have hwlo : w ≠ lo := by dsimp [w,lo]; omega
    have hwhi : w ≠ hi := by dsimp [w,hi]; omega
    let g := widthFormula (idx 0) lo hi w f
    have hbounded ρ : formulaFamily g (fun i => idx i.succ) ρ ⊆ coordinateBox n :=
      widthFormula_family_bounded f idx hb hK hlo hhi hw hlohi hloc hhic
        (hwi 0).symm hwlo hwhi hwi ρ
    obtain ⟨M,hM,hinner⟩ := ih g (fun i => idx i.succ) hbounded
    let C (k : ℕ) := if k = n then N else M k
    have hC (k : ℕ) : 0 < C k := by by_cases h : k = n <;> simp [C,h,hN,hM]
    refine ⟨C,hC,fun ρ => ?_⟩
    have hsub (x : Coordinates n) : fiber (formulaFamily f idx ρ) x ⊆ Icc (-2 : ℝ) 2 := by
      intro t ht
      have h := hb ρ ht 0
      simpa only [putFirst_zero] using h
    refine ⟨formulaFamily_measurable f idx ρ, ?_, ?_, ?_⟩
    · intro x
      exact (measure_mono (hsub x)).trans (by norm_num [Real.volume_Icc])
    · intro x y hy hyvol
      let σ := coordinateAssignment n (fun i => idx i.succ) ρ x
      have hf := fiber_formulaFamily f idx ρ x
      rw [hf] at hyvol
      rw [show C n = N by simp [C]] at hyvol
      obtain ⟨a,b,hab,hs⟩ := hinterval σ y (hf ▸ hsub x) hy.le hyvol
      exact ⟨a,b,hab,hf.symm ▸ hs⟩
    · intro y hy
      rw [← widthFormula_family_eq f idx ρ hK hlo hhi hw hlohi hloc hhic
        (hwi 0).symm hwlo hwhi hwi hy]
      have he : ∀ k < n, M k = C k := fun k hk => by simp [C,hk.ne]
      exact (fiberControls_congr he).mp (hinner (Function.update ρ w y))

theorem exists_formula_for_product_bound (n : ℕ) (f : PolynomialFormula)
    (idx : Fin n → ℕ) (g : MPoly) (z : ℕ) :
    ∃ F : PolynomialFormula, ∀ ρ : ℕ → ℝ,
      F.holds ρ ↔ ∀ t, feasible n (formulaFamily f idx ρ) t →
        evalM g ρ * (∏ i, t i) ≤ ρ z := by
  induction n generalizing f g z with
  | zero =>
    let F := f.impl ((PolynomialFormula.lt (varM z) g).not)
    refine ⟨F, fun ρ => ?_⟩
    have hzero (t : Fin 0 → ℝ) : feasible 0 (formulaFamily f idx ρ) t ↔ f.holds ρ :=
      ⟨fun ⟨x,hx⟩ => hx, fun h => ⟨Fin.elim0,h⟩⟩
    simp only [F, PolynomialFormula.holds_impl, PolynomialFormula.holds,
      PolynomialFormula.holds_lt, evalM_var, not_lt, Fin.prod_univ_zero, mul_one, hzero]
    exact ⟨fun h _ => h,fun h => h Fin.elim0⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := exists_dependency_bound f
    obtain ⟨L,hL⟩ := exists_eval_dependency_bound g
    let B := K + L + z + Finset.univ.sup idx + 1
    have hB (i : Fin (n+1)) : idx i < B := by
      have hi := Finset.le_sup (f := idx) (Finset.mem_univ i)
      dsimp [B]
      omega
    let lo := B
    let hi := B+1
    let w := B+2
    have hlo : K ≤ lo := by dsimp [lo,B]; omega
    have hhi : K ≤ hi := by dsimp [hi,B]; omega
    have hw : K ≤ w := by dsimp [w,B]; omega
    have hlohi : lo ≠ hi := by dsimp [lo,hi]; omega
    have hloc : lo ≠ idx 0 := (hB 0).ne'
    have hhic : hi ≠ idx 0 := ((hB 0).trans (Nat.lt_succ_self _)).ne'
    have hwi (i : Fin (n+1)) : idx i ≠ w := ((hB i).trans (by dsimp [w]; omega)).ne
    have hwlo : w ≠ lo := by dsimp [w,lo]; omega
    have hwhi : w ≠ hi := by dsimp [w,hi]; omega
    have hzw : z ≠ w := by dsimp [w,B]; omega
    let f' := widthFormula (idx 0) lo hi w f
    let g' := mulM g (varM w)
    obtain ⟨F',hF'⟩ := ih f' (fun i => idx i.succ) g' z
    let F := (PolynomialFormula.impl (PolynomialFormula.lt zeroM (varM w)) F').all w
    refine ⟨F, fun ρ => ?_⟩
    have hnew (y : ℝ) (hy : 0 < y) :
        F'.holds (Function.update ρ w y) ↔
          ∀ t, feasible n (wide (formulaFamily f idx ρ) y) t →
            (evalM g ρ * y) * (∏ i, t i) ≤ ρ z := by
      have hg' : evalM g (Function.update ρ w y) = evalM g ρ := by
        apply hL
        intro i hi
        apply Function.update_of_ne
        dsimp [w,B]
        omega
      rw [hF', show f' = widthFormula (idx 0) lo hi w f from rfl,
        widthFormula_family_eq f idx ρ hK hlo hhi hw hlohi hloc hhic
          (hwi 0).symm hwlo hwhi hwi hy]
      simp [g',hg',Function.update_self,Function.update_of_ne hzw]
    change (((PolynomialFormula.lt zeroM (varM w)).impl F').all w).holds ρ ↔ _
    simp only [PolynomialFormula.holds_all, PolynomialFormula.holds_impl,
      PolynomialFormula.holds_lt, evalM_zero, evalM_var, Function.update_self]
    constructor
    · intro h t ht
      obtain ⟨ht0, ht'⟩ := ht
      have hbound := ((hnew (t 0) ht0).mp (h _ ht0)) (fun i => t i.succ) ht'
      simpa only [Fin.prod_univ_succ, mul_assoc] using hbound
    · intro h y hy
      apply (hnew y hy).mpr
      intro t ht
      let tt : Fin (n+1) → ℝ := Fin.cons y t
      have htt : feasible (n+1) (formulaFamily f idx ρ) tt := by
        simpa only [feasible,tt,Fin.cons_zero,Fin.cons_succ] using And.intro hy ht
      simpa only [tt,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc] using h tt htt

end Mo244098


open Set MeasureTheory
open scoped ENNReal BigOperators Pointwise

namespace Mo244098

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def normalizedShell {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R T : ℝ) :
    Set (Fin n → ℝ) :=
  {x | 1 ≤ (∑ i, x i ^ 2) ∧ (∑ i, x i ^ 2) < 4 ∧
    -T ≤ MvPolynomial.eval (fun i => R * x i) p}

def physicalShell {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R T : ℝ) :
    Set (Vec n) :=
  {x | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R ∧ -T ≤ MvPolynomial.eval (fun i => x i) p}

theorem normalizedShell_subset_box {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R T : ℝ) :
    normalizedShell p R T ⊆ {x | ∀ i, x i ∈ Icc (-2 : ℝ) 2} := by
  intro x hx i
  have hterm : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hsq : x i ^ 2 < 4 := hterm.trans_lt hx.2.1
  constructor
  · by_contra! h
    nlinarith [sq_nonneg (x i + 2)]
  · by_contra! h
    nlinarith [sq_nonneg (x i - 2)]

theorem normalizedShell_measurable {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R T : ℝ) :
    MeasurableSet (normalizedShell p R T) := by
  have hsq : Continuous (fun x : Fin n → ℝ => ∑ i, x i ^ 2) := by fun_prop
  have hs : Continuous (fun x : Fin n → ℝ => fun i => R * x i) := by fun_prop
  exact (isClosed_le continuous_const hsq).measurableSet.inter
    ((isOpen_lt hsq continuous_const).measurableSet.inter
      (isClosed_le continuous_const ((MvPolynomial.continuous_eval p).comp hs)).measurableSet)

theorem physicalShell_smul {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {R T : ℝ}
    (hR : 0 < R) :
    physicalShell p R T = R • ((fun x : Vec n => fun i => x i) ⁻¹' normalizedShell p R T) := by
  have hs (x : Vec n) :
      1 ≤ (∑ i, x i ^ 2) ∧ (∑ i, x i ^ 2) < 4 ↔ 1 ≤ ‖x‖ ∧ ‖x‖ < 2 := by
    have hn : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← hn]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(sq_le_sq₀ (by norm_num : 0 ≤ (1 : ℝ)) (norm_nonneg x)).mp (by simpa using h1),
        (sq_lt_sq₀ (norm_nonneg x) (by norm_num : 0 ≤ (2 : ℝ))).mp (by norm_num; exact h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using (sq_le_sq₀ (by norm_num : 0 ≤ (1 : ℝ)) (norm_nonneg x)).mpr h1,
        by
          have hh := (sq_lt_sq₀ (norm_nonneg x) (by norm_num : 0 ≤ (2 : ℝ))).mpr h2
          norm_num at hh
          exact hh⟩
  ext x
  constructor
  · intro hx
    let y := R⁻¹ • x
    have hxy : R • y = x := smul_inv_smul₀ hR.ne' x
    refine ⟨y, ?_, hxy⟩
    have hy : ‖x‖ = R * ‖y‖ := by
      rw [← hxy, norm_smul, Real.norm_of_nonneg hR.le]
    have hlow : 1 ≤ ‖y‖ := by
      apply le_of_mul_le_mul_left _ hR
      simpa only [mul_one, ← hy] using hx.1
    have hhigh : ‖y‖ < 2 := by
      apply lt_of_mul_lt_mul_left _ hR.le
      rw [← hy, mul_comm R]
      exact hx.2.1
    change 1 ≤ (∑ i, y i ^ 2) ∧ (∑ i, y i ^ 2) < 4 ∧ _
    have hval : (fun i => R * y i) = (fun i => x i) := by
      funext i
      exact congrArg (fun z : Vec n => z i) hxy
    exact ⟨((hs y).mpr ⟨hlow, hhigh⟩).1, ((hs y).mpr ⟨hlow, hhigh⟩).2, hval.symm ▸ hx.2.2⟩
  · rintro ⟨y, hy, rfl⟩
    have hyn : y.ofLp ∈ normalizedShell p R T := hy
    have h := (hs y).mp ⟨hyn.1, hyn.2.1⟩
    change R ≤ ‖R • y‖ ∧ ‖R • y‖ < 2 * R ∧ _
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left h.1 hR.le,
      by simpa only [mul_comm R (2 : ℝ)] using mul_lt_mul_of_pos_left h.2 hR,
      hyn.2.2⟩

theorem physicalShell_volume {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {R T : ℝ}
    (hR : 0 < R) :
    volume.real (physicalShell p R T) = R ^ n * volume.real (normalizedShell p R T) := by
  change (volume (physicalShell p R T)).toReal = _
  rw [physicalShell_smul p hR, Measure.addHaar_smul_of_nonneg volume hR.le,
    finrank_euclideanSpace_fin,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (normalizedShell_measurable p R T).nullMeasurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  rfl

end Mo244098

-- A finite polynomial sign presentation for the annular volume bound.
namespace Mo244098

open Set MeasureTheory TarskiProof
open scoped ENNReal BigOperators

theorem coordinateAssignment_at_index (n : ℕ) (idx : Fin n → ℕ)
    (hinj : Function.Injective idx) (ρ : ℕ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    coordinateAssignment n idx ρ x (idx i) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coordinateAssignment]
    · rw [coordinateAssignment, Function.update_of_ne
        (fun h => Fin.succ_ne_zero j (hinj h))]
      exact ih _ (fun _ _ h => Fin.succ_inj.mp (hinj h)) _ j

theorem compact_coordinateBox (n : ℕ) : IsCompact (coordinateBox n) := by
  have h : coordinateBox n = (univ : Set (Fin n)).pi (fun _ => Icc (-2 : ℝ) 2) := by
    ext x
    change (∀ i, x i ∈ Icc (-2 : ℝ) 2) ↔
      ∀ i ∈ (univ : Set (Fin n)), x i ∈ Icc (-2 : ℝ) 2
    simp only [Set.mem_univ, true_implies]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_Icc

noncomputable def shellProxy {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R T : ℝ) : ℝ :=
  volumeProxy n (normalizedShell p R T)

theorem shellProxy_certificate {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ∃ Q : Finset (MvPolynomial (Fin 3) ℝ),
      (∀ R T, 0 ≤ shellProxy p R T ∧ shellProxy p R T ≤ volume.real (normalizedShell p R T)) ∧
      (∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R T : ℝ,
        volume.real (normalizedShell p R T) ≤ C * shellProxy p R T ^ θ) ∧
      (∀ R T z R' T' z' : ℝ, 0 ≤ z → 0 ≤ z' →
        (∀ q ∈ Q, realSign (MvPolynomial.eval ![R,T,z] q) =
          realSign (MvPolynomial.eval ![R',T',z'] q)) →
        (shellProxy p R T ≤ z ↔ shellProxy p R' T' ≤ z')) := by
  classical
  let idx (i : Fin n) : ℕ := 3 + (i : ℕ)
  have hi : Function.Injective idx := by
    intro i j h
    apply Fin.ext
    dsimp [idx] at h
    omega
  let e := Fintype.equivFin (↥p.support)
  let ci (d : Fin n →₀ ℕ) := if h : d ∈ p.support then 3+n+(e ⟨d,h⟩).val else 3+n
  have hci (d : Fin n →₀ ℕ) : 3+n ≤ ci d := by
    unfold ci
    split_ifs <;> omega
  let base (i : ℕ) : ℝ :=
    if h : ∃ d : ↥p.support, 3+n+(e d).val = i then p.coeff (Classical.choose h).val else 0
  have hbase (d : Fin n →₀ ℕ) (hd : d ∈ p.support) : base (ci d) = p.coeff d := by
    have hex : ∃ j : ↥p.support, 3+n+(e j).val = ci d :=
      ⟨⟨d,hd⟩, by simp only [ci,dif_pos hd]⟩
    dsimp only [base]
    rw [dif_pos hex]
    have hj : 3+n+(e (Classical.choose hex)).val = ci d := Classical.choose_spec hex
    have hcid : ci d = 3+n+(e ⟨d,hd⟩).val := dif_pos hd
    have heq : Classical.choose hex = (⟨d,hd⟩ : ↥p.support) := by
      apply e.injective
      apply Fin.ext
      exact Nat.add_left_cancel (hj.trans hcid)
    rw [heq]
  let f := codeNormalizedShell p 0 1 idx ci
  have hb (ρ : ℕ → ℝ) : formulaFamily f idx ρ ⊆ coordinateBox n := by
    intro x hx i
    have hx' : f.holds (coordinateAssignment n idx ρ x) := hx
    have hsq : (∑ j : Fin n, x j ^ 2) < 4 := by
      have ht : (PolynomialFormula.lt (squaredRadiusCode idx) (scaleNatM 4 oneM)).holds
          (coordinateAssignment n idx ρ x) := hx'.2.1
      simpa [coordinateAssignment_at_index n idx hi ρ x] using ht
    have hterm : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hlt := hterm.trans_lt hsq
    constructor
    · by_contra! hn
      nlinarith [sq_nonneg (x i+2)]
    · by_contra! hn
      nlinarith [sq_nonneg (x i-2)]
  let ρ (R T z : ℝ) := extendAssignment base ![R,T,z]
  have hρ0 (R T z : ℝ) : ρ R T z 0 = R := rfl
  have hρ1 (R T z : ℝ) : ρ R T z 1 = T := rfl
  have hρ2 (R T z : ℝ) : ρ R T z 2 = z := rfl
  have hfam (R T z : ℝ) : formulaFamily f idx (ρ R T z) = normalizedShell p R T := by
    ext x
    let ξ := coordinateAssignment n idx (ρ R T z) x
    have hξc (d : Fin n →₀ ℕ) (hd : d ∈ p.support) : ξ (ci d) = p.coeff d := by
      have hno (i : Fin n) : idx i ≠ ci d := by
        have hle := hci d
        dsimp [idx]
        omega
      rw [show ξ (ci d) = ρ R T z (ci d) from coordinateAssignment_parameter n idx _ x _ hno]
      have hge : ¬ ci d < 3 := by have := hci d; omega
      dsimp only [ρ, extendAssignment]
      rw [dif_neg hge]
      exact hbase d hd
    have hξ0 : ξ 0 = R :=
      (coordinateAssignment_parameter n idx _ x 0 (fun i => by dsimp [idx]; omega)).trans (hρ0 R T z)
    have hξ1 : ξ 1 = T :=
      (coordinateAssignment_parameter n idx _ x 1 (fun i => by dsimp [idx]; omega)).trans (hρ1 R T z)
    have hξx (i : Fin n) : ξ (idx i) = x i := coordinateAssignment_at_index n idx hi _ x i
    change (codeNormalizedShell p 0 1 idx ci).holds ξ ↔ _
    rw [codeNormalizedShell_correct p 0 1 idx ci ξ hξc]
    simp [normalizedShell,hξ0,hξ1,hξx]
  obtain ⟨M,hM,hcontrols⟩ := formulaFamily_has_uniform_controls n f idx hb
  have hc (R T : ℝ) : fiberControls M n (normalizedShell p R T) := by
    rw [← hfam R T 0]
    exact hcontrols (ρ R T 0)
  have hfin (R T : ℝ) : volume (normalizedShell p R T) ≠ ⊤ :=
    ((measure_mono (normalizedShell_subset_box p R T)).trans_lt
      (compact_coordinateBox n).measure_lt_top).ne
  have hspec (R T : ℝ) := volumeProxy_spec n (fiberControls_allMeasurable M n (hc R T)) (hfin R T)
  obtain ⟨F,hF⟩ := exists_formula_for_product_bound n f idx oneM 2
  have hrel (R T z : ℝ) (hz : 0 ≤ z) :
      F.holds (ρ R T z) ↔ shellProxy p R T ≤ z := by
    rw [hF, evalM_one, hρ2, hfam, shellProxy]
    simp only [one_mul]
    exact ((hspec R T).2.2 z hz).symm
  obtain ⟨Q,hQ⟩ := formula_has_finite_sign_presentation 3 F base
  refine ⟨Q,fun R T => ⟨(hspec R T).1,(hspec R T).2.1⟩,?_,?_⟩
  · intro θ hθ hθ'
    let D := proxyConstant M θ n
    have hD : D ≠ ⊤ := proxyConstant_ne_top hθ' M n
    refine ⟨D.toReal, ENNReal.toReal_nonneg, fun R T => ?_⟩
    have hv := measure_le_volumeProxy_power hθ M hM n (hc R T) (hfin R T)
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top) hv
    simpa [D, shellProxy, measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (hspec R T).1 θ)] using he
  · intro R T z R' T' z' hz hz' hsign
    exact (hrel R T z hz).symm.trans ((hQ _ _ hsign).trans (hrel R' T' z' hz'))

end Mo244098


open Filter
open scoped BigOperators Topology

namespace Mo244098

noncomputable def score (a : ℝ) (k : ℕ × ℕ) : ℝ :=
  (k.1 : ℝ) + a * (k.2 : ℝ)

theorem score_continuous (k : ℕ × ℕ) : Continuous (fun a => score a k) :=
  continuous_const.add (continuous_id.mul continuous_const)

theorem exists_rational_below_preserving_scores (S : Finset (ℕ × ℕ)) (a : ℝ) :
    ∃ b : ℚ, (b : ℝ) < a ∧
      ∀ i ∈ S, ∀ j ∈ S,
        score a i < score a j ∨ (score a i = score a j ∧ j.2 < i.2) →
          score (b : ℝ) i < score (b : ℝ) j := by
  have hnear : ∀ᶠ b in 𝓝 a, ∀ i ∈ S, ∀ j ∈ S,
      score a i < score a j → score b i < score b j := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finset]
    intro j _
    by_cases hij : score a i < score a j
    · filter_upwards [(score_continuous i).continuousAt.eventually_lt
        (score_continuous j).continuousAt hij] with b hb
      exact fun _ => hb
    · exact Eventually.of_forall (fun _ h => (hij h).elim)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (sub_lt_self a hε)
  have hb : (b : ℝ) ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hb2)]
    linarith only [hb1]
  refine ⟨b, hb2, fun i hi j hj hij => ?_⟩
  rcases hij with hij | ⟨heq, hlt⟩
  · exact hball hb i hi j hj hij
  · have h : (j.2 : ℝ) < (i.2 : ℝ) := by exact_mod_cast hlt
    have hmul := mul_pos (sub_pos.mpr hb2) (sub_pos.mpr h)
    dsimp [score] at heq ⊢
    linarith only [heq, hmul]

theorem normalized_sum_limit {ι : Type*} (S : Finset ι) (c e : ι → ℝ) (m : ℝ)
    (h : ∀ k ∈ S, e k ≤ m) :
    Tendsto (fun R : ℝ => ∑ k ∈ S, c k * R ^ (e k - m)) atTop
      (𝓝 (∑ k ∈ S, if e k = m then c k else 0)) := by
  classical
  apply tendsto_finsetSum
  intro k hk
  by_cases he : e k = m
  · simp [he]
  · have hpos : 0 < m - e k := sub_pos.mpr (lt_of_le_of_ne (h k hk) he)
    simpa only [if_neg he, neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop hpos).const_mul (c k)

theorem eventually_sign_of_weighted_sum {ι : Type*}
    (S : Finset ι) (c e : ι → ℝ) (m : ℝ) (h : ∀ k ∈ S, e k ≤ m)
    (hne : (∑ k ∈ S, if e k = m then c k else 0) ≠ 0) :
    ∀ᶠ R : ℝ in atTop,
      let value := ∑ k ∈ S, c k * R ^ e k
      let lead := ∑ k ∈ S, if e k = m then c k else 0
      (0 < value ↔ 0 < lead) ∧ (value < 0 ↔ lead < 0) := by
  let D := (∑ k ∈ S, if e k = m then c k else 0)
  have hlim := normalized_sum_limit S c e m h
  have hmul (R : ℝ) (hR : 0 < R) :
      (∑ k ∈ S, c k * R ^ (e k - m)) =
        (∑ k ∈ S, c k * R ^ e k) * R ^ (-m) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, ← Real.rpow_add hR]
    rw [sub_eq_add_neg]
  have hz := eventually_gt_atTop (0 : ℝ)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · filter_upwards [hlim.eventually (Iio_mem_nhds hneg), hz] with R hR hR0
    change (∑ k ∈ S, c k * R ^ (e k - m)) < 0 at hR
    rw [hmul R hR0] at hR
    have hneg' : (∑ k ∈ S, c k * R ^ e k) < 0 :=
      neg_of_mul_neg_left hR (Real.rpow_nonneg hR0.le _)
    simp [hneg, hneg', not_lt_of_ge hneg.le, not_lt_of_ge hneg'.le]
  · filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), hz] with R hR hR0
    change 0 < (∑ k ∈ S, c k * R ^ (e k - m)) at hR
    rw [hmul R hR0] at hR
    have hpos' : 0 < (∑ k ∈ S, c k * R ^ e k) :=
      pos_of_mul_pos_left hR (Real.rpow_nonneg hR0.le _)
    simp [hpos, hpos', not_lt_of_ge hpos.le, not_lt_of_ge hpos'.le]

theorem small_c_preserves_lowest_power (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℝ)
    {k : ℕ × ℕ} (hk : k ∈ S) (hc : C k ≠ 0)
    (hdeg : ∀ i ∈ S.erase k, k.2 < i.2) :
    ∀ᶠ z : ℝ in 𝓝 0, 0 < z →
      ((0 < ∑ i ∈ S, C i * z ^ i.2) ↔ 0 < C k) ∧
        ((∑ i ∈ S, C i * z ^ i.2) < 0 ↔ C k < 0) := by
  let W (z : ℝ) := ∑ i ∈ S.erase k, C i * z ^ (i.2 - k.2)
  have hcW : Continuous W :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow _)
  have hW0 : W 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [zero_pow (Nat.sub_ne_zero_of_lt (hdeg i hi))]
  have hlim : Tendsto (fun z : ℝ => W z + C k) (𝓝 0) (𝓝 (C k)) := by
    have hW : Tendsto W (𝓝 0) (𝓝 (W 0)) := hcW.continuousAt
    simpa only [hW0, zero_add] using
      hW.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => C k) (𝓝 0) (𝓝 (C k)))
  have hrw (z : ℝ) :
      (∑ i ∈ S, C i * z ^ i.2) = (W z + C k) * z ^ k.2 := by
    rw [add_mul, ← Finset.sum_erase_add S (fun i => C i * z ^ i.2) hk]
    congr 1
    dsimp [W]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt (hdeg i hi))]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · filter_upwards [hlim.eventually (Iio_mem_nhds hneg)] with z hz hz0
    rw [hrw]
    have hneg' := mul_neg_of_neg_of_pos hz (pow_pos hz0 k.2)
    simp [hneg, hneg', not_lt_of_ge hneg.le, not_lt_of_ge hneg'.le]
  · filter_upwards [hlim.eventually (Ioi_mem_nhds hpos)] with z hz hz0
    rw [hrw]
    have hpos' := mul_pos hz (pow_pos hz0 k.2)
    simp [hpos, hpos', not_lt_of_ge hpos.le, not_lt_of_ge hpos'.le]

def sameSigns (x y : ℝ) : Prop := (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)

theorem sameSigns.trans {x y z : ℝ} (h : sameSigns x y) (h' : sameSigns y z) : sameSigns x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem sameSigns.symm {x y : ℝ} (h : sameSigns x y) : sameSigns y x :=
  ⟨h.1.symm, h.2.symm⟩

theorem sameSigns.nonzero_right {x y : ℝ} (h : sameSigns x y) (hx : x ≠ 0) : y ≠ 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact (h.2.mp hlt).ne
  · exact (h.1.mp hgt).ne'

noncomputable def powerSeries (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℝ) (a c R : ℝ) : ℝ :=
  ∑ k ∈ S, (C k * c ^ k.2) * R ^ score a k

theorem powerSeries_eq_polynomial (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℝ)
    (a c : ℝ) {R : ℝ} (hR : 0 < R) :
    powerSeries S C a c R = ∑ k ∈ S, C k * (R ^ k.1 * (c * R ^ a) ^ k.2) := by
  apply Finset.sum_congr rfl
  intro k _
  have hp : (R ^ a) ^ k.2 = R ^ (a * (k.2 : ℝ)) := by
    rw [Real.rpow_mul hR.le, Real.rpow_natCast]
  rw [score, Real.rpow_add hR, Real.rpow_natCast, mul_pow, hp]
  ring

theorem signs_across_critical_power {ι : Type*} [Fintype ι]
    (S : Finset (ℕ × ℕ)) (a : ℝ) :
    ∃ b : ℚ, (b : ℝ) < a ∧ ∀ (C : ι → ℕ × ℕ → ℝ),
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ j : ι,
        sameSigns (powerSeries S (C j) a c R) (powerSeries S (C j) (b : ℝ) 1 R) := by
  classical
  obtain ⟨b, hb, hpres⟩ := exists_rational_below_preserving_scores S a
  refine ⟨b, hb, fun C => ?_⟩
  have hsingle (j : ι) : ∀ᶠ c : ℝ in 𝓝 0, 0 < c →
      ∀ᶠ R : ℝ in atTop,
        sameSigns (powerSeries S (C j) a c R) (powerSeries S (C j) (b : ℝ) 1 R) := by
    let U := S.filter (fun k => C j k ≠ 0)
    have hrw (u v R : ℝ) : powerSeries S (C j) u v R = powerSeries U (C j) u v R := by
      unfold powerSeries U
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : C j k = 0 <;> simp [hk]
    by_cases hU : U.Nonempty
    · obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image U (score a) hU
      let W := U.filter (fun i => score a i = score a k)
      have hW : W.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
      obtain ⟨l, hl, hlmin⟩ := Finset.exists_min_image W Prod.snd hW
      have hl' := Finset.mem_filter.mp hl
      have hlnz := (Finset.mem_filter.mp hl'.1).2
      have hWdeg (i : ℕ × ℕ) (hi : i ∈ W.erase l) : l.2 < i.2 := by
        have hiW := Finset.mem_of_mem_erase hi
        have hle : l.2 ≤ i.2 := hlmin _ hiW
        apply lt_of_le_of_ne hle
        intro heq
        have hscore : score a i = score a l := (Finset.mem_filter.mp hiW).2.trans hl'.2.symm
        have h₁ : i.1 = l.1 := by
          unfold score at hscore
          rw [heq] at hscore
          exact_mod_cast add_right_cancel hscore
        exact (Finset.ne_of_mem_erase hi) (Prod.ext h₁ heq.symm)
      have hscore (i : ℕ × ℕ) (hi : i ∈ U) : score a i ≤ score a l :=
        hl'.2.symm ▸ hkmax i hi
      have hbscore (i : ℕ × ℕ) (hi : i ∈ U.erase l) : score (b : ℝ) i < score (b : ℝ) l := by
        have hui := Finset.mem_of_mem_erase hi
        apply hpres _ (Finset.mem_of_mem_filter _ hui) _ (Finset.mem_of_mem_filter _ hl'.1)
        rcases lt_or_eq_of_le (hscore i hui) with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hWdeg i (Finset.mem_erase.mpr
            ⟨Finset.ne_of_mem_erase hi, Finset.mem_filter.mpr ⟨hui, heq.trans hl'.2⟩⟩)⟩
      filter_upwards [small_c_preserves_lowest_power W (C j) hl hlnz hWdeg] with c hc hc0
      have htop : sameSigns (C j l) (∑ i ∈ U, if score a i = score a l then C j i * c ^ i.2 else 0) := by
        rw [← Finset.sum_filter]
        have he : U.filter (fun i => score a i = score a l) = W := by
          simp only [hl'.2, W]
        rw [he]
        exact (show sameSigns (∑ i ∈ W, C j i * c ^ i.2) (C j l) from hc hc0).symm
      have haSign := eventually_sign_of_weighted_sum U (fun k => C j k * c ^ k.2)
        (score a) (score a l) hscore (htop.nonzero_right hlnz)
      have hbtop :
          (∑ i ∈ U, if score (b : ℝ) i = score (b : ℝ) l then C j i else 0) = C j l := by
        classical
        rw [← Finset.sum_filter]
        have ht : U.filter (fun i => score (b : ℝ) i = score (b : ℝ) l) = {l} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro hi
            by_contra hn
            exact (hbscore i (Finset.mem_erase.mpr ⟨hn,hi.1⟩)).ne hi.2
          · intro hi
            subst i
            exact ⟨hl'.1,rfl⟩
        simp [ht]
      have hbSign := eventually_sign_of_weighted_sum U (C j) (score (b : ℝ)) (score (b : ℝ) l)
        (fun i hi => by
          by_cases he : i = l
          · simp [he]
          · exact (hbscore i (Finset.mem_erase.mpr ⟨he,hi⟩)).le)
        (by rw [hbtop]; exact hlnz)
      filter_upwards [haSign, hbSign] with R ha' hb'
      rw [hrw, hrw, powerSeries, powerSeries]
      simp only [one_pow, mul_one]
      change sameSigns _ _ at ha' hb'
      rw [hbtop] at hb'
      exact ha'.trans (htop.symm.trans hb'.symm)
    · have hu : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      exact Eventually.of_forall (fun c _ => Eventually.of_forall (fun R => by
        rw [hrw, hrw, hu]; simp [powerSeries, sameSigns]))
  have hnear : ∀ᶠ c : ℝ in 𝓝 0, ∀ j, 0 < c → ∀ᶠ R : ℝ in atTop,
      sameSigns (powerSeries S (C j) a c R) (powerSeries S (C j) (b : ℝ) 1 R) := by
    simpa only [Finset.mem_univ, true_implies] using
      (eventually_all_finset (Finset.univ : Finset ι)).mpr (fun j _ => hsingle j)
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hp : η/2 ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  refine ⟨η/2, half_pos hη, ?_⟩
  simpa only [Finset.mem_univ, true_implies] using
    (eventually_all_finset (Finset.univ : Finset ι)).mpr
      (fun j _ => hball hp j (half_pos hη))

theorem fixed_level_power_gain_of_sign_presentation {ι : Type*} [Fintype ι]
    (S : Finset (ℕ × ℕ)) (a : ℝ) (H : ℝ → ℝ → ℝ)
    (C : ℝ → ι → ℕ × ℕ → ℝ)
    (hpresentation : ∀ T R z z' : ℝ, 0 < R → 0 ≤ z → 0 ≤ z' →
      (∀ j : ι, sameSigns (∑ k ∈ S, C T j k * (R ^ k.1 * z ^ k.2))
        (∑ k ∈ S, C T j k * (R ^ k.1 * z' ^ k.2))) →
      (H R T ≤ z ↔ H R T ≤ z'))
    (hlim : ∀ T : ℝ, Tendsto (fun R : ℝ => R ^ (-a) * H R T) atTop (𝓝 0)) :
    ∃ b : ℚ, (b : ℝ) < a ∧ ∀ T : ℝ, ∀ᶠ R : ℝ in atTop, H R T ≤ R ^ (b : ℝ) := by
  obtain ⟨b,hb,hclose⟩ := signs_across_critical_power (ι := ι) S a
  refine ⟨b,hb,fun T => ?_⟩
  obtain ⟨c,hc,hs⟩ := hclose (C T)
  filter_upwards [hs, (hlim T).eventually (Iio_mem_nhds hc),
    eventually_gt_atTop (0 : ℝ)] with R hsign hsmall hR
  have hpow : R ^ (-a) * R ^ a = 1 := by
    rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  have hscale : H R T ≤ c * R ^ a := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hR (-a))
    calc
      R ^ (-a) * H R T ≤ c := hsmall.le
      _ = R ^ (-a) * (c * R ^ a) := by rw [mul_left_comm, hpow, mul_one]
  apply (hpresentation T R (c * R ^ a) (R ^ (b : ℝ)) hR
    (mul_nonneg hc.le (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hR.le _) ?_).mp hscale
  intro j
  simpa only [powerSeries_eq_polynomial S (C T j) _ _ hR, one_mul] using hsign j

end Mo244098


open scoped BigOperators

namespace Mo244098

theorem strip_real_monomial_bound {R T i I g : ℝ} {j J d : ℕ}
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hstrip : T ^ (d + 1) ≤ R ^ g)
    (hj : j ≤ d) (hle : i + g ≤ I ∨ i = I ∧ j < J) :
    (R ^ i * T ^ j) * T ≤ R ^ I * T ^ J := by
  rw [mul_assoc, ← pow_succ]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  rcases hle with hi | ⟨rfl, hJ⟩
  · calc
      R ^ i * T ^ (j + 1) ≤ R ^ i * T ^ (d + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (Nat.succ_le_succ hj))
          (Real.rpow_nonneg hR0.le _)
      _ ≤ R ^ i * R ^ g := mul_le_mul_of_nonneg_left hstrip (Real.rpow_nonneg hR0.le _)
      _ = R ^ (i+g) := (Real.rpow_add hR0 _ _).symm
      _ ≤ R ^ I * 1 := by
        rw [mul_one]
        exact Real.rpow_le_rpow_of_exponent_le hR hi
      _ ≤ R ^ I * T ^ J :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hT) (Real.rpow_nonneg hR0.le _)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hJ) (Real.rpow_nonneg hR0.le _)

theorem strip_power_sum_sign
    (S : Finset (ℝ × ℕ)) (a : ℝ × ℕ → ℝ) {lead : ℝ × ℕ} {d : ℕ} {g : ℝ}
    (hmem : lead ∈ S) (ha : a lead ≠ 0) (hd : ∀ k ∈ S, k.2 ≤ d)
    (hord : ∀ k ∈ S.erase lead, k.1 + g ≤ lead.1 ∨ k.1 = lead.1 ∧ k.2 < lead.2) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ R T : ℝ, 1 ≤ R → M ≤ T → T ^ (d + 1) ≤ R ^ g →
      let y := ∑ k ∈ S, a k * (R ^ k.1 * T ^ k.2)
      (0 < y ↔ 0 < a lead) ∧ (y < 0 ↔ a lead < 0) ∧ y ≠ 0 := by
  let C : ℝ := ∑ k ∈ S.erase lead, |a k|
  let M := max 1 (2 * C / |a lead|)
  refine ⟨M, le_max_left _ _, fun R T hR hTM hstrip => ?_⟩
  have hT : 1 ≤ T := (le_max_left _ _ : 1 ≤ M).trans hTM
  have hapos : 0 < |a lead| := abs_pos.mpr ha
  have hc : C ≤ (|a lead| / 2) * T := by
    have hh : (2 * C) / |a lead| ≤ T := (le_max_right _ _ : _ ≤ M).trans hTM
    have hh' := (div_le_iff₀ hapos).mp hh
    linarith only [hh', mul_comm T |a lead|]
  let W := R ^ lead.1 * T ^ lead.2
  have hw : 0 < W := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _)
    (pow_pos (zero_lt_one.trans_le hT) _)
  let e : ℝ := ∑ k ∈ S.erase lead, a k * (R ^ k.1 * T ^ k.2)
  have he : |e| * T ≤ C * W := by
    calc
      _ ≤ (∑ k ∈ S.erase lead, |a k * (R ^ k.1 * T ^ k.2)|) * T :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (zero_le_one.trans hT)
      _ = ∑ k ∈ S.erase lead, |a k| * ((R ^ k.1 * T ^ k.2) * T) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hR) k.1)
          (pow_nonneg (zero_le_one.trans hT) k.2)), mul_assoc]
      _ ≤ ∑ k ∈ S.erase lead, |a k| * W := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left
          (strip_real_monomial_bound hR hT hstrip (hd k (Finset.mem_of_mem_erase hk)) (hord k hk))
          (abs_nonneg _)
      _ = C * W := (Finset.sum_mul ..).symm
  have hb : |e| ≤ |a lead * W| / 2 := by
    have h := he.trans (mul_le_mul_of_nonneg_right hc hw.le)
    rw [abs_mul, abs_of_pos hw]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hT)
    convert h using 1 <;> ring
  dsimp only
  rw [← Finset.sum_erase_add S (fun k => a k * (R ^ k.1 * T ^ k.2)) hmem]
  change (0 < e + a lead * W ↔ 0 < a lead) ∧
    (e + a lead * W < 0 ↔ a lead < 0) ∧ e + a lead * W ≠ 0
  rcases lt_or_gt_of_ne ha with han | hap
  · have hneg : a lead * W < 0 := mul_neg_of_neg_of_pos han hw
    rw [abs_of_neg hneg] at hb
    have hres : e + a lead * W < 0 := by linarith only [hneg, (abs_le.mp hb).2]
    simp [han, hres, not_lt_of_ge han.le, not_lt_of_ge hres.le, hres.ne]
  · have hpos : 0 < a lead * W := mul_pos hap hw
    rw [abs_of_pos hpos] at hb
    have hres : 0 < e + a lead * W := by linarith only [hpos, (abs_le.mp hb).1]
    simp [hap, hres, not_lt_of_ge hap.le, not_lt_of_ge hres.le, hres.ne']

theorem finite_positive_lower {ι : Type*} (S : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ S, 0 < v i) : ∃ g > 0, ∀ i ∈ S, g ≤ v i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg,hle⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    refine ⟨min (v i) g,lt_min (hv i (Finset.mem_insert_self _ _)) hg,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle j hj)

noncomputable def evaluatePowerSum (S : Finset (ℝ × ℕ)) (a : ℝ × ℕ → ℝ) (R T : ℝ) : ℝ :=
  ∑ k ∈ S, a k * (R ^ k.1 * T ^ k.2)

theorem constant_power_sign_on_strip (S : Finset (ℝ × ℕ)) (a : ℝ × ℕ → ℝ) {d : ℕ}
    (hd : ∀ i ∈ S, i.2 ≤ d) :
    ∃ g M c : ℝ, 0 < g ∧ 1 ≤ M ∧ ∀ R T : ℝ, 1 ≤ R → M ≤ T → T ^ (d+1) ≤ R ^ g →
      (0 < evaluatePowerSum S a R T ↔ 0 < c) ∧ (evaluatePowerSum S a R T < 0 ↔ c < 0) := by
  classical
  let U := S.filter (fun i => a i ≠ 0)
  have hrw (R T : ℝ) : evaluatePowerSum S a R T = evaluatePowerSum U a R T := by
    unfold evaluatePowerSum U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a i = 0 <;> simp [hi]
  by_cases hU : U.Nonempty
  · obtain ⟨j,hj,hjmax⟩ := Finset.exists_max_image U Prod.fst hU
    let W := U.filter (fun i => i.1 = j.1)
    have hW : W.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
    obtain ⟨k,hk,hkmax⟩ := Finset.exists_max_image W Prod.snd hW
    have hku := Finset.mem_filter.mp hk
    have hks := Finset.mem_filter.mp hku.1
    obtain ⟨g,hg,hgap⟩ := finite_positive_lower (U.filter (fun i => i.1 < k.1))
      (fun i => k.1-i.1) (fun i hi => sub_pos.mpr (Finset.mem_filter.mp hi).2)
    have hord : ∀ i ∈ U.erase k, i.1 + g ≤ k.1 ∨ i.1 = k.1 ∧ i.2 < k.2 := by
      intro i hi
      have hiu := Finset.mem_of_mem_erase hi
      have hf : i.1 ≤ k.1 := hku.2.symm ▸ hjmax i hiu
      rcases lt_or_eq_of_le hf with hlt | heq
      · exact Or.inl (le_sub_iff_add_le'.mp (hgap i (Finset.mem_filter.mpr ⟨hiu,hlt⟩)))
      · have hw : i ∈ W := Finset.mem_filter.mpr ⟨hiu, heq.trans hku.2⟩
        refine Or.inr ⟨heq, lt_of_le_of_ne (hkmax i hw) ?_⟩
        intro he
        exact (Finset.ne_of_mem_erase hi) (Prod.ext heq he)
    obtain ⟨M,hM,h⟩ := strip_power_sum_sign U a hku.1 hks.2
      (fun i hi => hd i (Finset.mem_of_mem_filter _ hi)) hord
    refine ⟨g,M,a k,hg,hM,fun R T hR hT hstrip => ?_⟩
    rw [hrw]
    exact ⟨(h R T hR hT hstrip).1,(h R T hR hT hstrip).2.1⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU] at hrw
    exact ⟨1,1,0,zero_lt_one,le_rfl,fun R T _ _ _ => by rw [hrw R T]; simp [evaluatePowerSum]⟩

theorem common_power_sign_strip {ι : Type*} [Fintype ι]
    (S : ι → Finset (ℝ × ℕ)) (a : ι → ℝ × ℕ → ℝ) {d : ℕ}
    (hd : ∀ j i, i ∈ S j → i.2 ≤ d) :
    ∃ g M : ℝ, 0 < g ∧ 1 ≤ M ∧ ∀ R T : ℝ, 1 ≤ R → M ≤ T → T ^ (d+1) ≤ R ^ g →
      ∀ j : ι,
        (0 < evaluatePowerSum (S j) (a j) R T ↔ 0 < evaluatePowerSum (S j) (a j) R M) ∧
        (evaluatePowerSum (S j) (a j) R T < 0 ↔ evaluatePowerSum (S j) (a j) R M < 0) := by
  classical
  choose g M c hg hM h using fun j => constant_power_sign_on_strip (S j) (a j) (hd j)
  obtain ⟨g₀,hg₀,hgle⟩ := finite_positive_lower (Finset.univ : Finset ι) g (fun j _ => hg j)
  obtain ⟨m,hm⟩ := (Set.finite_range M).bddAbove
  let N := max 1 m
  have hN : 1 ≤ N := le_max_left _ _
  refine ⟨g₀,N,hg₀,hN,fun R T hR hNT hstrip j => ?_⟩
  have hMN : M j ≤ N := (hm (Set.mem_range_self j)).trans (le_max_right _ _)
  have hs := hstrip.trans (Real.rpow_le_rpow_of_exponent_le hR (hgle j (Finset.mem_univ _)))
  have hsN : N ^ (d+1) ≤ R ^ g j :=
    (pow_le_pow_left₀ (zero_le_one.trans hN) hNT _).trans hs
  have hT := h j R T hR (hMN.trans hNT) hs
  have hbase := h j R N hR hMN hsN
  exact ⟨hT.1.trans hbase.1.symm, hT.2.trans hbase.2.symm⟩

end Mo244098

-- The signs give a power gain at fixed and growing sublevel thresholds.
namespace Mo244098

open Filter
open scoped BigOperators Topology

theorem regroup_weighted_sum {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (key : ι → κ) (c : ι → ℝ) (m : κ → ℝ) (hmap : ∀ i ∈ S, key i ∈ T) :
    (∑ k ∈ T, (∑ i ∈ S.filter (fun i => key i = k), c i) * m k) =
      ∑ i ∈ S, c i * m (key i) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := T) hmap]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem eval_three_sum (q : MvPolynomial (Fin 3) ℝ) (R T z : ℝ) :
    MvPolynomial.eval ![R,T,z] q =
      ∑ d ∈ q.support, q.coeff d * (R ^ d 0 * T ^ d 1 * z ^ d 2) := by
  classical
  change MvPolynomial.eval₂ (RingHom.id ℝ) (![R,T,z] : Fin 3 → ℝ) q = _
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_congr rfl
  intro d _
  simp only [RingHom.id_apply]
  change q.coeff d * d.prod (fun i m => (![R,T,z] : Fin 3 → ℝ) i ^ m) = _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_three, mul_assoc]

def SignCertificate (H : ℝ → ℝ → ℝ) (Q : Finset (MvPolynomial (Fin 3) ℝ)) : Prop :=
  ∀ R T z R' T' z' : ℝ, 0 ≤ z → 0 ≤ z' →
    (∀ q ∈ Q, sameSigns (MvPolynomial.eval ![R,T,z] q) (MvPolynomial.eval ![R',T',z'] q)) →
    (H R T ≤ z ↔ H R' T' ≤ z')

theorem fixed_level_gain_from_certificate (H : ℝ → ℝ → ℝ)
    (Q : Finset (MvPolynomial (Fin 3) ℝ)) (hQ : SignCertificate H Q) (a : ℝ)
    (hlim : ∀ T : ℝ, Tendsto (fun R : ℝ => R ^ (-a) * H R T) atTop (𝓝 0)) :
    ∃ b : ℚ, (b : ℝ) < a ∧ ∀ T : ℝ, ∀ᶠ R : ℝ in atTop, H R T ≤ R ^ (b : ℝ) := by
  classical
  let key (d : Fin 3 →₀ ℕ) : ℕ × ℕ := (d 0, d 2)
  let S := Q.biUnion (fun q => q.support.image key)
  let C (T : ℝ) (q : ↥Q) (k : ℕ × ℕ) :=
    ∑ d ∈ q.val.support.filter (fun d => key d = k), q.val.coeff d * T ^ d 1
  have heval (q : ↥Q) (R T z : ℝ) : (∑ k ∈ S, C T q k * (R ^ k.1 * z ^ k.2)) =
      MvPolynomial.eval ![R,T,z] q.val := by
    have hk (d : Fin 3 →₀ ℕ) (hd : d ∈ q.val.support) : key d ∈ S :=
      Finset.mem_biUnion.mpr ⟨q.val,q.property,Finset.mem_image_of_mem key hd⟩
    rw [eval_three_sum, show (∑ k ∈ S, C T q k * (R ^ k.1 * z ^ k.2)) =
        ∑ d ∈ q.val.support, (q.val.coeff d * T ^ d 1) * (R ^ d 0 * z ^ d 2)
      from regroup_weighted_sum _ _ key _ _ hk]
    apply Finset.sum_congr rfl
    intro d _
    ring
  refine fixed_level_power_gain_of_sign_presentation S a H C (fun T R z z' _ hz hz' h => ?_) hlim
  apply hQ R T z R T z' hz hz'
  intro q hq
  simpa only [heval ⟨q,hq⟩] using h ⟨q,hq⟩

theorem eventual_gain_from_certificate (H : ℝ → ℝ → ℝ)
    (Q : Finset (MvPolynomial (Fin 3) ℝ)) (hQ : SignCertificate H Q) (a : ℝ)
    (hlim : ∀ T : ℝ, Tendsto (fun R : ℝ => R ^ (-a) * H R T) atTop (𝓝 0)) :
    ∃ b δ : ℝ, b < a ∧ 0 < δ ∧ ∀ᶠ R : ℝ in atTop, H R (R ^ δ) ≤ R ^ b := by
  classical
  obtain ⟨bq,hb,hfixed⟩ := fixed_level_gain_from_certificate H Q hQ a hlim
  let b : ℝ := (bq : ℝ)
  let key (d : Fin 3 →₀ ℕ) : ℝ × ℕ := ((d 0 : ℝ) + b * (d 2 : ℝ), d 1)
  let S (q : ↥Q) := q.val.support.image key
  let C (q : ↥Q) (k : ℝ × ℕ) := ∑ d ∈ q.val.support.filter (fun d => key d = k), q.val.coeff d
  have heval (q : ↥Q) (R T : ℝ) (hR : 0 < R) :
      evaluatePowerSum (S q) (C q) R T = MvPolynomial.eval ![R,T,R ^ b] q.val := by
    have hmap (d : Fin 3 →₀ ℕ) (hd : d ∈ q.val.support) : key d ∈ S q :=
      Finset.mem_image_of_mem key hd
    rw [evaluatePowerSum, eval_three_sum, show (∑ k ∈ S q, C q k * (R ^ k.1 * T ^ k.2)) =
        ∑ d ∈ q.val.support, q.val.coeff d * (R ^ (key d).1 * T ^ (key d).2)
      from regroup_weighted_sum _ _ key _ _ hmap]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [key]
    rw [Real.rpow_add hR, Real.rpow_natCast, Real.rpow_mul hR.le, Real.rpow_natCast]
    ring
  let D := Q.sup (fun q => q.support.sup (fun d => d 1))
  have hD (q : ↥Q) (k : ℝ × ℕ) (hk : k ∈ S q) : k.2 ≤ D := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.le_sup (f := fun d => d 1) hd).trans
      (Finset.le_sup (f := fun q => q.support.sup (fun d => d 1)) q.property)
  obtain ⟨g,M,hg,hM,hstrip⟩ := common_power_sign_strip S C hD
  let δ := g / ((D : ℝ)+1)
  have hDpos : 0 < (D : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hg hDpos
  refine ⟨b,δ,hb,hδ,?_⟩
  filter_upwards [hfixed M, (tendsto_rpow_atTop hδ).eventually_ge_atTop M,
    eventually_ge_atTop (1 : ℝ)] with R hfix hT hR
  have hR0 := zero_lt_one.trans_le hR
  have hpow : (R ^ δ) ^ (D+1) = R ^ g := by
    have he : δ * ((D : ℝ)+1) = g := div_mul_cancel₀ _ hDpos.ne'
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, Nat.cast_add, Nat.cast_one, he]
  have hnon : 0 ≤ R ^ b := Real.rpow_nonneg hR0.le _
  apply (hQ R (R ^ δ) (R ^ b) R M (R ^ b) hnon hnon ?_).mpr hfix
  intro q hq
  simpa only [sameSigns, heval ⟨q,hq⟩ _ _ hR0] using
    hstrip R (R ^ δ) hR hT hpow.le ⟨q,hq⟩

end Mo244098


open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Mo244098

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def outer {n : ℕ} (R : ℝ) : Set (E n) :=
  {x | R ≤ ‖x‖}

def truncatedShell {n : ℕ} (P : E n → ℝ) (R T : ℝ) : Set (E n) :=
  {x | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R ∧ -T ≤ P x}

theorem tendsto_integral_outer_zero {n : ℕ} {g : E n → ℝ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in outer R, g x) atTop (𝓝 0) := by
  have hm (R : ℝ) : MeasurableSet (outer (n := n) R) :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hanti : Antitone (outer (n := n)) :=
    fun _ _ h _ hx => h.trans hx
  have hEmpty : (⋂ R : ℝ, outer (n := n) R) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h : ‖x‖ + 1 ≤ ‖x‖ := (mem_iInter.mp hx) (‖x‖+1)
    linarith
  have h := tendsto_setIntegral_of_antitone (f := g) hm hanti ⟨0, hg.integrableOn⟩
  rw [hEmpty] at h
  simpa only [setIntegral_empty] using h

theorem tendsto_weighted_truncatedShell_zero {n : ℕ} {P : E n → ℝ}
    (hP : Continuous P) {s : ℝ} (hs : 0 ≤ s)
    (hg : Integrable (fun x => ‖x‖ ^ s * Real.exp (P x))) (T : ℝ) :
    Tendsto (fun R : ℝ => R ^ s * volume.real (truncatedShell P R T)) atTop (𝓝 0) := by
  let g : E n → ℝ := fun x => ‖x‖ ^ s * Real.exp (P x)
  have hg0 (x : E n) : 0 ≤ g x :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  have hlim := (tendsto_integral_outer_zero hg).const_mul (Real.exp T)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (Real.rpow_nonneg hR _) ENNReal.toReal_nonneg
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    let S := truncatedShell P R T
    have hm : MeasurableSet S :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        ((isOpen_lt continuous_norm continuous_const).measurableSet.inter
          (isClosed_le continuous_const hP).measurableSet)
    have hsub : S ⊆ Metric.closedBall 0 (2 * R) := by
      intro x hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2.1.le
    have hf : volume S < ⊤ :=
      (measure_mono hsub).trans_lt measure_closedBall_lt_top
    letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hf.ne
    have hlow : Real.exp (-T) * R ^ s * volume.real S ≤ ∫ x in S, g x := by
      calc
        _ = ∫ _ in S, Real.exp (-T) * R ^ s := by simp [mul_comm]
        _ ≤ _ := by
          apply integral_mono_ae (integrable_const _) hg.integrableOn
          change ∀ᵐ x ∂volume.restrict S, Real.exp (-T) * R ^ s ≤ g x
          apply (ae_restrict_iff' hm).mpr
          exact Eventually.of_forall fun x hx => by
            rw [mul_comm]
            exact mul_le_mul (Real.rpow_le_rpow hR hx.1 hs) (Real.exp_le_exp.mpr hx.2.2)
              (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
    have hincl : S ⊆ outer R := fun _ hx => hx.1
    have hUpper : ∫ x in S, g x ≤ ∫ x in outer R, g x :=
      setIntegral_mono_set hg.integrableOn (Eventually.of_forall hg0) hincl.eventuallyLE
    calc
      R ^ s * volume.real (truncatedShell P R T) =
          Real.exp T * (Real.exp (-T) * R ^ s * volume.real S) := by
        dsimp only [S]
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow.trans hUpper) (Real.exp_pos _).le


end Mo244098


open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Mo244098

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def radius (k : ℕ) : ℝ := 2 ^ k

def shell {n : ℕ} (k : ℕ) : Set (Space n) :=
  {x | radius k ≤ ‖x‖ ∧ ‖x‖ < radius (k+1)}

theorem radius_one_le (k : ℕ) : 1 ≤ radius k := by
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem radius_pos (k : ℕ) : 0 < radius k :=
  zero_lt_one.trans_le (radius_one_le k)

theorem radius_next (k : ℕ) : radius (k+1) = 2 * radius k := by
  simp [radius, pow_succ, mul_comm]

theorem shell_subset_ball {n : ℕ} (k : ℕ) :
    shell (n := n) k ⊆ Metric.closedBall 0 (radius (k+1)) := by
  intro x hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2.le

theorem shell_cover {n : ℕ} (x : Space n) :
    x ∈ Metric.closedBall (0 : Space n) 1 ∨ ∃ k, x ∈ shell k := by
  by_cases hx : ‖x‖ ≤ 1
  · left
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  · right
    exact exists_nat_pow_near (le_of_lt (lt_of_not_ge hx))
      (by norm_num : (1 : ℝ) < 2)

theorem integrableOn_dyadic_majorant {n : ℕ} {g : Space n → ℝ}
    (hg : Continuous g) (A : ℕ → Set (Space n)) (hA : ∀ k, A k ⊆ shell k)
    {B D u v : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hdecay : u + v < 0)
    (hf : ∀ k x, x ∈ A k → ‖g x‖ ≤ B * radius k ^ u)
    (hvol : ∀ k, volume.real (A k) ≤ D * radius k ^ v) :
    IntegrableOn g (⋃ k, A k) := by
  have hsubset (k : ℕ) : A k ⊆ Metric.closedBall 0 (radius (k+1)) :=
    (hA k).trans (shell_subset_ball k)
  have hi (k : ℕ) : IntegrableOn g (A k) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set (hsubset k)
  apply integrableOn_iUnion_of_summable_integral_norm hi
  have hratio : 0 ≤ (2 : ℝ) ^ (u+v) := Real.rpow_nonneg (by norm_num) _
  have hratio' : (2 : ℝ) ^ (u+v) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hdecay
  refine ((summable_geometric_of_lt_one hratio hratio').mul_left (B * D)).of_nonneg_of_le
    (fun k => integral_nonneg (fun x => norm_nonneg _)) (fun k => ?_)
  have hfinite : volume (A k) < ⊤ :=
    (measure_mono (hsubset k)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hbound : ‖∫ x in A k, ‖g x‖‖ ≤ (B * radius k ^ u) * volume.real (A k) :=
    norm_setIntegral_le_of_norm_le_const (μ := volume) hfinite
      (fun x hx => by simpa only [norm_norm] using hf k x hx)
  rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))] at hbound
  calc
    _ ≤ (B * radius k ^ u) * volume.real (A k) := hbound
    _ ≤ (B * radius k ^ u) * (D * radius k ^ v) :=
      mul_le_mul_of_nonneg_left (hvol k)
        (mul_nonneg hB (Real.rpow_nonneg (radius_pos k).le _))
    _ = (B * D) * (radius k ^ u * radius k ^ v) := by ring
    _ = (B * D) * ((2 : ℝ) ^ (u + v)) ^ k := by
      rw [← Real.rpow_add (radius_pos k)]
      congr 1
      unfold radius
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

theorem exp_neg_power_bound {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 1 ≤ r →
      Real.exp (-(r ^ δ)) ≤ D * r ^ (-L) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (L / δ)
  refine ⟨(m.factorial : ℝ), by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hfact : 0 < (m.factorial : ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp (r ^ δ) (Real.rpow_nonneg hr0.le _) m
  have hexp :=
    (div_le_iff₀ hfact).mp h
  have hm' : L ≤ δ * (m : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hm
  have hpow : r ^ L ≤ (r ^ δ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hr hm'
  have hcompare : r ^ L / (m.factorial : ℝ) ≤ Real.exp (r ^ δ) :=
    (div_le_iff₀ hfact).mpr (hpow.trans hexp)
  rw [Real.exp_neg, Real.rpow_neg hr0.le, ← div_eq_mul_inv]
  simpa only [one_div, inv_div] using
    one_div_le_one_div_of_le (div_pos (Real.rpow_pos_of_pos hr0 L) hfact) hcompare

theorem integrable_of_truncated_shell_bound {n : ℕ} {P : Space n → ℝ}
    (hP : Continuous P) (hp : ∀ x, P x ≤ 0) {t δ η C : ℝ}
    (ht : 0 ≤ t) (hδ : 0 < δ) (hη : 0 < η) (hC : 0 ≤ C)
    (hvol : ∀ k, volume.real (shell (n := n) k ∩ {x | -(radius k ^ δ) ≤ P x})
      ≤ C * radius k ^ (-(t+η))) :
    Integrable (fun x => ‖x‖ ^ t * Real.exp (P x)) := by
  let g : Space n → ℝ := fun x => ‖x‖ ^ t * Real.exp (P x)
  have hg : Continuous g := ((Real.continuous_rpow_const ht).comp continuous_norm).mul hP.rexp
  have hg0 (x : Space n) : 0 ≤ g x := by
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  let low (k : ℕ) : Set (Space n) := shell k ∩ {x | -(radius k ^ δ) ≤ P x}
  let high (k : ℕ) : Set (Space n) := shell k ∩ {x | P x < -(radius k ^ δ)}
  have hrad (k : ℕ) (x : Space n) (hx : x ∈ shell k) :
      ‖x‖ ^ t ≤ (2 : ℝ) ^ t * radius k ^ t := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (radius_pos k).le, ← radius_next]
    exact Real.rpow_le_rpow (norm_nonneg _) hx.2.le ht
  have hlo : IntegrableOn g (⋃ k, low k) :=
    integrableOn_dyadic_majorant hg low (fun _ => inter_subset_left)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t) hC (by linarith : t + -(t + η) < 0)
      (fun k x hx => by
        rw [Real.norm_of_nonneg (hg0 x)]
        calc
          g x ≤ ‖x‖ ^ t * 1 := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (hp x))
            exact Real.rpow_nonneg (norm_nonneg _) _
          _ ≤ _ := by simpa only [mul_one] using hrad k x hx.1)
      hvol
  obtain ⟨D, hD, hb⟩ := exp_neg_power_bound hδ (t + n + 1)
  let V : ℝ := volume.real (Metric.ball (0 : Space n) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hball (k : ℕ) : volume.real (high k) ≤ (2 ^ n * V) * radius k ^ (n : ℝ) := by
    calc
      _ ≤ volume.real (Metric.closedBall (0 : Space n) (radius (k+1))) :=
        measureReal_mono
          ((inter_subset_left : high k ⊆ shell k).trans (shell_subset_ball k))
          measure_closedBall_lt_top.ne
      _ = (2 ^ n * V) * radius k ^ (n : ℝ) := by
        rw [Measure.addHaar_real_closedBall volume 0 (radius_pos (k+1)).le,
          finrank_euclideanSpace_fin, radius_next, mul_pow, Real.rpow_natCast]
        dsimp [V]
        ring
  have hhi : IntegrableOn g (⋃ k, high k) :=
    integrableOn_dyadic_majorant hg high (fun _ => inter_subset_left)
      (show 0 ≤ (2 : ℝ) ^ t * D from mul_nonneg (Real.rpow_nonneg (by norm_num) _) hD)
      (show 0 ≤ (2 : ℝ) ^ n * V by positivity)
      (by linarith : (t + -(t + (n : ℝ) + 1)) + (n : ℝ) < 0)
      (fun k x hx => by
        rw [Real.norm_of_nonneg (hg0 x)]
        calc
          g x ≤ ((2 : ℝ) ^ t * radius k ^ t) * (D * radius k ^ (-(t+n+1))) :=
            mul_le_mul (hrad k x hx.1)
              ((Real.exp_le_exp.mpr hx.2.le).trans (hb _ (radius_one_le k)))
              (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (Real.rpow_nonneg (radius_pos k).le _))
          _ = ((2 : ℝ) ^ t * D) * (radius k ^ t * radius k ^ (-(t+n+1))) := by ring
          _ = _ := by rw [← Real.rpow_add (radius_pos k)])
      hball
  have hlocal : IntegrableOn g (Metric.closedBall 0 1) :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [← integrableOn_univ]
  refine ((hlocal.union hlo).union hhi).mono_set ?_
  intro x _
  rcases shell_cover x with hx | ⟨k, hx⟩
  · exact Or.inl (Or.inl hx)
  · rcases le_or_gt (-(radius k ^ δ)) (P x) with h | h
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hx, h⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨k, hx, h⟩)

theorem moment_improves_from_shell_decay {n : ℕ} {P : Space n → ℝ}
    (hP : Continuous P) (hp : ∀ x, P x ≤ 0) {s δ η C : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (hη : 0 < η) (hC : 0 ≤ C)
    (hvol : ∀ᶠ R : ℝ in Filter.atTop,
      volume.real {x : Space n | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R ∧ -(R ^ δ) ≤ P x}
        ≤ C * R ^ (-(s+η))) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun x => ‖x‖ ^ (s+ε) * Real.exp (P x)) := by
  obtain ⟨Rbase, hbase⟩ := Filter.eventually_atTop.mp hvol
  let R0 := max 1 Rbase
  have hR0 : 1 ≤ R0 := le_max_left _ _
  let V : ℝ := volume.real (Metric.closedBall (0 : Space n) (2 * R0))
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let D := max C (V * R0 ^ (s+η))
  have hD : 0 ≤ D := hC.trans (le_max_left _ _)
  have hbound (k : ℕ) :
      volume.real (shell k ∩ {x | -(radius k ^ δ) ≤ P x})
        ≤ D * radius k ^ (-(s+η)) := by
    by_cases hr : R0 ≤ radius k
    · rw [show shell (n := n) k ∩ {x | -(radius k ^ δ) ≤ P x} =
          {x | radius k ≤ ‖x‖ ∧ ‖x‖ < 2 * radius k ∧ -(radius k ^ δ) ≤ P x} by
          ext x
          simp only [Set.mem_inter_iff, shell, Set.mem_setOf_eq, radius_next, and_assoc]]
      exact (hbase _ ((le_max_right (1 : ℝ) Rbase).trans hr)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C _) (Real.rpow_nonneg (radius_pos k).le _))
    · have hsub : shell (n := n) k ∩ {x | -(radius k ^ δ) ≤ P x} ⊆
          Metric.closedBall 0 (2 * R0) := by
        intro x hx
        have he := hx.1.2
        rw [radius_next] at he
        have hh : ‖x‖ ≤ 2 * R0 := he.le.trans (by linarith only [le_of_not_ge hr])
        simpa only [Metric.mem_closedBall, dist_zero_right] using hh
      have hmono : radius k ^ (s+η) ≤ R0 ^ (s+η) :=
        Real.rpow_le_rpow (radius_pos k).le (le_of_not_ge hr) (add_nonneg hs hη.le)
      have hrpow : 0 ≤ radius k ^ (-(s+η)) := Real.rpow_nonneg (radius_pos k).le _
      calc
        _ ≤ V := measureReal_mono hsub measure_closedBall_lt_top.ne
        _ = (V * radius k ^ (s+η)) * radius k ^ (-(s+η)) := by
          rw [mul_assoc, ← Real.rpow_add (radius_pos k), add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ (V * R0 ^ (s+η)) * radius k ^ (-(s+η)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hV) hrpow
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C _) hrpow
  refine ⟨η/2, half_pos hη, ?_⟩
  apply integrable_of_truncated_shell_bound hP hp (by linarith : 0 ≤ s+η/2) hδ (half_pos hη) hD
  intro k
  simpa only [show (s+η/2)+(η/2) = s+η by ring] using hbound k

theorem choose_moment_exponents (n : ℕ) (s b : ℝ) (hb : b < -(n : ℝ) - s) :
    ∃ θ η : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < η ∧ (n : ℝ) + θ*b = -(s+η) := by
  have hC : Continuous (fun θ : ℝ => (n : ℝ) + θ * b) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hc1 : (n : ℝ) + 1 * b < -s := by linarith only [hb]
  have hm : ∀ᶠ θ : ℝ in 𝓝 1, (n : ℝ) + θ * b < -s :=
    hC.continuousAt.eventually (Iio_mem_nhds hc1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hm
  let d : ℝ := min (r/2) (1/2)
  have hd0 : 0 < d := lt_min (half_pos hr) (by norm_num)
  have hd1 : d ≤ 1/2 := min_le_right _ _
  have hdr : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let θ : ℝ := 1 - d
  have hθ : θ ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hh : θ - 1 = -d := by simp [θ]
    rw [hh, abs_neg, abs_of_pos hd0]
    exact hdr
  have hθb : (n : ℝ) + θ*b < -s := hball hθ
  refine ⟨θ,-s-(n : ℝ)-θ*b, ?_, ?_, by linarith only [hθb], by ring⟩
  · dsimp only [θ]
    linarith only [hd1]
  · dsimp only [θ]
    exact sub_lt_self _ hd0

theorem moment_improves_from_proxy_exponent {n : ℕ} {P : Space n → ℝ}
    (hP : Continuous P) (hp : ∀ x, P x ≤ 0) {s b δ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (hb : b < -(n : ℝ) - s)
    (hvol : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      volume.real {x : Space n | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R ∧ -(R ^ δ) ≤ P x}
        ≤ C * R ^ ((n : ℝ) + θ*b)) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun x => ‖x‖ ^ (s+ε) * Real.exp (P x)) := by
  obtain ⟨θ,η,hθ0,hθ1,hη,hexp⟩ := choose_moment_exponents n s b hb
  obtain ⟨C,hC,hbound⟩ := hvol θ hθ0 hθ1
  exact moment_improves_from_shell_decay hP hp hs hδ hη hC (by simpa only [hexp] using hbound)

end Mo244098

namespace Mo244098

open Set MeasureTheory Filter TarskiProof
open scoped Topology

theorem polynomial_moment_open {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ x : Fin n → ℝ, MvPolynomial.eval x p ≤ 0)
    (s : ℝ) (hs : 0 ≤ s)
    (hg : Integrable (fun x : E n => ‖x‖ ^ s * Real.exp (MvPolynomial.eval (fun i => x i) p))) :
    ∃ ε : ℝ, 0 < ε ∧
      Integrable (fun x : E n => ‖x‖ ^ (s+ε) * Real.exp (MvPolynomial.eval (fun i => x i) p)) := by
  let P : E n → ℝ := fun x => MvPolynomial.eval (fun i => x i) p
  have hP : Continuous P :=
    (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i)
  obtain ⟨Q,hLower,hUpper,hSigns⟩ := shellProxy_certificate p
  have hCert : SignCertificate (shellProxy p) Q := by
    intro R T z R' T' z' hz hz' h
    exact hSigns R T z R' T' z' hz hz' fun q hq => realSign_eq_of_order_tests (h q hq)
  let a : ℝ := -(n : ℝ) - s
  have hlim (T : ℝ) : Tendsto (fun R : ℝ => R ^ (-a) * shellProxy p R T) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_weighted_truncatedShell_zero hP hs hg T) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact mul_nonneg (Real.rpow_nonneg hR _) (hLower R T).1
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR0 := zero_lt_one.trans_le hR
      change R ^ (-a) * shellProxy p R T ≤ R ^ s * volume.real (physicalShell p R T)
      rw [physicalShell_volume p hR0, ← mul_assoc]
      have he : -a = s + (n : ℝ) := by dsimp only [a]; ring
      rw [he, Real.rpow_add hR0, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (hLower R T).2
        (mul_nonneg (Real.rpow_nonneg hR0.le _) (pow_nonneg hR0.le _))
  obtain ⟨b,δ,hb,hδ,hgain⟩ := eventual_gain_from_certificate _ Q hCert a hlim
  apply moment_improves_from_proxy_exponent hP (fun x => hp (fun i => x i)) hs hδ hb
  intro θ hθ0 hθ1
  obtain ⟨C,hC,hupper⟩ := hUpper θ hθ0 hθ1
  refine ⟨C,hC,?_⟩
  filter_upwards [hgain, eventually_ge_atTop (1 : ℝ)] with R hRgain hR
  have hR0 := zero_lt_one.trans_le hR
  change volume.real (physicalShell p R (R ^ δ)) ≤ C * R ^ ((n : ℝ) + θ*b)
  rw [physicalShell_volume p hR0]
  have hnorm := hupper R (R ^ δ)
  have hpow := Real.rpow_le_rpow (hLower R (R ^ δ)).1 hRgain hθ0.le
  calc
    _ ≤ R ^ n * (C * (R ^ b) ^ θ) :=
      mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hpow hC))
        (pow_nonneg hR0.le _)
    _ = _ := by
      rw [mul_comm θ b, Real.rpow_add hR0, Real.rpow_natCast, Real.rpow_mul hR0.le]
      ring

end Mo244098

theorem OMA.solution : type_of% @OMA.S_mo_244098.main := by
  intro n p _ _ hp s hs hg
  exact Mo244098.polynomial_moment_open p hp s hs hg
