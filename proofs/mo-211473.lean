import OMAStatements.S_mo_211473

/- References:
David Handelman, Paths in Pascal's triangle; or balanced 0-1 initial segments, 2015, https://mathoverflow.net/questions/211473
-/

namespace TerminalSample

open Finset OMA.S_mo_211473

abbrev Word (N : ℕ) := Fin (2 * N) → Bool

noncomputable def mass (N : ℕ) (P : Word N → Prop) : ℚ :=
  (Nat.card {w // P w} : ℚ) / 4 ^ N

theorem mass_eq_filter (N : ℕ) (P : Word N → Prop) [DecidablePred P] :
    mass N P = ((univ.filter P).card : ℚ) / 4^N := by
  rw [mass, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem mass_congr {N : ℕ} {P Q : Word N → Prop} (h : ∀ w, P w ↔ Q w) :
    mass N P = mass N Q := by
  rw [mass, mass, Nat.card_congr ((Equiv.refl (Word N)).subtypeEquiv h)]

theorem mass_nonneg {N : ℕ} (P : Word N → Prop) : 0 ≤ mass N P := by
  unfold mass
  positivity

theorem card_word (N : ℕ) : Fintype.card (Word N) = 4 ^ N := by
  simp [pow_mul]

theorem mass_true (N : ℕ) : mass N (fun _ => True) = 1 := by
  rw [mass_eq_filter, filter_true_of_mem (by simp)]
  change (Fintype.card (Word N) : ℚ) / 4 ^ N = 1
  rw [card_word, Nat.cast_pow]
  exact div_self (by positivity)

def splitIndex {N a : ℕ} (ha : a ≤ N) : Fin (2*a) ⊕ Fin (2*(N-a)) ≃ Fin (2*N) :=
  finSumFinEquiv.trans (finCongr (by omega))

def splitWord {N a : ℕ} (ha : a ≤ N) : Word N ≃ Word a × Word (N-a) :=
  (Equiv.arrowCongr (splitIndex ha).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem mass_split {N a : ℕ} (ha : a ≤ N) (P : Word a → Prop) (Q : Word (N-a) → Prop) :
    mass N (fun w => P (splitWord ha w).1 ∧ Q (splitWord ha w).2) =
      mass a P * mass (N-a) Q := by
  have hc := Nat.card_congr
    (((splitWord ha).subtypeEquiv (p := fun w => P (splitWord ha w).1 ∧ Q (splitWord ha w).2)
      (q := fun v => P v.1 ∧ Q v.2) (fun _ => Iff.rfl)).trans Equiv.subtypeProdEquivProd)
  rw [Nat.card_prod] at hc
  simp only [mass, hc, Nat.cast_mul]
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le ha]

def ones {N : ℕ} (w : Word N) (s : ℕ) : ℕ :=
  (univ.filter fun i : Fin (2*N) => i.val < 2*s ∧ w i = true).card

theorem ones_split {N a : ℕ} (ha : a ≤ N) (w : Word N) (s : ℕ) :
    ones w s = ones (splitWord ha w).1 s + ones (splitWord ha w).2 (s-a) := by
  simp only [ones, Finset.card_filter]
  rw [Fintype.sum_equiv (splitIndex ha).symm _
    (fun i => if ((splitIndex ha) i).val < 2*s ∧ w ((splitIndex ha) i) = true
      then (1 : ℕ) else 0) (by simp), Fintype.sum_sum_type]
  congr 1
  apply sum_congr rfl
  intro i _
  have hv : ((splitIndex ha) (Sum.inr i)).val = 2*a + i.val := rfl
  have hlt : ((splitIndex ha) (Sum.inr i)).val < 2*s ↔ i.val < 2*(s-a) := by
    rw [hv]
    omega
  have hw : (splitWord ha w).2 i = w ((splitIndex ha) (Sum.inr i)) := rfl
  simp only [hlt, hw]

theorem ones_zero {N : ℕ} (w : Word N) : ones w 0 = 0 := by simp [ones]

theorem ones_full {N s : ℕ} (w : Word N) (h : N ≤ s) :
    ones w s = (univ.filter fun i : Fin (2*N) => w i = true).card := by
  unfold ones
  congr 1
  apply Finset.filter_congr
  intro i _
  have hi := i.isLt
  simp [show i.val < 2*s by omega]

theorem balanced_prefix {N a s : ℕ} (ha : a ≤ N) (hs : s ≤ a) (w : Word N) :
    BalancedAt w s ↔ BalancedAt (splitWord ha w).1 s := by
  change ones w s = s ↔ ones (splitWord ha w).1 s = s
  rw [ones_split ha, Nat.sub_eq_zero_of_le hs, ones_zero, add_zero]

theorem balanced_suffix {N a s : ℕ} (ha : a ≤ N) (hs : a ≤ s) (w : Word N)
    (h : BalancedAt (splitWord ha w).1 a) :
    BalancedAt w s ↔ BalancedAt (splitWord ha w).2 (s-a) := by
  change ones (splitWord ha w).1 a = a at h
  change ones w s = s ↔ ones (splitWord ha w).2 (s-a) = s-a
  rw [ones_split ha, ones_full _ hs, ← ones_full _ (le_refl a), h]
  omega

noncomputable def ret (a : ℕ) : ℚ := (a.centralBinom : ℚ) / 4^a

theorem ret_nonneg (a : ℕ) : 0 ≤ ret a := by
  unfold ret
  positivity

theorem mass_balanced_full (a : ℕ) : mass a (fun w => BalancedAt w a) = ret a := by
  classical
  let e : Word a ≃ Finset (Fin (2*a)) :=
    { toFun := fun w => univ.filter (fun i => w i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := by
        intro w
        funext i
        cases h : w i <;> simp [h]
      right_inv := by
        intro s
        ext i
        simp }
  have hb (w : Word a) : BalancedAt w a ↔ (e w).card = a := by
    change ones w a = a ↔ _
    simp [ones_full _ (le_refl a), e]
  have hc := Nat.card_congr
    (e.subtypeEquiv (p := fun w => BalancedAt w a) (q := fun s => s.card = a) hb)
  rw [Nat.card_eq_fintype_card (α := {s : Finset (Fin (2*a)) // s.card = a}),
    Fintype.card_finset_len, Fintype.card_fin] at hc
  rw [mass, ret, hc, Nat.centralBinom]

theorem mass_balanced {N s : ℕ} (hs : s ≤ N) :
    mass N (fun w => BalancedAt w s) = ret s := by
  calc
    _ = mass N (fun w => BalancedAt (splitWord hs w).1 s ∧ True) :=
      mass_congr (fun w => by simpa using balanced_prefix hs le_rfl w)
    _ = _ := by rw [mass_split hs (fun w => BalancedAt w s) (fun _ => True),
      mass_balanced_full, mass_true, mul_one]

theorem mass_false (N : ℕ) : mass N (fun _ => False) = 0 := by
  rw [mass_eq_filter, filter_false]
  simp

theorem mass_partition {ι : Type} [Fintype ι] {N : ℕ} (P : ι → Word N → Prop)
    (h : ∀ w i j, P i w → P j w → i = j) :
    mass N (fun w => ∃ i, P i w) = ∑ i, mass N (P i) := by
  classical
  let f (i : ι) : Finset (Word N) := univ.filter (P i)
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hi hj
    exact hij (h w i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have he : univ.filter (fun w => ∃ i, P i w) = univ.biUnion f := by
    ext w
    simp [f]
  have hm (i : ι) : mass N (P i) = ((f i).card : ℚ) / 4^N := mass_eq_filter N (P i)
  simp_rw [hm]
  rw [← sum_div, ← Nat.cast_sum, ← card_biUnion hd, mass_eq_filter, he]

def First {N k : ℕ} (s : Fin k → ℕ) (i : Fin k) (w : Word N) : Prop :=
  BalancedAt w (s i) ∧ ∀ j < i, ¬ BalancedAt w (s j)

theorem first_exists {N k : ℕ} (s : Fin k → ℕ) (w : Word N) :
    (∃ i, BalancedAt w (s i)) ↔ ∃ i, First s i w := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    let f : Finset (Fin k) := univ.filter (fun j => BalancedAt w (s j))
    obtain ⟨j, hj, hmin⟩ := exists_min_image f id ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    exact ⟨j, (mem_filter.mp hj).2, fun l hl hb =>
      (not_le_of_gt hl) (hmin l (mem_filter.mpr ⟨mem_univ l, hb⟩))⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.1⟩

theorem first_unique {N k : ℕ} {s : Fin k → ℕ} {w : Word N} {i j : Fin k}
    (hi : First s i w) (hj : First s j w) : i = j :=
  le_antisymm (le_of_not_gt fun h => hi.2 j h hj.1) (le_of_not_gt fun h => hj.2 i h hi.1)

theorem first_prefix {N k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) {i : Fin k}
    (ha : s i ≤ N) (w : Word N) :
    First s i w ↔ First s i (splitWord ha w).1 := by
  unfold First
  constructor <;> intro ⟨hb, hh⟩
  · exact ⟨(balanced_prefix ha le_rfl w).mp hb, fun j hj h =>
      hh j hj ((balanced_prefix ha (hs hj).le w).mpr h)⟩
  · exact ⟨(balanced_prefix ha le_rfl w).mpr hb, fun j hj h =>
      hh j hj ((balanced_prefix ha (hs hj).le w).mp h)⟩

theorem first_inter {N k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s)
    (hN : ∀ i, s i ≤ N) (i j : Fin k) :
    mass N (fun w => First s i w ∧ BalancedAt w (s j)) =
      if i ≤ j then mass N (First s i) * ret (s j - s i) else 0 := by
  split_ifs with hij
  · have hfirst : mass N (First s i) = mass (s i) (First s i) := by
      calc
        _ = mass N (fun w => First s i (splitWord (hN i) w).1 ∧ True) :=
          mass_congr (fun w => by simpa using first_prefix hs (hN i) w)
        _ = _ := by rw [mass_split (hN i) (First s i) (fun _ => True), mass_true, mul_one]
    calc
      _ = mass N (fun w => First s i (splitWord (hN i) w).1 ∧
          BalancedAt (splitWord (hN i) w).2 (s j - s i)) := by
        apply mass_congr
        intro w
        rw [first_prefix hs (hN i) w]
        exact and_congr_right (fun h => balanced_suffix (hN i) (hs.monotone hij) w h.1)
      _ = _ := by
        rw [mass_split (hN i) (First s i) (fun w => BalancedAt w (s j - s i)),
          ← hfirst, mass_balanced (Nat.sub_le_sub_right (hN j) (s i))]
  · rw [← mass_false N]
    apply mass_congr
    intro w
    exact ⟨fun h => h.1.2 j (lt_of_not_ge hij) h.2, False.elim⟩

theorem mass_hits {N k : ℕ} (s : Fin k → ℕ) :
    mass N (fun w => ∃ i, BalancedAt w (s i)) = ∑ i, mass N (First s i) := by
  rw [mass_congr (first_exists s)]
  exact mass_partition _ (fun _ _ _ => first_unique)

theorem mass_column {N k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s)
    (hN : ∀ i, s i ≤ N) (j : Fin k) :
    ret (s j) = ∑ i, if i ≤ j then mass N (First s i) * ret (s j - s i) else 0 := by
  rw [← mass_balanced (hN j)]
  calc
    _ = mass N (fun w => ∃ i, First s i w ∧ BalancedAt w (s j)) := by
      apply mass_congr
      intro w
      constructor
      · intro h
        obtain ⟨i, hi⟩ := (first_exists s w).mp ⟨j, h⟩
        exact ⟨i, hi, h⟩
      · rintro ⟨i, hi, hj⟩
        exact hj
    _ = _ := by
      rw [mass_partition _ (fun _ _ _ hi hj => first_unique hi.1 hj.1)]
      exact sum_congr rfl (fun i _ => first_inter hs hN i j)

theorem ret_succ_mul (n : ℕ) :
    ((n : ℚ) + 1) * ret (n+1) = ((n : ℚ) + 1/2) * ret n := by
  have h : ((n : ℚ) + 1) * ((n+1).centralBinom : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (n.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold ret
  rw [pow_succ, ← mul_div_assoc, h]
  ring

theorem ret_antitone : Antitone ret := by
  refine antitone_nat_of_succ_le fun n => ?_
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℚ) < (n : ℚ) + 1)).mp
  rw [ret_succ_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (ret_nonneg n)

theorem ret_convolution (n : ℕ) :
    ∑ j ∈ range (n+1), ret j * ret (n-j) = 1 := by
  induction n with
  | zero => norm_num [ret, Nat.centralBinom]
  | succ n ih =>
    let f (j : ℕ) : ℚ := ret j * ret (n+1-j)
    have h₁ : (∑ j ∈ range (n+2), (j : ℚ) * f j) =
        ∑ j ∈ range (n+1), ((j : ℚ) + 1/2) * (ret j * ret (n-j)) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro j hj
      have hsub : n+1-(j+1) = n-j := by omega
      simp only [f, hsub, Nat.cast_add, Nat.cast_one, ← mul_assoc, ret_succ_mul]
    have h₂ : (∑ j ∈ range (n+2), ((n+1-j : ℕ) : ℚ) * f j) =
        ∑ j ∈ range (n+1), (((n-j : ℕ) : ℚ) + 1/2) * (ret j * ret (n-j)) := by
      rw [sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro j hj
      have hsub : n+1-j = (n-j)+1 := by
        have := mem_range.mp hj
        omega
      simp only [f, hsub, Nat.cast_add, Nat.cast_one]
      rw [mul_left_comm, ret_succ_mul, mul_left_comm]
    have htotal : (((n : ℚ) + 1) * ∑ j ∈ range (n+2), f j) =
        ((n : ℚ) + 1) * ∑ j ∈ range (n+1), ret j * ret (n-j) := by
      calc
        _ = ∑ j ∈ range (n+2), ((j : ℚ) + ((n+1-j : ℕ) : ℚ)) * f j := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          have hh : j + (n+1-j) = n+1 := by
            have := mem_range.mp hj
            omega
          exact congrArg (fun x : ℚ => x * f j) (by exact_mod_cast hh.symm)
        _ = ∑ j ∈ range (n+1), (((j : ℚ) + 1/2) + (((n-j : ℕ) : ℚ) + 1/2)) *
            (ret j * ret (n-j)) := by
          simp only [add_mul, sum_add_distrib, h₁, h₂]
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          have hh : j + (n-j) = n := by
            have := mem_range.mp hj
            omega
          have hh' : (j : ℚ) + ((n-j : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hh
          exact congrArg (fun x : ℚ => x * (ret j * ret (n-j))) (by linarith)
    rw [ih, mul_one] at htotal
    exact (mul_left_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0)) (htotal.trans (mul_one _).symm)

theorem ret_row {k : ℕ} (i : Fin k) :
    ∑ j : Fin k, (if i ≤ j then ret (j.val-i.val) * ret (k-1-j.val) else 0) = 1 := by
  rw [← sum_filter]
  calc
    _ = ∑ d ∈ range ((k-1-i.val)+1), ret d * ret ((k-1-i.val)-d) := by
      refine sum_bij (fun j _ => j.val-i.val) ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_range]
        have := j.isLt
        omega
      · intro j hj l hl he
        have hij := (mem_filter.mp hj).2
        have hil := (mem_filter.mp hl).2
        change i.val ≤ j.val at hij
        change i.val ≤ l.val at hil
        apply Fin.ext
        omega
      · intro d hd
        have hd' := mem_range.mp hd
        have hi := i.isLt
        exact ⟨⟨i.val+d, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
          change i.val ≤ i.val+d
          omega⟩, by simp⟩
      · intro j hj
        have hij := (mem_filter.mp hj).2
        change i.val ≤ j.val at hij
        rw [show k-1-j.val = k-1-i.val-(j.val-i.val) by omega]
    _ = 1 := ret_convolution _


theorem weighted_columns {N k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) (hN : ∀ i, s i ≤ N) :
    (∑ j : Fin k, ret (s j) * ret (k-1-j.val)) =
      ∑ i, mass N (First s i) *
        ∑ j : Fin k, (if i ≤ j then ret (s j - s i) * ret (k-1-j.val) else 0) := by
  simp only [mass_column hs hN, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : i ≤ j <;> simp [h, mul_assoc]

theorem schedule_gap {k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) {i j : Fin k}
    (hij : i ≤ j) : j.val - i.val ≤ s j - s i := by
  have h (d : ℕ) : ∀ hd : i.val + d < k, s i + d ≤ s ⟨i.val+d, hd⟩ := by
    induction d with
    | zero =>
      intro hd
      have hi : (⟨i.val+0, hd⟩ : Fin k) = i := Fin.ext (by simp)
      rw [hi, add_zero]
    | succ d ih =>
      intro hd
      have hd' : i.val+d < k := by omega
      have hlt : (⟨i.val+d, hd'⟩ : Fin k) < ⟨i.val+(d+1), hd⟩ := by
        change i.val+d < i.val+(d+1)
        omega
      have hstep := hs hlt
      have hprev := ih hd'
      omega
  have he : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  have hj : i.val + (j.val - i.val) < k := by rw [he]; exact j.isLt
  have hh := h (j.val - i.val) hj
  rw [show (⟨i.val + (j.val - i.val), hj⟩ : Fin k) = j from Fin.ext he] at hh
  omega

theorem schedule_bound {N k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) (hN : ∀ i, s i ≤ N)
    (i : Fin k) : s i ≤ N+1-k+i.val := by
  have hi := i.isLt
  let j : Fin k := ⟨k-1, by omega⟩
  have hij : i ≤ j := show i.val ≤ k-1 by omega
  have hgap := schedule_gap hs hij
  have hj := hN j
  change k-1-i.val ≤ s j - s i at hgap
  have hle := hs.monotone hij
  omega

theorem weighted_le_hits {N k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) (hN : ∀ i, s i ≤ N) :
    (∑ j : Fin k, ret (s j) * ret (k-1-j.val)) ≤
      mass N (fun w => ∃ i, BalancedAt w (s i)) := by
  rw [weighted_columns hs hN, mass_hits s]
  apply sum_le_sum
  intro i _
  conv_rhs => rw [← mul_one (mass N (First s i))]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  rw [← ret_row i]
  apply sum_le_sum
  intro j _
  by_cases h : i ≤ j
  · simp only [h, if_true]
    exact mul_le_mul_of_nonneg_right (ret_antitone (schedule_gap hs h)) (ret_nonneg _)
  · simp [h]

theorem terminal_minimizes (N k : ℕ) (hk : k ≤ N) (times : Finset ℕ)
    (hsub : times ⊆ Icc 1 N) (hcard : times.card = k) :
    hitCount N (terminalTimes N k) ≤ hitCount N times := by
  classical
  let s : Fin k → ℕ := times.orderEmbOfFin hcard
  have hs : StrictMono s := (times.orderEmbOfFin hcard).strictMono
  have hsN (i : Fin k) : s i ≤ N := (mem_Icc.mp (hsub (times.orderEmbOfFin_mem hcard i))).2
  let e : Fin k → ℕ := fun i => N+1-k+i.val
  have he : StrictMono e := by
    intro i j hij
    exact Nat.add_lt_add_left hij _
  have heN (i : Fin k) : e i ≤ N := by
    have hi := i.isLt
    change N+1-k+i.val ≤ N
    omega
  have hdiff (i j : Fin k) : e j - e i = j.val-i.val := by
    dsimp only [e]
    omega
  have hequal : (∑ j : Fin k, ret (e j) * ret (k-1-j.val)) =
      mass N (fun w => ∃ i, BalancedAt w (e i)) := by
    simp only [weighted_columns he heN, hdiff, ret_row, mul_one, mass_hits e]
  have hevents (w : Word N) :
      (∃ i, BalancedAt w (e i)) ↔ ∃ x ∈ terminalTimes N k, BalancedAt w x := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, mem_Icc.mpr ⟨Nat.le_add_right _ _, heN i⟩, hi⟩
    · rintro ⟨x, hx, hb⟩
      have hx' := mem_Icc.mp hx
      have hlt : x-(N+1-k) < k := by omega
      let i : Fin k := ⟨x-(N+1-k), hlt⟩
      have hi : e i = x := by
        change N+1-k+(x-(N+1-k)) = x
        omega
      exact ⟨i, hi ▸ hb⟩
  have hsevents (w : Word N) :
      (∃ i, BalancedAt w (s i)) ↔ ∃ x ∈ times, BalancedAt w x := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨s i, times.orderEmbOfFin_mem hcard i, hi⟩
    · rintro ⟨x, hx, hb⟩
      have hx' : x ∈ Set.range s := by
        rw [show Set.range s = (↑times : Set ℕ) from times.range_orderEmbOfFin hcard]
        exact hx
      obtain ⟨i, rfl⟩ := hx'
      exact ⟨i, hb⟩
  have hm : mass N (fun w => ∃ x ∈ terminalTimes N k, BalancedAt w x) ≤
      mass N (fun w => ∃ x ∈ times, BalancedAt w x) := by
    rw [← mass_congr hevents, ← mass_congr hsevents, ← hequal]
    refine le_trans (sum_le_sum ?_) (weighted_le_hits hs hsN)
    intro i _
    exact mul_le_mul_of_nonneg_right (ret_antitone (schedule_bound hs hsN i)) (ret_nonneg _)
  have hcount (S : Finset ℕ) :
      mass N (fun w => ∃ x ∈ S, BalancedAt w x) = (hitCount N S : ℚ) / 4^N := by
    rw [mass_eq_filter]
    rfl
  rw [hcount, hcount] at hm
  have hm' := (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < 4^N)).mp hm
  exact_mod_cast hm'

end TerminalSample

theorem OMA.solution : type_of% @OMA.S_mo_211473.main := by
  intro t ht
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (t^2)
  refine ⟨N₀, ?_⟩
  intro N hN
  dsimp only
  have hNt : t^2 ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN)
  have hNnonneg : 0 ≤ (N : ℝ) := by positivity
  have hts : t ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq ht.le]
    exact Real.sqrt_le_sqrt hNt
  have hK : ⌊t * Real.sqrt (N : ℝ)⌋₊ ≤ N := by
    have hh : (⌊t * Real.sqrt (N : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) := calc
      _ ≤ t * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
      _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hts (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hNnonneg
    exact_mod_cast hh
  exact ⟨hK, fun times hs hc => TerminalSample.terminal_minimizes N _ hK times hs hc⟩
