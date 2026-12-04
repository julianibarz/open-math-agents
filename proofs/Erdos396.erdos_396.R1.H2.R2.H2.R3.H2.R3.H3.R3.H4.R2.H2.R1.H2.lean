import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2_H2_R1
/- References:
Erdős 396, https://www.erdosproblems.com/396
RGerhardt-Pressmind, repeated-prime digit-block bound, https://github.com/lefttosolve2/open-math-agents/pull/91016
Pixelstorm44, RGerhardt-Pressmind, yuka30240, pmaster and AlfredMelson, digit blocks and square-divisor estimates as credited in proofs/Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R1.H2.R1.H1.lean
-/
open Finset
open scoped Classical

namespace OMA.MatchedScale

/-- A block contains a payment if doubling one of its digits starts a carry. -/
def low (p ℓ q : ℕ) : Prop := ∀ j < ℓ, 2 * ((q / p ^ j) % p) < p

/-- All low digits of a complete block have at most ceil(p/2) choices apiece. -/
theorem low_count (p ℓ M : ℕ) (_hp : 0 < p) :
    ((range (p^ℓ * M)).filter (low p ℓ)).card ≤ ((p+1)/2)^ℓ*M := by
  classical
  induction ℓ with
  | zero => simpa using card_filter_le (range M) (low p 0)
  | succ ℓ ih =>
    let short := (range (p^ℓ*M)).filter (low p ℓ)
    have sub : ((range (p^(ℓ+1)*M)).filter (low p (ℓ+1))).card ≤
        (short ×ˢ range ((p+1)/2)).card := by
      apply card_le_card_of_injOn (fun q => (q/p,q%p))
      · intro q hq
        obtain ⟨hb,hl⟩ := mem_filter.mp hq
        have hr := mem_range.mp hb
        apply mem_product.mpr
        constructor
        · refine mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul ?_), ?_⟩
          · simpa only [pow_succ', Nat.mul_assoc] using hr
          · intro j hj
            have hd := hl (j+1) (by omega)
            simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd
        · apply mem_range.mpr
          change q % p < (p + 1) / 2
          have hh := hl 0 (by omega)
          simp only [pow_zero, Nat.div_one] at hh
          omega
      · intro a _ b _ equ
        have hh : a/p = b/p := congrArg Prod.fst equ
        have hr : a%p = b%p := congrArg Prod.snd equ
        rw [← Nat.div_add_mod a p, hh, hr, Nat.div_add_mod]
    rw [card_product, card_range] at sub
    exact sub.trans (calc
      short.card * ((p+1)/2) ≤ (((p+1)/2)^ℓ*M) * ((p+1)/2) := Nat.mul_le_mul_right _ ih
      _ = ((p+1)/2)^(ℓ+1)*M := by rw [pow_succ]; ac_rfl)

/-- Locate an all-low block at offset 'a', allowing all choices for the digits below it. -/
theorem shifted_low_count (p ℓ a M : ℕ) (hp : 0 < p) :
    ((range (p^a * (p^ℓ*M))).filter (fun n => low p ℓ (n/p^a))).card ≤
      p^a * (((p+1)/2)^ℓ*M) := by
  classical
  let src := (range (p^a * (p^ℓ*M))).filter (fun n => low p ℓ (n/p^a))
  let dst := (range (p^ℓ*M)).filter (low p ℓ)
  have hi : src.card ≤ (range (p^a) ×ˢ dst).card := by
    apply card_le_card_of_injOn (fun n => (n % p^a, n / p^a))
    · intro n hn
      obtain ⟨hb, hl⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp a)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp hb)), hl⟩⟩
    · intro n _ m _ hn
      have hq : n/p^a = m/p^a := congrArg Prod.snd hn
      have hr : n%p^a = m%p^a := congrArg Prod.fst hn
      rw [← Nat.div_add_mod n (p^a), hq, hr, Nat.div_add_mod]
  rw [card_product, card_range] at hi
  exact hi.trans (Nat.mul_le_mul_left _ (low_count p ℓ M hp))

theorem half_pair (p : ℕ) (hp : 2 ≤ p) : 2*((p+1)/2)^2 ≤ p^2 := by
  have h : 3*((p+1)/2) ≤ 2*p := by omega
  nlinarith [Nat.mul_self_le_mul_self h]

/-- A length-2t block costs at least 2^t, uniformly in the base. -/
theorem block_ratio (p t : ℕ) (hp : 2 ≤ p) :
    2^t * ((p+1)/2)^(2*t) ≤ p^(2*t) := by
  have h := Nat.pow_le_pow_left (half_pair p hp) t
  simpa only [mul_pow, pow_mul] using h

theorem shifted_low_prefix (p t a Y : ℕ) (hp : 2 ≤ p) (hY : p^(a+2*t) ≤ Y) :
    2^t * ((range Y).filter (fun n => low p (2*t) (n/p^a))).card ≤ 2*Y := by
  classical
  let Q := p^(a+2*t)
  let M := Y/Q+1
  have hQ : 0<Q := pow_pos (by omega) _
  have hupper : Y < Q*M := Nat.lt_mul_div_succ _ hQ
  have hd := Nat.mul_div_le Y Q
  have hwidth : Q*M ≤ 2*Y := by
    change Q*(Y/Q+1) ≤ _
    rw [Nat.mul_add, mul_one]
    change Q ≤ Y at hY
    omega
  have hsubset := filter_subset_filter (fun n : ℕ => low p (2*t) (n/p^a)) (range_mono hupper.le)
  have h := (card_le_card hsubset).trans (show ((range (Q*M)).filter _).card ≤ p^a * (((p+1)/2)^(2*t)*M) by
    dsimp [Q]
    rw [pow_add, Nat.mul_assoc]
    exact shifted_low_count p (2*t) a M (by omega))
  calc
    _ ≤ 2^t * (p^a * (((p + 1)/2)^(2*t)*M)) := Nat.mul_le_mul_left _ h
    _ = (p^a * (2^t * ((p+1)/2)^(2*t)))*M := by ac_rfl
    _ ≤ (p^a * p^(2*t))*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (block_ratio p t hp))
    _ = Q*M := by rw [← pow_add]
    _ ≤ _ := hwidth

/-- High digits in disjoint blocks force different Kummer carries. The digit-to-remainder
argument extends the public high-digits criterion of the R1.H2.R1.H3 polynomial-lift reduction. -/
theorem block_carries (p m s ℓ : ℕ) (hp : p.Prime)
    (h : ∀ i < s, ∃ j < ℓ, p ≤ 2*((m / p^(i*ℓ+j)) % p)) :
    s ≤ m.centralBinom.factorization p := by
  classical
  by_cases hs : s = 0
  · simp [hs]
  have hall : ∀ i : Fin s, ∃ j < ℓ, p ≤ 2*((m / p^(i.val*ℓ+j))%p) :=
    fun i => h i i.isLt
  choose dig dlt dhi using hall
  let j (i : Fin s) := i.val*ℓ + dig i
  let b := max (s*ℓ+1) (Nat.log p (m+m)+1)
  have hb : Nat.log p (m+m) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hb]
  rw [← Fintype.card_fin s, ← Finset.card_univ]
  apply card_le_card_of_injOn (fun i : Fin s => j i + 1)
  · intro i _
    apply mem_filter.mpr
    have hbound : j i < s*ℓ := by
      have hblock := Nat.mul_le_mul_right ℓ i.isLt
      change i.val*ℓ + dig i < _
      have hx := dlt i
      nlinarith [hblock]
    refine ⟨mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), (Nat.succ_lt_succ hbound).trans_le (le_max_left _ _)⟩, ?_⟩
    let q := p^(j i)
    have hh : p ≤ 2*((m/q)%p) := dhi i
    have hlow := Nat.div_mul_le_self (m % (q*p)) q
    rw [Nat.mod_mul_right_div_self] at hlow
    rw [pow_succ]
    change q*p ≤ m%(q*p) + m%(q*p)
    calc
      q*p ≤ q*(2*((m/q)%p)) := Nat.mul_le_mul_left q hh
      _ = 2*((m/q%p)*q) := by ring
      _ ≤ 2*(m%(q*p)) := Nat.mul_le_mul_left _ hlow
      _ = _ := two_mul _
  · intro i _ k _ eq
    apply Fin.ext
    have he : i.val*ℓ+dig i = k.val*ℓ+dig k := Nat.add_right_cancel eq
    rcases lt_trichotomy i.val k.val with hik | heq | hki
    · have hb := Nat.mul_le_mul_right ℓ hik
      nlinarith [dlt i, hb]
    · exact heq
    · have hb := Nat.mul_le_mul_right ℓ hki
      nlinarith [dlt k, hb]

/- The three floor and multiple counts below are from @yuka30240, published in
Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R4. -/
/-- One term of the square-divisor bound, with the floors kept throughout. -/
lemma square_quotient_step (X b : ℕ) (hb : 0 < b) :
    X / (b + 1) ^ 2 + X / (b + 1) ≤ X / b := by
  let q := X / (b + 1)
  have hq : q * (b + 1) ≤ X := Nat.div_mul_le_self _ _
  have hs : (q / (b + 1)) * b ≤ q := calc
    _ ≤ (q / (b + 1)) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ q := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hb).2
  rw [pow_two, ← Nat.div_div_eq_div_mul]
  change (q / (b + 1) + q) * b ≤ X
  rw [Nat.add_mul]
  calc
    _ ≤ q + q * b := Nat.add_le_add_right hs _
    _ = q * (b + 1) := by ring
    _ ≤ X := hq

lemma square_quotient_tail (X B t : ℕ) (hB : 0 < B) :
    (∑ j ∈ range t, X / (B + j + 1) ^ 2) + X / (B + t) ≤ X / B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (square_quotient_step X (B + t) (by omega)) _).trans ih

lemma shifted_multiples_bound (X i q : ℕ) :
    ((range X).filter (fun n => i < n ∧ q ∣ n - i)).card ≤ X / q := by
  let multiples := (Icc 1 (X / q)).image (fun z => i + q * z)
  have hsub : (range X).filter (fun n => i < n ∧ q ∣ n - i) ⊆ multiples := by
    intro n hn
    obtain ⟨hnX, hin, hd⟩ := mem_filter.mp hn
    have hnlt := mem_range.mp hnX
    obtain ⟨z, hz⟩ := hd
    have hp : 0 < q * z := by omega
    have hq : 0 < q := Nat.pos_of_mul_pos_right hp
    have hz0 : 0 < z := Nat.pos_of_mul_pos_left hp
    apply mem_image.mpr
    refine ⟨z, mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hq).mpr ?_⟩, by omega⟩
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ multiples.card := card_le_card hsub
    _ ≤ (Icc 1 (X / q)).card := card_image_le
    _ = _ := by simp [Nat.card_Icc]


private def multiples (Y q : ℕ) : Finset ℕ :=
  (range Y).filter fun m => 0 < m ∧ q ∣ m

private theorem count_mult (Y q : ℕ) : (multiples Y q).card ≤ Y/q := by
  simpa [multiples] using shifted_multiples_bound Y 0 q

private theorem linear_saved (r : ℕ) (hr : 4 ≤ r) : 1 + 8*r ≤ 2^(2*r) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [show 2*(r+1)=2*r+2 by ring, pow_add]
    norm_num
    omega

private theorem period_fits {p r i Y : ℕ} (hp : p ≤ 2^r)
    (hi : i < 4*r) (hY : 2^(32*r^3) ≤ Y) :
    p^(i*(8*r)+8*r) ≤ Y := by
  calc
    _ ≤ (2^r)^(i*(8*r)+8*r) := Nat.pow_le_pow_left hp _
    _ = 2^(r*(i*(8*r)+8*r)) := (pow_mul ..).symm
    _ ≤ 2^(32*r^3) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ = r*((i+1)*(8*r)) := by ring
        _ ≤ r*((4*r)*(8*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
        _ = _ := by ring
    _ ≤ _ := hY

private noncomputable def localBad (Y r p : ℕ) : Finset ℕ :=
  (multiples Y (p^(4*r))) ∪ (range (4*r)).biUnion (fun i =>
    (range Y).filter (fun m => low p (8*r) (m/p^(i*(8*r)))))

private theorem local_count {Y r p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 2^r)
    (hY : 2^(32*r^3) ≤ Y) : 2^(4*r)*(localBad Y r p).card ≤ (1+8*r)*Y := by
  let W (i : ℕ) := (range Y).filter (fun m => low p (8*r) (m / p^(i*(8*r))))
  have high : 2^(4*r)*(multiples Y (p^(4*r))).card ≤ Y := calc
    _ ≤ p^(4*r)*(Y/p^(4*r)) := Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (count_mult ..)
    _ ≤ _ := Nat.mul_div_le _ _
  have lone (i : ℕ) (hi : i ∈ range (4*r)) : 2^(4*r)*(W i).card ≤ 2*Y := by
    have ht : 2*(4*r) = 8*r := by ring
    simpa only [W, ht] using shifted_low_prefix p (4*r) (i*(8*r)) Y hp (ht ▸ period_fits hp' (mem_range.mp hi) hY)
  have bands : 2^(4*r)*((range (4*r)).biUnion W).card ≤ (4*r)*(2*Y) := calc
    _ ≤ 2^(4*r)*(∑ i ∈ range (4*r), (W i).card) := Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ i ∈ range (4*r), 2^(4*r)*(W i).card := mul_sum ..
    _ ≤ ∑ _i ∈ range (4*r), 2*Y := sum_le_sum lone
    _ = _ := by simp
  calc
    _ ≤ 2^(4*r)*((multiples Y (p^(4*r))).card+((range (4*r)).biUnion W).card) :=
      Nat.mul_le_mul_left _ (card_union_le ..)
    _ = 2^(4*r)*(multiples Y (p^(4*r))).card+2^(4*r)*((range (4*r)).biUnion W).card := Nat.mul_add ..
    _ ≤ Y+(4*r)*(2*Y) := Nat.add_le_add high bands
    _ = _ := by ring

private theorem mem_local_bad {Y r p m : ℕ} (hp : p.Prime) (hm : m < Y) (hv : 2 ≤ m.factorization p)
    (bad : m.centralBinom.factorization p < m.factorization p) : m ∈ localBad Y r p := by
  have hpos : 0 < m := by
    cases m with
    | zero => simp at hv
    | succ m => exact Nat.zero_lt_succ m
  rw [localBad, mem_union]
  by_cases hmany : 4*r ≤ m.factorization p
  · left
    exact mem_filter.mpr ⟨mem_range.mpr hm, hpos, (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hmany⟩
  · right
    by_contra hu
    have hl (i : ℕ) (hi : i < 4*r) : ¬ low p (8*r) (m / p^(i*(8*r))) := by
      intro l
      exact hu (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨mem_range.mpr hm,l⟩⟩)
    have paid := block_carries p m (4*r) (8*r) hp (fun i hi => by
      have h0 := hl i hi
      unfold low at h0
      push Not at h0
      simpa only [Nat.div_div_eq_div_mul, ← pow_add] using h0)
    omega

/-- Uniform stretched-exponential saving for all integers with unpaid repeated prime factors. -/
theorem block_bound {r Y : ℕ} (hr : 4 ≤ r) (hY : 2^(32*r^3) ≤ Y) :
    ∃ b : Finset ℕ, (2^r)*b.card ≤ 2*Y ∧ ∀ m < Y, ∀ p : ℕ, p.Prime →
      2 ≤ m.factorization p → m.centralBinom.factorization p < m.factorization p → m ∈ b := by
  let P := 2^r
  let small := (Icc 2 P).biUnion (localBad Y r)
  let large := (range Y).biUnion (fun j => multiples Y ((P+j+1)^2))
  have hP : 0 < P := by dsimp [P]; positivity
  have hP4 : P^4 = 2^(4*r) := by dsimp [P]; rw [← pow_mul]; congr 1; omega
  have hP2 : 1+8*r ≤ P^2 := by
    dsimp [P]
    rw [← pow_mul, Nat.mul_comm r 2]
    exact linear_saved r hr
  have small_raw : P^4*small.card ≤ P*((1+8*r)*Y) := calc
    _ ≤ P^4* ∑ p ∈ Icc 2 P, (localBad Y r p).card := Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ p ∈ Icc 2 P, P^4*(localBad Y r p).card := mul_sum ..
    _ ≤ ∑ _p ∈ Icc 2 P, (1+8*r)*Y := sum_le_sum (fun p hp => by
      rw [hP4]
      exact local_count (mem_Icc.mp hp).1 (mem_Icc.mp hp).2 hY)
    _ ≤ _ := by
      have hc : (Icc 2 P).card ≤ P := by rw [Nat.card_Icc]; omega
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right ((1+8*r)*Y) hc
  have small_pay : P*small.card ≤ Y := by
    apply Nat.le_of_mul_le_mul_left (c := P^3) _ (pow_pos hP _)
    calc
      _ = P^4*small.card := by ring
      _ ≤ _ := small_raw
      _ ≤ P*(P^2*Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP2)
      _ = _ := by ring
  have large_bound : large.card ≤ Y/P := calc
    _ ≤ ∑ j ∈ range Y, (multiples Y ((P+j+1)^2)).card := card_biUnion_le ..
    _ ≤ ∑ j ∈ range Y, Y/(P+j+1)^2 := sum_le_sum (fun i _ => count_mult ..)
    _ ≤ _ := (Nat.le_add_right _ _).trans (square_quotient_tail Y P Y hP)
  refine ⟨small ∪ large, ?_, ?_⟩
  · calc
      _ ≤ P*(small.card+large.card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ = P*small.card+P*large.card := Nat.mul_add ..
      _ ≤ Y+P*(Y/P) := Nat.add_le_add small_pay (Nat.mul_le_mul_left _ large_bound)
      _ ≤ 2*Y := by have := Nat.mul_div_le Y P; omega
  · intro m hm p hp hv hlow
    by_cases hc : p ≤ P
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hp.two_le, hc⟩, mem_local_bad hp hm hv hlow⟩)
    · have hm0 : 0 < m := by
        cases m with
        | zero => simp at hv
        | succ m => exact Nat.zero_lt_succ m
      have hd := (hp.pow_dvd_iff_le_factorization hm0.ne').mpr hv
      have hlower : p ≤ m := Nat.le_of_dvd hm0 ((dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans hd)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨p-(P+1), mem_range.mpr (by omega), ?_⟩
      have he : P+(p-(P+1))+1 = p := by omega
      rw [he]
      exact mem_filter.mpr ⟨mem_range.mpr hm, hm0, hd⟩

private theorem weighted_union {α : Type*} {s : Finset α} {f : α → Finset ℕ}
    {w C : ℕ} (h : ∀ i ∈ s, w * (f i).card ≤ C) :
    w * (s.biUnion f).card ≤ s.card * C := calc
  _ ≤ w * ∑ i ∈ s, (f i).card := Nat.mul_le_mul_left _ (card_biUnion_le ..)
  _ = ∑ i ∈ s, w * (f i).card := mul_sum ..
  _ ≤ ∑ _i ∈ s, C := sum_le_sum h
  _ = _ := by simp

private theorem weighted_image (B : Finset ℕ) (k w : ℕ) :
    w * (B.image (fun n => n-k)).card ≤ w * B.card :=
  Nat.mul_le_mul_left _ card_image_le

private theorem small_period {L p r i Y : ℕ} (hp : p ≤ 2^r)
    (hi : i < L * (4*r)) (hY : 2^(32*L*r^3) ≤ Y) :
    p^(i*(8*r)+8*r) ≤ Y := calc
  _ ≤ (2^r)^(i*(8*r)+8*r) := Nat.pow_le_pow_left hp _
  _ = 2^(r*(i*(8*r)+8*r)) := (pow_mul ..).symm
  _ ≤ 2^(32*L*r^3) := by
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ = r*((i+1)*(8*r)) := by ring
      _ ≤ r*((L*(4*r))*(8*r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
      _ = _ := by ring
  _ ≤ _ := hY

private noncomputable def windowHigh (L Y r p : ℕ) : Finset ℕ :=
  (range L).biUnion (fun i => (multiples Y (p^(4*r))).image (fun n => n-(L-i)))

private noncomputable def windowLow (L Y r p : ℕ) : Finset ℕ :=
  (range (L*(4*r))).biUnion (fun i =>
    ((range Y).filter (fun n => low p (8*r) (n/p^(i*(8*r))))).image (fun n => n-L))

private theorem window_count {L Y r p : ℕ} (hr : 4 ≤ r) (hp : 2 ≤ p) (hp' : p ≤ 2^r)
    (hY : 2^(32*L*r^3) ≤ Y) :
    2^r * (windowHigh L Y r p ∪ windowLow L Y r p).card ≤ L*Y := by
  let W := 2^r
  have Wpos : 0 < W := Nat.two_pow_pos _
  have hW4 : W^4 = 2^(4*r) := by dsimp [W]; rw [← pow_mul]; congr 1; omega
  have hW2 : 1+8*r ≤ W^2 := by
    dsimp [W]
    rw [← pow_mul, Nat.mul_comm r 2]
    exact linear_saved r hr
  have highOne : W^4 * (multiples Y (p^(4*r))).card ≤ Y := calc
    _ ≤ p^(4*r)*(Y/p^(4*r)) := by
      rw [hW4]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (count_mult ..)
    _ ≤ _ := Nat.mul_div_le _ _
  have high : W^4 * (windowHigh L Y r p).card ≤ L*Y := by
    simpa only [windowHigh, card_range] using
      (weighted_union (s := range L)
        (fun i _ => (weighted_image (multiples Y (p^(4*r))) (L-i) (W^4)).trans highOne))
  have lows : W^4 * (windowLow L Y r p).card ≤ (L*(4*r))*(2*Y) := calc
    _ ≤ (range (L*(4*r))).card * (2*Y) := by
      unfold windowLow
      apply weighted_union
      intro i hi
      refine (weighted_image _ _ _).trans ?_
      have hlen : 2*(4*r) = 8*r := by ring
      rw [hW4]
      simpa only [hlen] using shifted_low_prefix p (4*r) (i*(8*r)) Y hp
        (hlen ▸ small_period hp' (mem_range.mp hi) hY)
    _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left (c := W^3) _ (pow_pos Wpos _)
  calc
    _ = W^4 * (windowHigh L Y r p ∪ windowLow L Y r p).card := by
      change W^3 * (W * _) = _
      ring
    _ ≤ W^4 * ((windowHigh L Y r p).card + (windowLow L Y r p).card) :=
      Nat.mul_le_mul_left _ (card_union_le ..)
    _ ≤ L*Y+(L*(4*r))*(2*Y) := by rw [Nat.mul_add]; exact Nat.add_le_add high lows
    _ = (1+8*r)*(L*Y) := by ring
    _ ≤ W^3*(L*Y) := Nat.mul_le_mul_right _
      (hW2.trans (Nat.pow_le_pow_right Wpos (by decide)))

private theorem window_cover {L X r m p : ℕ} (hm : m < X) (hp : p.Prime)
    (hbad : (m+L).centralBinom.factorization p < ((m+L).descFactorial L).factorization p) :
    m ∈ windowHigh L (X+L) r p ∪ windowLow L (X+L) r p := by
  by_cases hhigh : ∃ i < L, 4*r ≤ (m+L-i).factorization p
  · obtain ⟨i, hi, hval⟩ := hhigh
    have hpos : 0 < m+L-i := by omega
    have hd := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hval
    apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr hi, mem_image.mpr ⟨m+L-i, ?_, by omega⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpos, hd⟩
  · apply mem_union_right
    by_contra hu
    have hl (i : ℕ) (hi : i < L*(4*r)) : ¬ low p (8*r) ((m+L)/p^(i*(8*r))) := by
      intro h
      apply hu
      apply mem_biUnion.mpr
      exact ⟨i, mem_range.mpr hi, mem_image.mpr ⟨m+L,
        mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩, by omega⟩⟩
    have paid := block_carries p (m+L) (L*(4*r)) (8*r) hp (fun i hi => by
      have h := hl i hi
      unfold low at h
      push Not at h
      simpa only [Nat.div_div_eq_div_mul, ← pow_add] using h)
    have hn (i : ℕ) (hi : i ∈ range L) : m+L-i ≠ 0 := by
      have := mem_range.mp hi
      omega
    have hsum : ((m+L).descFactorial L).factorization p ≤ L*(4*r) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hn]
      calc
        _ ≤ ∑ _i ∈ range L, 4*r := sum_le_sum (fun i hi =>
          Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hhigh ⟨i, mem_range.mp hi, h⟩)))
        _ = _ := by simp
    omega

end OMA.MatchedScale

open OMA.MatchedScale

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2_H2_R1.H2 := by
  classical
  intro L hL X r hLX hr hX
  let Y := X+L
  let small := (Icc 2 (2*L)).biUnion (fun p => windowHigh L Y r p ∪ windowLow L Y r p)
  have hr4 : 4 ≤ r := by omega
  have hY : 2^(32*L*r^3) ≤ Y := hX.trans (Nat.le_add_right _ _)
  have scale : 2^(32*r^3) ≤ Y := by
    apply le_trans _ hY
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_right_comm 32 L]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have cutoff : 2*L ≤ 2^r := calc
    _ ≤ 2 * 2^L := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2^(L+1) := (pow_succ' ..).symm
    _ ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨B, hB, coverB⟩ := block_bound hr4 scale
  let repeated := (range L).biUnion (fun i => B.image (fun n => n-(L-i)))
  have smallCount : 2^r * small.card ≤ (4*L*L)*X := calc
    _ ≤ (Icc 2 (2*L)).card * (L*Y) := weighted_union (fun _ hp =>
      window_count hr4 (mem_Icc.mp hp).1 ((mem_Icc.mp hp).2.trans cutoff) hY)
    _ ≤ (2*L)*(L*Y) := by
      apply Nat.mul_le_mul_right
      rw [Nat.card_Icc]
      omega
    _ ≤ (2*L)*(L*(2*X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp [Y]; omega))
    _ = _ := by ring
  have repeatedCount : 2^r * repeated.card ≤ (4*L)*X := calc
    _ ≤ (range L).card * (2*Y) := weighted_union (fun i _ =>
      (weighted_image B (L-i) (2^r)).trans hB)
    _ ≤ L*(2*(2*X)) := by
      rw [card_range]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp [Y]; omega))
    _ = _ := by ring
  refine ⟨small ∪ repeated, ?_, ?_⟩
  · calc
      _ ≤ 2^r*(small.card+repeated.card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ = 2^r*small.card+2^r*repeated.card := Nat.mul_add ..
      _ ≤ (4*L*L)*X+(4*L)*X := Nat.add_le_add smallCount repeatedCount
      _ = _ := (Nat.add_mul ..).symm
  · intro m hm bad
    rcases bad with ⟨p,hp,hpL,hbad⟩ | ⟨i,hi,p,hp,_,hv,hbad⟩
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨p, mem_Icc.mpr ⟨hp.two_le,hpL⟩, window_cover hm hp hbad⟩)
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨i, mem_range.mpr hi, mem_image.mpr ⟨m+L-i, ?_, by omega⟩⟩
      exact coverB _ (by dsimp [Y]; omega) p hp hv hbad
