import OMAStatements.S_oeis_a143528

-- Problem: A143528: Array D of denominators of Best Remaining Upper Approximates of x=sqrt(2), by antidiagonals.
-- Upstream: formal-conjectures statements/oeis-a143528.lean:0 (declaration OMA.S_oeis_a143528.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A143528

open OMA.S_oeis_a143528

structure Pt where
  h : ℤ
  k : ℤ

def det (p q : Pt) : ℤ := p.h * q.k - p.k * q.h

def mix (a : ℤ) (p : Pt) (b : ℤ) (q : Pt) : Pt :=
  ⟨a*p.h+b*q.h, a*p.k+b*q.k⟩

noncomputable def err (p : Pt) : ℝ := p.h - p.k * Real.sqrt 2

def basis : ℕ → Pt × Pt
  | 0 => (⟨1,0⟩, ⟨1,1⟩)
  | i+1 =>
    let u := mix 1 (basis i).1 2 (basis i).2
    (u, mix 1 (basis i).2 2 u)

def up (i : ℕ) : Pt := (basis i).1
def low (i : ℕ) : Pt := (basis i).2

lemma up_step (i : ℕ) : up (i+1) = mix 1 (up i) 2 (low i) := rfl
lemma low_step (i : ℕ) : low (i+1) = mix 1 (low i) 2 (up (i+1)) := rfl

lemma pt_ext {p q : Pt} (hh : p.h = q.h) (hk : p.k = q.k) : p = q := by
  cases p
  cases q
  simp_all

lemma low_cf (i : ℕ) :
    low i = ⟨cH (2*i), cK (2*i)⟩ ∧
    up (i+1) = ⟨cH (2*i+1), cK (2*i+1)⟩ := by
  have hH (j : ℕ) : cH (j+2) = 2*cH (j+1) + cH j := rfl
  have hK (j : ℕ) : cK (j+2) = 2*cK (j+1) + cK j := rfl
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨hl, hu⟩ := ih
    have hi : 2*(i+1) = 2*i+2 := by omega
    have hl' : low (i+1) = ⟨cH (2*(i+1)), cK (2*(i+1))⟩ := by
      rw [low_step, hl, hu, hi, hH (2*i), hK (2*i)]
      apply pt_ext <;> dsimp [mix] <;> ring
    refine ⟨hl', ?_⟩
    rw [up_step, hu, hl', hi, show 2*i+2+1 = (2*i+1)+2 by omega, hH (2*i+1), hK (2*i+1)]
    apply pt_ext <;> dsimp [mix] <;> ring

lemma det_mix_right (p q r : Pt) (a b : ℤ) :
    det p (mix a q b r) = a * det p q + b * det p r := by
  unfold det mix
  push_cast
  ring

lemma det_mix_left (p q r : Pt) (a b : ℤ) :
    det (mix a p b q) r = a * det p r + b * det q r := by
  unfold det mix
  push_cast
  ring

lemma det_self (p : Pt) : det p p = 0 := by simp [det, mul_comm]

lemma det_swap (p q : Pt) : det q p = -det p q := by
  unfold det
  ring

lemma det_basis (i : ℕ) : det (up i) (low i) = 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [low_step, det_mix_right, det_self, up_step, det_mix_left, det_self, ih]
    norm_num

lemma mix_expand (p u l : Pt) (hd : det u l = 1) :
    mix (det p l) u (-det p u) l = p := by
  have hh : (mix (det p l) u (-det p u) l).h = p.h * det u l := by
    simp only [mix, det]
    ring
  have hk : (mix (det p l) u (-det p u) l).k = p.k * det u l := by
    simp only [mix, det]
    ring
  rw [hd, mul_one] at hh hk
  exact pt_ext hh hk

lemma den_bounds (i : ℕ) : (i : ℤ) ≤ (up i).k ∧ 0 < (low i).k := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨hu, hl⟩ := ih
    have hstep : (up (i+1)).k = (up i).k + 2*(low i).k := by
      simp [up_step, mix]
    have hlstep : (low (i+1)).k = (low i).k + 2*(up (i+1)).k := by
      simp [low_step, mix]
    push_cast
    omega

lemma err_mix (p q : Pt) (a b : ℤ) :
    err (mix a p b q) = a * err p + b * err q := by
  simp only [err, mix]
  push_cast
  ring

lemma sqrt_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3/2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  constructor <;> nlinarith

lemma err_bounds (i : ℕ) :
    0 < err (up i) ∧ err (up i) ≤ 1 ∧
      err (low i) = (1-Real.sqrt 2)*err (up i) := by
  induction i with
  | zero =>
    change (0:ℝ) < (1:ℤ) - (0:ℤ) * Real.sqrt 2 ∧
      (1:ℤ) - (0:ℤ) * Real.sqrt 2 ≤ (1:ℝ) ∧
      (1:ℤ) - (1:ℤ) * Real.sqrt 2 = (1-Real.sqrt 2)*((1:ℤ) - (0:ℤ) * Real.sqrt 2)
    norm_num
  | succ i ih =>
    obtain ⟨hp, hb, he⟩ := ih
    obtain ⟨hlo, hhi⟩ := sqrt_bounds
    have hfactor : 0 < (3:ℝ)-2*Real.sqrt 2 := by linarith
    have hfactor' : (3:ℝ)-2*Real.sqrt 2 ≤ 1 := by linarith
    have hu : err (up (i+1)) = (3-2*Real.sqrt 2)*err (up i) := by
      rw [up_step, err_mix, he]
      push_cast
      ring
    refine ⟨hu.symm ▸ mul_pos hfactor hp, ?_, ?_⟩
    · rw [hu]
      exact mul_le_one₀ hfactor' hp.le hb
    · rw [low_step, err_mix, hu, he]
      push_cast
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      have h := congrArg (fun x : ℝ => x * err (up i)) hs
      linear_combination -2 * h

lemma low_neg (i : ℕ) : err (low i) < 0 := by
  rw [(err_bounds i).2.2]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr sqrt_bounds.1) (err_bounds i).1

lemma det_err (p q : Pt) :
    (det p q : ℝ) = err p * q.k - p.k * err q := by
  unfold det err
  push_cast
  ring

lemma det_low_pos {p : Pt} (hk : 0 < p.k) (he : 0 < err p) (i : ℕ) :
    0 < det p (low i) := by
  suffices (0:ℝ) < (det p (low i):ℝ) by exact_mod_cast this
  rw [det_err]
  exact sub_pos.mpr
    ((mul_neg_of_pos_of_neg (by exact_mod_cast hk) (low_neg i)).trans
      (mul_pos he (by exact_mod_cast (den_bounds i).2)))

def HasHeight (p : Pt) (a : ℤ) : Prop :=
  (∀ i, a ≤ det p (low i)) ∧ ∃ i, det p (low i) = a

lemma height_unique {p : Pt} {a b : ℤ} (ha : HasHeight p a) (hb : HasHeight p b) : a = b := by
  obtain ⟨i, hi⟩ := ha.2
  obtain ⟨j, hj⟩ := hb.2
  have h₁ := hb.1 i
  have h₂ := ha.1 j
  omega

lemma up_det_step (p : Pt) (i : ℕ) :
    det p (up (i+1)) = det p (up i) + 2 * det p (low i) := by
  rw [up_step, det_mix_right, one_mul]

lemma low_det_step (p : Pt) (i : ℕ) :
    det p (low (i+1)) = det p (low i) + 2 * det p (up (i+1)) := by
  rw [low_step, det_mix_right, one_mul]

lemma up_det_mono {p : Pt} (hk : 0 < p.k) (he : 0 < err p) :
    Monotone (fun i => det p (up i)) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [up_det_step]
  have := det_low_pos hk he i
  omega

lemma sector_exists {p : Pt} (hk : 0 < p.k) (he : 0 < err p) :
    ∃ i, det p (up i) ≤ 0 ∧ 0 < det p (up (i+1)) := by
  classical
  have hrk : (0:ℝ) < p.k := by exact_mod_cast hk
  have hex : ∃ j, 0 < det p (up j) := by
    obtain ⟨j,hj⟩ := exists_nat_gt ((p.k : ℝ) / err p)
    have hlarge : (p.k:ℝ) < j * err p := (div_lt_iff₀ he).mp hj
    have hden : (j:ℝ) ≤ (up j).k := by exact_mod_cast (den_bounds j).1
    have h₁ := hlarge.trans_le (mul_le_mul_of_nonneg_right hden he.le)
    have h₂ := mul_le_mul_of_nonneg_left (err_bounds j).2.1 hrk.le
    refine ⟨j, ?_⟩
    suffices (0:ℝ) < (det p (up j) : ℝ) by exact_mod_cast this
    rw [det_err, mul_comm (err p)]
    linarith
  have hj := Nat.find_spec hex
  have hnz : Nat.find hex ≠ 0 := by
    intro hz
    rw [hz] at hj
    change 0 < p.h * 0 - p.k * 1 at hj
    simp at hj
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hnz
  refine ⟨i, le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
  simpa only [hi] using hj

lemma height_in_sector {p : Pt} {i : ℕ} (hk : 0 < p.k) (he : 0 < err p)
    (hl : det p (up i) ≤ 0) (hr : 0 ≤ det p (up (i+1))) :
    HasHeight p (det p (low i)) := by
  have hm := up_det_mono hk he
  refine ⟨?_, ⟨i, rfl⟩⟩
  intro j
  by_cases hij : i ≤ j
  · induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      have h : 0 ≤ det p (up (j+1)) := hr.trans (hm (Nat.succ_le_succ hij))
      rw [low_det_step]
      omega
  · have aux : ∀ l, j ≤ l → l ≤ i → det p (low l) ≤ det p (low j) := by
      intro l hjl
      induction l, hjl using Nat.le_induction with
      | base => intro _; rfl
      | succ l hjl ih =>
        intro hli
        have h : det p (up (l+1)) ≤ 0 := (hm hli).trans hl
        have hs := ih (by omega)
        rw [low_det_step]
        omega
    exact aux i (by omega) le_rfl

lemma height_exists {p : Pt} (hk : 0 < p.k) (he : 0 < err p) :
    ∃ a : ℤ, 0 < a ∧ HasHeight p a := by
  obtain ⟨i, hi, hj⟩ := sector_exists hk he
  exact ⟨_, det_low_pos hk he i, height_in_sector hk he hi hj.le⟩

lemma sector_coordinates {p : Pt} {a : ℤ} (hk : 0 < p.k) (he : 0 < err p)
    (ha : HasHeight p a) :
    ∃ i b, p = mix a (up i) b (low i) ∧ 0 ≤ b ∧ b < 2*a := by
  obtain ⟨i, hi, hj⟩ := sector_exists hk he
  have hd := height_unique (height_in_sector hk he hi hj.le) ha
  rw [up_det_step, hd] at hj
  refine ⟨i, -det p (up i), ?_, by omega, by omega⟩
  rw [← hd]
  exact (mix_expand p _ _ (det_basis i)).symm

lemma mix_sector_low (i : ℕ) (a b : ℤ) :
    det (mix a (up i) b (low i)) (low i) = a := by
  rw [det_mix_left, det_basis, det_self]
  ring

lemma mix_sector_up (i : ℕ) (a b : ℤ) :
    det (mix a (up i) b (low i)) (up i) = -b := by
  rw [det_mix_left, det_self, det_swap (up i) (low i), det_basis]
  ring

lemma mix_sector_next (i : ℕ) (a b : ℤ) :
    det (mix a (up i) b (low i)) (up (i+1)) = 2*a-b := by
  rw [up_det_step, mix_sector_up, mix_sector_low]
  ring

lemma mix_sector_err_pos (i : ℕ) {a b : ℤ} (ha : 0 < a) (_hb : 0 ≤ b)
    (hb' : b ≤ 2*a) : 0 < err (mix a (up i) b (low i)) := by
  obtain ⟨hu, _, he⟩ := err_bounds i
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hbR : (b:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hb'
  have hx : 0 ≤ Real.sqrt 2 - 1 := by linarith [sqrt_bounds.1]
  have hm := mul_le_mul_of_nonneg_right hbR hx
  have hp : 0 < (a:ℝ) * (3-2*Real.sqrt 2) :=
    mul_pos haR (by linarith [sqrt_bounds.2])
  rw [err_mix, he, ← mul_assoc, ← add_mul]
  exact mul_pos (by nlinarith only [hm, hp]) hu

lemma mix_in_sector {i : ℕ} {a b : ℤ} (hk : 0 < (mix a (up i) b (low i)).k)
    (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 2*a) :
    HasHeight (mix a (up i) b (low i)) a := by
  have h := height_in_sector hk (mix_sector_err_pos i ha hb hb')
    (show det _ (up i) ≤ 0 by rw [mix_sector_up]; omega)
    (show 0 ≤ det _ (up (i+1)) by rw [mix_sector_next]; omega)
  rwa [mix_sector_low] at h

lemma height_lt_of_precedes {p q : Pt} {a b : ℤ}
    (hq : 0 < q.k) (he : 0 < err q) (hk : q.k < p.k) (hd : det q p ≤ 0)
    (ha : HasHeight q a) (hb : HasHeight p b) : a < b := by
  have hqR : (0:ℝ) < q.k := by exact_mod_cast hq
  have hkR : (q.k:ℝ) < p.k := by exact_mod_cast hk
  have hdR : (0:ℝ) ≤ (det p q : ℝ) := by
    suffices 0 ≤ det p q by exact_mod_cast this
    rw [det_swap q p]
    omega
  rw [det_err] at hdR
  have he' : err q < err p := by
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_right h hqR.le
    have h₂ := mul_lt_mul_of_pos_right hkR he
    linarith
  obtain ⟨i, hi⟩ := hb.2
  have hpos := det_low_pos (p := mix 1 p (-1) q) (by simp [mix]; omega)
    (by rw [err_mix]; push_cast; linarith) i
  rw [det_mix_left, hi] at hpos
  have := ha.1 i
  omega
def InStrip (p : Pt) : Prop := 0 < p.k ∧ 0 < err p ∧ err p ≤ 1

noncomputable def point (q : ℕ) : Pt := ⟨num q, q⟩

lemma point_strip {q : ℕ} (hq : 0 < q) : InStrip (point q) := by
  refine ⟨by change (0:ℤ) < (q:ℤ); exact_mod_cast hq, ?_, ?_⟩
  · unfold err point num
    push_cast
    linarith [Int.lt_floor_add_one ((q : ℝ) * Real.sqrt 2)]
  · unfold err point num
    push_cast
    linarith [Int.floor_le ((q : ℝ) * Real.sqrt 2)]

lemma strip_point {p : Pt} (hp : InStrip p) :
    ∃ q : ℕ, 0 < q ∧ p = point q := by
  obtain ⟨hk, hl, hh⟩ := hp
  let q := p.k.toNat
  have hq : (q : ℤ) = p.k := Int.toNat_of_nonneg hk.le
  have hqR : (q : ℝ) = p.k := by exact_mod_cast hq
  have hfloor : ⌊(q : ℝ) * Real.sqrt 2⌋ = p.h-1 := by
    apply Int.floor_eq_iff.mpr
    rw [hqR]
    push_cast
    unfold err at hl hh
    constructor <;> linarith
  have hqpos : 0 < q := by omega
  refine ⟨q, hqpos, pt_ext ?_ hq.symm⟩
  change p.h = num q
  unfold num
  omega

lemma strip_top {p : Pt} (hp : InStrip p) : p.h ≤ 2*p.k := by
  have hkR : (0:ℝ) < p.k := by exact_mod_cast hp.1
  have hmul := mul_lt_mul_of_pos_left (show Real.sqrt 2 < 2 by linarith [sqrt_bounds.2]) hkR
  have h := hp.2.2
  unfold err at h
  have hb : (p.h:ℝ) < 2*(p.k:ℝ)+1 := by linarith
  have hb' : p.h < 2 * p.k + 1 := by exact_mod_cast hb
  omega

lemma height_predecessor {p : Pt} {a : ℤ} (hpstrip : InStrip p)
    (ha : HasHeight p a) (ha' : 1 < a) :
    ∃ q, InStrip q ∧ HasHeight q (a-1) ∧ q.k < p.k ∧ det q p ≤ 0 := by
  obtain ⟨i, b, hp, hb, hb'⟩ := sector_coordinates hpstrip.1 hpstrip.2.1 ha
  have hz : i = 0 → a ≤ b := by
    intro hi
    have hh := strip_top hpstrip
    rw [hp, hi] at hh
    change a*1+b*1 ≤ 2*(a*0+b*1) at hh
    omega
  let t : ℤ := if i = 0 ∨ 2*(a-1) < b then 1 else 0
  have htone : (i = 0 ∨ 2*(a-1) < b) → t = 1 := fun h => if_pos h
  have ht : t = 0 ∨ t = 1 := by
    unfold t
    split <;> omega
  have htb : a*t ≤ b := by
    unfold t
    split
    · rename_i hs
      rcases hs with hz' | hbig
      · simpa using hz hz'
      · omega
    · omega
  have hbt0 : 0 ≤ b-t := by
    rcases ht with h | h
    · omega
    · rw [h, mul_one] at htb
      omega
  have hbt : b-t ≤ 2*(a-1) := by
    by_cases h : 2*(a-1) < b
    · have ht' := htone (Or.inr h)
      omega
    · omega
  let q := mix (a-1) (up i) (b-t) (low i)
  have hqk : 0 < q.k := by
    change 0 < (a-1)*(up i).k+(b-t)*(low i).k
    by_cases hi : i = 0
    · have ht' := htone (Or.inl hi)
      have hab := hz hi
      rw [hi]
      change 0 < (a-1)*0+(b-t)*1
      omega
    · have hu : 0 < (up i).k := by
        have := (den_bounds i).1
        omega
      exact add_pos_of_pos_of_nonneg (mul_pos (by omega) hu)
        (mul_nonneg hbt0 (den_bounds i).2.le)
  have hstepk : 0 < (up i).k + t*(low i).k := by
    rcases ht with h | h
    · have hi : i ≠ 0 := by
        intro hi
        have ht' := htone (Or.inl hi)
        omega
      rw [h, zero_mul, add_zero]
      have := (den_bounds i).1
      omega
    · rw [h, one_mul]
      have := (den_bounds i).1
      have := (den_bounds i).2
      omega
  have hqkp : q.k < p.k := by
    have hdiff : p.k - q.k = (up i).k + t*(low i).k := by
      rw [hp]
      dsimp [q, mix]
      ring
    omega
  have hstepe : 0 < err (up i) + (t:ℝ)*err (low i) := by
    rcases ht with h | h
    · simp [h, (err_bounds i).1]
    · rw [h, (err_bounds i).2.2]
      have he : 0 < (2-Real.sqrt 2) * err (up i) :=
        mul_pos (by linarith [sqrt_bounds.2]) (err_bounds i).1
      push_cast
      linarith
  have hqe : err q ≤ 1 := by
    have hdiff : err p - err q = err (up i) + (t:ℝ)*err (low i) := by
      rw [hp]
      dsimp only [q]
      rw [err_mix, err_mix]
      push_cast
      ring
    linarith [hpstrip.2.2]
  have hdet : det q p = a*t-b := by
    rw [hp]
    dsimp only [q]
    rw [det_mix_right, mix_sector_up, mix_sector_low]
    ring
  exact ⟨q, ⟨hqk, mix_sector_err_pos i (by omega) hbt0 hbt, hqe⟩,
    mix_in_sector hqk (by omega) hbt0 hbt, hqkp, by omega⟩
lemma num_upper {q : ℕ} (hq : 0 < q) :
    0 < (num q : ℝ) / (q : ℝ) - Real.sqrt 2 := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have he := (point_strip hq).2.1
  change 0 < (num q : ℝ) - ((q : ℤ) : ℝ)*Real.sqrt 2 at he
  push_cast at he
  apply sub_pos.mpr
  apply (lt_div_iff₀ hqR).mpr
  linarith

lemma num_min {q : ℕ} (hq : 0 < q) {c : ℤ}
    (hc : 0 < (c : ℝ) / (q : ℝ) - Real.sqrt 2) : num q ≤ c := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have h := (lt_div_iff₀ hqR).mp (sub_pos.mp hc)
  have h' : (q : ℝ) * Real.sqrt 2 < c := by linarith
  have hh := Int.floor_lt.mpr h'
  unfold num
  omega

lemma ratio_lt_iff_det {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    (num q : ℝ)/(q:ℝ) < (num d : ℝ)/(d:ℝ) ↔ det (point q) (point d) < 0 := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ hqR hdR]
  change (num q : ℝ) * (d:ℝ) < (num d : ℝ)*(q:ℝ) ↔
    num q * (d:ℤ) - (q:ℤ) * num d < 0
  rw [sub_neg, mul_comm (q:ℤ)]
  norm_cast

lemma row_iff_record (m q : ℕ) :
    q ∈ RowSet m ↔ 0 < q ∧ (∀ i, i < m → q ∉ RowSet i) ∧
      ∀ d, 0 < d → d < q → (∀ i, i < m → d ∉ RowSet i) →
        det (point q) (point d) < 0 := by
  rw [RowSet]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, hout, p, hp, h⟩
    refine ⟨hq, hout, fun d hd hdq hdout => (ratio_lt_iff_det hq hd).mp ?_⟩
    have hc := h d hd hdq hdout (num d) (num_upper hd)
    have hnum := num_min hq hp
    have hle : (num q : ℝ)/(q:ℝ) ≤ (p : ℝ)/(q:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnum) (Nat.cast_nonneg q)
    linarith
  · rintro ⟨hq, hout, h⟩
    refine ⟨hq, hout, num q, num_upper hq, ?_⟩
    intro d hd hdq hdout c hc
    have hr := (ratio_lt_iff_det hq hd).mpr (h d hd hdq hdout)
    have hnum := num_min hd hc
    have hle : (num d : ℝ)/(d:ℝ) ≤ (c : ℝ)/(d:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnum) (Nat.cast_nonneg d)
    linarith

lemma index_of_height {a : ℤ} {m : ℕ} (ha : 0 < a) (ham : a < (m:ℤ)+1) :
    ∃ i : ℕ, i < m ∧ a = (i:ℤ)+1 := by
  refine ⟨(a-1).toNat, ?_, ?_⟩ <;> omega

lemma row_iff_height (m q : ℕ) :
    q ∈ RowSet m ↔ 0 < q ∧ HasHeight (point q) ((m:ℤ)+1) := by
  induction m using Nat.strong_induction_on generalizing q with
  | h m ih =>
    rw [row_iff_record]
    constructor
    · rintro ⟨hq, hout, hr⟩
      have hp := point_strip hq
      obtain ⟨a, ha, hheight⟩ := height_exists hp.1 hp.2.1
      have hlo : (m:ℤ)+1 ≤ a := by
        by_contra! h
        obtain ⟨i, him, hi⟩ := index_of_height ha h
        exact hout i him ((ih i him q).mpr ⟨hq, hi ▸ hheight⟩)
      have hab : a ≤ (m:ℤ)+1 := by
        by_contra! h
        obtain ⟨pred, hpstrip, hpheight, hpk, hpd⟩ :=
          height_predecessor hp hheight (by omega)
        obtain ⟨d, hd, hpred⟩ := strip_point hpstrip
        subst pred
        have hdq : d < q := by
          change (d:ℤ) < (q:ℤ) at hpk
          exact_mod_cast hpk
        have hdout : ∀ i, i < m → d ∉ RowSet i := by
          intro i him hi
          have hh := height_unique ((ih i him d).mp hi).2 hpheight
          omega
        have hdet : det (point q) (point d) < 0 := hr d hd hdq hdout
        rw [det_swap (point d) (point q)] at hdet
        omega
      exact ⟨hq, (le_antisymm hab hlo) ▸ hheight⟩
    · rintro ⟨hq, hheight⟩
      refine ⟨hq, ?_, ?_⟩
      · intro i him hi
        have hh := height_unique ((ih i him q).mp hi).2 hheight
        omega
      · intro d hd hdq hdout
        by_contra! hcomp
        have hdet : det (point d) (point q) ≤ 0 := by
          rw [det_swap (point q) (point d)]
          omega
        have hp := point_strip hd
        obtain ⟨a, ha, hh⟩ := height_exists hp.1 hp.2.1
        have hdk : (point d).k < (point q).k := by
          change (d:ℤ) < (q:ℤ)
          exact_mod_cast hdq
        have hlt := height_lt_of_precedes hp.1 hp.2.1 hdk hdet hh hheight
        obtain ⟨i, him, hi⟩ := index_of_height ha hlt
        exact hdout i him ((ih i him d).mpr ⟨hd, hi ▸ hh⟩)
lemma det_trans_le {p q r : Pt} (hp : 0 ≤ p.k) (hq : 0 < q.k) (hr : 0 ≤ r.k)
    (hpq : det p q ≤ 0) (hqr : det q r ≤ 0) : det p r ≤ 0 := by
  have h : q.k * det p r = r.k * det p q + p.k * det q r := by
    unfold det
    ring
  by_contra! hpos
  have h₁ := mul_pos hq hpos
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hr hpq
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hp hqr
  linarith

lemma successor_in_height {p : Pt} {a : ℤ} (hpstrip : InStrip p) (ha : HasHeight p a) :
    ∃ i, let s := mix 1 p 1 (low i)
         InStrip s ∧ HasHeight s a ∧ p.k < s.k ∧ det p (low i) = a ∧
           ∀ r, InStrip r → HasHeight r a → p.k < r.k → r.k < s.k → False := by
  obtain ⟨i, b, hp, hb, hb'⟩ := sector_coordinates hpstrip.1 hpstrip.2.1 ha
  have ha' : 0 < a := by omega
  have hnb : 0 ≤ b+1 := by omega
  have hnb' : b+1 ≤ 2*a := by omega
  let s := mix 1 p 1 (low i)
  have hs : s = mix a (up i) (b+1) (low i) := by
    change mix 1 p 1 (low i) = _
    rw [hp]
    apply pt_ext <;> simp only [mix] <;> ring
  have hlt : p.k < s.k := by
    have := (den_bounds i).2
    simp only [s, mix, one_mul]
    omega
  have hsk : 0 < s.k := hpstrip.1.trans hlt
  have hse : 0 < err s := hs.symm ▸ mix_sector_err_pos i ha' hnb hnb'
  have hse' : err s ≤ 1 := by
    change err (mix 1 p 1 (low i)) ≤ 1
    rw [err_mix]
    push_cast
    linarith [hpstrip.2.2, low_neg i]
  have hsh : HasHeight s a := by
    rw [hs] at hsk ⊢
    exact mix_in_sector hsk ha' hnb hnb'
  have hpa : det p (low i) = a := by rw [hp, mix_sector_low]
  refine ⟨i, ⟨hsk, hse, hse'⟩, hsh, hlt, hpa, ?_⟩
  intro r hrstrip hrh hpr hrs
  have hdp : det r p ≤ 0 := by
    rw [det_swap p r]
    by_contra! h
    have hh : det p r ≤ 0 := by omega
    have := height_lt_of_precedes hpstrip.1 hpstrip.2.1 hpr hh ha hrh
    omega
  have hds : det s r ≤ 0 := by
    rw [det_swap r s]
    by_contra! h
    have hh : det r s ≤ 0 := by omega
    have := height_lt_of_precedes hrstrip.1 hrstrip.2.1 hrs hh hrh hsh
    omega
  have hpup : det p (up i) ≤ 0 := by
    rw [hp, mix_sector_up]
    omega
  have hsup : det (up (i+1)) s ≤ 0 := by
    rw [det_swap s (up (i+1)), hs, mix_sector_next]
    omega
  have hu_ge (j : ℕ) : 0 ≤ (up j).k := (Int.natCast_nonneg j).trans (den_bounds j).1
  have hl := det_trans_le hrstrip.1.le hpstrip.1 (hu_ge i) hdp hpup
  have hh := det_trans_le (hu_ge (i+1)) hsk hrstrip.1.le hsup hds
  rw [det_swap r (up (i+1))] at hh
  have hra := height_unique (height_in_sector hrstrip.1 hrstrip.2.1 hl (by omega)) hrh
  have hre := mix_expand r (up i) (low i) (det_basis i)
  rw [hra] at hre
  let c := -det r (up i)
  have hrk : r.k = a*(up i).k + c*(low i).k := (congrArg Pt.k hre).symm
  have hpk : p.k = a*(up i).k + b*(low i).k := congrArg Pt.k hp
  have hsk' : s.k = a*(up i).k + (b+1)*(low i).k := congrArg Pt.k hs
  by_cases hc : c ≤ b
  · have := mul_le_mul_of_nonneg_right hc (den_bounds i).2.le
    linarith
  · have := mul_le_mul_of_nonneg_right (show b+1 ≤ c by omega) (den_bounds i).2.le
    linarith

lemma err_weighted (i : ℕ) : ((i:ℝ)+1)*err (up i) ≤ 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs' : (5/4:ℝ) ≤ Real.sqrt 2 := by
    by_contra! h
    have hm := mul_self_lt_mul_self (Real.sqrt_nonneg 2) h
    nlinarith only [hs, hm]
  have hf : 3-2*Real.sqrt 2 ≤ (1/2:ℝ) := by linarith
  induction i with
  | zero =>
    change (((0:ℕ):ℝ)+1)*((1:ℤ) - (0:ℤ)*Real.sqrt 2) ≤ (1:ℝ)
    norm_num
  | succ i ih =>
    have he : err (up (i+1)) = (3-2*Real.sqrt 2)*err (up i) := by
      rw [up_step, err_mix, (err_bounds i).2.2]
      push_cast
      ring
    have hhalf := mul_le_mul_of_nonneg_right hf (err_bounds i).1.le
    have hcoef : (((i+1:ℕ):ℝ)+1)*(1/2) ≤ (i:ℝ)+1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    calc
      (((i+1:ℕ):ℝ)+1)*err (up (i+1)) ≤
          (((i+1:ℕ):ℝ)+1)*((1/2)*err (up i)) := by
        rw [he]
        exact mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ ≤ ((i:ℝ)+1)*err (up i) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (err_bounds i).1.le
      _ ≤ 1 := ih

lemma row_infinite (m : ℕ) : (RowSet m).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  let i := B+m+1
  let a : ℤ := (m:ℤ)+1
  let p := mix a (up i) 0 (low i)
  have ha : 0 < a := by dsimp [a]; omega
  have hia : a ≤ (i:ℤ)+1 := by dsimp [a, i]; omega
  have hui : 0 ≤ (up i).k := (Int.natCast_nonneg i).trans (den_bounds i).1
  have hmul : (up i).k ≤ a*(up i).k := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hui
  have hlarge : (B:ℤ) < p.k := by
    change (B:ℤ) < a*(up i).k+0*(low i).k
    have hdi := (den_bounds i).1
    have hBi : (B:ℤ) < (i:ℤ) := by dsimp [i]; omega
    omega
  have hpk : 0 < p.k := by omega
  have hpe : err p ≤ 1 := by
    change err (mix a (up i) 0 (low i)) ≤ 1
    rw [err_mix]
    push_cast
    rw [zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hia)
      (err_bounds i).1.le).trans (err_weighted i)
  have hpstrip : InStrip p :=
    ⟨hpk, mix_sector_err_pos i ha le_rfl (by omega), hpe⟩
  have hph : HasHeight p a := mix_in_sector hpk ha le_rfl (by omega)
  obtain ⟨q,hq,hqp⟩ := strip_point hpstrip
  have hrow : q ∈ RowSet m := (row_iff_height m q).mpr ⟨hq, hqp ▸ hph⟩
  have hqB : q ≤ B := hB hrow
  rw [hqp] at hlarge
  change (B:ℤ) < (q:ℤ) at hlarge
  omega
lemma adjacent {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ i, point (D n (k+1)) = mix 1 (point (D n k)) 1 (low i) ∧
      det (point (D n k)) (low i) = (n:ℤ) := by
  let m := n-1
  let t := k-1
  let N := Nat.nth (· ∈ RowSet m)
  have hm : (m:ℤ)+1 = (n:ℤ) := by dsimp [m]; omega
  have hD : D n k = N t := rfl
  have hD' : D n (k+1) = N (t+1) := by
    change Nat.nth (· ∈ RowSet m) (k+1-1) = Nat.nth (· ∈ RowSet m) (t+1)
    congr 1
    dsimp [t]
    omega
  have hi : (RowSet m).Infinite := row_infinite m
  have hmono : StrictMono N := Nat.nth_strictMono hi
  have hmem (j : ℕ) : N j ∈ RowSet m := Nat.nth_mem_of_infinite hi j
  have hq : D n k ∈ RowSet m := hD.symm ▸ hmem t
  obtain ⟨hqpos,hqheight⟩ := (row_iff_height m _).mp hq
  obtain ⟨i, hsstrip, hsh, hlt, hdet, hnone⟩ :=
    successor_in_height (point_strip hqpos) hqheight
  obtain ⟨v, hvpos, hv⟩ := strip_point hsstrip
  have hvrow : v ∈ RowSet m := (row_iff_height m v).mpr ⟨hvpos, hv ▸ hsh⟩
  obtain ⟨j,hj⟩ : ∃ j, N j = v :=
    Nat.subset_range_nth (p := (· ∈ RowSet m)) hvrow
  have hqv : N t < v := by
    rw [hv] at hlt
    change (D n k : ℤ) < (v:ℤ) at hlt
    rw [hD] at hlt
    exact_mod_cast hlt
  have hjlt : t < j := hmono.lt_iff_lt.mp (hj.symm ▸ hqv)
  have hj' : j = t+1 := by
    by_contra hne
    have hnlt : N t < N (t+1) := hmono (Nat.lt_succ_self t)
    have hnlv : N (t+1) < v := hj ▸ hmono (show t+1 < j by omega)
    obtain ⟨hpos, hheight⟩ := (row_iff_height m _).mp (hmem (t+1))
    apply hnone (point (N (t+1))) (point_strip hpos) hheight
    · change (D n k : ℤ) < (N (t+1):ℤ)
      rw [hD]
      exact_mod_cast hnlt
    · rw [hv]
      change (N (t+1):ℤ) < (v:ℤ)
      exact_mod_cast hnlv
  rw [hj'] at hj
  exact ⟨i, (hD'.trans hj).symm ▸ hv.symm, hm ▸ hdet⟩

end A143528

open A143528 OMA.S_oeis_a143528

theorem OMA.solution : type_of% @OMA.S_oeis_a143528.main := by
  intro n k hn hk
  obtain ⟨i, hi, hdet⟩ := adjacent hn hk
  have hh := congrArg Pt.h hi
  have hk' := congrArg Pt.k hi
  change num (D n (k+1)) = 1*num (D n k)+1*(low i).h at hh
  change (D n (k+1):ℤ) = 1*(D n k:ℤ)+1*(low i).k at hk'
  have hhZ : num (D n (k+1))-num (D n k) = (low i).h := by omega
  have hkZ : (D n (k+1):ℤ)-(D n k:ℤ) = (low i).k := by omega
  have hhQ : (num (D n (k+1)):ℚ)-(num (D n k):ℚ) = ((low i).h:ℚ) := by
    exact_mod_cast hhZ
  have hkQ : (D n (k+1):ℚ)-(D n k:ℚ) = ((low i).k:ℚ) := by
    exact_mod_cast hkZ
  constructor
  · exact ⟨i, by rw [hhQ, hkQ, (low_cf i).1]⟩
  · change det (point (D n k)) (point (D n (k+1))) = (n:ℤ)
    rw [hi, det_mix_right, det_self, hdet]
    ring
