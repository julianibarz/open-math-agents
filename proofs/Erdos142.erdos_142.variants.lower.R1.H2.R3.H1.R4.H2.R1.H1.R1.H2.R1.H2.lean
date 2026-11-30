import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Four successive Cauchy–Schwarz steps bound the balanced 5-AP average. -/

open Finset
open scoped BigOperators

private lemma avg_congr {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a = g a) :
    (𝔼 a, f a) = 𝔼 a, g a :=
  Finset.expect_congr rfl fun a _ => h a

private lemma avg_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    (𝔼 a, f a) ≤ 𝔼 a, g a :=
  Finset.expect_le_expect fun a _ => h a

private lemma weighted_cs {A : Type*} [Fintype A] [Nonempty A] (w F : A → ℝ)
    (hw : ∀ a, |w a| ≤ 1) :
    (𝔼 a, w a * F a) ^ 2 ≤ 𝔼 a, F a ^ 2 := by
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hsum : ∑ a, w a ^ 2 ≤ (Fintype.card A : ℝ) := by
    calc
      ∑ a, w a ^ 2 ≤ ∑ _ : A, (1 : ℝ) :=
        sum_le_sum fun a _ => (sq_le_one_iff_abs_le_one _).mpr (hw a)
      _ = _ := by simp
  have hcs := (sum_mul_sq_le_sq_mul_sq univ w F).trans
    (mul_le_mul_of_nonneg_right hsum (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [Fintype.expect_eq_sum_div_card, div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hc) hc).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hcs hc.le]

private lemma avg_pow_two {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (k : ℕ) :
    (𝔼 a, f a) ^ (2^k) ≤ 𝔼 a, f a ^ (2^k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h := weighted_cs (fun _ : A => (1 : ℝ)) f (by simp)
    simp only [one_mul] at h
    rw [pow_succ, pow_mul']
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (by simpa only [pow_mul'] using ih (fun a => f a ^ 2))

section
variable {K : Type*} [Field K] [Fintype K]

private def derivative (g : K → ℝ) (h : K) (x : K) := g x * g (x+h)

private noncomputable def cube : ℕ → (K → ℝ) → ℝ
  | 0, g => 𝔼 x, g x
  | k+1, g => 𝔼 h, cube k (derivative g h)

private noncomputable def pattern (L : List K) (b : K → K → ℝ) (i : K) (g : K → ℝ) :=
  𝔼 u, 𝔼 d, g (u+i*d) * (L.map (fun j => b j (u+j*d))).prod

omit [Fintype K] in
private lemma abs_derivative (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) (h x : K) :
    |derivative f h x| ≤ 1 := by
  rw [derivative, abs_mul]
  simpa using mul_le_mul (hf x) (hf (x+h)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

private lemma fiber (a : K) (F : K → K → ℝ) :
    (𝔼 u, 𝔼 d, F u d) = 𝔼 v, 𝔼 d, F (v-a*d) d := by
  rw [Finset.expect_comm univ univ F, Finset.expect_comm univ univ (fun v d => F (v-a*d) d)]
  exact avg_congr fun d =>
    (Fintype.expect_equiv (Equiv.subRight (a*d)) (fun v => F (v-a*d) d) (fun u => F u d) (fun _ => rfl)).symm

private lemma fiber_square (F : K → ℝ) :
    (𝔼 d, F d) ^ 2 = 𝔼 h, 𝔼 d, F d * F (d+h) := by
  rw [Finset.expect_comm]
  have translate (d : K) : (𝔼 h, F (d+h)) = 𝔼 t, F t :=
    Fintype.expect_equiv (Equiv.addLeft d) (fun t => F (d+t)) F (fun _ => rfl)
  calc
    _ = 𝔼 d, F d * 𝔼 t, F t := by rw [pow_two, Finset.expect_mul]
    _ = _ := avg_congr fun d => by rw [← Finset.mul_expect, translate d]

private lemma one_step (a i : K) (L : List K) (b : K → K → ℝ) (g : K → ℝ)
    (ha : ∀ x, |b a x| ≤ 1) :
    pattern (a::L) b i g ^ 2 ≤
      𝔼 h, pattern L (fun j => derivative (b j) ((j-a)*h)) i (derivative g ((i-a)*h)) := by
  let F (v d : K) := g (v-a*d+i*d) * (L.map (fun j => b j (v-a*d+j*d))).prod
  have e : pattern (a::L) b i g = 𝔼 v, b a v * (𝔼 d, F v d) := by
    unfold pattern
    rw [fiber a]
    simp only [List.map_cons, List.prod_cons]
    refine avg_congr fun v => ?_
    rw [Finset.mul_expect]
    refine avg_congr fun d => ?_
    rw [show v-a*d+a*d=v by ring]
    unfold F
    ring
  rw [e]
  refine (weighted_cs (b a) (fun v => 𝔼 d, F v d) ha).trans_eq ?_
  simp_rw [fiber_square]
  rw [Finset.expect_comm]
  refine avg_congr fun h => ?_
  unfold pattern
  conv_rhs => rw [fiber a]
  refine avg_congr fun v => avg_congr fun d => ?_
  dsimp only [F, derivative]
  have he (j : K) : v-a*(d+h)+j*(d+h) = v-a*d+j*d+(j-a)*h := by ring
  simp_rw [he]
  have hl (M : List K) :
      (M.map (fun j => b j (v-a*d+j*d))).prod *
        (M.map (fun j => b j (v-a*d+j*d+(j-a)*h))).prod =
      (M.map (fun j => b j (v-a*d+j*d)*b j (v-a*d+j*d+(j-a)*h))).prod := by
    induction M with
    | nil => simp
    | cons j M ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [mul_mul_mul_comm, ih]
  rw [mul_mul_mul_comm, hl]

private theorem von_neumann (L : List K) (b : K → K → ℝ) (i : K) (g : K → ℝ)
    (hi : i ∉ L) (hb : ∀ j ∈ L, ∀ x, |b j x| ≤ 1) :
    pattern L b i g ^ (2^L.length) ≤ cube L.length g := by
  induction L generalizing b g with
  | nil =>
    simp only [List.length_nil, pow_zero, pow_one, pattern, List.map_nil, List.prod_nil, mul_one, cube]
    rw [Finset.expect_comm]
    exact le_of_eq (by
      have e (d : K) : (𝔼 u, g (u+i*d)) = 𝔼 x, g x :=
      Fintype.expect_equiv (Equiv.addRight (i*d)) _ _ (fun _ => rfl)
      simp_rw [e, Fintype.expect_const])
  | cons a L ih =>
    have hne : i-a ≠ 0 := sub_ne_zero.mpr (fun h => hi (by simp [h]))
    have hstep := one_step a i L b g (hb a (by simp))
    let P (h : K) := pattern L (fun j => derivative (b j) ((j-a)*h)) i (derivative g ((i-a)*h))
    change pattern (a::L) b i g ^ 2 ≤ 𝔼 h, P h at hstep
    simp only [List.length_cons, pow_succ, pow_mul', cube]
    calc
      _ ≤ (𝔼 h, P h) ^ (2^L.length) := pow_le_pow_left₀ (sq_nonneg _) hstep _
      _ ≤ 𝔼 h, P h ^ (2^L.length) := avg_pow_two P _
      _ ≤ 𝔼 h, cube L.length (derivative g ((i-a)*h)) := by
        refine avg_mono fun h => ih _ _ (fun hx => hi (List.mem_cons_of_mem _ hx)) ?_
        exact fun j hj => abs_derivative _ (hb j (List.mem_cons_of_mem _ hj)) _
      _ = _ := Fintype.expect_equiv (Equiv.mulLeft₀ _ hne) _ _ (fun _ => rfl)

end

private noncomputable def apFive {K : Type*} [Field K] [Fintype K]
    (f₀ f₁ f₂ f₃ f₄ : K → ℝ) : ℝ :=
  𝔼 u, 𝔼 d, f₀ u * f₁ (u+d) * f₂ (u+2*d) * f₃ (u+3*d) * f₄ (u+4*d)

private lemma bounded_five_gap {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hp5 : 5 ≤ p) :
    let α := (E.card : ℝ) / p
    let ind : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
    let f : ZMod p → ℝ := fun x => ind x - α
    ∃ M : ℝ, 0 ≤ M ∧ M^16 ≤ cube 4 f ∧
      |apFive ind ind ind ind ind - α^5| ≤ (1+α+α^2+α^3+α^4)*M := by
  dsimp only
  let α := (E.card : ℝ) / p
  let ind : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  let f : ZMod p → ℝ := fun x => ind x - α
  let u : ZMod p → ℝ := fun _ => 1
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have α₀ : 0 ≤ α := by dsimp [α]; positivity
  have hi (x : ZMod p) : |ind x| ≤ 1 := by by_cases hx : x ∈ E <;> simp [ind, hx]
  have cast_ne {a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
      (a : ZMod p) ≠ (b : ZMod p) := by
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at he
    exact hne he
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h02 : (0 : ZMod p) ≠ 2 := by
    simpa using cast_ne (a:=0) (b:=2) (by omega) (by omega) (by omega)
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa using cast_ne (a:=0) (b:=3) (by omega) (by omega) (by omega)
  have h04 : (0 : ZMod p) ≠ 4 := by
    simpa using cast_ne (a:=0) (b:=4) (by omega) (by omega) (by omega)
  have h12 : (1 : ZMod p) ≠ 2 := by
    simpa using cast_ne (a:=1) (b:=2) (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa using cast_ne (a:=1) (b:=3) (by omega) (by omega) (by omega)
  have h14 : (1 : ZMod p) ≠ 4 := by
    simpa using cast_ne (a:=1) (b:=4) (by omega) (by omega) (by omega)
  have h23 : (2 : ZMod p) ≠ 3 := by
    simpa using cast_ne (a:=2) (b:=3) (by omega) (by omega) (by omega)
  have h24 : (2 : ZMod p) ≠ 4 := by
    simpa using cast_ne (a:=2) (b:=4) (by omega) (by omega) (by omega)
  have h34 : (3 : ZMod p) ≠ 4 := by
    simpa using cast_ne (a:=3) (b:=4) (by omega) (by omega) (by omega)
  let T0 := apFive f ind ind ind ind
  have t0 : T0^16 ≤ cube 4 f := by
    have hb (k x : ZMod p) : |(fun _ x => ind x) k x| ≤ 1 := by
      exact hi x
    have hne : (0 : ZMod p) ∉ [1, 2, 3, 4] := by
      simp [List.mem_cons, h01, h02, h03, h04]
    have h := von_neumann [1, 2, 3, 4] (fun _ x => ind x) (0 : ZMod p) f hne (fun k _ => hb k)
    have ev : T0 = pattern [1, 2, 3, 4] (fun _ x => ind x) (0 : ZMod p) f := by
      exact avg_congr fun x => avg_congr fun d => by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, zero_mul, add_zero, one_mul, mul_one]
        ring
    rw [ev]
    exact h
  let T1 := apFive u f ind ind ind
  have t1 : T1^16 ≤ cube 4 f := by
    have hb (k x : ZMod p) : |(fun k x => if k.val < 1 then 1 else ind x) k x| ≤ 1 := by
      change |(if k.val < 1 then (1:ℝ) else ind x)| ≤ 1; split_ifs <;> simp [hi]
    have hne : (1 : ZMod p) ∉ [0, 2, 3, 4] := by
      simp [List.mem_cons, Ne.symm h01, h12, h13, h14]
    have h := von_neumann [0, 2, 3, 4] (fun k x => if k.val < 1 then 1 else ind x) (1 : ZMod p) f hne (fun k _ => hb k)
    have v0 : (0 : ZMod p).val = 0 := ZMod.val_zero
    have v2 : (2 : ZMod p).val = 2 := by
      simpa using (ZMod.val_natCast_of_lt (show 2 < p by omega))
    have v3 : (3 : ZMod p).val = 3 := by
      simpa using (ZMod.val_natCast_of_lt (show 3 < p by omega))
    have v4 : (4 : ZMod p).val = 4 := by
      simpa using (ZMod.val_natCast_of_lt (show 4 < p by omega))
    have ev : T1 = pattern [0, 2, 3, 4] (fun k x => if k.val < 1 then 1 else ind x) (1 : ZMod p) f := by
      exact avg_congr fun x => avg_congr fun d => by
        simp only [u, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, zero_mul, add_zero, one_mul, mul_one, v0, v2, v3, v4]
        norm_num
        ring
    rw [ev]
    exact h
  let T2 := apFive u u f ind ind
  have t2 : T2^16 ≤ cube 4 f := by
    have hb (k x : ZMod p) : |(fun k x => if k.val < 2 then 1 else ind x) k x| ≤ 1 := by
      change |(if k.val < 2 then (1:ℝ) else ind x)| ≤ 1; split_ifs <;> simp [hi]
    have hne : (2 : ZMod p) ∉ [0, 1, 3, 4] := by
      simp [List.mem_cons, Ne.symm h02, Ne.symm h12, h23, h24]
    have h := von_neumann [0, 1, 3, 4] (fun k x => if k.val < 2 then 1 else ind x) (2 : ZMod p) f hne (fun k _ => hb k)
    have v0 : (0 : ZMod p).val = 0 := ZMod.val_zero
    have v1 : (1 : ZMod p).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (show 1 < p by omega))
    have v3 : (3 : ZMod p).val = 3 := by
      simpa using (ZMod.val_natCast_of_lt (show 3 < p by omega))
    have v4 : (4 : ZMod p).val = 4 := by
      simpa using (ZMod.val_natCast_of_lt (show 4 < p by omega))
    have ev : T2 = pattern [0, 1, 3, 4] (fun k x => if k.val < 2 then 1 else ind x) (2 : ZMod p) f := by
      exact avg_congr fun x => avg_congr fun d => by
        simp only [u, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, zero_mul, add_zero, one_mul, mul_one, v0, v1, v3, v4]
        norm_num
        ring
    rw [ev]
    exact h
  let T3 := apFive u u u f ind
  have t3 : T3^16 ≤ cube 4 f := by
    have hb (k x : ZMod p) : |(fun k x => if k.val < 3 then 1 else ind x) k x| ≤ 1 := by
      change |(if k.val < 3 then (1:ℝ) else ind x)| ≤ 1; split_ifs <;> simp [hi]
    have hne : (3 : ZMod p) ∉ [0, 1, 2, 4] := by
      simp [List.mem_cons, Ne.symm h03, Ne.symm h13, Ne.symm h23, h34]
    have h := von_neumann [0, 1, 2, 4] (fun k x => if k.val < 3 then 1 else ind x) (3 : ZMod p) f hne (fun k _ => hb k)
    have v0 : (0 : ZMod p).val = 0 := ZMod.val_zero
    have v1 : (1 : ZMod p).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (show 1 < p by omega))
    have v2 : (2 : ZMod p).val = 2 := by
      simpa using (ZMod.val_natCast_of_lt (show 2 < p by omega))
    have v4 : (4 : ZMod p).val = 4 := by
      simpa using (ZMod.val_natCast_of_lt (show 4 < p by omega))
    have ev : T3 = pattern [0, 1, 2, 4] (fun k x => if k.val < 3 then 1 else ind x) (3 : ZMod p) f := by
      exact avg_congr fun x => avg_congr fun d => by
        simp only [u, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, zero_mul, add_zero, one_mul, mul_one, v0, v1, v2, v4]
        norm_num
    rw [ev]
    exact h
  let T4 := apFive u u u u f
  have t4 : T4^16 ≤ cube 4 f := by
    have hb (k x : ZMod p) : |(fun k x => if k.val < 4 then 1 else ind x) k x| ≤ 1 := by
      change |(if k.val < 4 then (1:ℝ) else ind x)| ≤ 1; split_ifs <;> simp [hi]
    have hne : (4 : ZMod p) ∉ [0, 1, 2, 3] := by
      simp [List.mem_cons, Ne.symm h04, Ne.symm h14, Ne.symm h24, Ne.symm h34]
    have h := von_neumann [0, 1, 2, 3] (fun k x => if k.val < 4 then 1 else ind x) (4 : ZMod p) f hne (fun k _ => hb k)
    have v0 : (0 : ZMod p).val = 0 := ZMod.val_zero
    have v1 : (1 : ZMod p).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (show 1 < p by omega))
    have v2 : (2 : ZMod p).val = 2 := by
      simpa using (ZMod.val_natCast_of_lt (show 2 < p by omega))
    have v3 : (3 : ZMod p).val = 3 := by
      simpa using (ZMod.val_natCast_of_lt (show 3 < p by omega))
    have ev : T4 = pattern [0, 1, 2, 3] (fun k x => if k.val < 4 then 1 else ind x) (4 : ZMod p) f := by
      exact avg_congr fun x => avg_congr fun d => by
        simp only [u, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, zero_mul, add_zero, one_mul, mul_one, v0, v1, v2, v3]
        norm_num
    rw [ev]
    exact h

  let c := max |T0| (max |T1| (max |T2| (max |T3| |T4|)))
  have hc₀ : 0 ≤ c := (abs_nonneg T0).trans (le_max_left _ _)
  have h0 : |T0| ≤ c := le_max_left _ _
  have h1 : |T1| ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : |T2| ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : |T3| ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h4 : |T4| ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hc : c^16 ≤ cube 4 f := by
    have combine (x y : ℝ) (hx : x^16 ≤ cube 4 f) (hy : y^16 ≤ cube 4 f) :
        max x y ^ 16 ≤ cube 4 f := by
      rcases le_total x y with hxy|hyx
      · simpa only [max_eq_right hxy] using hy
      · simpa only [max_eq_left hyx] using hx
    have ev (t : ℝ) : |t|^16 = t^16 := (by decide : Even (16 : ℕ)).pow_abs t
    have lift (t : ℝ) (ht : t^16 ≤ cube 4 f) : |t|^16 ≤ cube 4 f := by rwa [ev]
    exact combine _ _ (lift T0 t0) (combine _ _ (lift T1 t1)
      (combine _ _ (lift T2 t2) (combine _ _ (lift T3 t3) (lift T4 t4))))
  refine ⟨c,hc₀,hc,?_⟩
  have telescoping : apFive ind ind ind ind ind - α^5 =
      T0 + α*T1 + α^2*T2 + α^3*T3 + α^4*T4 := by
    simp only [T0,T1,T2,T3,T4,apFive, Finset.mul_expect, ← Finset.expect_add_distrib]
    rw [show α^5 = (𝔼 _x : ZMod p, 𝔼 _d : ZMod p, α^5) by simp, ←Finset.expect_sub_distrib]
    refine avg_congr fun x => ?_
    rw [←Finset.expect_sub_distrib]
    exact avg_congr fun d => by dsimp [f,u]; ring
  rw [telescoping]
  calc
    _ ≤ |T0| + |α*T1| + |α^2*T2| + |α^3*T3| + |α^4*T4| := by
      calc
        _ ≤ |T0 + α*T1 + α^2*T2 + α^3*T3| + |α^4*T4| := abs_add_le _ _
        _ ≤ |T0 + α*T1 + α^2*T2| + |α^3*T3| + |α^4*T4| := by
          gcongr
          exact abs_add_le _ _
        _ ≤ |T0 + α*T1| + |α^2*T2| + |α^3*T3| + |α^4*T4| := by
          gcongr
          exact abs_add_le _ _
        _ ≤ _ := by
          gcongr
          exact abs_add_le _ _
    _ ≤ c + α*c + α^2*c + α^3*c + α^4*c := by
      simp only [abs_mul, abs_pow, abs_of_nonneg α₀]
      exact add_le_add (add_le_add (add_le_add (add_le_add h0
        (mul_le_mul_of_nonneg_left h1 α₀)) (mul_le_mul_of_nonneg_left h2 (by positivity)))
        (mul_le_mul_of_nonneg_left h3 (by positivity))) (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = _ := by ring

private lemma diagonal_five {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) :
    let ind : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
    apFive ind ind ind ind ind = (E.card : ℝ) / (p : ℝ)^2 := by
  let ind : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  change apFive ind ind ind ind ind = _
  have eval (x d : ZMod p) : ind x * ind (x+d) * ind (x+2*d) * ind (x+3*d) * ind (x+4*d) =
      if d=0 then ind x else 0 := by
    by_cases h : d=0
    · subst d
      by_cases hx : x ∈ E <;> simp [ind,hx]
    · rw [if_neg h]
      by_cases h₀ : x ∈ E
      · by_cases h₁ : x+d ∈ E
        · by_cases h₂ : x+2*d ∈ E
          · by_cases h₃ : x+3*d ∈ E
            · by_cases h₄ : x+4*d ∈ E
              · exfalso
                apply hE
                refine ⟨x,d,h,fun i hi => ?_⟩
                interval_cases i
                · simpa using h₀
                · simpa using h₁
                · simpa using h₂
                · simpa using h₃
                · simpa using h₄
              · simp [ind,h₄]
            · simp [ind,h₃]
          · simp [ind,h₂]
        · simp [ind,h₁]
      · simp [ind,h₀]
  simp_rw [apFive, eval, Fintype.expect_eq_sum_div_card, ZMod.card]
  simp [ind, ← Finset.sum_div, div_div, pow_two]

private lemma cube_four_sum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    (p : ℝ)^5 * cube 4 f =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        derivative (derivative (derivative (derivative f h₁) h₂) h₃) h₄ x := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  simp only [cube, Fintype.expect_eq_sum_div_card, ZMod.card, ← Finset.sum_div, div_div]
  field_simp


private lemma density_four_fifths {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) :
    (E.card : ℝ) / p ≤ 4/5 := by
  let A (x : ZMod p) : ℝ := if x ∈ E then 1 else 0
  have translate (i : Fin 5) : (∑ x : ZMod p, A (x+(i.val : ZMod p))) = E.card := by
    calc
      _ = ∑ x : ZMod p, A x :=
        Fintype.sum_equiv (Equiv.addRight (i.val : ZMod p)) _ _ (fun _ => rfl)
      _ = _ := by simp [A]
  have pointwise (x : ZMod p) : ∑ i : Fin 5, A (x+(i.val : ZMod p)) ≤ 4 := by
    obtain ⟨j,hj,hjE⟩ : ∃ j : ℕ, j < 5 ∧ x+(j : ZMod p) ∉ E := by
      by_contra! h
      exact hE ⟨x,1,one_ne_zero,fun i hi => by simpa using h i hi⟩
    let j₀ : Fin 5 := ⟨j,hj⟩
    have hz : A (x+(j₀.val : ZMod p)) = 0 := if_neg hjE
    rw [← Finset.sum_erase_add _ _ (mem_univ j₀), hz, add_zero]
    calc
      _ ≤ ∑ _i ∈ (univ.erase j₀), (1:ℝ) := sum_le_sum (fun i _ => by dsimp [A]; split_ifs <;> norm_num)
      _ = _ := by simp [Finset.card_erase_of_mem (mem_univ j₀)]
  have hb : 5*(E.card : ℝ) ≤ 4*(p : ℝ) := calc
    _ = ∑ _i : Fin 5, (E.card : ℝ) := by simp [nsmul_eq_mul]
    _ = ∑ i : Fin 5, ∑ x : ZMod p, A (x+(i.val : ZMod p)) := by simp only [translate]
    _ = ∑ x : ZMod p, ∑ i : Fin 5, A (x+(i.val : ZMod p)) := sum_comm
    _ ≤ ∑ _x : ZMod p, (4 : ℝ) := sum_le_sum (fun x _ => pointwise x)
    _ = _ := by simp [ZMod.card, nsmul_eq_mul, mul_comm]
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  apply (div_le_iff₀ hp).mpr
  linarith only [hb]

private lemma expanded_cube {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    (p : ℝ)^5 * cube 4 f =
    ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := by
  rw [cube_four_sum]
  refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ =>
    sum_congr rfl fun h₃ _ => sum_congr rfl fun h₄ _ =>
      sum_congr rfl fun x _ => ?_
  simp only [derivative]
  simp only [add_assoc, add_left_comm, add_comm]
  ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro p _ hp7 E hE
  dsimp only
  let α := (E.card : ℝ) / p
  let ind : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  let f : ZMod p → ℝ := fun x => ind x - α
  obtain ⟨M,hM,hMC,hgap⟩ := bounded_five_gap E (by omega)
  have α₀ : 0 ≤ α := by dsimp [α]; positivity
  have α₁ : α ≤ 4/5 := density_four_fifths E hE
  have hs : 1+α+α^2+α^3+α^4 ≤ 4 := by
    have h2 := pow_le_pow_left₀ α₀ α₁ 2
    have h3 := pow_le_pow_left₀ α₀ α₁ 3
    have h4 := pow_le_pow_left₀ α₀ α₁ 4
    norm_num at h2 h3 h4
    linarith
  have hn : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hdiag : apFive ind ind ind ind ind = (E.card:ℝ)/(p:ℝ)^2 := diagonal_five E hE
  change |apFive ind ind ind ind ind - α^5| ≤ (1+α+α^2+α^3+α^4)*M at hgap
  rw [hdiag] at hgap
  have hd : |(E.card:ℝ)/(p:ℝ)^2-α^5| ≤ 4*M :=
    hgap.trans (mul_le_mul_of_nonneg_right hs hM)
  have hpowers : ((E.card:ℝ)/(p:ℝ)^2-α^5)^16 ≤ (4:ℝ)^16*cube 4 f := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 16
    rw [(by decide : Even (16 : ℕ)).pow_abs, mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hMC (by positivity))
  change ((E.card:ℝ) - α^5 * (p:ℝ)^2)^16 ≤ (4:ℝ)^16*(p:ℝ)^27 * _
  rw [←expanded_cube]
  calc
    _ = (((E.card:ℝ)/(p:ℝ)^2-α^5) * (p:ℝ)^2)^16 := by
      congr 1
      field_simp
    _ ≤ (4:ℝ)^16*cube 4 f * ((p:ℝ)^2)^16 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hpowers (by positivity)
    _ = _ := by ring
