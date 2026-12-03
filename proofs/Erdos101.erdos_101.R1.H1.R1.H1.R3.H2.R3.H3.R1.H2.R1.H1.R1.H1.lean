import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1_H1_R1
/- References:
Mathlib, affineSpan_pair_eq_of_mem_of_mem_of_ne, https://leanprover-community.github.io/mathlib4_docs/
-/
open Finset
open scoped BigOperators Classical
namespace MonotoneExtract

private lemma fixedColors {V : Type*} [Fintype V] (x y z : V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Fintype.card (V → Fin 3) ≤ 27 *
      Fintype.card {c : V → Fin 3 // c x = 0 ∧ c y = 1 ∧ c z = 2} := by
  classical
  let paint (c : V → Fin 3) (v : V) : Fin 3 :=
    if v = x then 0 else if v = y then 1 else if v = z then 2 else c v
  let encode (c : V → Fin 3) :
      {d : V → Fin 3 // d x = 0 ∧ d y = 1 ∧ d z = 2} × (Fin 3 × Fin 3 × Fin 3) :=
    (⟨paint c, by simp [paint, hxy.symm, hxz.symm, hyz.symm]⟩, c x, c y, c z)
  have hi : Function.Injective encode := by
    intro c d h
    funext v
    by_cases hvx : v = x
    · subst v
      exact congrArg (fun t => t.2.1) h
    by_cases hvy : v = y
    · subst v
      exact congrArg (fun t => t.2.2.1) h
    by_cases hvz : v = z
    · subst v
      exact congrArg (fun t => t.2.2.2) h
    have hh := congrArg (fun t => t.1.val v) h
    simpa [encode, paint, hvx, hvy, hvz] using hh
  simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective encode hi

private lemma selectColors {V I : Type*} [Fintype V] [Fintype I] (x y z : I → V)
    (hxy : ∀ i, x i ≠ y i) (hxz : ∀ i, x i ≠ z i) (hyz : ∀ i, y i ≠ z i) :
    ∃ c : V → Fin 3, Fintype.card I ≤ 27 *
      (univ.filter (fun i => c (x i) = 0 ∧ c (y i) = 1 ∧ c (z i) = 2)).card := by
  classical
  let good (c : V → Fin 3) (i : I) := c (x i) = 0 ∧ c (y i) = 1 ∧ c (z i) = 2
  have count (i : I) : Fintype.card (V → Fin 3) ≤
      27 * ∑ c : V → Fin 3, (if good c i then 1 else 0 : ℕ) := by
    simpa only [Fintype.card_subtype, Finset.card_filter, good] using
      fixedColors (x i) (y i) (z i) (hxy i) (hxz i) (hyz i)
  by_contra! h
  have hlt (c : V → Fin 3) : 27 * ∑ i : I, (if good c i then 1 else 0 : ℕ) < Fintype.card I := by
    simpa only [good, Finset.card_filter] using h c
  have ha := Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ => count i)
  have hb := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (V → Fin 3)))
    univ_nonempty (fun c _ => hlt c)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum] at ha hb
  rw [Finset.sum_comm] at ha
  have hh := lt_of_le_of_lt ha hb
  simpa [Nat.mul_comm] using hh
end MonotoneExtract
open EuclideanGeometry
namespace MonotoneExtract

private lemma orderedTriple (U : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (slope : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1))
    (w : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ L = line[ℝ, a, b] ∧ c ∈ L) :
    ∃ x y z : U,
      x.val 0 < y.val 0 ∧ y.val 0 < z.val 0 ∧
      x.val 1 < y.val 1 ∧ y.val 1 < z.val 1 ∧
      line[ℝ, x.val, y.val] = L ∧ z.val ∈ L := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, rfl, hcL⟩ := w
  have haL := left_mem_affineSpan_pair ℝ a b
  have hbL := right_mem_affineSpan_pair ℝ a b
  have diff {p q : ℝ²} (hp : p ∈ line[ℝ, a,b]) (hq : q ∈ line[ℝ, a,b])
      (hpq : p ≠ q) : p 0 ≠ q 0 := by
    intro he
    simpa [he] using slope p hp q hq hpq
  have inc {p q : ℝ²} (hp : p ∈ line[ℝ, a,b]) (hq : q ∈ line[ℝ, a,b])
      (hpq : p 0 < q 0) : p 1 < q 1 := by
    have hn : p ≠ q := fun he => hpq.ne (congrArg (fun v : ℝ² => v 0) he)
    have hh := slope q hq p hp hn.symm
    exact sub_pos.mp (pos_of_mul_pos_right hh (sub_nonneg.mpr hpq.le))
  have mk {p q r : ℝ²} (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U)
      (hpL : p ∈ line[ℝ,a,b]) (hqL : q ∈ line[ℝ,a,b]) (hrL : r ∈ line[ℝ,a,b])
      (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
      ∃ x y z : U, x.val 0 < y.val 0 ∧ y.val 0 < z.val 0 ∧
        x.val 1 < y.val 1 ∧ y.val 1 < z.val 1 ∧
        line[ℝ, x.val, y.val] = line[ℝ,a,b] ∧ z.val ∈ line[ℝ,a,b] :=
    ⟨⟨p,hp⟩, ⟨q,hq⟩, ⟨r,hr⟩, hpq, hqr, inc hpL hqL hpq, inc hqL hrL hqr,
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL (fun he => hpq.ne (congrArg (fun v : ℝ² => v 0) he)), hrL⟩
  rcases lt_or_gt_of_ne (diff haL hbL hab) with h | h
  · rcases lt_or_gt_of_ne (diff hbL hcL hbc) with j | j
    · exact mk ha hb hc haL hbL hcL h j
    · rcases lt_or_gt_of_ne (diff haL hcL hac) with k | k
      · exact mk ha hc hb haL hcL hbL k j
      · exact mk hc ha hb hcL haL hbL k h
  · rcases lt_or_gt_of_ne (diff haL hcL hac) with j | j
    · exact mk hb ha hc hbL haL hcL h j
    · rcases lt_or_gt_of_ne (diff hbL hcL hbc) with k | k
      · exact mk hb hc ha hbL hcL haL k j
      · exact mk hc hb ha hcL hbL haL k h
end MonotoneExtract

open MonotoneExtract EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro U A hA
  have ordered (i : A) := orderedTriple U i.val (hA i.val i.property).1 (hA i.val i.property).2
  choose x y z hx hy hu hv hline hz using ordered
  have neq {p q : U} (h : p.val 0 < q.val 0) : p ≠ q :=
    fun e => h.ne (congrArg (fun v : U => v.val 0) e)
  obtain ⟨c, hc⟩ := selectColors x y z (fun i => neq (hx i))
    (fun i => neq ((hx i).trans (hy i))) (fun i => neq (hy i))
  let color (p : ℝ²) : Fin 3 := if hp : p ∈ U then c ⟨p,hp⟩ else 0
  have color_val (v : U) : color v.val = c v := by simp [color, v.property]
  let W (k : Fin 3) := U.filter (fun p => color p = k)
  have disj {k j : Fin 3} (h : k ≠ j) : Disjoint (W k) (W j) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact h ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  let S := univ.filter (fun i : A => c (x i) = 0 ∧ c (y i) = 1 ∧ c (z i) = 2)
  let triple (i : A) : ℝ² × ℝ² × ℝ² := ((x i).val, (y i).val, (z i).val)
  let lineOf (e : ℝ² × ℝ² × ℝ²) := line[ℝ,e.1,e.2.1]
  have recLine (i : A) : lineOf (triple i) = i.val := hline i
  have inj : Function.Injective triple := by
    intro i j h
    exact Subtype.ext ((recLine i).symm.trans ((congrArg lineOf h).trans (recLine j)))
  refine ⟨W 0, W 1, W 2, filter_subset _ _, filter_subset _ _, filter_subset _ _,
    disj (by decide), disj (by decide), disj (by decide), S.image triple, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj]
    simpa only [Fintype.card_coe, S] using hc
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    obtain ⟨h0, h1, h2⟩ := (mem_filter.mp hi).2
    exact ⟨mem_filter.mpr ⟨(x i).property, (color_val _).trans h0⟩,
      mem_filter.mpr ⟨(y i).property, (color_val _).trans h1⟩,
      mem_filter.mpr ⟨(z i).property, (color_val _).trans h2⟩,
      hx i, hy i, hu i, hv i, (hline i).symm ▸ hz i, (hline i).symm ▸ i.property⟩
  · intro e he f hf h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
    exact congrArg triple (Subtype.ext ((recLine i).symm.trans (h.trans (recLine j))))
