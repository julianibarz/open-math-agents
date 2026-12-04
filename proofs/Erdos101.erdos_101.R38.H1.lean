import OMAReductions.R_Erdos101_erdos_101_R38

/- References:
None beyond Mathlib and the parent reduction.
-/

/-! Quadratic moment weights for four points on a line. -/

namespace OMA.R38H1Proof

open EuclideanGeometry
open scoped Classical

private def Moments (a b c d : ℝ²) (u v w z : ℝ) : Prop :=
  u + v + w + z = 0 ∧
  u * a 0 + v * b 0 + w * c 0 + z * d 0 = 0 ∧
  u * a 1 + v * b 1 + w * c 1 + z * d 1 = 0 ∧
  u * a 0 ^ 2 + v * b 0 ^ 2 + w * c 0 ^ 2 + z * d 0 ^ 2 = 0 ∧
  u * (a 0 * a 1) + v * (b 0 * b 1) + w * (c 0 * c 1) + z * (d 0 * d 1) = 0 ∧
  u * a 1 ^ 2 + v * b 1 ^ 2 + w * c 1 ^ 2 + z * d 1 ^ 2 = 0

private def weight₀ (b c d : ℝ) : ℝ := -((c - b) * (d - b) * (d - c))

private def weight₁ (a c d : ℝ) : ℝ := (c - a) * (d - a) * (d - c)

private def weight₂ (a b d : ℝ) : ℝ := -((b - a) * (d - a) * (d - b))

private def weight₃ (a b c : ℝ) : ℝ := (b - a) * (c - a) * (c - b)

private theorem line_moments (p q : ℝ²) (a b c d : ℝ) :
    Moments (AffineMap.lineMap p q a) (AffineMap.lineMap p q b)
      (AffineMap.lineMap p q c) (AffineMap.lineMap p q d)
      (weight₀ b c d) (weight₁ a c d) (weight₂ a b d) (weight₃ a b c) := by
  simp only [Moments, weight₀, weight₁, weight₂, weight₃, AffineMap.lineMap_apply_module,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem affine_product {a b c d : ℝ²} {u v w z : ℝ}
    (h : Moments a b c d u v w z) (A B C D E F : ℝ) :
    let f := fun p : ℝ² => (A * p 0 + B * p 1 + C) * (D * p 0 + E * p 1 + F)
    u * f a + v * f b + w * f c + z * f d = 0 := by
  obtain ⟨h0, hx, hy, hxx, hxy, hyy⟩ := h
  dsimp
  linear_combination (C * F) * h0 + (A * F + C * D) * hx + (B * F + C * E) * hy +
    (A * D) * hxx + (A * E + B * D) * hxy + (B * E) * hyy

private def determinant (a b p : ℝ²) : ℝ :=
  (a 1 - b 1) * p 0 + (b 0 - a 0) * p 1 + (b 1 * a 0 - b 0 * a 1)

private theorem determinant_left (a b : ℝ²) : determinant a b a = 0 := by
  unfold determinant
  ring

private theorem determinant_right (a b : ℝ²) : determinant a b b = 0 := by
  unfold determinant
  ring

private theorem exists_coord_ne {p q : ℝ²} (h : p ≠ q) : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
  by_contra! he
  apply h
  ext i
  fin_cases i
  · exact he.1
  · exact he.2

private theorem mem_line_of_determinant {a b p : ℝ²} (hab : a ≠ b)
    (hp : determinant a b p = 0) : p ∈ line[ℝ, a, b] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  simp only [determinant] at hp
  rcases exists_coord_ne hab with hx | hy
  · have hx' : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hx.symm
    refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i <;> simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · change (p 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0 = p 0
      field_simp [hx']
      <;> ring
    · change (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = p 1
      field_simp [hx']
      <;> linear_combination -hp
  · have hy' : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hy.symm
    refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    fin_cases i <;> simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · change (p 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0 = p 0
      field_simp [hy']
      <;> linear_combination hp
    · change (p 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1 = p 1
      field_simp [hy']
      <;> ring

private theorem determinants_zero {a b c d : ℝ²} {u v w z : ℝ}
    (hc : w ≠ 0) (hd : z ≠ 0) (hcd : c ≠ d) (h : Moments a b c d u v w z) :
    determinant a b c = 0 ∧ determinant a b d = 0 := by
  have hv (s t k : ℝ) :
      w * (determinant a b c * (s * c 0 + t * c 1 + k)) +
        z * (determinant a b d * (s * d 0 + t * d 1 + k)) = 0 := by
    have he := affine_product h (a 1 - b 1) (b 0 - a 0) (b 1 * a 0 - b 0 * a 1) s t k
    change u * (determinant a b a * _) + v * (determinant a b b * _) +
      w * (determinant a b c * _) + z * (determinant a b d * _) = 0 at he
    simpa only [determinant_left, determinant_right, zero_mul, mul_zero, zero_add] using he
  have hzero (f : ℝ² → ℝ) (hf : f c ≠ f d)
      (he : ∀ k : ℝ, w * (determinant a b c * (f c + k)) +
        z * (determinant a b d * (f d + k)) = 0) :
      determinant a b c = 0 ∧ determinant a b d = 0 := by
    have h₁ := he (-f d)
    rw [add_neg_cancel, mul_zero, mul_zero, add_zero] at h₁
    have h₂ := he (-f c)
    rw [add_neg_cancel, mul_zero, mul_zero, zero_add] at h₂
    exact ⟨((mul_eq_zero.mp h₁).resolve_left hc |> mul_eq_zero.mp).resolve_right
        (by simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr hf),
      ((mul_eq_zero.mp h₂).resolve_left hd |> mul_eq_zero.mp).resolve_right
        (by simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr hf.symm)⟩
  rcases exists_coord_ne hcd with hx | hy
  · exact hzero (fun p => p 0) hx fun k => by simpa using hv 1 0 k
  · exact hzero (fun p => p 1) hy fun k => by simpa using hv 0 1 k

private theorem criterion (a b c d : ℝ²) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Collinear ℝ ({a, b, c, d} : Set ℝ²) ↔
      ∃ u v w z : ℝ, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ z ≠ 0 ∧ Moments a b c d u v w z := by
  constructor
  · intro hcol
    have ha : a ∈ ({a, b, c, d} : Set ℝ²) := by simp
    have hb : b ∈ ({a, b, c, d} : Set ℝ²) := by simp
    have hline := hcol.affineSpan_eq_of_ne ha hb hab
    have param (p : ℝ²) (hp : p ∈ ({a, b, c, d} : Set ℝ²)) :
        ∃ t : ℝ, AffineMap.lineMap a b t = p := by
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      rw [hline]
      exact subset_affineSpan ℝ _ hp
    obtain ⟨t₀, ht₀⟩ := param a (by simp)
    obtain ⟨t₁, ht₁⟩ := param b (by simp)
    obtain ⟨t₂, ht₂⟩ := param c (by simp)
    obtain ⟨t₃, ht₃⟩ := param d (by simp)
    have different {s t : ℝ} {p q : ℝ²} (hp : AffineMap.lineMap a b s = p)
        (hq : AffineMap.lineMap a b t = q) (hne : p ≠ q) : t ≠ s := by
      rintro rfl
      exact hne (hp.symm.trans hq)
    have h₀₁ := different ht₀ ht₁ hab
    have h₀₂ := different ht₀ ht₂ hac
    have h₀₃ := different ht₀ ht₃ had
    have h₁₂ := different ht₁ ht₂ hbc
    have h₁₃ := different ht₁ ht₃ hbd
    have h₂₃ := different ht₂ ht₃ hcd
    refine ⟨weight₀ t₁ t₂ t₃, weight₁ t₀ t₂ t₃, weight₂ t₀ t₁ t₃, weight₃ t₀ t₁ t₂,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [weight₀, sub_ne_zero, h₁₂, h₁₃, h₂₃]
    · simp [weight₁, sub_ne_zero, h₀₂, h₀₃, h₂₃]
    · simp [weight₂, sub_ne_zero, h₀₁, h₀₃, h₁₃]
    · simp [weight₃, sub_ne_zero, h₀₁, h₀₂, h₁₂]
    · simpa only [ht₀, ht₁, ht₂, ht₃] using line_moments a b t₀ t₁ t₂ t₃
  · rintro ⟨u, v, w, z, _, _, hw, hz, hm⟩
    obtain ⟨hc, hd⟩ := determinants_zero hw hz hcd hm
    have ha : a ∈ ({a, b, c, d} : Set ℝ²) := by simp
    apply (collinear_iff_of_mem ha).mpr
    refine ⟨b -ᵥ a, ?_⟩
    intro p hp
    have hm : p ∈ line[ℝ, a, b] := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with he | he | he | he <;> subst p
      · exact left_mem_affineSpan_pair ℝ a b
      · exact right_mem_affineSpan_pair ℝ a b
      · exact mem_line_of_determinant hab hc
      · exact mem_line_of_determinant hab hd
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
    exact ⟨t, by simpa only [AffineMap.lineMap_apply] using ht.symm⟩

private theorem ordered_parameters (P : Finset ℝ²) (g : ℝ → ℝ²) (hcard : P.card = 4)
    (hparam : ∀ p ∈ P, ∃ t, g t = p) :
    ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ P = {g a, g b, g c, g d} := by
  have hf : ∀ p : ℝ², ∃ t : ℝ, p ∈ P → g t = p := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨t, ht⟩ := hparam p hp
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun hp' => False.elim (hp hp')⟩
  choose f hf using hf
  let T := P.image f
  have hT : T.card = 4 := by
    change (P.image f).card = 4
    rw [Finset.card_image_of_injOn, hcard]
    intro p hp q hq he
    exact (hf p hp).symm.trans ((congrArg g he).trans (hf q hq))
  let e : Fin 4 ≃o T := T.orderIsoOfFin hT
  have hlt {i j : Fin 4} (hij : i < j) : (e i).1 < (e j).1 := e.strictMono hij
  have hmem (i : Fin 4) : g (e i).1 ∈ P := by
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (e i).2
    rw [← he, hf p hp]
    exact hp
  refine ⟨(e 0).1, (e 1).1, (e 2).1, (e 3).1,
    hlt (by decide), hlt (by decide), hlt (by decide), ?_⟩
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    let t : T := ⟨f p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    obtain ⟨i, hi⟩ := e.surjective t
    have he : p = g (e i).1 := by rw [hi]; exact (hf p hp).symm
    fin_cases i
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [hmem 0, hmem 1, hmem 2, hmem 3]

open OMA.R_Erdos101_erdos_101_R38

private theorem alternating_on_line (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ a b c d : ℝ², ∃ u v w z : ℝ,
      S.filter (fun p => p ∈ L) = {a, b, c, d} ∧
       u < 0 ∧ 0 < v ∧ w < 0 ∧ 0 < z ∧ Moments a b c d u v w z := by
  have hcard := four_points hL
  obtain ⟨p, _, q, _, _, rfl⟩ := hL.1
  let g := AffineMap.lineMap (k := ℝ) p q
  obtain ⟨a, b, c, d, hab, hbc, hcd, he⟩ :=
    ordered_parameters _ g hcard fun x hx =>
      mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hx).2
  have hab' := sub_pos.mpr hab
  have hac' := sub_pos.mpr (hab.trans hbc)
  have had' := sub_pos.mpr (hab.trans (hbc.trans hcd))
  have hbc' := sub_pos.mpr hbc
  have hbd' := sub_pos.mpr (hbc.trans hcd)
  have hcd' := sub_pos.mpr hcd
  refine ⟨g a, g b, g c, g d, weight₀ b c d, weight₁ a c d, weight₂ a b d, weight₃ a b c,
    he, ?_, ?_, ?_, ?_, line_moments p q a b c d⟩
  · exact neg_lt_zero.mpr (mul_pos (mul_pos hbc' hbd') hcd')
  · exact mul_pos (mul_pos hac' had') hcd'
  · exact neg_lt_zero.mpr (mul_pos (mul_pos hab' had') hbd')
  · exact mul_pos (mul_pos hab' hac') hbc'

end OMA.R38H1Proof

open EuclideanGeometry
open scoped Classical
open OMA.R38H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R38.H1 := by
  refine ⟨criterion, ?_⟩
  intro S B hB
  have h (L : AffineSubspace ℝ ℝ²) : ∃ a b c d : ℝ², ∃ u v w z : ℝ,
      L ∈ B → S.filter (fun p => p ∈ L) = {a, b, c, d} ∧
        u < 0 ∧ 0 < v ∧ w < 0 ∧ 0 < z ∧ Moments a b c d u v w z := by
    by_cases hL : L ∈ B
    · obtain ⟨a, b, c, d, u, v, w, z, h⟩ := alternating_on_line S L (hB L hL)
      exact ⟨a, b, c, d, u, v, w, z, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, fun hm => False.elim (hL hm)⟩
  choose a b c d u v w z h using h
  exact ⟨a, b, c, d, u, v, w, z, h⟩
