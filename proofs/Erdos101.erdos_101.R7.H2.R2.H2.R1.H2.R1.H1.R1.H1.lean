import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1
/- References:
None beyond Mathlib.
-/
/-! Determinant fibers and affine graphs. -/
open EuclideanGeometry
open scoped Classical Finset

namespace RichSecants101

noncomputable def key (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (f p.2 - f p.1) / (p.2 - p.1)
  (m, f p.1 - m * p.1)

noncomputable def fiber (X : Finset ℝ) (f : ℝ → ℝ) (k : ℝ × ℝ) : Finset ℝ :=
  X.filter (fun t => f t = k.1 * t + k.2)

lemma mem_fiber {X : Finset ℝ} {f : ℝ → ℝ} {k : ℝ × ℝ} {t : ℝ} :
    t ∈ fiber X f k ↔ t ∈ X ∧ f t = k.1 * t + k.2 := Finset.mem_filter

lemma key_spec (f : ℝ → ℝ) (p : ℝ × ℝ) (hp : p.1 ≠ p.2) (t : ℝ) :
    f t = (key f p).1 * t + (key f p).2 ↔
      (p.2 - p.1) * (f t - f p.1) = (f p.2 - f p.1) * (t - p.1) := by
  have hn : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr hp.symm
  change f t = ((f p.2 - f p.1) / (p.2 - p.1)) * t +
    (f p.1 - ((f p.2 - f p.1) / (p.2 - p.1)) * p.1) ↔ _
  rw [show ((f p.2 - f p.1) / (p.2 - p.1)) * t +
      (f p.1 - ((f p.2 - f p.1) / (p.2 - p.1)) * p.1) =
      f p.1 + ((f p.2 - f p.1) * (t - p.1)) / (p.2 - p.1) by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_sub, sub_div]
    ring]
  rw [← sub_eq_iff_eq_add', eq_div_iff hn, mul_comm (f t - f p.1)]

lemma fiber_eq (X : Finset ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) (hp : p.1 ≠ p.2) :
    fiber X f (key f p) = X.filter (fun t =>
      (p.2 - p.1) * (f t - f p.1) = (f p.2 - f p.1) * (t - p.1)) := by
  ext t
  rw [mem_fiber, Finset.mem_filter, key_spec f p hp]

lemma key_unique (f : ℝ → ℝ) (p k : ℝ × ℝ) (hp : p.1 ≠ p.2)
    (ha : f p.1 = k.1 * p.1 + k.2) (hb : f p.2 = k.1 * p.2 + k.2) : key f p = k := by
  have hm : (f p.2 - f p.1) / (p.2 - p.1) = k.1 := by
    apply (div_eq_iff (sub_ne_zero.mpr hp.symm)).mpr
    rw [ha, hb]
    ring
  apply Prod.ext
  · exact hm
  · change f p.1 - ((f p.2 - f p.1) / (p.2 - p.1)) * p.1 = k.2
    rw [hm, ha]
    ring

lemma fiber_cap (U : Finset ℝ²) (X : Finset ℝ) (f : ℝ → ℝ)
    (hn : NonCollinearFor 5 (U : Set ℝ²)) (hg : ∀ x ∈ X, !₂[x, f x] ∈ U)
    (k : ℝ × ℝ) : (fiber X f k).card ≤ 4 := by
  by_contra! h
  obtain ⟨A, hsub, hc⟩ := Finset.exists_subset_card_eq (s := fiber X f k) (n := 5) (by omega)
  let g : ℝ → ℝ² := fun x => !₂[x, f x]
  have hi : Function.Injective g := by
    intro x y he
    simpa [g] using congrArg (fun p : ℝ² => p 0) he
  have hAu : (↑(A.image g) : Set ℝ²) ⊆ ↑U := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hg x (mem_fiber.mp (hsub hx)).1
  apply hn _ hAu (Finset.finite_toSet _) (by rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hi, hc])
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨!₂[0, k.2], !₂[1, k.1], ?_⟩
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  refine ⟨x, ?_⟩
  have hf := (mem_fiber.mp (hsub hx)).2
  ext i
  fin_cases i <;> simp [g, vadd_eq_add, hf, mul_comm]

lemma ordered_four (A : Finset ℝ) (h : A.card = 4) :
    ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ A = {a, b, c, d} := by
  obtain ⟨a, b, c, d, hs⟩ := List.length_eq_four.mp
    ((Finset.length_sort (· ≤ ·)).trans h : (A.sort (· ≤ ·)).length = 4)
  have hle := A.pairwise_sort (· ≤ ·)
  have hne := A.sort_nodup (· ≤ ·)
  rw [hs] at hle hne
  simp at hle hne
  refine ⟨a, b, c, d, lt_of_le_of_ne hle.1.1 hne.1.1,
    lt_of_le_of_ne hle.2.1.1 hne.2.1.1, lt_of_le_of_ne hle.2.2 hne.2.2, ?_⟩
  ext t
  rw [← Finset.mem_sort (· ≤ ·), hs]
  simp

end RichSecants101

open RichSecants101 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro U W X f hWU hn hg
  let R := (X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧
    4 ≤ (X.filter (fun t => (p.2 - p.1) * (f t - f p.1) =
      (f p.2 - f p.1) * (t - p.1))).card)
  let K := R.image (key f)
  have hR (p : ℝ × ℝ) : p ∈ R ↔
      p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ 4 ≤ (fiber X f (key f p)).card := by
    dsimp only [R]
    rw [Finset.mem_filter, Finset.mem_product]
    by_cases hp : p.1 = p.2
    · simp [hp]
    · rw [fiber_eq X f p hp]
      tauto
  have hfour : ∀ k ∈ K, (fiber X f k).card = 4 := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact le_antisymm (fiber_cap U X f hn (fun x hx => hWU (hg x hx)) _)
      ((hR p).mp hp).2.2.2
  have hfib (k : ℝ × ℝ) (hk : k ∈ K) :
      R.filter (fun p => key f p = k) = (fiber X f k).offDiag := by
    ext p
    rw [Finset.mem_filter, Finset.mem_offDiag, mem_fiber, mem_fiber, hR]
    constructor
    · rintro ⟨⟨ha, hb, hn, _⟩, he⟩
      have hpa := (key_spec f p hn p.1).mpr (by simp)
      have hpb := (key_spec f p hn p.2).mpr (mul_comm _ _)
      rw [he] at hpa hpb
      exact ⟨⟨ha, hpa⟩, ⟨hb, hpb⟩, hn⟩
    · rintro ⟨⟨ha, hpa⟩, ⟨hb, hpb⟩, hn⟩
      have he := key_unique f p k hn hpa hpb
      exact ⟨⟨ha, hb, hn, by rw [he, hfour k hk]⟩, he⟩
  have hcount : R.card = 12 * K.card := by
    calc
      R.card = ∑ k ∈ K, (R.filter (fun p => key f p = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
      _ = ∑ _k ∈ K, 12 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hfib k hk, Finset.offDiag_card, hfour k hk]
      _ = 12 * K.card := by simp [Nat.mul_comm]
  have ho : ∀ k : ℝ × ℝ, ∃ a b c d : ℝ, k ∈ K →
      a < b ∧ b < c ∧ c < d ∧ fiber X f k = {a, b, c, d} := by
    intro k
    by_cases hk : k ∈ K
    · obtain ⟨a, b, c, d, h⟩ := ordered_four _ (hfour k hk)
      exact ⟨a, b, c, d, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, fun h => (hk h).elim⟩
  choose a b c d ho using ho
  let edge (k : ℝ × ℝ) : ℝ × ℝ := (a k, d k)
  let E := K.image edge
  have hcode {k : ℝ × ℝ} (hk : k ∈ K) : key f (edge k) = k := by
    obtain ⟨hab, hbc, hcd, heq⟩ := ho k hk
    have ha : a k ∈ fiber X f k := by rw [heq]; simp
    have hd : d k ∈ fiber X f k := by rw [heq]; simp
    exact key_unique f (edge k) k (hab.trans (hbc.trans hcd)).ne
      (mem_fiber.mp ha).2 (mem_fiber.mp hd).2
  have hcard : E.card = K.card := by
    apply Finset.card_image_of_injOn
    intro k hk l hl h
    rw [← hcode hk, ← hcode hl, h]
  have hm : ∀ e : ℝ × ℝ, ∃ y z : ℝ, e ∈ E →
      ∃ k ∈ K, edge k = e ∧ y = b k ∧ z = c k := by
    intro e
    by_cases he : e ∈ E
    · obtain ⟨k, hk, hke⟩ := Finset.mem_image.mp he
      exact ⟨b k, c k, fun _ => ⟨k, hk, hke, rfl, rfl⟩⟩
    · exact ⟨0, 0, fun h => (he h).elim⟩
  choose y z hm using hm
  refine ⟨E, y, z, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨k, hk, rfl, _, _⟩ := hm e he
    have heq := (ho k hk).2.2.2
    have ha : a k ∈ fiber X f k := by rw [heq]; simp
    have hd : d k ∈ fiber X f k := by rw [heq]; simp
    exact Finset.mem_product.mpr ⟨(mem_fiber.mp ha).1, (mem_fiber.mp hd).1⟩
  · exact hcount.trans (congrArg (12 * ·) hcard.symm)
  · intro e he
    obtain ⟨k, hk, rfl, hy, hz⟩ := hm e he
    obtain ⟨hab, hbc, hcd, heq⟩ := ho k hk
    rw [hy, hz]
    have hb : b k ∈ fiber X f k := by rw [heq]; simp
    have hc : c k ∈ fiber X f k := by rw [heq]; simp
    refine ⟨(mem_fiber.mp hb).1, (mem_fiber.mp hc).1, hab, hbc, hcd, ?_⟩
    intro t ht
    apply (key_spec f (edge k) (hab.trans (hbc.trans hcd)).ne t).mp
    rw [hcode hk]
    apply (mem_fiber.mp (show t ∈ fiber X f k from ?_)).2
    rw [heq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    tauto
  · intro e he e' he' hne
    obtain ⟨k, hk, rfl, hy, hz⟩ := hm e he
    obtain ⟨l, hl, rfl, hy', hz'⟩ := hm e' he'
    rw [hy, hz, hy', hz']
    change (({a k,b k,c k,d k} : Finset ℝ) ∩ {a l,b l,c l,d l}).card ≤ 1
    rw [← (ho k hk).2.2.2, ← (ho l hl).2.2.2]
    by_contra! h
    obtain ⟨x, hx, t, ht, hxt⟩ := Finset.one_lt_card.mp h
    obtain ⟨hxk, hxl⟩ := Finset.mem_inter.mp hx
    obtain ⟨htk, htl⟩ := Finset.mem_inter.mp ht
    have h1 := key_unique f (x, t) k hxt (mem_fiber.mp hxk).2 (mem_fiber.mp htk).2
    have h2 := key_unique f (x, t) l hxt (mem_fiber.mp hxl).2 (mem_fiber.mp htl).2
    exact hne (congrArg edge (h1.symm.trans h2))
