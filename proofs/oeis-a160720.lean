import OMAStatements.S_oeis_a160720

-- Problem: oeis-a160720 (statement written in this run, statements/oeis-a160720.lean)
-- Credit: @julianibarz

namespace OMA.A160720

open S_oeis_a160720

abbrev Point := ℤ × ℤ

-- The square lattice uses diagonal basis vectors, and the triangular lattice
-- uses two consecutive toothpick directions in each sector.
def square (i : Fin 4) (p : Point) : Point :=
  ![(p.1 + p.2, p.1 - p.2), (p.1 - p.2, -p.1 - p.2),
    (-p.1 - p.2, p.2 - p.1), (p.2 - p.1, p.1 + p.2)] i

def triangle (i : Fin 3) (p : Point) : Point :=
  ![p, (-p.2, p.1 - p.2), (p.2 - p.1, -p.1)] i

lemma square_injective (i : Fin 4) : Function.Injective (square i) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  fin_cases i <;> simp [square, Prod.mk.injEq] at h ⊢ <;> omega

lemma triangle_injective (i : Fin 3) : Function.Injective (triangle i) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  fin_cases i <;> simp [triangle, Prod.mk.injEq] at h ⊢ <;> omega

def squareEmbedding (i : Fin 4) : Point ↪ Point :=
  ⟨square i, square_injective i⟩

def triangleEmbedding (i : Fin 3) : Point ↪ Point :=
  ⟨triangle i, triangle_injective i⟩

lemma square_zero (i : Fin 4) : squareEmbedding i (0, 0) = (0, 0) := by
  fin_cases i <;> decide

lemma triangle_zero (i : Fin 3) : triangleEmbedding i (0, 0) = (0, 0) := by
  fin_cases i <;> decide

def squareParents (p : Point) : Finset Point :=
  (diagNeighbors p).filter fun q => sqDist q ≤ sqDist p

def triangleParents (p : Point) : Finset Point :=
  (yParents p).filter fun q => triDist q < triDist p

def sectorParents (p : Point) : Finset Point :=
  ({(p.1 - 1, p.2), (p.1, p.2 - 1)} : Finset Point).filter
    fun q => 0 ≤ q.1 ∧ 0 ≤ q.2

lemma mem_sectorParents {a b : ℤ} {q : Point} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q ∈ sectorParents (a, b) ↔
      (q = (a - 1, b) ∧ 0 < a) ∨ (q = (a, b - 1) ∧ 0 < b) := by
  simp only [sectorParents, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, h₁, h₂⟩
    · exact Or.inl ⟨rfl, by dsimp at h₁; omega⟩
    · exact Or.inr ⟨rfl, by dsimp at h₂; omega⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨Or.inl rfl, by dsimp; omega, hb⟩
    · exact ⟨Or.inr rfl, ha, by dsimp; omega⟩

lemma square_dist (i : Fin 4) (a b : ℤ) :
    sqDist (square i (a, b)) = 2 * (a * a + b * b) := by
  fin_cases i <;> simp [square, sqDist] <;> ring

lemma square_neighbors (i : Fin 4) (a b : ℤ) (q : Point) :
    q ∈ diagNeighbors (square i (a, b)) ↔
      q = square i (a - 1, b) ∨ q = square i (a, b - 1) ∨
      q = square i (a + 1, b) ∨ q = square i (a, b + 1) := by
  rcases q with ⟨x, y⟩
  fin_cases i <;>
    simp [diagNeighbors, square, Prod.mk.injEq] <;> omega

lemma square_parent_map (i : Fin 4) (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    squareParents (squareEmbedding i (a, b)) =
      (sectorParents (a, b)).map (squareEmbedding i) := by
  have d₁ : sqDist (square i (a - 1, b)) = sqDist (square i (a, b)) - 4 * a + 2 := by
    simp only [square_dist]
    ring
  have d₂ : sqDist (square i (a, b - 1)) = sqDist (square i (a, b)) - 4 * b + 2 := by
    simp only [square_dist]
    ring
  have d₃ : sqDist (square i (a + 1, b)) = sqDist (square i (a, b)) + 4 * a + 2 := by
    simp only [square_dist]
    ring
  have d₄ : sqDist (square i (a, b + 1)) = sqDist (square i (a, b)) + 4 * b + 2 := by
    simp only [square_dist]
    ring
  ext q
  simp only [squareParents, Finset.mem_filter, Finset.mem_map, mem_sectorParents ha hb]
  change (q ∈ diagNeighbors (square i (a, b)) ∧ sqDist q ≤ sqDist (square i (a, b))) ↔
    ∃ r, _ ∧ square i r = q
  rw [square_neighbors]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
    · exact ⟨_, Or.inl ⟨rfl, by omega⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨rfl, by omega⟩, rfl⟩
    · omega
    · omega
  · rintro ⟨r, (⟨rfl, h⟩ | ⟨rfl, h⟩), rfl⟩
    · exact ⟨Or.inl rfl, by omega⟩
    · exact ⟨Or.inr (Or.inl rfl), by omega⟩

lemma triangle_dist (i : Fin 3) (a b : ℤ) :
    triDist (triangle i (a, b)) = a + b - 3 * min (min a b) 0 := by
  fin_cases i <;> simp [triangle, triDist] <;> omega

lemma triangle_neighbors (i : Fin 3) (a b : ℤ) (q : Point) :
    q ∈ yParents (triangle i (a, b)) ↔
      q = triangle i (a - 1, b) ∨ q = triangle i (a, b - 1) ∨
      q = triangle i (a + 1, b + 1) := by
  rcases q with ⟨x, y⟩
  fin_cases i <;>
    simp [yParents, triangle, Prod.mk.injEq] <;> omega

lemma triangle_parent_map (i : Fin 3) (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    triangleParents (triangleEmbedding i (a, b)) =
      (sectorParents (a, b)).map (triangleEmbedding i) := by
  ext q
  simp only [triangleParents, Finset.mem_filter, Finset.mem_map, mem_sectorParents ha hb]
  change (q ∈ yParents (triangle i (a, b)) ∧ triDist q < triDist (triangle i (a, b))) ↔
    ∃ r, _ ∧ triangle i r = q
  rw [triangle_neighbors]
  constructor
  · rintro ⟨rfl | rfl | rfl, hd⟩
    · exact ⟨_, Or.inl ⟨rfl, by simp only [triangle_dist] at hd; omega⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨rfl, by simp only [triangle_dist] at hd; omega⟩, rfl⟩
    · simp only [triangle_dist] at hd
      omega
  · rintro ⟨r, (⟨rfl, h⟩ | ⟨rfl, h⟩), rfl⟩
    · exact ⟨Or.inl rfl, by simp only [triangle_dist]; omega⟩
    · exact ⟨Or.inr (Or.inl rfl), by simp only [triangle_dist]; omega⟩

lemma mem_growth (out parents : Point → Finset Point)
    (inv : ∀ p q, q ∈ parents p → p ∈ out q) (s : Finset Point) (p : Point) :
    p ∈ s ∪ (s.biUnion out).filter (fun q =>
      q ∉ s ∧ ((parents q).filter (· ∈ s)).card = 1) ↔
      p ∈ s ∨ ((parents p).filter (· ∈ s)).card = 1 := by
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨_, _, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hs : p ∈ s
      · exact Or.inl hs
      · obtain ⟨q, hq⟩ := Finset.card_pos.mp
          (show 0 < ((parents p).filter (· ∈ s)).card by omega)
        obtain ⟨hparent, hqs⟩ := Finset.mem_filter.mp hq
        exact Or.inr ⟨⟨q, hqs, inv p q hparent⟩, hs, h⟩

lemma mem_next_square (s : Finset Point) (p : Point) :
    p ∈ nextA160720 s ↔ p ∈ s ∨ ((squareParents p).filter (· ∈ s)).card = 1 := by
  have inv : ∀ p q, q ∈ squareParents p → p ∈ diagNeighbors q := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hn := (Finset.mem_filter.mp h).1
    simp [diagNeighbors, Prod.mk.injEq] at hn ⊢
    omega
  simpa only [nextA160720, squareParents, Finset.filter_filter] using
    mem_growth diagNeighbors squareParents inv s p

lemma mem_next_triangle (s : Finset Point) (p : Point) :
    p ∈ nextA266532 s ↔ p ∈ s ∨ ((triangleParents p).filter (· ∈ s)).card = 1 := by
  have inv : ∀ p q, q ∈ triangleParents p → p ∈ yEndpoints q := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hn := (Finset.mem_filter.mp h).1
    simp [yParents, yEndpoints, Prod.mk.injEq] at hn ⊢
    omega
  have no_ties (q r : Point) (hr : r ∈ yParents q) : triDist r ≠ triDist q := by
    rcases q with ⟨a, b⟩
    simp only [yParents, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp [triDist] <;> omega
  have strict_filter (q : Point) :
      ((yParents q).filter fun r => triDist r ≤ triDist q ∧ r ∈ s) =
      ((yParents q).filter fun r => triDist r < triDist q ∧ r ∈ s) := by
    ext r
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro hr
    exact and_congr_left fun _ =>
      ⟨fun h => lt_of_le_of_ne h (no_ties q r hr), le_of_lt⟩
  simpa only [nextA266532, triangleParents, Finset.filter_filter, ← strict_filter] using
    mem_growth yEndpoints triangleParents inv s p

def sectorStage : ℕ → Point → Prop
  | 0, p => p = (0, 0)
  | n + 1, p => sectorStage n p ∨ ∃! q, q ∈ sectorParents p ∧ sectorStage n q

lemma sector_agrees (S : ℕ → Finset Point) (parents : Point → Finset Point)
    (e : Point ↪ Point) (h₀ : S 0 = {(0, 0)}) (he : e (0, 0) = (0, 0))
    (hstep : ∀ n p, p ∈ S (n + 1) ↔ p ∈ S n ∨ ((parents p).filter (· ∈ S n)).card = 1)
    (hparents : ∀ p : Point, 0 ≤ p.1 → 0 ≤ p.2 →
      parents (e p) = (sectorParents p).map e)
    (n : ℕ) (p : Point) (ha : 0 ≤ p.1) (hb : 0 ≤ p.2) :
    e p ∈ S n ↔ sectorStage n p := by
  induction n generalizing p with
  | zero =>
    rw [h₀, Finset.mem_singleton, ← he]
    exact e.injective.eq_iff
  | succ n ih =>
    rw [hstep, hparents p ha hb, ih p ha hb]
    change (_ ∨ _) ↔ sectorStage n p ∨ ∃! q, q ∈ sectorParents p ∧ sectorStage n q
    apply or_congr Iff.rfl
    rw [Finset.filter_map, Finset.card_map, Finset.card_eq_one_iff_existsUnique]
    apply existsUnique_congr
    intro q
    rw [Finset.mem_filter]
    apply and_congr_right
    intro hq
    have h := (Finset.mem_filter.mp hq).2
    exact ih q h.1 h.2

lemma square_agrees (i : Fin 4) (n : ℕ) (p : Point) (ha : 0 ≤ p.1) (hb : 0 ≤ p.2) :
    squareEmbedding i p ∈ stageA160720 (n + 1) ↔ sectorStage n p := by
  apply sector_agrees (fun k => stageA160720 (k + 1)) squareParents
    (squareEmbedding i) rfl (square_zero i) _ _ n p ha hb
  · intro k q
    exact mem_next_square _ _
  · rintro ⟨a, b⟩
    exact square_parent_map i a b

lemma triangle_agrees (i : Fin 3) (n : ℕ) (p : Point) (ha : 0 ≤ p.1) (hb : 0 ≤ p.2) :
    triangleEmbedding i p ∈ stageA266532 (n + 1) ↔ sectorStage n p := by
  apply sector_agrees (fun k => stageA266532 (k + 1)) triangleParents
    (triangleEmbedding i) rfl (triangle_zero i) _ _ n p ha hb
  · intro k q
    exact mem_next_triangle _ _
  · rintro ⟨a, b⟩
    exact triangle_parent_map i a b

lemma square_parity (n : ℕ) (p : Point) (hp : p ∈ stageA160720 (n + 1)) :
    (p.1 + p.2) % 2 = 0 := by
  induction n generalizing p with
  | zero =>
    have h : p = (0, 0) := Finset.mem_singleton.mp hp
    simp [h]
  | succ n ih =>
    change p ∈ nextA160720 (stageA160720 (n + 1)) at hp
    rcases (mem_next_square _ _).mp hp with hp | hp
    · exact ih p hp
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp
        (show 0 < ((squareParents p).filter (· ∈ stageA160720 (n + 1))).card by
          rw [hp]
          exact Nat.zero_lt_one)
      have hparity := ih q (Finset.mem_filter.mp hq).2
      have hn := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      simp [diagNeighbors, Prod.mk.injEq] at hn
      dsimp at hparity ⊢
      omega

lemma square_cover (p : Point) (hparity : (p.1 + p.2) % 2 = 0) (hp : p ≠ (0, 0)) :
    ∃ (i : Fin 4) (r : Point), 0 < r.1 ∧ 0 ≤ r.2 ∧ squareEmbedding i r = p := by
  rcases p with ⟨x, y⟩
  let u := (x + y) / 2
  let v := (x - y) / 2
  have hu : 2 * u = x + y := by dsimp [u] at *; omega
  have hv : 2 * v = x - y := by dsimp [v] at *; omega
  have hnonzero : x ≠ 0 ∨ y ≠ 0 := by
    simpa only [ne_eq, Prod.mk.injEq, not_and_or] using hp
  by_cases h₀ : 0 < u ∧ 0 ≤ v
  · refine ⟨0, (u, v), h₀.1, h₀.2, ?_⟩
    simp [squareEmbedding, square, Prod.mk.injEq]
    omega
  by_cases h₁ : 0 < v ∧ u ≤ 0
  · refine ⟨1, (v, -u), h₁.1, by dsimp; omega, ?_⟩
    simp [squareEmbedding, square, Prod.mk.injEq]
    omega
  by_cases h₂ : u < 0 ∧ v ≤ 0
  · refine ⟨2, (-u, -v), by dsimp; omega, by dsimp; omega, ?_⟩
    simp [squareEmbedding, square, Prod.mk.injEq]
    omega
  · refine ⟨3, (-v, u), by dsimp; omega, by dsimp; omega, ?_⟩
    simp [squareEmbedding, square, Prod.mk.injEq]
    omega

lemma triangle_cover (p : Point) (hp : p ≠ (0, 0)) :
    ∃ (i : Fin 3) (r : Point), 0 < r.1 ∧ 0 ≤ r.2 ∧ triangleEmbedding i r = p := by
  rcases p with ⟨x, y⟩
  have hnonzero : x ≠ 0 ∨ y ≠ 0 := by
    simpa only [ne_eq, Prod.mk.injEq, not_and_or] using hp
  by_cases h₀ : 0 < x ∧ 0 ≤ y
  · exact ⟨0, (x, y), h₀.1, h₀.2, rfl⟩
  by_cases h₁ : x < y ∧ x ≤ 0
  · refine ⟨1, (y - x, -x), by dsimp; omega, by dsimp; omega, ?_⟩
    simp [triangleEmbedding, triangle]
  · refine ⟨2, (-y, x - y), by dsimp; omega, by dsimp; omega, ?_⟩
    simp [triangleEmbedding, triangle]

lemma square_sector_injective (i j : Fin 4) (p q : Point)
    (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) (hq₁ : 0 < q.1) (hq₂ : 0 ≤ q.2)
    (h : squareEmbedding i p = squareEmbedding j q) : i = j ∧ p = q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  dsimp at hp₁ hp₂ hq₁ hq₂
  fin_cases i <;> fin_cases j <;>
    simp [squareEmbedding, square, Prod.mk.injEq] at h ⊢ <;> omega

lemma triangle_sector_injective (i j : Fin 3) (p q : Point)
    (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) (hq₁ : 0 < q.1) (hq₂ : 0 ≤ q.2)
    (h : triangleEmbedding i p = triangleEmbedding j q) : i = j ∧ p = q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  dsimp at hp₁ hp₂ hq₁ hq₂
  fin_cases i <;> fin_cases j <;>
    simp [triangleEmbedding, triangle, Prod.mk.injEq] at h ⊢ <;> omega

lemma sector_origin (n : ℕ) : sectorStage n (0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

-- Each nonzero point belongs to exactly one sector with its first coordinate positive.
def wedge (n : ℕ) : Finset Point :=
  (stageA266532 (n + 1)).filter fun p => 0 < p.1 ∧ 0 ≤ p.2

lemma mem_wedge (n : ℕ) (p : Point) :
    p ∈ wedge n ↔ sectorStage n p ∧ 0 < p.1 ∧ 0 ≤ p.2 := by
  rw [wedge, Finset.mem_filter]
  apply and_congr_left
  intro hp
  exact triangle_agrees 0 n p hp.1.le hp.2

lemma card_sectors {k : ℕ} (s : Finset Point) (e : Fin k → Point ↪ Point) (n : ℕ)
    (hz : (0, 0) ∈ s) (he : ∀ i, e i (0, 0) = (0, 0))
    (hchart : ∀ i p, 0 ≤ p.1 → 0 ≤ p.2 → (e i p ∈ s ↔ sectorStage n p))
    (hinj : ∀ i j p q, 0 < p.1 → 0 ≤ p.2 → 0 < q.1 → 0 ≤ q.2 →
      e i p = e j q → i = j ∧ p = q)
    (hcover : ∀ p ∈ s, p ≠ (0, 0) →
      ∃ (i : Fin k) (r : Point), 0 < r.1 ∧ 0 ≤ r.2 ∧ e i r = p) :
    s.card = 1 + k * (wedge n).card := by
  have hcard : (Finset.univ ×ˢ wedge n : Finset (Fin k × Point)).card =
      (s.erase (0, 0)).card := by
    refine Finset.card_bij (fun t _ => e t.1 t.2) ?_ ?_ ?_
    · rintro ⟨i, p⟩ ht
      obtain ⟨hon, ha, hb⟩ := (mem_wedge n p).mp (Finset.mem_product.mp ht).2
      refine Finset.mem_erase.mpr ⟨?_, (hchart i p ha.le hb).mpr hon⟩
      intro h
      have hp : p = (0, 0) := (e i).injective (h.trans (he i).symm)
      rw [hp] at ha
      exact lt_irrefl (0 : ℤ) ha
    · rintro ⟨i, p⟩ hp ⟨j, q⟩ hq heq
      obtain ⟨_, ha, hb⟩ := (mem_wedge n p).mp (Finset.mem_product.mp hp).2
      obtain ⟨_, hc, hd⟩ := (mem_wedge n q).mp (Finset.mem_product.mp hq).2
      exact Prod.ext_iff.mpr (hinj i j p q ha hb hc hd heq)
    · intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      obtain ⟨i, r, ha, hb, rfl⟩ := hcover p hmem hne
      have hon := (hchart i r ha.le hb).mp hmem
      exact ⟨(i, r), Finset.mem_product.mpr
        ⟨Finset.mem_univ i, (mem_wedge n r).mpr ⟨hon, ha, hb⟩⟩, rfl⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem hz] at hcard
  have hpos := Finset.card_pos.mpr ⟨_, hz⟩
  omega

lemma square_count (n : ℕ) : a160720 (n + 1) = 1 + 4 * (wedge n).card := by
  have hz : (0, 0) ∈ stageA160720 (n + 1) := by
    rw [← square_zero 0]
    exact (square_agrees 0 n (0, 0) le_rfl le_rfl).mpr (sector_origin n)
  exact card_sectors _ squareEmbedding n hz square_zero
    (fun i p ha hb => square_agrees i n p ha hb) square_sector_injective
    (fun p hp hne => square_cover p (square_parity n p hp) hne)

lemma triangle_count (n : ℕ) : a266532 (n + 1) = 1 + 3 * (wedge n).card := by
  have hz : (0, 0) ∈ stageA266532 (n + 1) := by
    rw [← triangle_zero 0]
    exact (triangle_agrees 0 n (0, 0) le_rfl le_rfl).mpr (sector_origin n)
  exact card_sectors _ triangleEmbedding n hz triangle_zero
    (fun i p ha hb => triangle_agrees i n p ha hb) triangle_sector_injective
    (fun p _ hne => triangle_cover p hne)

end OMA.A160720

theorem OMA.solution : type_of% @OMA.S_oeis_a160720.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [OMA.A160720.square_count, OMA.A160720.triangle_count]
    push_cast
    ring
