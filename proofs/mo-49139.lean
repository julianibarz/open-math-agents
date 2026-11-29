import OMAStatements.S_mo_49139

namespace OMA.Mo49139Disproof

open OMA.S_mo_49139

private lemma mem_tri4_iff (v : ℤ × ℤ) :
    v ∈ Tri 4 ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (2, 0) ∨ v = (1, 1) ∨
      v = (0, 2) ∨ v = (3, 0) ∨ v = (2, 1) ∨ v = (1, 2) ∨ v = (0, 3) := by
  rcases v with ⟨x, y⟩
  simp only [Tri, Set.mem_ofPred_eq, Prod.mk.injEq]
  omega

private lemma int_abs_add_abs_eq_one (a b : ℤ) :
    |a| + |b| = 1 ↔
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> omega

private lemma adj_iff (u v : ℤ × ℤ) :
    (G 4).Adj u v ↔ u ∈ Tri 4 ∧ v ∈ Tri 4 ∧ |u.1 - v.1| + |u.2 - v.2| = 1 :=
  Iff.rfl

private lemma neighborSet_eq_finset {u : ℤ × ℤ} {s : Finset (ℤ × ℤ)}
    (h : ∀ v, (G 4).Adj u v ↔ v ∈ s) :
    (G 4).neighborSet u = (s : Set (ℤ × ℤ)) := by
  ext v
  exact h v

private lemma finsum_neighborSet {u : ℤ × ℤ} {s : Finset (ℤ × ℤ)}
    (h : (G 4).neighborSet u = (s : Set (ℤ × ℤ))) (g : ℤ × ℤ → ℝ) :
    ∑ᶠ j ∈ (G 4).neighborSet u, g j = ∑ j ∈ s, g j := by
  rw [h, finsum_mem_coe_finset]

private lemma ns_00 : (G 4).neighborSet (0, 0) = ({(1, 0), (0, 1)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_10 : (G 4).neighborSet (1, 0) = ({(0, 0), (2, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_01 : (G 4).neighborSet (0, 1) = ({(0, 0), (1, 1), (0, 2)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_20 : (G 4).neighborSet (2, 0) = ({(1, 0), (3, 0), (2, 1)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_11 : (G 4).neighborSet (1, 1) = ({(1, 0), (0, 1), (2, 1), (1, 2)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_02 : (G 4).neighborSet (0, 2) = ({(0, 1), (1, 2), (0, 3)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_30 : (G 4).neighborSet (3, 0) = ({(2, 0)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_21 : (G 4).neighborSet (2, 1) = ({(2, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_12 : (G 4).neighborSet (1, 2) = ({(1, 1), (0, 2)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ns_03 : (G 4).neighborSet (0, 3) = ({(0, 2)} : Finset (ℤ × ℤ)) := by
  apply neighborSet_eq_finset; intro ⟨x, y⟩
  simp only [adj_iff, Tri, Set.mem_ofPred_eq, int_abs_add_abs_eq_one,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

private noncomputable def fVal : ℤ × ℤ → ℝ
  | (0, 0) => 1
  | (1, 0) => 1 / 4
  | (0, 1) => 3 / 4
  | (2, 0) => 1 / 12
  | (1, 1) => 1 / 2
  | (0, 2) => 1 / 4
  | _ => 0

private noncomputable def pVal : ℤ × ℤ → ℤ × ℤ → ℝ
  | (0, 0), _ => 1 / 2
  | (1, 0), (0, 0) => 1 / 8
  | (1, 0), (1, 1) => 1 / 8
  | (1, 0), (2, 0) => 3 / 4
  | (0, 1), (0, 0) => 3 / 5
  | (0, 1), (1, 1) => 1 / 5
  | (0, 1), (0, 2) => 1 / 5
  | (2, 0), _ => 1 / 3
  | (1, 1), (0, 1) => 3 / 5
  | (1, 1), (1, 0) => 1 / 5
  | (1, 1), (2, 1) => 1 / 10
  | (1, 1), (1, 2) => 1 / 10
  | (0, 2), _ => 1 / 3
  | (3, 0), _ => 1
  | (2, 1), _ => 1 / 2
  | (1, 2), _ => 1 / 2
  | (0, 3), _ => 1
  | _, _ => 0

private lemma pVal_pos : ∀ i j, (G 4).Adj i j → 0 < pVal i j := by
  intro i j hij
  have hi : i ∈ Tri 4 := hij.1
  rw [mem_tri4_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [pVal]
  · have hj : j ∈ (G 4).neighborSet (1, 0) := hij
    rw [ns_10] at hj
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> norm_num [pVal]
  · have hj : j ∈ (G 4).neighborSet (0, 1) := hij
    rw [ns_01] at hj
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> norm_num [pVal]
  · norm_num [pVal]
  · have hj : j ∈ (G 4).neighborSet (1, 1) := hij
    rw [ns_11] at hj
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> norm_num [pVal]
  · norm_num [pVal]
  · norm_num [pVal]
  · norm_num [pVal]
  · norm_num [pVal]
  · norm_num [pVal]

private lemma pVal_sum : ∀ i ∈ Tri 4, ∑ᶠ j ∈ (G 4).neighborSet i, pVal i j = 1 := by
  intro i hi
  rw [mem_tri4_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [finsum_neighborSet ns_00]; norm_num [pVal]
  · rw [finsum_neighborSet ns_10]; norm_num [pVal]
  · rw [finsum_neighborSet ns_01]; norm_num [pVal]
  · rw [finsum_neighborSet ns_20]; norm_num [pVal]
  · rw [finsum_neighborSet ns_11]; norm_num [pVal]
  · rw [finsum_neighborSet ns_02]; norm_num [pVal]
  · rw [finsum_neighborSet ns_30]; norm_num [pVal]
  · rw [finsum_neighborSet ns_21]; norm_num [pVal]
  · rw [finsum_neighborSet ns_12]; norm_num [pVal]
  · rw [finsum_neighborSet ns_03]; norm_num [pVal]

private lemma fVal_sink : ∀ v ∈ Tri 4, v.1 + v.2 = (4 : ℤ) - 1 → fVal v = 0 := by
  intro v hv hsum
  rw [mem_tri4_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [fVal]

private lemma fVal_harm :
    ∀ i, Interior 4 i → fVal i = ∑ᶠ j ∈ (G 4).neighborSet i, pVal i j * fVal j := by
  intro i hi
  have hmem := hi.1
  have hne0 := hi.2.1
  have hne3 := hi.2.2
  rw [mem_tri4_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne0
  · rw [finsum_neighborSet ns_10]; norm_num [pVal, fVal]
  · rw [finsum_neighborSet ns_01]; norm_num [pVal, fVal]
  · rw [finsum_neighborSet ns_20]; norm_num [pVal, fVal]
  · rw [finsum_neighborSet ns_11]; norm_num [pVal, fVal]
  · rw [finsum_neighborSet ns_02]; norm_num [pVal, fVal]
  · norm_num at hne3
  · norm_num at hne3
  · norm_num at hne3
  · norm_num at hne3

private lemma dist_lt : (G 4).dist (1, 0) (0, 0) < (G 4).dist (1, 1) (0, 0) := by
  have hadj10 : (G 4).Adj (1, 0) (0, 0) := by
    simp [adj_iff, Tri]
  have hadj11 : (G 4).Adj (1, 1) (1, 0) := by
    simp [adj_iff, Tri]
  have hd1 : (G 4).dist (1, 0) (0, 0) = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj10
  have hreach : (G 4).Reachable (1, 1) (0, 0) :=
    ⟨SimpleGraph.Walk.cons hadj11 (SimpleGraph.Walk.cons hadj10 SimpleGraph.Walk.nil)⟩
  have hpos : 0 < (G 4).dist (1, 1) (0, 0) :=
    hreach.pos_dist_of_ne (by decide)
  have hne1 : (G 4).dist (1, 1) (0, 0) ≠ 1 := by
    intro h1
    have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h1
    simp [adj_iff, Tri] at hadj
  omega

end OMA.Mo49139Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49139.main) := by
  intro hmain
  have hlt := hmain 4 (by omega) OMA.Mo49139Disproof.pVal
    OMA.Mo49139Disproof.pVal_pos
    OMA.Mo49139Disproof.pVal_sum
    OMA.Mo49139Disproof.fVal
    rfl
    OMA.Mo49139Disproof.fVal_sink
    OMA.Mo49139Disproof.fVal_harm
    (1, 0) (1, 1)
    (by simp [OMA.S_mo_49139.Interior, OMA.S_mo_49139.Tri])
    (by simp [OMA.S_mo_49139.Interior, OMA.S_mo_49139.Tri])
    (by simp [OMA.S_mo_49139.G, OMA.S_mo_49139.Tri])
    OMA.Mo49139Disproof.dist_lt
  norm_num [OMA.Mo49139Disproof.fVal] at hlt
