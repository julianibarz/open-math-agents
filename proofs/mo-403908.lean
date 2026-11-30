import OMAStatements.S_mo_403908
/- References:
Narutaka Ozawa, Uniform amenability at infinity (MathOverflow, 2021), https://mathoverflow.net/questions/403908
Narutaka Ozawa, Uniform amenability at infinity (2026), Corollary C(2) and Section 9, https://arxiv.org/abs/2604.22412v4
-/

namespace OMA.P_mo_403908

open Matrix Polynomial OMA.S_mo_403908

-- A walk with distinct consecutive labels cannot revisit a vertex within the relation bound.
private def NoShortRelations {G : Type} [Group G] (s : Fin 3 → G) (B : ℕ) : Prop :=
  ∀ w : List (Fin 3), w ≠ [] → w.length ≤ B → w.IsChain (· ≠ ·) →
    (w.map s).prod ≠ 1

private def walk {G : Type} [Group G] (s : Fin 3 → G) : List (Fin 3) → G → List G
  | [], x => [x]
  | i :: w, x => x :: walk s w (s i * x)

private theorem walk_length {G : Type} [Group G] (s : Fin 3 → G)
    (w : List (Fin 3)) (x : G) : (walk s w x).length = w.length + 1 := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => simp [walk, ih]

private theorem walk_prefix {G : Type} [Group G] (s : Fin 3 → G)
    (w : List (Fin 3)) (x y : G) (hy : y ∈ walk s w x) :
    ∃ p q : List (Fin 3), w = p ++ q ∧ y = (p.reverse.map s).prod * x := by
  induction w generalizing x with
  | nil =>
    refine ⟨[], [], rfl, ?_⟩
    simpa [walk] using hy
  | cons i w ih =>
    simp only [walk, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨[], i :: w, rfl, by simp⟩
    · obtain ⟨p, q, rfl, hp⟩ := ih (s i * x) hy
      exact ⟨i :: p, q, rfl, by simpa [List.reverse_cons, List.prod_append, mul_assoc] using hp⟩

private theorem walk_nodup {G : Type} [Group G] (s : Fin 3 → G) {B : ℕ}
    (hrel : NoShortRelations s B) (w : List (Fin 3)) (x : G)
    (hlen : w.length ≤ B) (hchain : w.IsChain (· ≠ ·)) : (walk s w x).Nodup := by
  induction w generalizing x with
  | nil => simp [walk]
  | cons i w ih =>
    rw [walk, List.nodup_cons]
    refine ⟨?_, ih _ (by simpa using hlen.trans' (Nat.le_succ w.length)) hchain.tail⟩
    intro hx
    obtain ⟨p, q, hpq, heq⟩ := walk_prefix s w (s i * x) x hx
    have hw : (i :: w).reverse = q.reverse ++ (i :: p).reverse := by
      simp [hpq, List.reverse_cons, List.reverse_append, List.append_assoc]
    have hrev : (i :: p).reverse.IsChain (· ≠ ·) := by
      have hr : (i :: w).reverse.IsChain (· ≠ ·) := by
        rw [List.isChain_reverse]
        exact hchain.imp (fun _ _ h => Ne.symm h)
      rw [hw] at hr
      exact hr.suffix (by exact List.suffix_append _ _)
    have hp : (i :: p).reverse.length ≤ B := by
      have h := congrArg List.length hw
      rw [List.length_reverse, List.length_append] at h
      omega
    apply hrel (i :: p).reverse (by simp) hp hrev
    apply mul_right_cancel (b := x)
    simpa [List.reverse_cons, List.prod_append, mul_assoc] using heq.symm

private theorem extend_walk {G : Type} [Group G] (s : Fin 3 → G) (F : Finset G)
    (hext : ∀ x ∈ F, ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ s j * x ∈ F)
    (n : ℕ) (x : G) (hx : x ∈ F) (i : Fin 3) :
    ∃ w : List (Fin 3), w.length = n ∧ (i :: w).IsChain (· ≠ ·) ∧
      ∀ y ∈ walk s w x, y ∈ F := by
  induction n generalizing x i with
  | zero => exact ⟨[], rfl, by simp, by simpa [walk] using hx⟩
  | succ n ih =>
    obtain ⟨j, hji, hj⟩ := hext x hx i
    obtain ⟨w, hw, hchain, hmem⟩ := ih (s j * x) hj j
    refine ⟨j :: w, by simp [hw], List.isChain_cons_cons.mpr ⟨Ne.symm hji, hchain⟩, ?_⟩
    intro y hy
    simp only [walk, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact hmem y hy

private theorem exists_leaf {G : Type} [Group G] (s : Fin 3 → G) {B : ℕ}
    (hrel : NoShortRelations s B) (F : Finset G) (hF : F.Nonempty) (hcard : F.card ≤ B) :
    ∃ x ∈ F, ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → s j * x ∉ F := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := hF
  obtain ⟨w, hw, hchain, hmem⟩ := extend_walk s F h F.card x hx 0
  have hn := walk_nodup s hrel w x (hw ▸ hcard) hchain.tail
  have hle : (walk s w x).toFinset.card ≤ F.card :=
    Finset.card_le_card (fun y hy => hmem y (List.mem_toFinset.mp hy))
  rw [List.toFinset_card_of_nodup hn, walk_length, hw] at hle
  omega

-- The coefficient of maximal possible degree is an outer product of two nonzero vectors.
private abbrev Base := ZMod 2
private abbrev K := AlgebraicClosure Base
private abbrev M (R : Type) := Matrix (Fin 2) (Fin 2) R

private def u : Fin 3 → Fin 2 → Base := ![![1, 0], ![0, 1], ![1, 1]]
private def v : Fin 3 → Fin 2 → Base := ![![0, 1], ![1, 0], ![1, 1]]

private theorem dot_same (i : Fin 3) : v i ⬝ᵥ u i = 0 := by
  fin_cases i <;> decide

private theorem dot_diff (i j : Fin 3) (h : i ≠ j) : v i ⬝ᵥ u j = 1 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private def nilp (i j : Fin 3) : M Base := vecMulVec (u i) (v j)

private theorem nilp_ne (i j : Fin 3) : nilp i j ≠ 0 := by
  intro h
  have h' (a b : Fin 2) := congrFun (congrFun h a) b
  fin_cases i <;> fin_cases j <;>
    first | exact (by decide : (1 : Base) ≠ 0) (h' 0 0)
          | exact (by decide : (1 : Base) ≠ 0) (h' 0 1)
          | exact (by decide : (1 : Base) ≠ 0) (h' 1 0)
          | exact (by decide : (1 : Base) ≠ 0) (h' 1 1)

private noncomputable def polyGen (i : Fin 3) : M (Base[X]) :=
  1 + Matrix.of (fun a b => (X : Base[X]) * C (nilp i i a b))

private def coeffMat (p : M (Base[X])) (n : ℕ) : M Base := fun i j => (p i j).coeff n

private theorem polyGen_bound (i : Fin 3) (a b : Fin 2) :
    (polyGen i a b).natDegree ≤ 1 := by
  have h : ((1 : M (Base[X])) a b).natDegree ≤ 1 := by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  change (((1 : M (Base[X])) a b) + X * C (nilp i i a b)).natDegree ≤ 1
  refine (Polynomial.natDegree_add_le _ _).trans (max_le h ?_)
  exact natDegree_mul_le.trans (by simp)

private theorem polyGen_coeff (i : Fin 3) : coeffMat (polyGen i) 1 = nilp i i := by
  ext a b
  change (((1 : M (Base[X])) a b) + X * C (nilp i i a b)).coeff 1 = _
  rw [Polynomial.coeff_add]
  have h : ((1 : M (Base[X])) a b).coeff 1 = 0 := by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab, Polynomial.coeff_one]
  rw [h, zero_add]
  simp

private theorem coeff_mul_bound (p q : Base[X]) (m n : ℕ)
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m,n) ?_ ?_
  · rintro ⟨i,j⟩ hij hne
    have hij' : i + j = m + n := by simpa using hij
    have h : m < i ∨ n < j := by
      by_contra! hn
      apply hne
      exact Prod.ext (by omega) (by omega)
    rcases h with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt h), mul_zero]
  · intro h
    exact (h (by simp)).elim

private theorem sum_coeff {ι : Type} (S : Finset ι) (f : ι → Base[X]) (n : ℕ) :
    (∑ i ∈ S, f i).coeff n = ∑ i ∈ S, (f i).coeff n :=
  map_sum (Polynomial.lcoeff Base n) f S

private theorem coeffMat_mul (p q : M (Base[X])) (m n : ℕ)
    (hp : ∀ i j, (p i j).natDegree ≤ m)
    (hq : ∀ i j, (q i j).natDegree ≤ n) :
    coeffMat (p * q) (m + n) = coeffMat p m * coeffMat q n := by
  ext i j
  change (∑ k, p i k * q k j).coeff (m + n) = ∑ k, (p i k).coeff m * (q k j).coeff n
  rw [sum_coeff]
  exact Finset.sum_congr rfl (fun k _ => coeff_mul_bound _ _ _ _ (hp i k) (hq k j))

private theorem polyWord_bound (w : List (Fin 3)) (a b : Fin 2) :
    (((w.map polyGen).prod) a b).natDegree ≤ w.length := by
  induction w generalizing a b with
  | nil =>
    change ((1 : M (Base[X])) a b).natDegree ≤ 0
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_apply]
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [sum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    exact coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans_lt (by have := polyGen_bound i a j; have := ih j b; omega))

private theorem polyWord_coeff (i : Fin 3) (w : List (Fin 3))
    (hw : (i :: w).IsChain (· ≠ ·)) :
    ∃ j : Fin 3, coeffMat (((i :: w).map polyGen).prod) (w.length + 1) = nilp i j := by
  induction w generalizing i with
  | nil => exact ⟨i, by simpa using polyGen_coeff i⟩
  | cons j w ih =>
    obtain ⟨k, hk⟩ := ih j hw.tail
    refine ⟨k, ?_⟩
    have hij := (List.isChain_cons_cons.mp hw).1
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [show w.length + 1 + 1 = 1 + (w.length + 1) by omega]
    have hmul := coeffMat_mul (polyGen i) ((j :: w).map polyGen).prod 1
      (w.length + 1) (polyGen_bound i) (polyWord_bound (j :: w))
    change coeffMat (polyGen i * ((j :: w).map polyGen).prod) (1 + (w.length + 1)) =
      nilp i k
    rw [hmul, polyGen_coeff, hk]
    simp [nilp, Matrix.vecMulVec_mul_vecMulVec, dot_diff i j hij]

private noncomputable def specialize (t : K) : Base[X] →+* K :=
  Polynomial.eval₂RingHom (algebraMap Base K) t

private theorem exists_specialization (B : ℕ) :
    ∃ t : K, ∀ p : Base[X], p ≠ 0 → p.natDegree ≤ B → specialize t p ≠ 0 := by
  let D := Polynomial.degreeLT Base (B + 1)
  let P := {p : D // (p.1 : Base[X]) ≠ 0}
  let : Finite D := Finite.of_injective _ (Polynomial.degreeLTEquiv Base (B + 1)).injective
  let : Finite P := inferInstanceAs (Finite {p : D // (p.1 : Base[X]) ≠ 0})
  let r : P → Set K := fun p => {t | ((p.1.1 : Base[X]).map (algebraMap Base K)).IsRoot t}
  have hfinite : (⋃ p : P, r p).Finite :=
    Set.finite_iUnion (fun p => Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero p.2))
  obtain ⟨t, ht⟩ := hfinite.exists_notMem
  refine ⟨t, fun p hp hB hz => ht (Set.mem_iUnion.mpr ?_)⟩
  have hd : p ∈ D := Polynomial.mem_degreeLT.mpr
    (lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.mp hB) (by exact_mod_cast Nat.lt_succ_self B))
  refine ⟨⟨⟨p, hd⟩, hp⟩, ?_⟩
  change Polynomial.eval t (p.map (algebraMap Base K)) = 0
  rw [Polynomial.eval_map]
  exact hz

private theorem polyGen_sq (i : Fin 3) : polyGen i * polyGen i = 1 := by
  let N : M Base := nilp i i
  let P : M (Base[X]) := RingHom.mapMatrix C N
  have hN : N * N = 0 := by
    change nilp i i * nilp i i = 0
    unfold nilp
    rw [Matrix.vecMulVec_mul_vecMulVec, dot_same]
    ext a b
    simp [Matrix.vecMulVec]
  have hP : P * P = 0 := by
    exact ((map_mul (RingHom.mapMatrix C) N N).symm.trans
      ((congrArg (RingHom.mapMatrix C) hN).trans (map_zero (RingHom.mapMatrix C))))
  have hgen : polyGen i = 1 + (X : Base[X]) • P := by
    ext a b
    rfl
  have hsq : ((X : Base[X]) • P) * ((X : Base[X]) • P) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hP, smul_zero, smul_zero]
  have htwo : (2 : M (Base[X])) = 0 := by
    exact CharP.cast_eq_zero (M (Base[X])) 2
  rw [hgen, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq, add_zero,
    add_assoc, ← two_mul, htwo, zero_mul, add_zero]

private noncomputable def polyUnit (i : Fin 3) : GL (Fin 2) (Base[X]) :=
  Units.mkOfMulEqOne (polyGen i) (polyGen i) (polyGen_sq i)

private noncomputable def matrixGen (t : K) (i : Fin 3) : GL (Fin 2) K :=
  GeneralLinearGroup.map (specialize t) (polyUnit i)

private theorem matrixGen_sq (t : K) (i : Fin 3) : matrixGen t i * matrixGen t i = 1 := by
  unfold matrixGen
  rw [← map_mul, show polyUnit i * polyUnit i = 1 from Units.ext (polyGen_sq i), map_one]

private theorem matrixWord_val (t : K) (w : List (Fin 3)) :
    (↑((w.map (matrixGen t)).prod) : M K) = (specialize t).mapMatrix ((w.map polyGen).prod) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, map_mul, ih]
    rfl

private theorem matrixWord_ne (B : ℕ) (t : K)
    (ht : ∀ p : Base[X], p ≠ 0 → p.natDegree ≤ B → specialize t p ≠ 0)
    (w : List (Fin 3)) (hwn : w ≠ []) (hB : w.length ≤ B)
    (hc : w.IsChain (· ≠ ·)) : (w.map (matrixGen t)).prod ≠ 1 := by
  cases w with
  | nil => exact (hwn rfl).elim
  | cons i w =>
    intro he
    obtain ⟨j,hj⟩ := polyWord_coeff i w hc
    obtain ⟨a,b,hab⟩ : ∃ a b : Fin 2, nilp i j a b ≠ 0 := by
      by_contra! h
      apply nilp_ne i j
      ext a b
      exact h a b
    let P := (((i :: w).map polyGen).prod)
    let q : Base[X] := P a b - (1 : M (Base[X])) a b
    have hone : ((1 : M (Base[X])) a b).natDegree ≤ 0 := by
      by_cases hd : a = b <;> simp [Matrix.one_apply, hd]
    have hq : q ≠ 0 := by
      intro hz
      apply hab
      have hh : (P a b).coeff (w.length + 1) = nilp i j a b :=
        congrFun (congrFun hj a) b
      rw [← hh, sub_eq_zero.mp hz, coeff_eq_zero_of_natDegree_lt (hone.trans_lt (by omega))]
    have hqB : q.natDegree ≤ B := by
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((polyWord_bound (i :: w) a b).trans hB) (hone.trans (Nat.zero_le _)))
    apply ht q hq hqB
    have hh := matrixWord_val t (i :: w)
    rw [he, Units.val_one] at hh
    have hp : specialize t (P a b) = (1 : M K) a b :=
      (congrFun (congrFun hh a) b).symm
    have h1 : specialize t ((1 : M (Base[X])) a b) = (1 : M K) a b := by
      by_cases hd : a = b <;> simp [Matrix.one_apply, hd]
    rw [show q = _ - _ by rfl, map_sub, hp, h1, sub_self]

-- Entries of a finite family of matrices and their inverses lie in one finite subfield.
private theorem finite_subgroup_containing {G : Type} [Group G]
    (ρ : G →* GL (Fin 2) K) (hρ : Function.Injective ρ) (S : Finset G) :
    ∃ H : Subgroup G, Finite H ∧ ∀ g ∈ S, g ∈ H := by
  classical
  let T := S.map ⟨ρ, hρ⟩
  let entries (inv : Bool) : Set K := Set.range fun p : T × Fin 2 × Fin 2 =>
    (↑(if inv then (p.1.1)⁻¹ else p.1.1) : Matrix (Fin 2) (Fin 2) K) p.2.1 p.2.2
  let A := entries false ∪ entries true
  have hA : A.Finite := (Set.finite_range _).union (Set.finite_range _)
  let : Fintype A := hA.fintype
  let L := IntermediateField.adjoin Base A
  let : FiniteDimensional Base L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let : Finite L := Module.finite_of_finite Base
  let F : GL (Fin 2) L →* GL (Fin 2) K := GeneralLinearGroup.map L.val.toRingHom
  have hFR : Finite F.range := by
    apply Finite.of_surjective (fun g : GL (Fin 2) L => (⟨F g, ⟨g, rfl⟩⟩ : F.range))
    rintro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := MonoidHom.mem_range.mp hg
    exact ⟨k, rfl⟩
  let H := F.range.comap ρ
  have hH : Finite H := by
    let : Finite F.range := hFR
    exact Finite.of_injective (fun g : H => (⟨ρ g.1, g.2⟩ : F.range))
      (fun x y h => Subtype.ext (hρ (congrArg Subtype.val h)))
  refine ⟨H, hH, ?_⟩
  intro g hg
  change ρ g ∈ F.range
  have ht : ρ g ∈ T := Finset.mem_map.mpr ⟨g, hg, rfl⟩
  have hentry (inv : Bool) (i j : Fin 2) :
      (↑(if inv then (ρ g)⁻¹ else ρ g) : Matrix (Fin 2) (Fin 2) K) i j ∈ entries inv :=
    ⟨(⟨ρ g, ht⟩, i, j), rfl⟩
  let U (inv : Bool) : Matrix (Fin 2) (Fin 2) L :=
    Matrix.of fun i j => ⟨(↑(if inv then (ρ g)⁻¹ else ρ g) : Matrix (Fin 2) (Fin 2) K) i j,
      IntermediateField.subset_adjoin Base A
      (by cases inv
          · exact Or.inl (hentry false i j)
          · exact Or.inr (hentry true i j))⟩
  let j := L.val.toRingHom.mapMatrix (m := Fin 2)
  have hU (inv : Bool) : j (U inv) =
      (↑(if inv then (ρ g)⁻¹ else ρ g) : Matrix (Fin 2) (Fin 2) K) := by
    ext i k
    rfl
  have hU0 : j (U false) = ↑(ρ g) := hU false
  have hU1 : j (U true) = ↑((ρ g)⁻¹) := hU true
  have hmul : U false * U true = 1 := by
    ext i k
    change (j (U false * U true)) i k = (j 1) i k
    rw [map_mul, hU0, hU1, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine MonoidHom.mem_range.mpr ⟨Units.mkOfMulEqOne (U false) (U true) hmul, ?_⟩
  exact Units.ext hU0

-- Removing a vertex with at most one neighbor in the support gives the error lower bound.
private def energy {G : Type} [Group G] [Fintype G] (s : G) (f : G → ℝ) : ℝ :=
  ∑ y, |f (s * y) - f y|

private theorem energy_split {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (s a : G) (hss : s * s = 1) (hsa : s * a ≠ a) (f : G → ℝ) :
    energy s f = 2 * |f (s * a) - f a| +
      ∑ y ∈ (Finset.univ.erase a).erase (s * a), |f (s * y) - f y| := by
  have ha : a ∈ (Finset.univ : Finset G) := Finset.mem_univ a
  have hs : s * a ∈ (Finset.univ : Finset G).erase a := by simp [hsa]
  have h₁ := Finset.sum_erase_add _ (fun y => |f (s * y) - f y|) ha
  have h₂ := Finset.sum_erase_add _ (fun y => |f (s * y) - f y|) hs
  rw [← mul_assoc, hss, one_mul, abs_sub_comm (f a)] at h₂
  unfold energy
  linarith

private theorem energy_bound {G : Type} [Group G] [Fintype G]
    (s : Fin 3 → G) (hss : ∀ i, s i * s i = 1) (hne : ∀ i, s i ≠ 1) (B : ℕ)
    (hLeaf : ∀ F : Finset G, F.Nonempty → F.card ≤ B →
      ∃ a ∈ F, ∃ k : Fin 3, ∀ i : Fin 3, i ≠ k → s i * a ∉ F)
    (F : Finset G) (hcard : F.card ≤ B) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hsupp : ∀ y, y ∉ F → f y = 0) :
    2 * (∑ y, f y) ≤ ∑ i, energy (s i) f := by
  classical
  induction F using Finset.strongInductionOn generalizing f
  · rename_i F ih
    by_cases hF : F.Nonempty
    · obtain ⟨a, ha, k, hk⟩ := hLeaf F hF hcard
      let f' : G → ℝ := fun y => if y = a then 0 else f y
      have hsmall : F.erase a ⊂ F := Finset.erase_ssubset ha
      have hbound := ih (F.erase a) hsmall ((Finset.card_le_card (Finset.erase_subset a F)).trans hcard)
        f' (fun y => by by_cases h : y = a <;> simp [f', h, hf])
        (fun y hy => by
          by_cases h : y = a
          · simp [f', h]
          · have ht : y ∉ F := fun hmem => hy (Finset.mem_erase.mpr ⟨h, hmem⟩)
            simp [f', h, hsupp y ht])
      have hmass : (∑ y, f' y) + f a = ∑ y, f y := by
        have hp (g : G → ℝ) := Finset.sum_erase_add (Finset.univ : Finset G) g (Finset.mem_univ a)
        have he : (∑ y ∈ (Finset.univ : Finset G).erase a, f' y) =
            ∑ y ∈ (Finset.univ : Finset G).erase a, f y := by
          apply Finset.sum_congr rfl
          intro y hy
          simp [f', (Finset.mem_erase.mp hy).1]
        have h' := hp f'
        rw [he, show f' a = 0 by simp [f']] at h'
        linarith [hp f]
      have hstep (i : Fin 3) :
          (if i = k then (-2 : ℝ) else 2) * f a + energy (s i) f' ≤ energy (s i) f := by
        have hsa : s i * a ≠ a := by
          intro h
          apply hne i
          exact mul_right_cancel (b := a) (h.trans (one_mul a).symm)
        rw [energy_split _ _ (hss i) hsa f', energy_split _ _ (hss i) hsa f]
        have he : (∑ y ∈ ((Finset.univ : Finset G).erase a).erase (s i * a),
            |f' (s i * y) - f' y|) =
            ∑ y ∈ ((Finset.univ : Finset G).erase a).erase (s i * a), |f (s i * y) - f y| := by
          apply Finset.sum_congr rfl
          intro y hy
          obtain ⟨hs, hy⟩ := Finset.mem_erase.mp hy
          have ht : s i * y ≠ a := by
            intro hz
            apply hs
            rw [← hz, ← mul_assoc, hss i, one_mul]
          simp [f', ht, (Finset.mem_erase.mp hy).1]
        rw [he, show f' a = 0 by simp [f'], show f' (s i * a) = f (s i * a) by simp [f', hsa],
          sub_zero, abs_of_nonneg (hf (s i * a))]
        by_cases hi : i = k
        · rw [if_pos hi]
          linarith [le_abs_self (f (s i * a) - f a)]
        · rw [if_neg hi, hsupp _ (hk i hi), zero_sub, abs_neg, abs_of_nonneg (hf a)]
          linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => hstep i)
      rw [Finset.sum_add_distrib] at hsum
      have hc : (∑ i : Fin 3, (if i = k then (-2 : ℝ) else 2) * f a) = 2 * f a := by
        fin_cases k <;> simp [Fin.sum_univ_three]
      rw [hc] at hsum
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF] at hsupp
      have hz : ∀ y, f y = 0 := fun y => hsupp y (Finset.notMem_empty y)
      simp [hz, energy]

-- Averaging over a finite subgroup gives a single probability weight.
private theorem average_weights {G : Type} [Group G] (H : Subgroup G) [Fintype H]
    (s : Fin 3 → H) (hss : ∀ i, s i * s i = 1)
    (E F : Finset G) (ε : ℝ) (hE : ∀ i, (s i : G) ∈ E)
    (hF : ∀ y ∈ F, y ∈ H) (hw : AdmitsWeights E F ε) :
    ∃ f : H → ℝ, (∀ y, 0 ≤ f y) ∧ (∀ y : H, (y : G) ∉ F → f y = 0) ∧
      (∑ y, f y) = 1 ∧ ∀ i, (∑ y, |f (s i * y) - f y|) ≤ ε := by
  classical
  obtain ⟨η, hnonneg, hzero, hone, herr⟩ := hw
  let U : Finset G := (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩
  have hU (y : G) : y ∈ U ↔ y ∈ H := by
    constructor
    · intro hy
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hy
      exact hz ▸ z.property
    · intro hy
      exact Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
  have hFU : F ⊆ U := fun _ hy => (hU _).mpr (hF _ hy)
  let r : ℝ := (Fintype.card H : ℝ)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrN : r * Fintype.card H = 1 := by
    have hN : (Fintype.card H : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Fintype.card_pos (α := H))
    simp [r, hN]
  let f : H → ℝ := fun y => r * ∑ x : H, η (x : G) (y : G)
  refine ⟨f, fun y => mul_nonneg hr (Finset.sum_nonneg (fun x _ => hnonneg x y)), ?_, ?_, ?_⟩
  · intro y hy
    simp [f, hzero _ _ hy]
  · have hrows (x : H) : (∑ y : H, η (x : G) (y : G)) = 1 := by
      rw [← Finset.sum_subtype U hU (η (x : G))]
      exact (Finset.sum_subset hFU (fun y _ hy => hzero x y hy)).symm.trans (hone x)
    change (∑ y : H, r * ∑ x : H, η (x : G) (y : G)) = 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp [hrows, nsmul_eq_mul, hrN]
  · intro i
    have hi : (s i)⁻¹ = s i := inv_eq_of_mul_eq_one_left (hss i)
    have hrows (x : H) :
        (∑ y : H, |η (x : G) (↑(s i * y)) - η (↑(s i * x)) (y : G)|) ≤ ε := by
      let t : G := (s i : G)
      have ht : t⁻¹ = t := congrArg Subtype.val hi
      change (∑ y : H, |η (x : G) (t * (y : G)) - η (t * (x : G)) (y : G)|) ≤ ε
      have htu : F ∪ F.image (fun z => t * z) ⊆ U := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact hFU hy
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          exact (hU _).mpr (H.mul_mem (s i).property (hF _ hz))
      let error : G → ℝ := fun y => |η (x : G) (t⁻¹ * y) - η (t * (x : G)) y|
      have herrors : (∑ y ∈ F ∪ F.image (fun z => t * z), error y) =
          ∑ y ∈ U, error y := by
        apply Finset.sum_subset htu
        intro y hy h
        have h₁ : y ∉ F := fun hh => h (Finset.mem_union.mpr (Or.inl hh))
        have h₂ : t⁻¹ * y ∉ F := by
          intro hh
          apply h
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_, hh, by simp⟩))
        simp [error, hzero _ _ h₁, hzero _ _ h₂]
      have hcalc := herr t (hE i) (x : G)
      change (∑ y ∈ F ∪ F.image (fun z => t * z), error y) ≤ ε at hcalc
      rw [herrors, Finset.sum_subtype U hU error] at hcalc
      simpa [error, ht] using hcalc
    have hpoint (y : H) : |f (s i * y) - f y| ≤
        r * ∑ x : H, |η (x : G) (↑(s i * y)) - η (↑(s i * x)) (y : G)| := by
      have hshift : (∑ x : H, η (↑(s i * x)) (y : G)) = ∑ x : H, η (x : G) (y : G) :=
        Equiv.sum_comp (Equiv.mulLeft (s i)) (fun x : H => η (x : G) (y : G))
      dsimp only [f]
      rw [← hshift, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr
    calc
      (∑ y, |f (s i * y) - f y|) ≤
          ∑ y : H, r * ∑ x : H, |η (x : G) (↑(s i * y)) - η (↑(s i * x)) (y : G)| :=
        Finset.sum_le_sum (fun y _ => hpoint y)
      _ = r * ∑ x : H, ∑ y : H, |η (x : G) (↑(s i * y)) - η (↑(s i * x)) (y : G)| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ r * ∑ _ : H, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hrows x)) hr
      _ = ε := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc, hrN, one_mul]


private theorem no_short_of_map {G H : Type} [Group G] [Group H] (φ : G →* H)
    (s : Fin 3 → G) (B : ℕ) (h : NoShortRelations (φ ∘ s) B) : NoShortRelations s B := by
  intro w hn hb hc he
  apply h w hn hb hc
  simpa only [map_list_prod, List.map_map, map_one] using congrArg φ he

private theorem counterexample :
    ¬ UniformlyExact (⊤ : Subgroup (GL (Fin 2) K)) := by
  classical
  intro h
  obtain ⟨bound, hbound⟩ := h
  let G := (⊤ : Subgroup (GL (Fin 2) K))
  let equiv : G ≃* GL (Fin 2) K := Subgroup.topEquiv
  let ε : ℝ := 1 / 2
  let B := max 2 (bound 3 ε)
  have hB : 2 ≤ B := le_max_left _ _
  obtain ⟨t, ht⟩ := exists_specialization B
  let a : Fin 3 → G := fun i => equiv.symm (matrixGen t i)
  have hass (i : Fin 3) : a i * a i = 1 := by
    apply equiv.injective
    simp [a, matrixGen_sq]
  have har : NoShortRelations a B := by
    apply no_short_of_map equiv.toMonoidHom
    have he : equiv.toMonoidHom ∘ a = matrixGen t := by
      funext i
      exact equiv.apply_symm_apply _
    rw [he]
    exact matrixWord_ne B t ht
  have hai : Function.Injective a := by
    intro i j he
    by_contra hn
    apply har [i, j] (by simp) hB (by simp [hn])
    simp [he, hass]
  let E := (Finset.univ : Finset (Fin 3)).map ⟨a, hai⟩
  have hE (i : Fin 3) : a i ∈ E := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hEcard : E.card = 3 := by simp [E]
  obtain ⟨F, hcard, hweights⟩ := hbound E ε (by norm_num [ε])
  have hFB : F.card ≤ B := by
    rw [hEcard] at hcard
    exact hcard.trans (le_max_right _ _)
  obtain ⟨H, hH, hHF⟩ := finite_subgroup_containing equiv.toMonoidHom equiv.injective (E ∪ F)
  let : Fintype H := Fintype.ofFinite H
  let s : Fin 3 → H := fun i => ⟨a i, hHF _ (Finset.mem_union.mpr (Or.inl (hE i)))⟩
  have hss (i : Fin 3) : s i * s i = 1 := Subtype.ext (hass i)
  have hrel : NoShortRelations s B := no_short_of_map H.subtype s B har
  have hne (i : Fin 3) : s i ≠ 1 := by
    simpa using hrel [i] (by simp) (Nat.le_trans (by decide : 1 ≤ 2) hB) (by simp)
  obtain ⟨f, hf, hzero, hmass, herr⟩ :=
    average_weights H s hss E F ε hE (fun y hy => hHF y (Finset.mem_union.mpr (Or.inr hy))) hweights
  let F' : Finset H := F.subtype (· ∈ H)
  have hF' : F'.card ≤ B := by
    change (F.subtype (· ∈ H)).card ≤ B
    rw [Finset.card_subtype]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hFB
  have hlower := energy_bound s hss hne B (exists_leaf s hrel) F' hF' f hf
    (fun y hy => hzero y (fun hm => hy (Finset.mem_subtype.mpr hm)))
  rw [hmass, mul_one] at hlower
  have hupper : (∑ i, energy (s i) f) ≤ 3 * ε := by
    calc
      _ ≤ ∑ _ : Fin 3, ε := Finset.sum_le_sum (fun i _ => herr i)
      _ = _ := by simp [nsmul_eq_mul]
  have hcontr := hlower.trans hupper
  norm_num [ε] at hcontr

end OMA.P_mo_403908

open OMA.P_mo_403908 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403908.main) := by
  intro h
  exact counterexample (h 2 K ⊤)
