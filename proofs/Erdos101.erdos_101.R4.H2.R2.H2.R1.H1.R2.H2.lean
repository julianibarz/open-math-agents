import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2
import Mathlib

/-! Use the H3 campaign's real triple or affine intersection bound. -/
namespace OMA.P_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2_H2
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
end H3ElekesSzabo
namespace H3ElekesSzabo
open AffineSubspace
open scoped Affine
variable {K : Type*} [Field K]
end H3ElekesSzabo
namespace H3ElekesSzabo
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K]
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K]
def p6 (d m : ℕ) : ℕ := (d + m) * max d m
end H3ElekesSzabo
namespace H3ElekesSzabo
variable {K : Type*}
end H3ElekesSzabo
namespace H3ElekesSzabo
open Set
end H3ElekesSzabo
namespace H3ElekesSzabo
open Finset MvPolynomial
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial
variable {K : Type*} [Field K]
def p4 (l : K × K) (x : K) : K := l.1 * x + l.2
structure p3 (K : Type*) [Field K] where
  row : Fin 3 → K × K
  column : Fin 3 → K × K
  abscissa : Fin 3 → Fin 3 → K
  meet : ∀ i j, p4 (row i) (abscissa i j) = p4 (column j) (abscissa i j)
  crossSlope : ∀ i j, (row i).1 ≠ (column j).1
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 =>
    (abscissa ij.1 ij.2, p4 (row ij.1) (abscissa ij.1 ij.2)))
def p3.point (G : p3 K) (i j : Fin 3) : Fin 2 → K :=
  ![G.abscissa i j, p4 (G.row i) (G.abscissa i j)]
namespace p3
variable (G : p3 K)
end p3
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped BigOperators
variable {K : Type*} [Field K]
end H3ElekesSzabo
namespace H3ElekesSzabo
open AffineSubspace MvPolynomial
open scoped Affine Classical
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
end H3ElekesSzabo
namespace Erdos101Incidence
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
end Erdos101Incidence
namespace Erdos101Incidence
open Finset MvPolynomial
open scoped Classical
section Coordinates
variable {K : Type*} [Field K]
end Coordinates
end Erdos101Incidence
namespace Erdos101Incidence
open Finset MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]
end Erdos101Incidence
namespace Erdos101Incidence
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
end Erdos101Incidence
namespace Erdos101Incidence
open Filter Set
open scoped Topology Classical
end Erdos101Incidence
namespace Erdos101Incidence
open scoped BigOperators Classical
open Finset
variable {α β κ : Type*}
end Erdos101Incidence
namespace Erdos101.Hypergraph
open Finset SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Finset SimpleGraph
open scoped Classical
variable {A B C P : Type*}
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq P]
variable [Fintype A] [Fintype B] [Fintype C]
def p16 (T : Finset (A × B × C)) (D : ℕ) : Prop :=
  (∀ a b, (T.filter fun t => t.1 = a ∧ t.2.1 = b).card ≤ D) ∧
  (∀ a c, (T.filter fun t => t.1 = a ∧ t.2.2 = c).card ≤ D) ∧
  (∀ b c, (T.filter fun t => t.2.1 = b ∧ t.2.2 = c).card ≤ D)
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Finset
open scoped Classical
abbrev Point := Fin 2 → ℂ
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
theorem p21 {f g : Polynomial (K[X])}
    (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) {x y : K}
    (hf : f.evalEval x y = 0) (hg : g.evalEval x y = 0) :
    (f.resultant g).eval x = 0 := by
  obtain ⟨u, v, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hdeg
  have h' := congrArg (evalEval x y) h
  simpa only [evalEval_add, evalEval_mul, hf, hg, zero_mul, add_zero, evalEval_C] using h'.symm
theorem p25 {f g : Polynomial (K[X])} {m n : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ m)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ n) :
    (f.resultant g m n).natDegree ≤ m * n := by
  let w (j : Fin (m + n)) : ℕ := if (j : ℕ) < m then n else 0
  have hentry (i j : Fin (m + n)) (hne : f.sylvester g m n i j ≠ 0) :
      (f.sylvester g m n i j).natDegree + (i : ℕ) ≤ (j : ℕ) + w j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      have hj : (j : ℕ) < m := j.isLt
      simp only [w, Fin.val_castAdd, if_pos hj]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hg ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      have hj : ¬ m + (j : ℕ) < m := by omega
      simp only [w, Fin.val_natAdd, if_neg hj, add_zero]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hf ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
  have hweight : (∑ j, w j) = m * n := by
    rw [Fin.sum_univ_add]
    have hw₁ (j : Fin m) : w (j.castAdd n) = n := by simp [w, j.isLt]
    have hw₂ (j : Fin n) : w (j.natAdd m) = 0 := by
      have h : ¬ m + (j : ℕ) < m := by omega
      simp [w, h]
    simp [hw₁, hw₂]
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let a (j : Fin (m + n)) : K[X] := f.sylvester g m n (σ j) j
  have hprod : (∏ j, a j).natDegree ≤ m * n := by
    by_cases hz : ∃ j, a j = 0
    · obtain ⟨j, h⟩ := hz
      rw [Finset.prod_eq_zero (mem_univ j) h, natDegree_zero]
      exact Nat.zero_le _
    · push Not at hz
      apply (natDegree_prod_le _ a).trans
      have hsum := sum_le_sum (s := (univ : Finset (Fin (m + n))))
        (fun j _ => hentry (σ j) j (hz j))
      simp only [sum_add_distrib, hweight, Equiv.sum_comp σ (fun j : Fin (m + n) => (j : ℕ))] at hsum
      exact Nat.le_of_add_le_add_right (hsum.trans_eq (Nat.add_comm _ _))
  obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa only [hs, one_smul, a] using hprod
  · simpa only [hs, Units.neg_smul, one_smul, natDegree_neg, a] using hprod
theorem p28 {f g : Polynomial (K[X])}
    (hf : f.Monic) (hg : g.Monic) (hfi : Irreducible f) (hgi : Irreducible g) (hne : f ≠ g) :
    f.resultant g ≠ 0 := by
  let a := algebraMap K[X] (FractionRing K[X])
  have hA : Function.Injective a := IsFractionRing.injective _ _
  have hfi' : Irreducible (f.map a) := (hf.irreducible_iff_irreducible_map_fraction_map).mp hfi
  have hgi' : Irreducible (g.map a) := (hg.irreducible_iff_irreducible_map_fraction_map).mp hgi
  have hc : IsCoprime (f.map a) (g.map a) := hfi'.coprime_iff_not_dvd.mpr fun hd => by
    have he := eq_of_monic_of_associated (hf.map a) (hg.map a) (hfi'.associated_of_dvd hgi' hd)
    exact hne (Polynomial.map_injective _ hA he)
  have hn := resultant_ne_zero _ _ hc
  rw [hf.natDegree_map, hg.natDegree_map] at hn
  intro hz
  apply hn
  simp [hz]
theorem p17 {f g : Polynomial (K[X])} {S : Finset (K × K)}
    (hf : f.Monic) (hg : g.Monic) (hfi : Irreducible f) (hgi : Irreducible g) (hne : f ≠ g)
    (hfc : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ f.natDegree)
    (hgc : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ g.natDegree)
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0)
    (hinj : Set.InjOn Prod.fst (S : Set (K × K))) :
    S.card ≤ f.natDegree * g.natDegree := by
  have hn : f.natDegree ≠ 0 := fun h => hfi.not_isUnit (by simp [eq_one_of_monic_natDegree_zero hf h])
  have hR := p28 hf hg hfi hgi hne
  have hi : S.image Prod.fst ⊆ (f.resultant g).roots.toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hfz, hgz⟩ := hS p hp
    exact Multiset.mem_toFinset.mpr ((mem_roots hR).mpr
      (p21 (Or.inl hn) hfz hgz))
  calc
    S.card = (S.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ (f.resultant g).roots.toFinset.card := card_le_card hi
    _ ≤ (f.resultant g).natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ ≤ _ := p25 hfc hgc
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open MvPolynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
private abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K
private noncomputable def shearHom (t : K) : Plane K →ₐ[K] Plane K :=
  aeval ![X 0, X 1 + C t * X 0]
noncomputable def planeShear (t : K) : Plane K ≃ₐ[K] Plane K :=
  AlgEquiv.ofAlgHom (shearHom t) (shearHom (-t))
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
private theorem p13 (t : K) (p : Plane K) : planeShear t p = shearHom t p := rfl
theorem p20 (t u v : K) (p : Plane K) :
    eval ![v, u] (planeShear t p) = eval ![v, u + t * v] p := by
  have h : (aeval ![v, u]).comp (shearHom t) = (aeval ![v, u + t * v] :
      Plane K →ₐ[K] K) := by
    ext i
    fin_cases i <;> simp [shearHom]
  exact DFunLike.congr_fun h p
private theorem degree_two (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
theorem p7 (t : K) (p : Plane K) :
    (planeShear t p).totalDegree ≤ p.totalDegree := by
  let a : Plane K := X 1 + C t * X 0
  have ha : a.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  rw [p13]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  change (aeval ![X 0, a] (monomial m (p.coeff m))).totalDegree ≤ _
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change (C (p.coeff m) * (X 0 ^ m 0 * a ^ m 1)).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  have h₁ : ((X (R := K) (0 : Fin 2)) ^ m 0).totalDegree ≤ m 0 := by simp
  have h₂ : (a ^ m 1).totalDegree ≤ m 1 :=
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m 1) ha)
  exact (add_le_add h₁ h₂).trans (by
    rw [← degree_two, Finsupp.degree_apply]
    exact le_totalDegree hm)
noncomputable def p1 (K : Type*) [Field K] :
    Plane K ≃ₐ[K] Polynomial (Polynomial K) :=
  (finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))
@[simp] private theorem p41 :
    p1 K (X 0) = Polynomial.X := by
  simp [p1, finSuccEquiv_X_zero]
@[simp] private theorem p40 :
    p1 K (X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (finSuccEquiv K 1 (X ((0 : Fin 1).succ))) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  simp [uniqueAlgEquiv]
@[simp] private theorem p39 (c : K) :
    p1 K (C c) = Polynomial.C (Polynomial.C c) := by
  simpa only [MvPolynomial.algebraMap_eq, Polynomial.coe_algebraMap_eq_CC] using
    (p1 K).commutes c
private theorem p22 (u v : K) (p : Plane K) :
    (p1 K p).evalEval u v = eval ![v, u] p := by
  have h : (Polynomial.aevalAeval u v).comp (p1 K).toAlgHom =
      (aeval ![v, u] : Plane K →ₐ[K] K) := by
    ext i
    fin_cases i
    · change Polynomial.aevalAeval u v (p1 K (X 0)) = aeval ![v, u] (X 0)
      simp
    · change Polynomial.aevalAeval u v (p1 K (X 1)) = aeval ![v, u] (X 1)
      simp
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    aeval_eq_eval] using DFunLike.congr_fun h p
private theorem p26 (p : MvPolynomial (Fin 1) K) :
    (uniqueAlgEquiv K (Fin 1) p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  simpa using hi.not_ge (by simpa using h)
theorem p5 (p : Plane K) (i : ℕ)
    (hi : (p1 K p).coeff i ≠ 0) :
    ((p1 K p).coeff i).natDegree + i ≤ p.totalDegree := by
  have hc : (p1 K p).coeff i =
      uniqueAlgEquiv K (Fin 1) ((finSuccEquiv K 1 p).coeff i) := by
    simp [p1, Polynomial.coeff_map]
  have hn : (finSuccEquiv K 1 p).coeff i ≠ 0 := by
    intro hz
    apply hi
    simp [hc, hz]
  rw [hc]
  exact (Nat.add_le_add_right (p26 _) _).trans
    (totalDegree_coeff_finSuccEquiv_add_le p i hn)
theorem p23 (t u v : K) (p : Plane K) :
    (p1 K (planeShear t p)).evalEval (u - t * v) v = eval ![v, u] p := by
  rw [p22, p20]
  simp
private noncomputable def topSlope (p : Plane K) : Polynomial K :=
  ∑ m ∈ p.support with m.degree = p.totalDegree, Polynomial.monomial (m 1) (p.coeff m)
private theorem p15 {p : Plane K} (hp : p ≠ 0) : topSlope p ≠ 0 := by
  obtain ⟨m, hm, hdeg⟩ := exists_mem_eq_sup p.support (support_nonempty.mpr hp) Finsupp.degree
  change p.totalDegree = m.degree at hdeg
  have hm' : m ∈ p.support.filter (fun m => m.degree = p.totalDegree) := mem_filter.mpr ⟨hm, hdeg.symm⟩
  have hc : (topSlope p).coeff (m 1) = p.coeff m := by
    rw [topSlope, Polynomial.finsetSum_coeff, sum_eq_single m]
    · simp
    · intro q hq hne
      have hdiff : q 1 ≠ m 1 := by
        intro he
        have h := (mem_filter.mp hq).2.trans hdeg
        rw [degree_two, degree_two] at h
        apply hne
        ext i
        fin_cases i
        · change q 0 = m 0
          omega
        · exact he
      simp [Polynomial.coeff_monomial, hdiff]
    · exact fun h => (h hm').elim
  intro hz
  rw [hz, Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hm) hc.symm
private theorem p31 (t : K) (p : Plane K) :
    (p1 K (planeShear t p)).map (Polynomial.evalRingHom 0) =
      aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] p := by
  let φ := (Polynomial.mapAlgHom (Polynomial.aeval (0 : K))).comp (p1 K).toAlgHom
  have h : φ.comp (shearHom t) = (aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] :
      Plane K →ₐ[K] Polynomial K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change φ (shearHom t (X 0)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (0 : Fin 2))
      simp [φ, shearHom]
    · change φ (shearHom t (X 1)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (1 : Fin 2))
      simp [φ, shearHom]
  simpa [φ, p13, Polynomial.aeval_def] using DFunLike.congr_fun h p
private theorem p32 (t : K) (m : Fin 2 →₀ ℕ) (a : K) :
    aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (monomial m a) =
      Polynomial.monomial m.degree (a * t ^ m 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change Polynomial.C a * (Polynomial.X ^ m 0 * (Polynomial.C t * Polynomial.X) ^ m 1) = _
  rw [mul_pow, ← Polynomial.C_mul_X_pow_eq_monomial, degree_two, pow_add, Polynomial.C_mul,
    Polynomial.C_pow, mul_left_comm (Polynomial.X ^ m 0), mul_assoc]
private theorem p14 (t : K) (p : Plane K) :
    ((p1 K (planeShear t p)).coeff p.totalDegree).coeff 0 = (topSlope p).eval t := by
  have hc : ((p1 K (planeShear t p)).map (Polynomial.evalRingHom 0)).coeff p.totalDegree =
      ((p1 K (planeShear t p)).coeff p.totalDegree).coeff 0 := by
    rw [Polynomial.coeff_map]
    change Polynomial.eval (0 : K) _ = _
    exact (Polynomial.coeff_zero_eq_eval_zero _).symm
  rw [← hc, p31]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  simp only [p32, Polynomial.finsetSum_coeff, topSlope, Polynomial.eval_finsetSum,
    Finset.sum_filter, Polynomial.coeff_monomial]
  apply sum_congr rfl
  intro m _
  rw [p.support_sum_monomial_coeff]
  by_cases h : m.degree = p.totalDegree
  · simp only [h, if_true, Polynomial.eval_monomial]
  · simp only [h, if_false, Polynomial.eval_zero]
private theorem p29 {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    (p1 K (planeShear t p)).natDegree = p.totalDegree ∧
    (p1 K (planeShear t p)).leadingCoeff = Polynomial.C ((topSlope p).eval t) := by
  let q := p1 K (planeShear t p)
  have hc : q.coeff p.totalDegree ≠ 0 := fun hz => h (by simpa [q, hz] using (p14 t p).symm)
  have hq : q ≠ 0 := fun hz => hc (by simp [hz])
  have hd₁ := (p5 (planeShear t p) q.natDegree
    (by simpa [q] using Polynomial.leadingCoeff_ne_zero.mpr hq)).trans (p7 t p)
  have hd₂ := Polynomial.le_natDegree_of_ne_zero hc
  have hd : q.natDegree = p.totalDegree := by omega
  refine ⟨hd, ?_⟩
  have hconst : (q.coeff p.totalDegree).natDegree + p.totalDegree ≤ p.totalDegree :=
    (p5 (planeShear t p) p.totalDegree hc).trans
      (p7 t p)
  have hz : (q.coeff p.totalDegree).natDegree = 0 := by omega
  change q.leadingCoeff = _
  rw [Polynomial.leadingCoeff, hd, Polynomial.eq_C_of_natDegree_eq_zero hz, p14]
private theorem p24 [Infinite K] {f g : Plane K} (hf : f ≠ 0) (hg : g ≠ 0)
    (S : Finset (Fin 2 → K)) :
    ∃ t : K, (topSlope f).eval t ≠ 0 ∧ (topSlope g).eval t ≠ 0 ∧
      Set.InjOn (fun p => p 1 - t * p 0) (S : Set (Fin 2 → K)) := by
  let ratio (pair : (Fin 2 → K) × (Fin 2 → K)) : K :=
    (pair.1 1 - pair.2 1) / (pair.1 0 - pair.2 0)
  let bad := S.offDiag.image ratio
  let rootsF := (topSlope f).roots.toFinset
  let rootsG := (topSlope g).roots.toFinset
  obtain ⟨t, ht⟩ := (bad ∪ rootsF ∪ rootsG).exists_notMem
  rw [mem_union, mem_union, not_or, not_or] at ht
  refine ⟨t, ?_, ?_, ?_⟩
  · exact fun h => ht.1.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (p15 hf)).mpr h))
  · exact fun h => ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (p15 hg)).mpr h))
  intro p hp q hq he
  have he' : p 1 - q 1 = t * (p 0 - q 0) := by linear_combination he
  by_cases hpq : p 0 = q 0
  · have h : p 1 = q 1 := sub_eq_zero.mp (by simpa only [hpq, sub_self, mul_zero] using he')
    funext i
    fin_cases i
    · exact hpq
    · exact h
  · exfalso
    have hneq : p ≠ q := fun h => hpq (congrFun h 0)
    have hv : ratio (p, q) = t := (div_eq_iff (sub_ne_zero.mpr hpq)).mpr he'
    exact ht.1.1 (mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hneq⟩, hv⟩)
private theorem p12 {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    ∃ q : Polynomial (Polynomial K),
      Associated (p1 K (planeShear t p)) q ∧ q.Monic ∧ q.natDegree = p.totalDegree ∧
      (∀ i, q.coeff i ≠ 0 → (q.coeff i).natDegree + i ≤ q.natDegree) ∧
      ∀ u v, eval ![v, u] p = 0 → q.evalEval (u - t * v) v = 0 := by
  let r := p1 K (planeShear t p)
  let a := (topSlope p).eval t
  let q := Polynomial.C (Polynomial.C a⁻¹) * r
  obtain ⟨hdeg, hlead⟩ := p29 t h
  have ha : a⁻¹ ≠ 0 := inv_ne_zero h
  have hC : Polynomial.C a⁻¹ ≠ 0 := Polynomial.C_ne_zero.mpr ha
  have hdegq : q.natDegree = p.totalDegree := (Polynomial.natDegree_C_mul hC).trans hdeg
  have hm : q.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
    change Polynomial.C a⁻¹ * r.leadingCoeff = 1
    rw [hlead, ← Polynomial.C_mul, inv_mul_cancel₀ h, Polynomial.C_1])
  have hassoc : Associated r q :=
    (associated_unit_mul_left _ _ (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).map Polynomial.C)).symm
  refine ⟨q, hassoc, hm, hdegq, ?_, ?_⟩
  · intro i hi
    have hr : r.coeff i ≠ 0 := fun hz => hi (by simp [q, Polynomial.coeff_C_mul, hz])
    have hc : (q.coeff i).natDegree ≤ (r.coeff i).natDegree := by
      dsimp [q]
      rw [Polynomial.coeff_C_mul]
      exact Polynomial.natDegree_C_mul_le _ _
    rw [hdegq]
    exact (Nat.add_le_add_right hc i).trans
      ((p5 (planeShear t p) i hr).trans
        (p7 t p))
  · intro u v hz
    have hr : r.evalEval (u - t * v) v = 0 := (p23 t u v p).trans hz
    rw [show q = Polynomial.C (Polynomial.C a⁻¹) * r from rfl, Polynomial.evalEval_mul, hr, mul_zero]
theorem p19 [Infinite K] {f g : Plane K}
    (hf : Irreducible f) (hg : Irreducible g) (hne : ¬ Associated f g)
    (S : Finset (Fin 2 → K)) (hS : ∀ z ∈ S, eval z f = 0 ∧ eval z g = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  obtain ⟨t, ht, ht', hinj⟩ := p24 hf.ne_zero hg.ne_zero S
  obtain ⟨F, hF, hFm, hFd, hFc, hFe⟩ := p12 t ht
  obtain ⟨G, hG, hGm, hGd, hGc, hGe⟩ := p12 t ht'
  let e := (planeShear t).trans (p1 K)
  have hFi : Irreducible F := hF.irreducible_iff.mp (hf.map e.toMulEquiv)
  have hGi : Irreducible G := hG.irreducible_iff.mp (hg.map e.toMulEquiv)
  have hFG : F ≠ G := by
    intro he
    have h : Associated (e f) (e g) := hF.trans (he ▸ hG.symm)
    exact hne (by simpa using h.map e.symm.toRingEquiv.toMonoidHom)
  let point (z : Fin 2 → K) : K × K := (z 1 - t * z 0, z 0)
  have hp : Set.InjOn point (S : Set (Fin 2 → K)) :=
    fun _ ha _ hb h => hinj ha hb (congrArg Prod.fst h)
  have hpi : Set.InjOn Prod.fst (S.image point : Set (K × K)) := by
    intro a ha b hb h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (show a ∈ S.image point from ha)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (show b ∈ S.image point from hb)
    exact congrArg point (hinj hx hy h)
  have hz : ∀ z ∈ S.image point, F.evalEval z.1 z.2 = 0 ∧ G.evalEval z.1 z.2 = 0 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have he : ![w 0, w 1] = w := by funext i; fin_cases i <;> rfl
    exact ⟨hFe _ _ (he ▸ (hS w hw).1), hGe _ _ (he ▸ (hS w hw).2)⟩
  simpa only [card_image_of_injOn hp, hFd, hGd] using
    p17 hFm hGm hFi hGi hFG hFc hGc hz hpi
end Erdos101.Hypergraph
namespace H3Polynomial
open scoped Classical
variable {K : Type*} [Field K]
end H3Polynomial
namespace H3LineSection
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
end H3LineSection
namespace H3Campaign
noncomputable section
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators
abbrev PlanePoly := MvPolynomial (Fin 2) ℂ
abbrev Tripoly := MvPolynomial (Fin 3) ℂ
abbrev Triple := ℝ × ℝ × ℝ
def p27 (d : ℕ) : ℕ :=
  p6 d (p6 d (p6 d 2))
def eval3 (F : Tripoly) (x y z : ℂ) : ℂ :=
  eval ![x, y, z] F
def eval2 (F : PlanePoly) (p : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2] F
def p30 (F : Tripoly) (t : Triple) : Prop :=
  eval3 F t.1 t.2.1 t.2.2 = 0
structure p9 (d n : ℕ) where
  curves : Fin 3 → PlanePoly
  irreducible : ∀ i, Irreducible (curves i)
  minDegree : ∀ i, 2 ≤ (curves i).totalDegree
  maxDegree : ∀ i, (curves i).totalDegree ≤ d
  eligible : ¬ Associated (curves 0) (curves 1) ∨ 4 ≤ (curves 0).totalDegree
  A : Finset ℝ
  B : Finset ℝ
  C : Finset ℝ
  cardA : A.card ≤ n
  cardB : B.card ≤ n
  cardC : C.card ≤ n
  triples : Finset Triple
  inProduct : triples ⊆ A ×ˢ (B ×ˢ C)
  pairFibres : p16 triples d
  projection : Tripoly
  projection_ne : projection ≠ 0
  degree_projection : projection.totalDegree ≤ p27 d
  onProjection : ∀ t ∈ triples, p30 projection t
  exactProjection : ∀ x y z : ℂ, eval3 projection x y z = 0 ↔
    ∃ a b c : ℂ, eval ![x, a] (curves 0) = 0 ∧ eval ![y, b] (curves 1) = 0 ∧
      eval ![z, c] (curves 2) = 0 ∧ (y - x) * (c - a) - (b - a) * (z - x) = 0
structure p8 (F : Tripoly) where
  radius : ℝ
  positive : 0 < radius
  coord : Fin 3 → ℂ → ℂ
  continuous : ∀ i, ContinuousOn (coord i) (Metric.ball 0 radius)
  injective : ∀ i, Set.InjOn (coord i) (Metric.ball 0 radius)
  equation : ∀ u ∈ Metric.ball (0 : ℂ) radius, ∀ v ∈ Metric.ball (0 : ℂ) radius,
    ∀ w ∈ Metric.ball (0 : ℂ) radius,
    eval3 F (coord 0 u) (coord 1 v) (coord 2 w) = 0 ↔ u + v + w = 0
end
end H3Campaign
namespace H3Campaign.T01
open Finset MvPolynomial UniqueFactorizationMonoid Erdos101.Hypergraph
open scoped Classical BigOperators
noncomputable local instance : StrongNormalizationMonoid Tripoly :=
  UniqueFactorizationMonoid.strongNormalizationMonoid
end H3Campaign.T01
namespace H3Campaign.T02
open MvPolynomial H3ElekesSzabo
open scoped Classical BigOperators
noncomputable section
private def point : (k : ℕ) → (Fin 4 → ℂ) → (Fin k → ℂ) → Fin (4 + k) → ℂ
  | 0, a, _ => a
  | k + 1, a, w => Fin.cons (w 0) (point k a (Fin.tail w))
end
end H3Campaign.T02
namespace H3Campaign.T03
noncomputable section
open MvPolynomial Set Filter Metric H3ElekesSzabo
open scoped Topology NNReal
private abbrev Base := ℂ × ℂ
private abbrev Space := Base × ℂ
private def value (F : Tripoly) (p : Space) : ℂ :=
  eval3 F p.1.1 p.1.2 p.2
private def p2 (F : Tripoly) (i : Fin 3) (p : Space) : ℂ :=
  value (pderiv i F) p
private def linear₂ (a b : ℂ) : Base →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ
@[simp] private theorem p35 (a b : ℂ) (v : Base) :
    linear₂ a b v = a * v.1 + b * v.2 := by
  simp [linear₂, smul_eq_mul]
private def p11 (F : Tripoly) (p : Space) : Space →L[ℂ] ℂ :=
  (linear₂ (p2 F 0 p) (p2 F 1 p)).comp (ContinuousLinearMap.fst ℂ Base ℂ) +
    p2 F 2 p • ContinuousLinearMap.snd ℂ Base ℂ
@[simp] private theorem p34 (F : Tripoly) (p v : Space) :
    p11 F p v =
      p2 F 0 p * v.1.1 + p2 F 1 p * v.1.2 + p2 F 2 p * v.2 := by
  simp [p11, smul_eq_mul]
private def axis (i : Fin 3) : Space →L[ℂ] ℂ :=
  ![(ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ Base ℂ),
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ Base ℂ),
    ContinuousLinearMap.snd ℂ Base ℂ] i
@[simp] private theorem value_X (i : Fin 3) (p : Space) :
    value (X i) p = axis i p := by
  fin_cases i <;> simp [value, eval3, axis]
private def inZ (F : Tripoly) : Polynomial PlanePoly :=
  finSuccEquiv ℂ 2 (rename (finRotate 3) F)
private def specialize (F : Tripoly) (p : Base) : Polynomial ℂ :=
  (inZ F).map (eval ![p.1, p.2])
@[simp] private theorem p37 (F : Tripoly) (p : Base) (z : ℂ) :
    (specialize F p).eval z = value F (p, z) := by
  rw [specialize, inZ, ← eval_eq_eval_mv_eval', eval_rename]
  congr 1
  exact congrArg eval (by
    funext i
    fin_cases i <;> rfl :
    Fin.cons z ![p.1, p.2] ∘ finRotate 3 = ![p.1, p.2, z])
@[simp] private theorem p36 (F : Tripoly) (p : Base) (i : ℕ) :
    (specialize F p).coeff i = eval2 ((inZ F).coeff i) p :=
  Polynomial.coeff_map _ _
private structure RootChart (F : Tripoly) (center : Base) (root : ℂ) where
  g : Base → ℂ
  U : Set Base
  W : Set ℂ
  openU : IsOpen U
  openW : IsOpen W
  center_mem : center ∈ U
  root_mem : root ∈ W
  memW : ∀ p ∈ U, g p ∈ W
  equation : ∀ p ∈ U, ∀ z ∈ W, value F (p, z) = 0 ↔ g p = z
private theorem RootChart.zero {F : Tripoly} {p : Base} {z : ℂ} (c : RootChart F p z)
    {q : Base} (hq : q ∈ c.U) : value F (q, c.g q) = 0 :=
  (c.equation q hq _ (c.memW q hq)).2 rfl
end
end H3Campaign.T03
namespace H3Campaign.T04
open H3ElekesSzabo Filter Set MvPolynomial
open scoped Polynomial.Bivariate Topology ContDiff BigOperators
noncomputable section
private structure p10 {d n : ℕ} (p : p9 d n)
    {F : Tripoly} (c : p8 F) (Q : Tripoly) where
  center : Fin 3 → ℂ
  sum_center : center 0 + center 1 + center 2 = 0
  radius : ℝ
  positive : 0 < radius
  labels : Fin 3 → Finset ℂ
  ordinate : ∀ i, labels i → ℂ → ℂ
  continuous : ∀ i j, ContinuousOn (ordinate i j) (Metric.ball (center i) radius)
  chart : ∀ i, Metric.ball (center i) radius ⊆ Metric.ball 0 c.radius
  cofactor : ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (center i) radius) →
    eval3 Q (c.coord 0 (a 0)) (c.coord 1 (a 1)) (c.coord 2 (a 2)) ≠ 0
  separates : ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (center i) radius) →
    Function.Injective (fun i => c.coord i (a i))
  roots : ∀ i u, u ∈ Metric.ball (center i) radius → ∀ y : ℂ,
    eval ![c.coord i u, y] (p.curves i) = 0 ↔ ∃ j, ordinate i j u = y
private def p10.point {d n : ℕ} {p : p9 d n} {F Q : Tripoly}
  {c : p8 F} (b : p10 p c Q) (i : Fin 3) (j : b.labels i)
  (u : ℂ) : Fin 2 → ℂ := ![c.coord i u, b.ordinate i j u]
end
end H3Campaign.T04
namespace H3Campaign.T05
noncomputable section
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators
end
end H3Campaign.T05
namespace H3Campaign.T06
open Set Filter MvPolynomial
open scoped Topology BigOperators ContDiff
noncomputable section
end
end H3Campaign.T06
namespace H3Campaign.T07
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators Polynomial Polynomial.Bivariate
noncomputable section
private def coords (p : ℂ × ℂ) : Fin 2 → ℂ := ![p.1, p.2]
end
end H3Campaign.T07
namespace H3Campaign.T08
noncomputable section
open Finset MvPolynomial Erdos101Incidence
open scoped Classical BigOperators
abbrev RealPoly := MvPolynomial (Fin 2) ℝ
end
end H3Campaign.T08
namespace RSDZGreen
open scoped Classical Finset
open AffineSubspace Finset MvPolynomial
noncomputable section
abbrev Point := ℝ × ℝ
abbrev RealPoly := MvPolynomial (Fin 2) ℝ
def coords (p : Point) : Fin 2 → ℝ := ![p.1, p.2]
def lift (p : Point) : Fin 2 → ℂ := fun i => (coords p i : ℂ)
def unlift (p : Fin 2 → ℂ) : Point := ((p 0).re, (p 1).re)
@[simp] lemma p38 (p : Point) : unlift (lift p) = p := by
  rcases p with ⟨a, b⟩
  rfl
end
end RSDZGreen
namespace RSDZDescent
open MvPolynomial
open scoped ComplexConjugate
end RSDZDescent
namespace RSDZAbsolute
open MvPolynomial
end RSDZAbsolute
namespace RSDZErdos
open EuclideanGeometry AffineSubspace Finset MvPolynomial
open scoped Classical Finset ComplexConjugate
noncomputable section
abbrev RealPoly := MvPolynomial (Fin 2) ℝ
def xy (p : ℝ²) : Fin 2 → ℝ := fun i => p i
lemma p33 : Function.Injective xy := by
  intro p q h
  ext i
  exact congrFun h i
lemma p18 {F : RealPoly} (hF : Irreducible F) (P : RealPoly)
    (hP : P ≠ 0) (hnd : ¬ F ∣ P) (S : Finset ℝ²)
    (hz : ∀ p ∈ S, eval (xy p) F = 0 ∧ eval (xy p) P = 0) :
    S.card ≤ F.totalDegree * P.totalDegree := by
  induction P using WfDvdMonoid.induction_on_irreducible generalizing S with
  | zero => exact (hP rfl).elim
  | unit P hu =>
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hu.map (eval (xy p))).ne_zero (hz p hp).2
    simp [he]
  | mul P Q hP0 hQ ih =>
    have hnQ : ¬ F ∣ Q := fun h => hnd (dvd_mul_of_dvd_left h P)
    have hnP : ¬ F ∣ P := fun h => hnd (dvd_mul_of_dvd_right h Q)
    let T := S.filter fun p => eval (xy p) Q = 0
    let U := S.filter fun p => eval (xy p) P = 0
    have hcover : S ⊆ T ∪ U := by
      intro p hp
      have h := (hz p hp).2
      rw [map_mul, mul_eq_zero] at h
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hT0 : ∀ p ∈ T, eval (xy p) F = 0 ∧ eval (xy p) Q = 0 := by
      intro p hp
      obtain ⟨hpS, hpQ⟩ := Finset.mem_filter.mp hp
      exact ⟨(hz p hpS).1, hpQ⟩
    have hT := Erdos101.Hypergraph.p19 hF hQ
      (fun h => hnQ h.dvd) (T.image xy) (by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hT0 q hq)
    rw [Finset.card_image_of_injective _ p33] at hT
    have hU := ih hP0 hnP U (by
      intro p hp
      obtain ⟨hpS, hpP⟩ := Finset.mem_filter.mp hp
      exact ⟨(hz p hpS).1, hpP⟩)
    calc
      S.card ≤ T.card + U.card :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      _ ≤ F.totalDegree * Q.totalDegree + F.totalDegree * P.totalDegree := add_le_add hT hU
      _ = F.totalDegree * (Q * P).totalDegree := by
        rw [totalDegree_mul_of_isDomain hQ.ne_zero hP0, mul_add]
end
end RSDZErdos
namespace RSDZErdos
open EuclideanGeometry AffineSubspace Finset MvPolynomial
open scoped Classical Finset ComplexConjugate
noncomputable section
end
end RSDZErdos
namespace RSDZErdos
open EuclideanGeometry AffineSubspace Finset MvPolynomial
open scoped Classical Finset
noncomputable section
end
end RSDZErdos
open RSDZErdos EuclideanGeometry AffineSubspace Finset MvPolynomial
open scoped Classical Finset
theorem solve : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2.H2 := by
  intro F P hF hP hdeg S hS hS'
  exact p18 hF P hP
    (fun h => hdeg.not_ge (totalDegree_le_of_dvd_of_isDomain h hP))
    S (fun p hp => ⟨hS p hp, hS' p hp⟩)
end OMA.P_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2_H2
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2.H2 := OMA.P_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2_H2.solve
