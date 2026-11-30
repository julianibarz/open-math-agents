import OMAStatements.S_mo_282489
/- References:
Owen Barrett, Proof of this ‘lemme connu’, 2017, https://mathoverflow.net/questions/282489/proof-of-this-lemme-connu
Alexander Grothendieck, SGA 1, Exposé I, Corollary 10.12, 1971, https://arxiv.org/abs/math/0206203
-/
import Mathlib

open Polynomial

private theorem separatingOutside {k B L ι : Type} [Field k] [Infinite k]
    [CommRing B] [Field L] [Algebra k B] [Algebra k L] [Finite ι]
    (f : ι → B →ₐ[k] L) (hf : Function.Injective f)
    (S : Submodule k B) (hS : S ≠ ⊤) :
    ∃ b, b ∉ S ∧ Function.Injective (fun i => f i b) := by
  classical
  let P := {p : ι × ι // p.1 ≠ p.2}
  let U : Option P → Submodule k B
    | none => S
    | some p => LinearMap.ker ((f p.val.1).toLinearMap - (f p.val.2).toLinearMap)
  have hU (p : Option P) : U p ≠ ⊤ := by
    cases p with
    | none => exact hS
    | some p =>
      intro htop
      apply p.property
      apply hf
      apply AlgHom.ext
      intro y
      have hy : y ∈ U (some p) := htop.symm ▸ Submodule.mem_top
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hU
  refine ⟨b, hb none, fun i j hij => ?_⟩
  by_contra hne
  exact hb (some ⟨(i, j), hne⟩) (LinearMap.mem_ker.mpr (sub_eq_zero.mpr hij))

private theorem rootsOfSeparating {k B L ι : Type} [Field k] [CommRing B] [Field L]
    [Algebra k B] [Algebra k L] [Fintype ι] [DecidableEq L] (f : ι → B →ₐ[k] L)
    {b : B} (hb : IsIntegral k b) (hs : Function.Injective (fun i => f i b))
    (hd : (minpoly k b).natDegree ≤ Fintype.card ι) :
    ((minpoly k b).map (algebraMap k L)).roots = (Finset.univ.image (fun i => f i b)).val := by
  refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ ((minpoly.monic hb).map _).ne_zero
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  · simpa only [natDegree_map_eq_of_injective (algebraMap k L).injective,
      Finset.card_image_of_injective _ hs, Finset.card_univ] using hd

private theorem squareZeroOfSameMinpoly {k B : Type} [Field k] [CommRing B] [Algebra k B]
    {a y : B} (hy : y ^ 2 = 0) (he : minpoly k (a + y) = minpoly k a)
    (hs : (minpoly k a).Separable) : y = 0 := by
  have hz := minpoly.aeval k (a + y)
  rw [he, aeval_add_of_sq_eq_zero _ _ _ hy, minpoly.aeval, zero_add] at hz
  obtain ⟨u, v, huv⟩ := hs
  have hu := congrArg (fun p : k[X] => aeval a p) huv
  simp only [map_add, map_mul, map_one, minpoly.aeval, mul_zero, zero_add] at hu
  calc
    y = 1 * y := (one_mul _).symm
    _ = (aeval a v * aeval a (minpoly k a).derivative) * y := congrArg (· * y) hu.symm
    _ = 0 := by rw [mul_assoc, hz, mul_zero]

private theorem sepOfSeparating {k B L ι : Type} [Field k] [CommRing B] [Field L]
    [Algebra k B] [Algebra k L] [IsAlgClosed L] [Fintype ι] (f : ι → B →ₐ[k] L)
    {b : B} (hb : IsIntegral k b) (hs : Function.Injective (fun i => f i b))
    (hd : (minpoly k b).natDegree ≤ Fintype.card ι) : (minpoly k b).Separable := by
  classical
  have hm : ((minpoly k b).map (algebraMap k L)).Monic := (minpoly.monic hb).map _
  apply (separable_map (algebraMap k L)).mp
  apply (nodup_roots_iff_of_splits hm.ne_zero (IsAlgClosed.splits _)).mp
  rw [rootsOfSeparating f hb hs hd]
  exact Finset.nodup _

private theorem sepOfImage {k B L ι : Type} [Field k] [Infinite k] [CommRing B] [Field L]
    [Algebra k B] [Algebra k L] [Finite ι] (f : ι → B →ₐ[k] L) (hf : Function.Injective f)
    (hSep : ∀ b, Function.Injective (fun j => f j b) → (minpoly k b).Separable)
    (i : ι) (x : B) : IsSeparable k (f i x) := by
  let S := (separableClosure k L).toSubalgebra.toSubmodule.comap (f i).toLinearMap
  have hmem (b : B) : b ∈ S ↔ IsSeparable k (f i b) := by
    change f i b ∈ separableClosure k L ↔ _
    exact mem_separableClosure_iff
  by_contra hx
  have hS : S ≠ ⊤ := by
    intro ht
    exact hx ((hmem x).mp (ht.symm ▸ Submodule.mem_top))
  obtain ⟨b, hb, hbi⟩ := separatingOutside f hf S hS
  apply hb
  apply (hmem b).mpr
  apply (hSep b hbi).of_dvd
  apply minpoly.dvd k (f i b)
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem reducedOfDegreeBound {k B L ι : Type} [Field k] [Infinite k] [CommRing B]
    [Field L] [Algebra k B] [Algebra k L] [IsAlgClosed L] [Fintype ι]
    (f : ι → B →ₐ[k] L) (hf : Function.Injective f) (hIntegral : ∀ b : B, IsIntegral k b)
    (hDegree : ∀ b : B, (minpoly k b).natDegree ≤ Fintype.card ι) : IsReduced B := by
  classical
  apply (isReduced_iff_pow_one_lt 2 (by decide)).mpr
  intro y hy
  by_contra hne
  have hbot : (⊥ : Submodule k B) ≠ ⊤ := by
    intro ht
    have hym : y ∈ (⊥ : Submodule k B) := ht.symm ▸ Submodule.mem_top
    exact hne (by simpa using hym)
  obtain ⟨b, -, hb⟩ := separatingOutside f hf ⊥ hbot
  have hyz (i : ι) : f i y = 0 := by
    have hz := congrArg (f i) hy
    rw [map_pow, map_zero] at hz
    exact eq_zero_of_pow_eq_zero hz
  have hby (i : ι) : f i (b + y) = f i b := by rw [map_add, hyz, add_zero]
  have hbi : Function.Injective (fun i => f i (b + y)) := by simpa only [hby] using hb
  have hr := rootsOfSeparating f (hIntegral (b + y)) hbi (hDegree (b + y))
  simp only [hby] at hr
  have hSplit (a : B) : ((minpoly k a).map (algebraMap k L)).Splits := IsAlgClosed.splits _
  have hMonic (a : B) : ((minpoly k a).map (algebraMap k L)).Monic :=
    (minpoly.monic (hIntegral a)).map _
  have he : minpoly k (b + y) = minpoly k b := by
    apply Polynomial.map_injective _ (algebraMap k L).injective
    rw [(hSplit (b + y)).eq_prod_roots_of_monic (hMonic (b + y)),
      (hSplit b).eq_prod_roots_of_monic (hMonic b), hr,
      rootsOfSeparating f (hIntegral b) hb (hDegree b)]
  exact hne (squareZeroOfSameMinpoly hy he (sepOfSeparating f (hIntegral b) hb (hDegree b)))

open OMA.S_mo_282489

private theorem prodSeparableFieldsOfEquiv {k B ι : Type} [Field k] [CommRing B]
    [Algebra k B] [Fintype ι] (F : ι → Type) [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
    (hs : ∀ i, Algebra.IsSeparable k (F i)) (E : B ≃ₐ[k] (i : ι) → F i) :
    IsProdSeparableFields k B := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => F (e.symm i), fun i => inferInstance,
    fun i => inferInstance, fun i => hs (e.symm i), ?_⟩
  exact ⟨E.trans (AlgEquiv.piCongrLeft' k F e)⟩

theorem OMA.solution : type_of% @OMA.S_mo_282489.main := by
  classical
  intro k B _ _ _ _ _ hProd
  by_contra! hDeg
  apply hProd
  let : IsArtinianRing B := IsArtinianRing.of_finite k B
  let : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  let L := AlgebraicClosure k
  let F (m : MaximalSpectrum B) := B ⧸ m.asIdeal
  let (m : MaximalSpectrum B) : Field (F m) := Ideal.Quotient.field m.asIdeal
  let (m : MaximalSpectrum B) : Algebra k (F m) := inferInstanceAs (Algebra k (B ⧸ m.asIdeal))
  let q (m : MaximalSpectrum B) : B →ₐ[k] F m := Ideal.Quotient.mkₐ k m.asIdeal
  have hq (m : MaximalSpectrum B) : Function.Surjective (q m) := Ideal.Quotient.mk_surjective
  let (m : MaximalSpectrum B) : Module.Finite k (F m) :=
    Module.Finite.of_surjective (q m).toLinearMap (hq m)
  let (m : MaximalSpectrum B) : Fintype (F m →ₐ[k] L) := by
    let : Finite (F m →ₐ[k] L) := Nat.finite_of_card_ne_zero (by
      rw [← Field.finSepDegree_eq_of_isAlgClosed k (F m) L]
      exact NeZero.ne _)
    exact Fintype.ofFinite _
  let I := Σ m : MaximalSpectrum B, F m →ₐ[k] L
  let : Fintype I := inferInstanceAs (Fintype (Σ m : MaximalSpectrum B, F m →ₐ[k] L))
  let f (i : I) : B →ₐ[k] L := i.2.comp (q i.1)
  have hf : Function.Injective f := by
    have hk (i : I) (y : B) : f i y = 0 ↔ y ∈ i.1.asIdeal := by
      change i.2 (Ideal.Quotient.mk i.1.asIdeal y) = 0 ↔ _
      refine Iff.trans ?_ Ideal.Quotient.eq_zero_iff_mem
      constructor
      · intro hy
        apply i.2.injective
        exact hy.trans (map_zero i.2).symm
      · intro hz
        rw [hz, map_zero]
    rintro ⟨m, e⟩ ⟨n, d⟩ h
    have hmn : m = n := by
      apply MaximalSpectrum.ext
      ext y
      rw [← hk ⟨m, e⟩ y, ← hk ⟨n, d⟩ y, h]
    subst n
    apply congrArg (Sigma.mk m)
    apply AlgHom.ext
    intro z
    obtain ⟨y, rfl⟩ := hq m z
    exact DFunLike.congr_fun h y
  have hCard : Fintype.card I = algebraSepDegree k B := by
    change Fintype.card (Σ m : MaximalSpectrum B, F m →ₐ[k] L) = _
    rw [Fintype.card_sigma, algebraSepDegree, finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro m _
    change Fintype.card (F m →ₐ[k] L) = Field.finSepDegree k (F m)
    rw [Field.finSepDegree_eq_of_isAlgClosed k (F m) L, Nat.card_eq_fintype_card]
  have hIntegral (b : B) : IsIntegral k b := Algebra.IsIntegral.isIntegral b
  have hDegree (b : B) : (minpoly k b).natDegree ≤ Fintype.card I := by
    rw [hCard]
    exact hDeg b
  have hSep (b : B) (hb : Function.Injective fun i => f i b) : (minpoly k b).Separable :=
    sepOfSeparating f (hIntegral b) hb (hDegree b)
  have hResidue (m : MaximalSpectrum B) : Algebra.IsSeparable k (F m) := by
    constructor
    intro y
    obtain ⟨x, rfl⟩ := hq m y
    let g : F m →ₐ[k] L := IsAlgClosed.lift
    apply (isSeparable_map_iff g g.injective).mp
    exact sepOfImage f hf hSep ⟨m, g⟩ x
  let : IsReduced B := reducedOfDegreeBound f hf hIntegral hDegree
  let E : B ≃ₐ[k] (m : MaximalSpectrum B) → F m :=
    (IsArtinianRing.equivPi B).restrictScalars k
  exact prodSeparableFieldsOfEquiv F hResidue E
