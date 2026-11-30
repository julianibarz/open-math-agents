import OMAStatements.S_mo_427165

/- References:
Taras Banakh, Is there a hereditarily disconnected space which is not the union of countably many totally disconnected subspaces?, 2022, https://mathoverflow.net/questions/427165
Taras Banakh and Robert Cauty, On universality of countable and weak products of sigma hereditarily disconnected spaces, 2001, https://doi.org/10.4064/fm167-2-1
Robert Cauty, La classe borelienne ne determine pas le type topologique de Cp(X), 1998, cited as Ca2 at https://doi.org/10.4064/fm167-2-1
Allen Hatcher, Algebraic Topology, 2002, Section 2.2 (Mayer-Vietoris), https://pi.math.cornell.edu/~hatcher/AT/AT.pdf
The PoincareLib contributors, Integral singular homology and open covers, 2026, https://github.com/LehengChen/PoincareConjecture/tree/60de1a94ca7038d04ed123b490a3229f8aa5fa75
Local adaptation source for singular chains: proofs/PoincareConjecture.poincare_conjecture.R1.H2.R1.H1.R1.H2.lean (Apache-2.0).
-/

noncomputable section SingularChains

/- Integral singular chains and the inclusion of a subspace. -/


section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev integralCoefficient : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev integralChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    integralCoefficient

abbrev integralChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  integralChainsFunctor.obj (TopCat.of X)

abbrev integralHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (integralChains X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSubspaceChains (A : Set X) : integralChains A ⟶ integralChains X :=
  integralChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (integralSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (integralChainsFunctor.map i)
  infer_instance

def integralHomeomorphHomologyIso (e : X ≃ₜ Y) (n : Nat) :
    integralHomology X n ≅ integralHomology Y n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
    (integralChainsFunctor.mapIso (TopCat.isoOfHomeo e))

end Poincare.Topology
end

end SingularChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev integralSimplex (n : Nat) := stdSimplex Real (Fin (n + 1))

def integralSimplexFace (n : Nat) (i : Fin (n + 2)) :
    C(integralSimplex n, integralSimplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSingularGenerator {n : Nat} (s : C(integralSimplex n, X)) :
    integralCoefficient.{u} ⟶ (integralChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def integralChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (integralChains X).X n ≃ₗ[Int]
      (C(integralSimplex n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
    integralChainCoordinates X n (integralSingularGenerator s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan integralCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (integralSingularGenerator s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (integralSingularGenerator s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(integralSimplex (n + 1), X)) :
    (CategoryStruct.comp (integralSingularGenerator s ) ( (integralChains X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        integralSingularGenerator (s.comp (integralSimplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex integralCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (integralSimplexFace n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := integralCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (integralSimplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(integralSimplex n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (integralSingularGenerator s ) (
      (integralChainsFunctor.map (TopCat.ofHom f)).f n)) =
        integralSingularGenerator (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (integralChains X).X n) :
    c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      ∀ s ∈ (integralChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(integralSimplex n, A) → C(integralSimplex n, X) := fun s => v.comp s
  let i := (integralSubspaceChains A).f n
  let EA := integralChainCoordinates A n
  let EX := integralChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(integralSimplex n, X) => k z) h
  have hgen (s : C(integralSimplex n, A)) :
      (CategoryStruct.comp (integralSingularGenerator s ) ( i)) = integralSingularGenerator (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = integralSingularGenerator s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (integralSingularGenerator s a) = integralSingularGenerator (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (integralChains A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(integralSimplex n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem integral_chain_finite_representation (n : Nat)
    (c : (integralChains X).X n) :
    c = ∑ s ∈ (integralChainCoordinates X n c).support,
      integralSingularGenerator s (integralChainCoordinates X n c s) := by
  apply (integralChainCoordinates X n).injective
  simp only [map_sum]
  calc
    integralChainCoordinates X n c =
        ∑ s ∈ (integralChainCoordinates X n c).support,
          Finsupp.single s (integralChainCoordinates X n c s) :=
      (Finsupp.sum_single (integralChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (integralChainCoordinates_generator s _).symm

end Poincare.Topology
end

end FzIntegralChainCoordinates

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IntegralSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(integralSimplex n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def integralSmallChains (U : I → Set X) (n : Nat) :
    Submodule Int ((integralChains X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(integralSimplex n, X) //
    IntegralSmallSimplex U s} => integralSingularGenerator s.val (ULift.up 1)))

def integralSmallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : integralSmallChains U i) :
      (integralChains X).d i j c.val ∈ integralSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : integralSmallChains U (j + 1) ≤
          (integralSmallChains U j).comap ((integralChains X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralChains X).d (j + 1) j
          (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U j
        let ev : (integralCoefficient.{u} ⟶ (integralChains X).X j) →+
            (integralChains X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (integralChains X).d (j + 1) j
          (integralSingularGenerator s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (integralSmallChains U j).toAddSubgroup.zsmul_mem
        change integralSingularGenerator (s.val.comp (integralSimplexFace j k))
          (ULift.up 1) ∈ integralSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (integralSimplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨integralSimplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(integralChains X).shape i j hij]
      exact (integralSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    ModuleCat.of Int (integralSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (integralSmallChains U i) := (integralSmallChains U i).module
    letI : Module Int (integralSmallChains U j) := (integralSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U j)
      (((integralChains X).d i j).hom.domRestrict (integralSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (integralChains X).d i j c.val = 0
    rw [(integralChains X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (integralChains X).d j k ((integralChains X).d i j c.val) = 0
    exact congrArg (fun f : (integralChains X).X i ⟶ (integralChains X).X k =>
      f c.val) ((integralChains X).d_comp_d i j k)

def integralSmallChainInclusion (U : I → Set X) :
    integralSmallChainComplex U ⟶ integralChains X where
  f n := by
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (integralSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (integralSmallChainInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology
end

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (integralChains X).X n) :
    integralChainCoordinates Y n ((integralChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (integralChainCoordinates X n c) := by
  let EX := integralChainCoordinates X n
  let EY := integralChainCoordinates Y n
  let q := (integralChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = integralSingularGenerator s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (integralSingularGenerator s a) = integralSingularGenerator (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(integralSimplex n, X)) (hs : IntegralSmallSimplex U s)
    (a : ULift.{u} Int) : integralSingularGenerator s a ∈ integralSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (integralChains X).X n)
    (hc : ∀ s ∈ (integralChainCoordinates X n c).support, IntegralSmallSimplex U s) :
    c ∈ integralSmallChains U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((integralSubspaceChains A).f n).hom ≤ integralSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(integralSimplex n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    integralSingularGenerator s a ∈ LinearMap.range ((integralSubspaceChains A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_inf (A B : Set X) (n : Nat) :
    LinearMap.range ((integralSubspaceChains A).f n).hom ⊓
        LinearMap.range ((integralSubspaceChains B).f n).hom =
      LinearMap.range ((integralSubspaceChains (A ∩ B)).f n).hom := by
  ext c
  simp only [Submodule.mem_inf, integral_subspace_range_iff]
  constructor
  · rintro ⟨hA, hB⟩ s hs x hx
    exact ⟨hA s hs hx, hB s hs hx⟩
  · intro h
    exact ⟨fun s hs x hx => (h s hs hx).1, fun s hs x hx => (h s hs hx).2⟩

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (integralChains B).X n) :
    (integralSubspaceChains B).f n c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(integralSimplex n, B) → C(integralSimplex n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(integralSimplex n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains B).f n c) =
    Finsupp.mapDomain g (integralChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (integralChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (integralChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    integralSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((integralSubspaceChains A).f n).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (integralSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (integralSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact integralSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact integralSubspaceChains_range_le_small _ B false (fun _ h => h) n

end Poincare.Topology
end

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


section
open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev integralOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def integralOrderedBoundary (V : Type u) (k : Nat) :
    integralOrderedChains V (k + 1) →ₗ[Int] integralOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def integralOrderedCone {V : Type u} (k : Nat) (b : V) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def integralOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem integralOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    integralOrderedBoundary V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [integralOrderedBoundary, Finsupp.lmapDomain_apply]

theorem integralOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    integralOrderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [integralOrderedCone, Finsupp.lmapDomain_apply]

theorem integralOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    integralOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [integralOrderedMap, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : integralOrderedChains V 0) :
    integralOrderedBoundary V 0 (integralOrderedCone 0 b c) = c := by
  have h : (integralOrderedBoundary V 0).comp (integralOrderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedBoundary V 0 (integralOrderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V (k + 1) (integralOrderedCone (k + 1) b c) =
      c - integralOrderedCone k b (integralOrderedBoundary V k c) := by
  have h : (integralOrderedBoundary V (k + 1)).comp (integralOrderedCone (k + 1) b) =
      LinearMap.id - (integralOrderedCone k b).comp (integralOrderedBoundary V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedBoundary V (k + 1)
        (integralOrderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - integralOrderedCone k b
        (integralOrderedBoundary V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [integralOrderedCone_single, integralOrderedBoundary_single,
      integralOrderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, integralOrderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : integralOrderedChains V (k + 2)) :
    integralOrderedBoundary V k (integralOrderedBoundary V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 0).comp (integralOrderedBoundary V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change integralOrderedBoundary V 0
          (integralOrderedBoundary V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 1)).comp
          (integralOrderedBoundary V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change integralOrderedBoundary V (k + 1)
          (integralOrderedBoundary V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : integralOrderedChains V (k + 1)) :
    integralOrderedMap k f (integralOrderedBoundary V k c) =
      integralOrderedBoundary W k (integralOrderedMap (k + 1) f c) := by
  have h : (integralOrderedMap k f).comp (integralOrderedBoundary V k) =
      (integralOrderedBoundary W k).comp (integralOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap k f (integralOrderedBoundary V k (Finsupp.single v a)) =
      integralOrderedBoundary W k (integralOrderedMap (k + 1) f (Finsupp.single v a))
    rw [integralOrderedBoundary_single, map_sum, integralOrderedMap_single,
      integralOrderedBoundary_single]
    simp only [map_smul, integralOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedCone k b c) =
      integralOrderedCone k (f b) (integralOrderedMap k f c) := by
  have h : (integralOrderedMap (k + 1) f).comp (integralOrderedCone k b) =
      (integralOrderedCone k (f b)).comp (integralOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap (k + 1) f (integralOrderedCone k b (Finsupp.single v a)) =
      integralOrderedCone k (f b) (integralOrderedMap k f (Finsupp.single v a))
    rw [integralOrderedCone_single, integralOrderedMap_single,
      integralOrderedMap_single, integralOrderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology
end

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


section
open scoped BigOperators

universe u v

namespace Poincare.Topology

def integralOrderedSubdivision {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V k :=
  Nat.rec (motive := fun k => integralOrderedChains V k →ₗ[Int] integralOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone k (b k v)
          (S (integralOrderedBoundary V k (Finsupp.single v 1)))))) k

def integralOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
            T (integralOrderedBoundary V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    integralOrderedSubdivision b 0 = LinearMap.id := rfl

theorem integralOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone k (b k v)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [integralOrderedSubdivision, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : integralOrderedPrism b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedPrism b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
          integralOrderedPrism b k
            (integralOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [integralOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedSubdivision b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedSubdivision b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change integralOrderedCone 0 (b 0 v)
    (integralOrderedBoundary V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [integralOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, integralOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [integralOrderedPrism_single_succ, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem integralOrderedSubdivision_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V k (integralOrderedSubdivision b (k + 1) c) =
      integralOrderedSubdivision b k (integralOrderedBoundary V k c) := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 0).comp (integralOrderedSubdivision b 1) =
          (integralOrderedSubdivision b 0).comp (integralOrderedBoundary V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V 0
          (integralOrderedSubdivision b 1 (Finsupp.single v 1)) =
            integralOrderedSubdivision b 0
              (integralOrderedBoundary V 0 (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 1)).comp
          (integralOrderedSubdivision b (k + 2)) =
          (integralOrderedSubdivision b (k + 1)).comp
            (integralOrderedBoundary V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V (k + 1)
          (integralOrderedSubdivision b (k + 2) (Finsupp.single v 1)) =
            integralOrderedSubdivision b (k + 1)
              (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_succ,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V (k + 1) (integralOrderedPrism b (k + 1) c) +
      integralOrderedPrism b k (integralOrderedBoundary V k c) =
        c - integralOrderedSubdivision b (k + 1) c := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 1).comp (integralOrderedPrism b 1) +
          (integralOrderedPrism b 0).comp (integralOrderedBoundary V 0) =
          LinearMap.id - integralOrderedSubdivision b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V 1
            (integralOrderedPrism b 1 (Finsupp.single v 1)) +
          integralOrderedPrism b 0 (integralOrderedBoundary V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - integralOrderedSubdivision b 1 (Finsupp.single v 1)
        rw [integralOrderedPrism_single_succ, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : integralOrderedBoundary V 0
            (Finsupp.single v 1 - integralOrderedSubdivision b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, integralOrderedSubdivision_boundary, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [integralOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 2)).comp
          (integralOrderedPrism b (k + 2)) +
          (integralOrderedPrism b (k + 1)).comp (integralOrderedBoundary V (k + 1)) =
          LinearMap.id - integralOrderedSubdivision b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V (k + 2)
            (integralOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          integralOrderedPrism b (k + 1)
            (integralOrderedBoundary V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - integralOrderedSubdivision b (k + 2) (Finsupp.single v 1)
        have ht := ih (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : integralOrderedBoundary V (k + 1)
            (Finsupp.single v 1 - integralOrderedSubdivision b (k + 2) (Finsupp.single v 1) -
              integralOrderedPrism b (k + 1)
                (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap k f (integralOrderedSubdivision b k c) =
      integralOrderedSubdivision bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (integralOrderedMap (k + 1) f).comp (integralOrderedSubdivision b (k + 1)) =
          (integralOrderedSubdivision bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 1) f
            (integralOrderedSubdivision b (k + 1) (Finsupp.single v 1)) =
          integralOrderedSubdivision bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedPrism b k c) =
      integralOrderedPrism bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (integralOrderedMap (k + 2) f).comp (integralOrderedPrism b (k + 1)) =
          (integralOrderedPrism bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 2) f
            (integralOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          integralOrderedPrism bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedPrism_single_succ, integralOrderedMap_cone,
          (integralOrderedMap (k + 1) f).map_sub,
          (integralOrderedMap (k + 1) f).map_sub,
          integralOrderedMap_single, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : integralOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (integralOrderedSubdivision b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (integralOrderedBoundary V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [integralOrderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • integralOrderedCone k (b k v)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology
end

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


section
open scoped BigOperators

namespace Poincare.Topology

def integralSimplexVertices (n : Nat) : Fin (n + 1) → integralSimplex n :=
  fun i => stdSimplex.vertex (S := Real) i

def integralSimplexBarycenter (d n : Nat)
    (v : Fin (n + 1) → integralSimplex d) : integralSimplex d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def integralSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) :
    C(integralSimplex n, integralSimplex d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem integralSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → integralSimplex d) :
    (integralSimplexBarycenter d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → integralSimplex d) :
    integralSimplexBarycenter d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (x : integralSimplex n) :
    (integralSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (i : Fin (n + 1)) :
    integralSimplexAffine v (integralSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_vertices (n : Nat) :
    integralSimplexAffine (integralSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → integralSimplex d)
    (w : Fin (k + 1) → integralSimplex n) :
    (integralSimplexAffine v).comp (integralSimplexAffine w) =
      integralSimplexAffine (fun i => integralSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → integralSimplex d)
    (w : Fin (k + 1) → integralSimplex n) :
    integralSimplexAffine v (integralSimplexBarycenter n k w) =
      integralSimplexBarycenter d k (fun i => integralSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → integralSimplex d) (i : Fin (n + 2)) :
    (integralSimplexAffine v).comp (integralSimplexFace n i) =
      integralSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem integralSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : integralSimplex d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (integralSimplexBarycenter d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (integralSimplexBarycenter d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (integralSimplexBarycenter d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (integralSimplexBarycenter d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (integralSimplexBarycenter d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : integralSimplex n) : dist (integralSimplexAffine v x)
      (integralSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : integralSimplex n) :
      (integralSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [integralSimplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem integralSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → integralSimplex d)
    (hw : w ∈ (integralOrderedSubdivision (integralSimplexBarycenter d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [integralOrderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → integralSimplex d =>
          Fin.cons (α := fun _ : Fin (n + 2) => integralSimplex d)
            (integralSimplexBarycenter d (n + 1) v) t)
        (integralOrderedSubdivision (integralSimplexBarycenter d) (n + 1)
          (integralOrderedBoundary (integralSimplex d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [integralOrderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (integralSimplex d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → integralSimplex d)
          (hu : Set.range u ⊆ A) : integralSimplexBarycenter d m u ∈ A := by
        change (integralSimplexBarycenter d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [integralSimplexBarycenter_val, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : Int)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        integralOrderedSubdivision_support (integralSimplexBarycenter d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (integralSimplexBarycenter d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        integralSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem integralSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → integralSimplex d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → integralSimplex d)
    (hw : w ∈ (((integralOrderedSubdivision (integralSimplexBarycenter d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((integralOrderedSubdivision (integralSimplexBarycenter d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • integralOrderedCone n
        (integralSimplexBarycenter d n u)
        (integralOrderedSubdivision (integralSimplexBarycenter d) n
          (integralOrderedBoundary (integralSimplex d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (integralOrderedSubdivision (integralSimplexBarycenter d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology
end

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def integralTupleRealization (d n : Nat) (s : C(integralSimplex d, X)) :
    integralOrderedChains (integralSimplex d) (n + 1) →ₗ[Int]
      (integralChains X).X n :=
  letI : MulAction Int ((integralChains X).X n) :=
    ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (integralChains X).X n) Int
    (fun v : Fin (n + 1) → integralSimplex d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (integralChains X).X n)
        (integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(integralSimplex d, X))
    (v : Fin (n + 1) → integralSimplex d) (a : Int) :
    integralTupleRealization d n s (Finsupp.single v a) =
      a • integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1) := by
  simp only [integralTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((integralChains X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(integralSimplex d, X))
    (c : integralOrderedChains (integralSimplex d) (n + 2)) :
    (integralChains X).d (n + 1) n (integralTupleRealization d (n + 1) s c) =
      integralTupleRealization d n s
        (integralOrderedBoundary (integralSimplex d) (n + 1) c) := by
  have h : ((integralChains X).d (n + 1) n).hom.comp
        (integralTupleRealization d (n + 1) s) =
      (integralTupleRealization d n s).comp
        (integralOrderedBoundary (integralSimplex d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (integralChains X).d (n + 1) n
        (integralTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      integralTupleRealization d n s
        (integralOrderedBoundary (integralSimplex d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
        (integralChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (integralSimplexAffine v)))
    rw [map_sum] at hg
    change (integralChains X).d (n + 1) n
      (integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (integralChains X).X n => ((-1 : Int) ^ i.val) • x)
    change integralSingularGenerator
        (s.comp ((integralSimplexAffine v).comp (integralSimplexFace n i)))
          (ULift.up 1) =
      integralSingularGenerator (s.comp (integralSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → integralSimplex e) (s : C(integralSimplex e, X))
    (c : integralOrderedChains (integralSimplex d) (n + 1)) :
    integralTupleRealization d n (s.comp (integralSimplexAffine v)) c =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) c) := by
  have h : integralTupleRealization d n (s.comp (integralSimplexAffine v)) =
      (integralTupleRealization e n s).comp
        (integralOrderedMap (n + 1) (integralSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change integralTupleRealization d n (s.comp (integralSimplexAffine v))
        (Finsupp.single w a) =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) (Finsupp.single w a))
    rw [integralOrderedMap_single, integralTupleRealization_single,
      integralTupleRealization_single]
    apply congrArg (fun x : (integralChains X).X n => a • x)
    change integralSingularGenerator
        (s.comp ((integralSimplexAffine v).comp (integralSimplexAffine w)))
          (ULift.up 1) =
      integralSingularGenerator
        (s.comp (integralSimplexAffine ((integralSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(integralSimplex d, X)) (hs : IntegralSmallSimplex U s)
    (c : integralOrderedChains (integralSimplex d) (n + 1)) :
    integralTupleRealization d n s c ∈ integralSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → integralSimplex d) (a : Int) :
      integralTupleRealization d n s (Finsupp.single v a) ∈
        integralSmallChains U n := by
    rw [integralTupleRealization_single]
    apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (integralSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨integralSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change integralTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ integralSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology
end

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def integralBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    integralChains X ⟶ integralChains X := by
  classical
  let R (n : Nat) (s : C(integralSimplex n, X)) :=
    integralTupleRealization n n s
      (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let F (n : Nat) : (integralChains X).X n ⟶ (integralChains X).X n :=
    letI : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (integralChains X).X n) Int
        (fun s : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X n) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
      F n (integralSingularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X n) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X n) (R n t)))
      (integralChainCoordinates X n (integralSingularGenerator s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((integralChains X).X n).isModule a.down _
  have hface (n : Nat) (s : C(integralSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) n s
          (integralOrderedSubdivision (integralSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → integralSimplex n) :
        integralSimplexAffine w (integralSimplexBarycenter n k v) =
          integralSimplexBarycenter (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (integralSimplexBarycenter n)
        (integralSimplexBarycenter (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(integralSimplex (n + 1), X)) :
      (integralChains X).d (n + 1) n
          (F (n + 1) (integralSingularGenerator s (ULift.up 1))) =
        F n ((integralChains X).d (n + 1) n
          (integralSingularGenerator s (ULift.up 1))) := by
    let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
        (integralChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (integralChains X).d (n + 1) n
      (integralSingularGenerator s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (integralSingularGenerator (s.comp (integralSimplexFace n i)))) =
        R n (s.comp (integralSimplexFace n i)) := by
      change F n (integralSingularGenerator (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (integralChains X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (integralSingularGenerator s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (integralChains X).d (j + 1) j))))) =
    (CategoryStruct.comp (integralSingularGenerator s ) ( ((CategoryStruct.comp ((integralChains X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (integralChains X).d (j + 1) j (F (j + 1) (integralSingularGenerator s a)) =
    F j ((integralChains X).d (j + 1) j (integralSingularGenerator s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (integralChains X).X j => a.down • c) (hunit j s)

def integralSubdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (integralChains X)) (integralBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(integralSimplex n, X)) :=
    integralTupleRealization n (n + 1) s
      (integralOrderedPrism (integralSimplexBarycenter n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let T (n : Nat) : (integralChains X).X n ⟶ (integralChains X).X (n + 1) :=
    letI : MulAction Int ((integralChains X).X (n + 1)) :=
      ((integralChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (integralChains X).X (n + 1)) Int
        (fun s : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X (n + 1)) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (integralChains X).X i ⟶ (integralChains X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (integralChains X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
      T n (integralSingularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((integralChains X).X (n + 1)) :=
      ((integralChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X (n + 1)) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X (n + 1)) (R n t)))
      (integralChainCoordinates X n (integralSingularGenerator s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((integralChains X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(integralSimplex n, X)) :
      (integralBarycentricSubdivision X).f n (integralSingularGenerator s (ULift.up 1)) =
        integralTupleRealization n n s
          (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1)) := by
    let Q (t : C(integralSimplex n, X)) :=
      integralTupleRealization n n t
        (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1))
    let : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X n) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X n) (Q t)))
      (integralChainCoordinates X n (integralSingularGenerator s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((integralChains X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(integralSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) (n + 1) s
          (integralOrderedPrism (integralSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → integralSimplex n) :
        integralSimplexAffine w (integralSimplexBarycenter n k v) =
          integralSimplexBarycenter (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (integralSimplexBarycenter n)
        (integralSimplexBarycenter (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(integralSimplex n, X)) :
      integralSingularGenerator s (ULift.up 1) =
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
          (integralSingularGenerator s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (integralSingularGenerator s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change integralSingularGenerator s (ULift.up 1) =
          0 + (integralChains X).d 1 0 (T 0 (integralSingularGenerator s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f 0 (integralSingularGenerator s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
            (integralChains X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (integralChains X).d (n + 1) n
          (integralSingularGenerator s (ULift.up 1)) = _ at hd
        have htd : T n ((integralChains X).d (n + 1) n
            (integralSingularGenerator s (ULift.up 1))) =
          integralTupleRealization (n + 1) (n + 1) s
            (integralOrderedPrism (integralSimplexBarycenter (n + 1)) (n + 1)
              (integralOrderedBoundary (integralSimplex (n + 1)) (n + 1)
                (Finsupp.single (integralSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (integralSingularGenerator (s.comp (integralSimplexFace n i)))) =
              R n (s.comp (integralSimplexFace n i)) := by
            change T n
              (integralSingularGenerator (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (integralChains X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (integralTupleRealization (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (integralSimplexBarycenter (n + 1))
            (n + 1) (Finsupp.single (integralSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change integralSingularGenerator s (ULift.up 1) =
          T n ((integralChains X).d (n + 1) n (integralSingularGenerator s (ULift.up 1))) +
            (integralChains X).d (n + 2) (n + 1)
              (T (n + 1) (integralSingularGenerator s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f (n + 1)
              (integralSingularGenerator s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [integralTupleRealization_boundary]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (integralSingularGenerator s ) ( 𝟙 ((integralChains X).X n))) =
      (CategoryStruct.comp (integralSingularGenerator s ) (
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change integralSingularGenerator s a =
      (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
        (integralSingularGenerator s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (integralChains X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    integralChains X ⟶ integralChains X :=
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (integralChains X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  let T := integralSubdivisionPrism X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((integralChains X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

theorem integralSubdivision_small (U : I → Set X) (n : Nat)
    (c : (integralChains X).X n) (hc : c ∈ integralSmallChains U n) :
    (integralBarycentricSubdivision X).f n c ∈ integralSmallChains U n := by
  have hle : integralSmallChains U n ≤
      (integralSmallChains U n).comap ((integralBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (integralBarycentricSubdivision X).f n
      (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U n
    have hS : (integralBarycentricSubdivision X).f n
        (integralSingularGenerator s.val (ULift.up 1)) =
      integralTupleRealization n n s.val
        (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1)) := by
      let Q (t : C(integralSimplex n, X)) :=
        integralTupleRealization n n t
          (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1))
      let : MulAction Int ((integralChains X).X n) :=
        ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (integralChains X).X n) Int
        (fun t : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X n) (Q t)))
        (integralChainCoordinates X n (integralSingularGenerator s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((integralChains X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (integralChains X).X i) (hc : c ∈ integralSmallChains U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ integralSmallChains U j := by
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (integralChains X).X n)
      (hc : c ∈ integralSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ integralSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (integralChains X).X a)
      (hc : c ∈ integralSmallChains U a) :
      (integralSubdivisionPrism X).hom a b c ∈ integralSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : integralSmallChains U a ≤ (integralSmallChains U (a + 1)).comap
          ((integralSubdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralSubdivisionPrism X).hom a (a + 1)
          (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U (a + 1)
        have hgen : (integralSubdivisionPrism X).hom a (a + 1)
            (integralSingularGenerator s.val (ULift.up 1)) =
          integralTupleRealization a (a + 1) s.val
            (integralOrderedPrism (integralSimplexBarycenter a) (a + 1)
              (Finsupp.single (integralSimplexVertices a) 1)) := by
          let Q (t : C(integralSimplex a, X)) :=
            integralTupleRealization a (a + 1) t
              (integralOrderedPrism (integralSimplexBarycenter a) (a + 1)
                (Finsupp.single (integralSimplexVertices a) 1))
          let : MulAction Int ((integralChains X).X (a + 1)) :=
            ((integralChains X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [integralSubdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (integralChains X).X (a + 1)) Int
            (fun t : C(integralSimplex a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (integralChains X).X (a + 1)) (Q t)))
            (integralChainCoordinates X a (integralSingularGenerator s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((integralChains X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(integralSubdivisionPrism X).zero a b hab]
      exact (integralSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (integralSubdivisionPrism X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (integralChains X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ integralSmallChains U n := by
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hS (m : Nat) (s : C(integralSimplex m, X)) :
      (integralBarycentricSubdivision X).f m (integralSingularGenerator s (ULift.up 1)) =
        integralTupleRealization m m s
          (integralOrderedSubdivision (integralSimplexBarycenter m) (m + 1)
            (Finsupp.single (integralSimplexVertices m) 1)) := by
    let Q (t : C(integralSimplex m, X)) :=
      integralTupleRealization m m t
        (integralOrderedSubdivision (integralSimplexBarycenter m) (m + 1)
          (Finsupp.single (integralSimplexVertices m) 1))
    let : MulAction Int ((integralChains X).X m) :=
      ((integralChains X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X m) Int
      (fun t : C(integralSimplex m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X m) (Q t)))
      (integralChainCoordinates X m (integralSingularGenerator s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((integralChains X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(integralSimplex d, X))
      (b : integralOrderedChains (integralSimplex d) (m + 1)) :
      (integralBarycentricSubdivision X).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1) b) := by
    have he : ((integralBarycentricSubdivision X).f m).hom.comp
          (integralTupleRealization d m s) =
        (integralTupleRealization d m s).comp
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (integralBarycentricSubdivision X).f m
          (integralTupleRealization d m s (Finsupp.single w 1)) =
        integralTupleRealization d m s
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → integralSimplex m) :
          integralSimplexAffine w (integralSimplexBarycenter m k v) =
            integralSimplexBarycenter d k (integralSimplexAffine w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : integralSimplexAffine w ∘ integralSimplexVertices m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (integralSimplexBarycenter m)
          (integralSimplexBarycenter d) (integralSimplexAffine w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(integralSimplex d, X))
      (b : integralOrderedChains (integralSimplex d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          ((integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (integralBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (integralChains X).X m)
      (hb : b ∈ integralSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ integralSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(integralSimplex n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (integralSingularGenerator s (ULift.up 1)) ∈ integralSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (integralSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : IntegralSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (integralSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change integralSingularGenerator s (ULift.up 1) ∈ integralSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (integralSimplex (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (integralOrderedSubdivision (integralSimplexBarycenter (m + 1))
          (m + 2) ^ r) (Finsupp.single (integralSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (integralSimplexVertices (m + 1) i)
              (integralSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (integralSimplexVertices (m + 1) i).property
            (integralSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → integralSimplex (m + 1)) (hw : w ∈ b.support) :
            IntegralSmallSimplex U (s.comp (integralSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (integralSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (integralSimplexAffine w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (integralSimplexVertices (m + 1) 0)
          rw [integralSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : integralTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (integralSimplexVertices (m + 1)) 1) =
              integralSingularGenerator s (ULift.up 1) := by
          rw [integralTupleRealization_single, one_smul,
            integralSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change integralTupleRealization (m + 1) (m + 1) s b ∈ integralSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change integralTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ integralSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [integralTupleRealization_single]
        apply (integralSmallChains U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (integralChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ integralSmallChains U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := integralChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (integralSingularGenerator s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology
end

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

private theorem integralHomologyπ_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem integralSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (integralChains X).X n)
    (hc : (integralChains X).d n (n - 1) c = 0)
    (hsmall : c ∈ integralSmallChains U n)
    (b : (integralChains X).X (n + 1))
    (hb : (integralChains X).d (n + 1) n b = c) :
    ∃ b' : (integralChains X).X (n + 1),
      b' ∈ integralSmallChains U (n + 1) ∧
      (integralChains X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := integralChains X
  let S := integralSubdivisionIterate X k
  let H := integralIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (integralSmallChains U (n + 1)).add_mem hk
      (integralIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small integral chains induces an isomorphism in every degree. -/
theorem integralSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSmallChainInclusion U) n) := by
  let K := integralChains X
  let L := integralSmallChainComplex U
  let f := integralSmallChainInclusion U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := integralSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (integralHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := integralSubdivisionIterate X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (integralIteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same integral homology. -/
theorem integralSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (integralSmallChainInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

end Poincare.Topology
end

end FzIntegralSmallHomology

noncomputable section ChainInclusions

/- Inclusion maps for nested subspaces and degreewise biproducts. -/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

def integralNestedInclusion {A B : Set X} (h : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a => ⟨a.val, h a.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def integralNestedChains {A B : Set X} (h : A ⊆ B) :
    integralChains A ⟶ integralChains B :=
  integralChainsFunctor.map (integralNestedInclusion h)

@[simp]
theorem integralNestedChains_subspaceChains {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (integralNestedChains h ) ( integralSubspaceChains B)) = integralSubspaceChains A := by
  rw [integralNestedChains, integralSubspaceChains, ← integralChainsFunctor.map_comp]
  rfl

theorem integralBiprod_component_ext {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    {n : Nat} {x y : (C ⊞ D).X n}
    (h₁ : (biprod.fst : C ⊞ D ⟶ C).f n x =
      (biprod.fst : C ⊞ D ⟶ C).f n y)
    (h₂ : (biprod.snd : C ⊞ D ⟶ D).f n x =
      (biprod.snd : C ⊞ D ⟶ D).f n y) :
    x = y := by
  have ht (z : (C ⊞ D).X n) := congrArg (fun f => f z) (biprod_total_f C D n)
  exact (ht x).symm.trans ((congrArg₂ (· + ·)
    (congrArg ((biprod.inl : C ⟶ C ⊞ D).f n) h₁)
    (congrArg ((biprod.inr : D ⟶ C ⊞ D).f n) h₂)).trans (ht y))

end Poincare.Topology
end

end ChainInclusions

noncomputable section FzIntegralOpenMayerVietoris

/-!
# Integral chains of an open cover

The signed intersection map and the sum map form a short exact sequence
with the actual small-chain complex. Openness is needed only when comparing
that complex with all singular chains.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

def integralCoverMemberChains {I : Type v} (U : I → Set X)
    (A : Set X) (i : I) (hi : A ⊆ U i) :
    integralChains A ⟶ integralSmallChainComplex U where
  f n := by
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U n)
      ((integralSubspaceChains A).f n).hom (fun c =>
        integralSubspaceChains_range_le_small U A i hi n ⟨c, rfl⟩))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f => f c) ((integralSubspaceChains A).comm i j)

@[simp]
theorem integralCoverMemberChains_inclusion {I : Type v} (U : I → Set X)
    (A : Set X) (i : I) (hi : A ⊆ U i) :
    CategoryStruct.comp (integralCoverMemberChains U A i hi) (integralSmallChainInclusion U) =
      integralSubspaceChains A := by
  ext n c
  rfl

abbrev integralBinaryCover (A B : Set X) : Bool → Set X :=
  fun b => if b then A else B

def integralOpenDifference (A B : Set X) :
    integralChains ↥(A ∩ B) ⟶ integralChains A ⊞ integralChains B :=
  biprod.lift
    (integralNestedChains (Set.inter_subset_left : A ∩ B ⊆ A))
    (-integralNestedChains (Set.inter_subset_right : A ∩ B ⊆ B))

def integralOpenSum (A B : Set X) :
    integralChains A ⊞ integralChains B ⟶
      integralSmallChainComplex (integralBinaryCover A B) :=
  biprod.desc
    (integralCoverMemberChains (integralBinaryCover A B) A true (fun _ h => h))
    (integralCoverMemberChains (integralBinaryCover A B) B false (fun _ h => h))

@[simp]
theorem integralOpenSum_inclusion (A B : Set X) :
    (CategoryStruct.comp (integralOpenSum A B ) ( integralSmallChainInclusion (integralBinaryCover A B))) =
      biprod.desc (integralSubspaceChains A) (integralSubspaceChains B) := by
  apply biprod.hom_ext' <;> simp [integralOpenSum] <;> exact integralCoverMemberChains_inclusion _ _ _ _

@[simp]
theorem integralOpenDifference_sum (A B : Set X) :
    (CategoryStruct.comp (integralOpenDifference A B ) ( integralOpenSum A B)) = 0 := by
  let := integralSmallChainInclusion_mono (integralBinaryCover A B)
  apply (cancel_mono (integralSmallChainInclusion (integralBinaryCover A B))).mp
  rw [Category.assoc, integralOpenSum_inclusion, zero_comp]
  simp [integralOpenDifference, biprod.lift_desc, Preadditive.neg_comp]

def integralOpenChainSequence (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (integralOpenDifference A B) (integralOpenSum A B)
    (integralOpenDifference_sum A B)

theorem integralNestedChains_injective {A B : Set X} (h : A ⊆ B) (n : Nat) :
    Function.Injective ((integralNestedChains h).f n) := by
  let := integralSubspaceChains_mono A
  intro a b hab
  apply (ModuleCat.mono_iff_injective ((integralSubspaceChains A).f n)).mp inferInstance
  have hcomp := congrArg (fun f => f.f n) (integralNestedChains_subspaceChains h)
  exact (congrArg (fun f => f a) hcomp).symm.trans
    ((congrArg ((integralSubspaceChains B).f n) hab).trans
      (congrArg (fun f => f b) hcomp))

theorem integralOpenDifference_injective (A B : Set X) (n : Nat) :
    Function.Injective ((integralOpenDifference A B).f n) := by
  intro a b hab
  apply integralNestedChains_injective (Set.inter_subset_left : A ∩ B ⊆ A) n
  have h := congrArg ((biprod.fst : integralChains A ⊞ integralChains B ⟶ _).f n) hab
  have hf := congrArg (fun f => f.f n)
    (show (CategoryStruct.comp (integralOpenDifference A B ) ( biprod.fst)) =
      integralNestedChains (Set.inter_subset_left : A ∩ B ⊆ A) by
      simp [integralOpenDifference])
  exact (congrArg (fun f => f a) hf).symm.trans
    (h.trans (congrArg (fun f => f b) hf))

theorem integralOpenSum_inclusion_apply (A B : Set X) (n : Nat)
    (y : (integralChains A ⊞ integralChains B).X n) :
    (integralSmallChainInclusion (integralBinaryCover A B)).f n
      ((integralOpenSum A B).f n y) =
    (integralSubspaceChains A).f n
      ((biprod.fst : integralChains A ⊞ integralChains B ⟶ integralChains A).f n y) +
    (integralSubspaceChains B).f n
      ((biprod.snd : integralChains A ⊞ integralChains B ⟶ integralChains B).f n y) := by
  have h : (CategoryStruct.comp (integralOpenSum A B ) (
      integralSmallChainInclusion (integralBinaryCover A B))) =
      (CategoryStruct.comp (biprod.fst ) ( integralSubspaceChains A)) + (CategoryStruct.comp (biprod.snd ) ( integralSubspaceChains B)) := by
    rw [integralOpenSum_inclusion]
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add]
  exact congrArg (fun f => f.f n y) h

theorem integralOpenChainSequence_shortExact (A B : Set X) :
    (integralOpenChainSequence A B).ShortExact := by
  let := integralSubspaceChains_mono A
  let := integralSubspaceChains_mono B
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    let a := (biprod.fst : integralChains A ⊞ integralChains B ⟶ integralChains A).f n y
    let b := (biprod.snd : integralChains A ⊞ integralChains B ⟶ integralChains B).f n y
    have hz : (integralSubspaceChains A).f n a + (integralSubspaceChains B).f n b = 0 := by
      have h := integralOpenSum_inclusion_apply A B n y
      change (integralOpenSum A B).f n y = 0 at hy
      rw [hy, map_zero] at h
      exact h.symm
    have ha : (integralSubspaceChains A).f n a ∈
        LinearMap.range ((integralSubspaceChains A).f n).hom ⊓
          LinearMap.range ((integralSubspaceChains B).f n).hom := by
      refine ⟨⟨a, rfl⟩, ⟨-b, ?_⟩⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    rw [integralSubspaceChains_range_inf] at ha
    obtain ⟨c, hc⟩ := ha
    refine ⟨c, ?_⟩
    apply integralBiprod_component_ext
    · have hf := congrArg (fun f => f.f n c)
        (show (CategoryStruct.comp (integralOpenDifference A B ) ( biprod.fst)) =
          integralNestedChains (Set.inter_subset_left : A ∩ B ⊆ A) by
          simp [integralOpenDifference])
      change (biprod.fst : integralChains A ⊞ integralChains B ⟶ integralChains A).f n
        ((integralOpenDifference A B).f n c) = a
      refine hf.trans ?_
      apply (ModuleCat.mono_iff_injective ((integralSubspaceChains A).f n)).mp inferInstance
      exact (congrArg (fun f => f.f n c)
        (integralNestedChains_subspaceChains (Set.inter_subset_left : A ∩ B ⊆ A))).trans hc
    · have hf := congrArg (fun f => f.f n c)
        (show (CategoryStruct.comp (integralOpenDifference A B ) ( biprod.snd)) =
          -integralNestedChains (Set.inter_subset_right : A ∩ B ⊆ B) by
          simp [integralOpenDifference])
      change (biprod.snd : integralChains A ⊞ integralChains B ⟶ integralChains B).f n
        ((integralOpenDifference A B).f n c) = b
      refine hf.trans ?_
      apply (ModuleCat.mono_iff_injective ((integralSubspaceChains B).f n)).mp inferInstance
      change (integralSubspaceChains B).f n
        (-((integralNestedChains (Set.inter_subset_right : A ∩ B ⊆ B)).f n c)) = _
      rw [map_neg]
      have hc' := congrArg (fun f => f.f n c)
        (integralNestedChains_subspaceChains (Set.inter_subset_right : A ∩ B ⊆ B))
      change (integralSubspaceChains B).f n
        ((integralNestedChains (Set.inter_subset_right : A ∩ B ⊆ B)).f n c) =
          (integralSubspaceChains (A ∩ B)).f n c at hc'
      rw [hc', hc]
      exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hz)
  · exact (ModuleCat.mono_iff_injective _).mpr (integralOpenDifference_injective A B n)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    let c : (integralChains X).X n := z.val
    have hz : c ∈ integralSmallChains (integralBinaryCover A B) n := z.property
    rw [integralSmallChains_two_eq_sup] at hz
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hz
    refine ⟨(biprod.inl : integralChains A ⟶ integralChains A ⊞ integralChains B).f n a +
      (biprod.inr : integralChains B ⟶ integralChains A ⊞ integralChains B).f n b, ?_⟩
    apply Subtype.ext
    change (integralSmallChainInclusion (integralBinaryCover A B)).f n
      ((integralOpenSum A B).f n _) = z.val
    rw [map_add, map_add]
    have hA := congrArg (fun f => f.f n a)
      (show (CategoryStruct.comp (biprod.inl ) ( (CategoryStruct.comp (integralOpenSum A B ) (
        integralSmallChainInclusion (integralBinaryCover A B))))) = integralSubspaceChains A by
        simp)
    have hB := congrArg (fun f => f.f n b)
      (show (CategoryStruct.comp (biprod.inr ) ( (CategoryStruct.comp (integralOpenSum A B ) (
        integralSmallChainInclusion (integralBinaryCover A B))))) = integralSubspaceChains B by
        simp)
    exact (congrArg₂ (· + ·) hA hB).trans hab

theorem integralOpenComparison_quasiIso (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    QuasiIso (integralSmallChainInclusion (integralBinaryCover A B)) := by
  apply integralSmallChainInclusion_quasiIso
  · intro b
    cases b <;> assumption
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ A ∪ B := hcover ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩

def integralOpenHomologyIso (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    (integralSmallChainComplex (integralBinaryCover A B)).homology n ≅
      integralHomology X n := by
  let := integralOpenComparison_quasiIso A B hA hB hcover
  exact asIso (homologyMap (integralSmallChainInclusion (integralBinaryCover A B)) n)


end Poincare.Topology
end

end FzIntegralOpenMayerVietoris

noncomputable section FzIntegralOpenUnionMayerVietoris

/-! # Mayer--Vietoris for an arbitrary open union

The ordinary open-cover sequence is run on the union subtype.  Its signed
difference and sum are therefore literal nested inclusion maps, while the
small-chain comparison identifies the target with ordinary homology of the
union.
-/


section
open CategoryTheory Limits HomologicalComplex Set

universe u

namespace Poincare.Topology

variable {X : Type u}

abbrev integralOpenUnion (U V : Set X) := U ∪ V

abbrev integralOpenUnionLeft (U V : Set X) : Set (integralOpenUnion U V) :=
  (Subtype.val : integralOpenUnion U V → X) ⁻¹' U

abbrev integralOpenUnionRight (U V : Set X) : Set (integralOpenUnion U V) :=
  (Subtype.val : integralOpenUnion U V → X) ⁻¹' V

theorem integralOpenUnion_cover (U V : Set X) :
    integralOpenUnionLeft U V ∪ integralOpenUnionRight U V = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  rcases x.property with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx

variable [TopologicalSpace X]

theorem integralOpenUnionLeft_open (U V : Set X) (hU : IsOpen U) :
    IsOpen (integralOpenUnionLeft U V) :=
  hU.preimage continuous_subtype_val

theorem integralOpenUnionRight_open (U V : Set X) (hV : IsOpen V) :
    IsOpen (integralOpenUnionRight U V) :=
  hV.preimage continuous_subtype_val

abbrev integralOpenUnionIntersection (U V : Set X) : Set (integralOpenUnion U V) :=
  integralOpenUnionLeft U V ∩ integralOpenUnionRight U V

def integralOpenUnionChainSequence (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  integralOpenChainSequence (integralOpenUnionLeft U V) (integralOpenUnionRight U V)

theorem integralOpenUnionChainSequence_shortExact
    (U V : Set X) :
    (integralOpenUnionChainSequence U V).ShortExact :=
  integralOpenChainSequence_shortExact
    (integralOpenUnionLeft U V) (integralOpenUnionRight U V)

def integralOpenUnionHomologyIso
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (integralSmallChainComplex (integralBinaryCover
      (integralOpenUnionLeft U V) (integralOpenUnionRight U V))).homology n ≅
      integralHomology (integralOpenUnion U V) n :=
  integralOpenHomologyIso (integralOpenUnionLeft U V) (integralOpenUnionRight U V)
    (integralOpenUnionLeft_open U V hU) (integralOpenUnionRight_open U V hV)
    (integralOpenUnion_cover U V) n

def integralOpenUnionLeftHomeomorph (U V : Set X) :
    integralOpenUnionLeft U V ≃ₜ U :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def integralOpenUnionRightHomeomorph (U V : Set X) :
    integralOpenUnionRight U V ≃ₜ V :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def integralOpenUnionIntersectionHomeomorph (U V : Set X) :
    integralOpenUnionIntersection U V ≃ₜ ↥(U ∩ V) :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2.1⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def integralOpenUnionHomologyDifference (U V : Set X) (n : Nat) :
    integralHomology ↥(U ∩ V) n ⟶ integralHomology U n ⊞ integralHomology V n :=
  biprod.lift
    (homologyMap (integralNestedChains (Set.inter_subset_left : U ∩ V ⊆ U)) n)
    (-homologyMap (integralNestedChains (Set.inter_subset_right : U ∩ V ⊆ V)) n)

def integralOpenUnionHomologyPairIso (U V : Set X) (n : Nat) :
    (integralChains (integralOpenUnionLeft U V) ⊞
      integralChains (integralOpenUnionRight U V)).homology n ≅
        integralHomology U n ⊞ integralHomology V n where
  hom := biprod.lift
    ((CategoryStruct.comp (homologyMap biprod.fst n ) (
      (integralHomeomorphHomologyIso (integralOpenUnionLeftHomeomorph U V) n).hom)))
    ((CategoryStruct.comp (homologyMap biprod.snd n ) (
      (integralHomeomorphHomologyIso (integralOpenUnionRightHomeomorph U V) n).hom)))
  inv := biprod.desc
    ((CategoryStruct.comp ((integralHomeomorphHomologyIso (integralOpenUnionLeftHomeomorph U V) n).inv ) (
      homologyMap biprod.inl n)))
    ((CategoryStruct.comp ((integralHomeomorphHomologyIso (integralOpenUnionRightHomeomorph U V) n).inv ) (
      homologyMap biprod.inr n)))
  hom_inv_id := by
    rw [biprod.lift_desc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, biprod.total,
      homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, ← homologyMap_comp_assoc]

theorem integralOpenUnionHomologyLeft_intersection (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (integralNestedChains
      (Set.inter_subset_left : integralOpenUnionIntersection U V ⊆
        integralOpenUnionLeft U V)) n ) (
      (integralHomeomorphHomologyIso (integralOpenUnionLeftHomeomorph U V) n).hom)) =
    (CategoryStruct.comp ((integralHomeomorphHomologyIso (integralOpenUnionIntersectionHomeomorph U V) n).hom ) (
      homologyMap (integralNestedChains (Set.inter_subset_left : U ∩ V ⊆ U)) n)) := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n))
  rw [← homologyMap_comp, ← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _)) =
    (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _))
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem integralOpenUnionHomologyRight_intersection (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (integralNestedChains
      (Set.inter_subset_right : integralOpenUnionIntersection U V ⊆
        integralOpenUnionRight U V)) n ) (
      (integralHomeomorphHomologyIso (integralOpenUnionRightHomeomorph U V) n).hom)) =
    (CategoryStruct.comp ((integralHomeomorphHomologyIso (integralOpenUnionIntersectionHomeomorph U V) n).hom ) (
      homologyMap (integralNestedChains (Set.inter_subset_right : U ∩ V ⊆ V)) n)) := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n))
  rw [← homologyMap_comp, ← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _)) =
    (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _))
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem integralOpenUnionHomologyDifference_transport (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (integralOpenDifference
      (integralOpenUnionLeft U V) (integralOpenUnionRight U V)) n ) (
      (integralOpenUnionHomologyPairIso U V n).hom)) =
    (CategoryStruct.comp ((integralHomeomorphHomologyIso (integralOpenUnionIntersectionHomeomorph U V) n).hom ) (
      integralOpenUnionHomologyDifference U V n)) := by
  apply biprod.hom_ext
  · simpa [integralOpenUnionHomologyPairIso, integralOpenUnionHomologyDifference,
      Category.assoc, ← homologyMap_comp_assoc, integralOpenDifference] using
      integralOpenUnionHomologyLeft_intersection U V n
  · simpa [integralOpenUnionHomologyPairIso, integralOpenUnionHomologyDifference,
      Category.assoc, ← homologyMap_comp_assoc, integralOpenDifference,
      homologyMap_neg, Preadditive.neg_comp, Preadditive.comp_neg] using
      congrArg Neg.neg (integralOpenUnionHomologyRight_intersection U V n)


end Poincare.Topology
end

end FzIntegralOpenUnionMayerVietoris


open Set Topology

namespace BanakhCover

variable {X : Type} [TopologicalSpace X]

def Small (s : Set X) : Prop :=
  ∃ T : Set (Set X), T.Countable ∧ s ⊆ ⋃₀ T ∧ ∀ t ∈ T, IsTotallyDisconnected t

theorem Small.mono {s t : Set X} (ht : Small t) (hst : s ⊆ t) : Small s := by
  obtain ⟨T, hc, hcov, hd⟩ := ht
  exact ⟨T, hc, hst.trans hcov, hd⟩

theorem Small.of_disconnected {s : Set X} (hs : IsTotallyDisconnected s) : Small s := by
  refine ⟨{s}, countable_singleton _, by simp, ?_⟩
  simpa using hs

theorem Small.of_subsingleton {s : Set X} (hs : s.Subsingleton) : Small s :=
  Small.of_disconnected fun _ hst _ _ hx _ hy => hs (hst hx) (hst hy)

theorem Small.iUnion {ι : Type} [Countable ι] {s : ι → Set X}
    (h : ∀ i, Small (s i)) : Small (⋃ i, s i) := by
  classical
  choose T hc hcov hd using h
  refine ⟨⋃ i, T i, countable_iUnion hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (hcov i hi)
    exact mem_sUnion.mpr ⟨t, mem_iUnion.mpr ⟨i, ht⟩, hxt⟩
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact hd i t hi

theorem Small.union {s t : Set X} (hs : Small s) (ht : Small t) : Small (s ∪ t) := by
  have h : ∀ b : Bool, Small (cond b s t) := by
    intro b
    cases b
    · exact ht
    · exact hs
  apply (Small.iUnion h).mono
  intro x hx
  rcases hx with hx | hx
  · exact mem_iUnion.mpr ⟨true, hx⟩
  · exact mem_iUnion.mpr ⟨false, hx⟩

theorem Small.of_fibers {Y : Type} [TopologicalSpace Y] [TotallyDisconnectedSpace Y]
    {s : Set X} {f : X → Y} (hf : ContinuousOn f s)
    (hs : ∀ y : Y, Small (s ∩ f ⁻¹' {y})) : Small s := by
  classical
  have enum (y : Y) : ∃ T : ℕ → Set X,
      s ∩ f ⁻¹' {y} ⊆ ⋃ j, T j ∧ ∀ j, IsTotallyDisconnected (T j) := by
    obtain ⟨T, hT, hcov, hd⟩ := hs y
    by_cases hne : T.Nonempty
    · obtain ⟨t, ht⟩ := hT.exists_eq_range hne
      refine ⟨t, ?_, fun j => hd _ (ht.symm ▸ mem_range_self j)⟩
      simpa only [ht, sUnion_range] using hcov
    · refine ⟨fun _ => ∅, ?_, ?_⟩
      · simpa [Set.not_nonempty_iff_eq_empty.mp hne] using hcov
      · exact fun _ z hz _ => Set.subsingleton_empty.anti hz
  choose T hcov hd using enum
  have cover : s ⊆ ⋃ j, ⋃ y, (s ∩ f ⁻¹' {y}) ∩ T y j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov (f x) ⟨hx, rfl⟩)
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨f x, ⟨⟨hx, rfl⟩, hj⟩⟩⟩
  apply (Small.iUnion fun j => Small.of_disconnected ?_).mono cover
  intro r hr hconn x hx z hz
  have hrs : r ⊆ s := by
    intro p hp
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hr hp)
    exact hy.1.1
  have hfib (p : X) (hp : p ∈ r) : f p = f x :=
    (hconn.image f (hf.mono hrs)).subsingleton (mem_image_of_mem f hp) (mem_image_of_mem f hx)
  apply hd (f x) j r _ hconn hx hz
  intro p hp
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hr hp)
  have heq : f p = y := hy.1.2
  simpa [← heq, hfib p hp] using hy.2

structure LargeCompact (X : Type) [TopologicalSpace X] where
  carrier : Set X
  closed : IsClosed carrier
  compact : IsCompact carrier
  large : ¬ Small carrier

theorem LargeCompact.nonempty (K : LargeCompact X) : K.carrier.Nonempty := by
  by_contra h
  exact K.large (Small.of_subsingleton (Set.not_nonempty_iff_eq_empty.mp h ▸ Set.subsingleton_empty))

variable [TopologicalSpace.MetrizableSpace X]

theorem closed_refinement {x : X} {u : Set X} (hu : IsOpen u) (hx : x ∈ u) :
    ∃ v, IsOpen v ∧ x ∈ v ∧ closure v ⊆ u := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu x hx
  refine ⟨Metric.ball x (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
  exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans <|
    (Metric.closedBall_subset_ball (by linarith)).trans hball

variable [SecondCountableTopology X]

theorem LargeCompact.split (K : LargeCompact X) :
    ∃ L M : LargeCompact X, L.carrier ⊆ K.carrier ∧ M.carrier ⊆ K.carrier ∧
      Disjoint L.carrier M.carrier := by
  classical
  let support : Set X := {x | ∀ u, IsOpen u → x ∈ u → ¬ Small (K.carrier ∩ u)}
  obtain ⟨b, hbc, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  let good := {u : ↥b // Small (K.carrier ∩ u.val)}
  have : Countable ↥b := hbc.to_subtype
  have hsmall : Small (K.carrier \ support) := by
    refine (Small.iUnion (fun u : good => u.property)).mono ?_
    intro x hx
    have hx' : ¬ ∀ u, IsOpen u → x ∈ u → ¬ Small (K.carrier ∩ u) := hx.2
    push Not at hx'
    obtain ⟨u, huo, hxu, hu⟩ := hx'
    obtain ⟨v, hv, hxv, hvu⟩ := hb.exists_subset_of_mem_open hxu huo
    exact mem_iUnion.mpr ⟨⟨⟨v, hv⟩, hu.mono (inter_subset_inter_right _ hvu)⟩, hx.1, hxv⟩
  have hsupport : ¬ support.Subsingleton := by
    intro h
    exact K.large ((hsmall.union (Small.of_subsingleton h)).mono (by
      intro x hx
      by_cases hxs : x ∈ support
      · exact Or.inr hxs
      · exact Or.inl ⟨hx, hxs⟩))
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hsupport
  obtain ⟨u, v, huo, hvo, hxu, hyv, huv⟩ := t2_separation hxy
  obtain ⟨u', hu'o, hxu', hu'⟩ := closed_refinement huo hxu
  obtain ⟨v', hv'o, hyv', hv'⟩ := closed_refinement hvo hyv
  let L : LargeCompact X :=
    ⟨K.carrier ∩ closure u', K.closed.inter isClosed_closure,
      K.compact.inter_right isClosed_closure,
      fun h => hx u' hu'o hxu' (h.mono (inter_subset_inter_right _ subset_closure))⟩
  let M : LargeCompact X :=
    ⟨K.carrier ∩ closure v', K.closed.inter isClosed_closure,
      K.compact.inter_right isClosed_closure,
      fun h => hy v' hv'o hyv' (h.mono (inter_subset_inter_right _ subset_closure))⟩
  exact ⟨L, M, inter_subset_left, inter_subset_left,
    huv.mono (inter_subset_right.trans hu') (inter_subset_right.trans hv')⟩

end BanakhCover

open Set Topology
open OMA.S_mo_427165

namespace BanakhCover

variable {X : Type} [TopologicalSpace X]

structure Cuts (X : Type) [TopologicalSpace X] where
  side : ℕ → Bool → Set X
  isOpen_side : ∀ k b, IsOpen (side k b)
  disjoint_sides : ∀ k, Disjoint (side k true) (side k false)

def Cuts.domain (C : Cuts X) : Set X :=
  ⋂ k, C.side k true ∪ C.side k false

noncomputable def Cuts.code (C : Cuts X) (x : X) (k : ℕ) : Bool := by
  classical
  exact if x ∈ C.side k true then true else false

theorem Cuts.mem_domain {C : Cuts X} {x : X} (hx : x ∈ C.domain) (k : ℕ) :
    x ∈ C.side k (C.code x k) := by
  classical
  rcases mem_iInter.mp hx k with h | h
  · simp [Cuts.code, h]
  · have hn : x ∉ C.side k true := fun ht => disjoint_left.mp (C.disjoint_sides k) ht h
    simpa [Cuts.code, hn] using h

theorem Cuts.continuousOn_code (C : Cuts X) : ContinuousOn C.code C.domain := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_pi (fun k => (continuous_bool_rng true).mpr ?_)
  change IsClopen ((fun x : C.domain => C.code x k) ⁻¹' {true})
  have ht : (fun x : C.domain => C.code x k) ⁻¹' {true} = Subtype.val ⁻¹' C.side k true := by
    ext x
    simp [Cuts.code]
  have hf : (fun x : C.domain => C.code x k) ⁻¹' {false} = Subtype.val ⁻¹' C.side k false := by
    ext x
    constructor
    · intro hx
      change C.code x k = false at hx
      change (x : X) ∈ C.side k false
      simpa only [hx] using C.mem_domain x.property k
    · intro hx
      have hn : (x : X) ∉ C.side k true := fun h => disjoint_left.mp (C.disjoint_sides k) h hx
      simp [Cuts.code, hn]
  refine ⟨?_, ht ▸ (C.isOpen_side k true).preimage continuous_subtype_val⟩
  have hc : ((fun x : C.domain => C.code x k) ⁻¹' {true})ᶜ =
      (fun x : C.domain => C.code x k) ⁻¹' {false} := by
    ext x
    cases C.code x k <;> simp
  rw [← isOpen_compl_iff, hc, hf]
  exact (C.isOpen_side k false).preimage continuous_subtype_val

variable [TopologicalSpace.MetrizableSpace X]

theorem ambient_separation {Y : Type} [TopologicalSpace Y] {f : Y → X}
    (hf : IsEmbedding f) (hY : TotallyDisconnected Y)
    {x y : Y} (hne : x ≠ y) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ f x ∈ U ∧ f y ∈ V ∧
      range f ⊆ U ∪ V ∧ Disjoint U V := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨u, hu, hxu, hyu⟩ := hY x y hne
  let a : Set X := f '' u
  let b : Set X := f '' uᶜ
  have sep {t : Set Y} (ht : IsClosed t) :
      Disjoint (closure (f '' t : Set X)) (f '' tᶜ) := by
    obtain ⟨F, hF, hFt⟩ := hf.isInducing.isClosed_iff.mp ht
    apply disjoint_left.mpr
    intro z hz hzt
    obtain ⟨p, hp, rfl⟩ := hzt
    apply hp
    rw [← hFt]
    apply closure_minimal _ hF hz
    rintro _ ⟨q, hq, rfl⟩
    show q ∈ f ⁻¹' F
    rwa [hFt]
  have hab : SeparatedNhds a b := separatedNhds_iff_disjoint.mpr
    (CompletelyNormalSpace.completely_normal (sep hu.1)
      (by simpa only [a, b, compl_compl] using (sep hu.2.isClosed_compl).symm))
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := hab
  refine ⟨U, V, hU, hV, haU ⟨_, hxu, rfl⟩, hbV ⟨_, hyu, rfl⟩, ?_, hUV⟩
  rintro _ ⟨z, rfl⟩
  by_cases hzu : z ∈ u
  · exact Or.inl (haU ⟨_, hzu, rfl⟩)
  · exact Or.inr (hbV ⟨_, hzu, rfl⟩)

variable [SecondCountableTopology X]

theorem countable_separation {Y : Type} [TopologicalSpace Y] {f : Y → X}
    (hf : IsEmbedding f) (hY : TotallyDisconnected Y) :
    ∃ C : Cuts X, range f ⊆ C.domain ∧ Set.InjOn C.code (range f) := by
  classical
  let I := {UV : Set X × Set X // IsOpen UV.1 ∧ IsOpen UV.2 ∧ range f ⊆ UV.1 ∪ UV.2 ∧
    Disjoint UV.1 UV.2}
  let S : Set (X × X) := {xy | xy.1 ∈ range f ∧ xy.2 ∈ range f ∧ xy.1 ≠ xy.2}
  have hL : IsLindelof S := IsLindelof.of_coe
  have hcover : S ⊆ ⋃ i : I, i.val.1 ×ˢ i.val.2 := by
    rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩, hne⟩
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV, hd⟩ := ambient_separation hf hY (fun h => hne (congrArg f h))
    exact mem_iUnion.mpr ⟨⟨(U, V), hU, hV, hUV, hd⟩, hxU, hyV⟩
  obtain ⟨J, hJc, hJcov⟩ := hL.elim_countable_subcover _ (fun i => i.property.1.prod i.property.2.1) hcover
  let base : I := ⟨(univ, ∅), isOpen_univ, isOpen_empty, by simp, by simp⟩
  obtain ⟨e, he⟩ := (hJc.insert base).exists_eq_range (insert_nonempty base J)
  let C : Cuts X :=
    ⟨fun k b => cond b (e k).val.1 (e k).val.2,
      fun k b => by cases b; exact (e k).property.2.1; exact (e k).property.1,
      fun k => (e k).property.2.2.2⟩
  refine ⟨C, fun x hx => mem_iInter.mpr (fun k => (e k).property.2.2.1 hx), ?_⟩
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hJcov (show (x, y) ∈ S from ⟨hx, hy, hne⟩))
  obtain ⟨hjJ, hxU, hyV⟩ := mem_iUnion.mp hj
  obtain ⟨k, rfl⟩ := mem_range.mp (he ▸ mem_insert_of_mem base hjJ)
  have hyU : y ∉ (e k).val.1 := fun h => disjoint_left.mp (e k).property.2.2.2 h hyV
  have hk := congrFun hxy k
  change (if x ∈ (e k).val.1 then true else false) =
    (if y ∈ (e k).val.1 then true else false) at hk
  simp [hxU, hyU] at hk

end BanakhCover

open Set Topology
namespace BanakhCover

variable {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X]

theorem Cuts.split_large (C : Cuts X) (K : LargeCompact X) :
    ∃ L M : LargeCompact X, L.carrier ⊆ K.carrier ∧ M.carrier ⊆ K.carrier ∧
      Disjoint L.carrier M.carrier ∧
      ∀ x ∈ L.carrier, ∀ y ∈ M.carrier, x ∈ C.domain → y ∈ C.domain → C.code x = C.code y := by
  classical
  by_cases he : ∃ k, ¬ Small (K.carrier ∩ (C.side k true ∪ C.side k false)ᶜ)
  · obtain ⟨k, hk⟩ := he
    have hclosed := ((C.isOpen_side k true).union (C.isOpen_side k false)).isClosed_compl
    let P : LargeCompact X := ⟨_, K.closed.inter hclosed, K.compact.inter_right hclosed, hk⟩
    obtain ⟨L, M, hL, hM, hd⟩ := P.split
    refine ⟨L, M, hL.trans inter_subset_left, hM.trans inter_subset_left, hd, ?_⟩
    exact fun x hx _ _ hxd _ => False.elim ((hL hx).2 (mem_iInter.mp hxd k))
  · have hout : Small (K.carrier \ C.domain) := by
      push Not at he
      apply (Small.iUnion he).mono
      intro x hx
      have hn : ¬ ∀ k, x ∈ C.side k true ∪ C.side k false := fun h => hx.2 (mem_iInter.mpr h)
      push Not at hn
      obtain ⟨k, hk⟩ := hn
      exact mem_iUnion.mpr ⟨k, hx.1, hk⟩
    have hin : ¬ Small (K.carrier ∩ C.domain) := by
      intro h
      exact K.large ((hout.union h).mono (fun x hx => by
        by_cases hxd : x ∈ C.domain
        · exact Or.inr ⟨hx, hxd⟩
        · exact Or.inl ⟨hx, hxd⟩))
    have hcont : ContinuousOn C.code (K.carrier ∩ C.domain) :=
      C.continuousOn_code.mono inter_subset_right
    obtain ⟨bit, hb⟩ : ∃ bit, ¬ Small ((K.carrier ∩ C.domain) ∩ C.code ⁻¹' {bit}) := by
      by_contra! h
      exact hin (Small.of_fibers hcont h)
    let F := (K.carrier ∩ C.domain) ∩ C.code ⁻¹' {bit}
    have hsubset : closure F ⊆ K.carrier :=
      closure_minimal (inter_subset_left.trans inter_subset_left) K.closed
    let P : LargeCompact X :=
      ⟨closure F, isClosed_closure, K.compact.of_isClosed_subset isClosed_closure hsubset,
        fun h => hb (h.mono subset_closure)⟩
    have code_eq {x : X} (hx : x ∈ closure F) (hxd : x ∈ C.domain) : C.code x = bit := by
      funext k
      have hdis : Disjoint (C.side k (bit k)) (C.side k (!(bit k))) := by
        cases bit k
        · exact (C.disjoint_sides k).symm
        · exact C.disjoint_sides k
      have hf : F ⊆ (C.side k (!(bit k)))ᶜ := by
        intro p hp
        have hpcode : C.code p = bit := hp.2
        have hps := C.mem_domain hp.1.2 k
        rw [hpcode] at hps
        exact fun hn => disjoint_left.mp hdis hps hn
      have hnot := closure_minimal hf (C.isOpen_side k (!(bit k))).isClosed_compl hx
      by_contra hne
      have hflip : C.code x k = !(bit k) := by
        cases h₁ : C.code x k <;> cases h₂ : bit k <;> simp_all
      have hxs := C.mem_domain hxd k
      rw [hflip] at hxs
      exact hnot hxs
    obtain ⟨L, M, hL, hM, hd⟩ := P.split
    exact ⟨L, M, hL.trans hsubset, hM.trans hsubset, hd,
      fun x hx y hy hxd hyd => (code_eq (hL hx) hxd).trans (code_eq (hM hy) hyd).symm⟩

theorem fusion (K : LargeCompact X) (C : ℕ → Cuts X) :
    ∃ H : Set X, IsTotallyDisconnected H ∧
      ∀ A : ℕ → Set X, (∀ n, A n ⊆ (C n).domain ∧ Set.InjOn (C n).code (A n)) →
        ∃ x ∈ H, ∀ n, x ∉ A n := by
  classical
  have children (n : ℕ) (P : LargeCompact X) :
      ∃ L M : LargeCompact X, L.carrier ⊆ P.carrier ∧ M.carrier ⊆ P.carrier ∧
        Disjoint L.carrier M.carrier ∧
        ∀ x ∈ L.carrier, ∀ y ∈ M.carrier,
          x ∈ (C n).domain → y ∈ (C n).domain → (C n).code x = (C n).code y :=
    (C n).split_large P
  choose L M hL hM hdis heq using children
  let child (n : ℕ) (P : LargeCompact X) (b : Bool) : LargeCompact X := cond b (L n P) (M n P)
  have sub (n : ℕ) (P : LargeCompact X) (b : Bool) : (child n P b).carrier ⊆ P.carrier := by
    cases b
    · exact hM n P
    · exact hL n P
  let node (n : ℕ) (p : ℕ → Bool) : LargeCompact X :=
    Nat.rec K (fun j P => child j P (p j)) n
  have pref (n : ℕ) (p q : ℕ → Bool) (h : ∀ i < n, p i = q i) :
      node n p = node n q := by
    induction n with
    | zero => rfl
    | succ j ih =>
      change child j (node j p) (p j) = child j (node j q) (q j)
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h j (Nat.lt_succ_self j)]
  have existsPoint (p : ℕ → Bool) : ∃ x, ∀ n, x ∈ (node n p).carrier := by
    have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (node n p).carrier) (fun n => sub n (node n p) (p n))
      (fun n => (node n p).nonempty) K.compact (fun n => (node n p).closed)
    obtain ⟨x, hx⟩ := h
    exact ⟨x, mem_iInter.mp hx⟩
  choose point hpoint using existsPoint
  refine ⟨range point, ?_, ?_⟩
  · intro S hS hconn x hx y hy
    obtain ⟨p, rfl⟩ := hS hx
    have fixed (n : ℕ) : ∀ q, point q ∈ S → ∀ i < n, p i = q i := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro q hq i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | heq_i
        · exact ih q hq i hil
        subst i
        have hSsub : S ⊆ (L n (node n p)).carrier ∪ (M n (node n p)).carrier := by
          intro z hz
          obtain ⟨r, rfl⟩ := hS hz
          have hr := hpoint r (n + 1)
          change point r ∈ (child n (node n r) (r n)).carrier at hr
          rw [← pref n p r (ih r hz)] at hr
          cases h : r n
          · exact Or.inr (by simpa [child, h] using hr)
          · exact Or.inl (by simpa [child, h] using hr)
        let U := (L n (node n p)).carrier
        let V := (M n (node n p)).carrier
        have hd : Disjoint U V := hdis n (node n p)
        have hUnotV : U ⊆ Vᶜ := disjoint_left.mp hd
        have hVnotU : V ⊆ Uᶜ := disjoint_left.mp hd.symm
        have hSc : S ⊆ Vᶜ ∪ Uᶜ := fun z hz =>
          (hSsub hz).elim (fun h => Or.inl (hUnotV h)) (fun h => Or.inr (hVnotU h))
        have one : ¬ ((S ∩ Vᶜ).Nonempty ∧ (S ∩ Uᶜ).Nonempty) := by
          rintro ⟨hl, hr⟩
          obtain ⟨z, hz, hzV, hzU⟩ := hconn _ _
            (M n (node n p)).closed.isOpen_compl (L n (node n p)).closed.isOpen_compl hSc hl hr
          exact (hSsub hz).elim hzU hzV
        have hp := hpoint p (n + 1)
        have hq' := hpoint q (n + 1)
        change point p ∈ (child n (node n p) (p n)).carrier at hp
        change point q ∈ (child n (node n q) (q n)).carrier at hq'
        rw [← pref n p q (ih q hq)] at hq'
        cases hpbit : p n <;> cases hqbit : q n
        · rfl
        · exact False.elim (one ⟨⟨_, hq, hUnotV (by simpa [child, hqbit, U, V] using hq')⟩, ⟨_, hx, hVnotU (by simpa [child, hpbit, U, V] using hp)⟩⟩)
        · exact False.elim (one ⟨⟨_, hx, hUnotV (by simpa [child, hpbit, U, V] using hp)⟩, ⟨_, hq, hVnotU (by simpa [child, hqbit, U, V] using hq')⟩⟩)
        · rfl
    obtain ⟨q, rfl⟩ := hS hy
    exact congrArg point (funext fun i => fixed (i + 1) q hy i (Nat.lt_succ_self i))
  · intro A hA
    let pick (n : ℕ) (P : LargeCompact X) : Bool :=
      if Disjoint (L n P).carrier (A n) then true else false
    have hpick (n : ℕ) (P : LargeCompact X) :
        Disjoint (child n P (pick n P)).carrier (A n) := by
      by_cases h : Disjoint (L n P).carrier (A n)
      · simp [pick, h, child]
      · have hm : Disjoint (M n P).carrier (A n) := by
          rw [Set.disjoint_left] at h ⊢
          push Not at h
          obtain ⟨x, hx, hxa⟩ := h
          intro y hy hya
          have e := (hA n).2 hxa hya (heq n P x hx y hy ((hA n).1 hxa) ((hA n).1 hya))
          exact disjoint_left.mp (hdis n P) hx (e.symm ▸ hy)
        simpa [pick, h, child] using hm
    let P (n : ℕ) : LargeCompact X := Nat.rec K (fun i P => child i P (pick i P)) n
    let p : ℕ → Bool := fun n => pick n (P n)
    have hn (n : ℕ) : node n p = P n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change child n (node n p) (p n) = child n (P n) (p n)
        rw [ih]
    refine ⟨point p, mem_range_self p, fun n ha => disjoint_left.mp (hpick n (P n)) ?_ ha⟩
    have h := hpoint p (n + 1)
    change point p ∈ (child n (node n p) (p n)).carrier at h
    rw [hn n] at h
    exact h

end BanakhCover

open Set Topology OMA.S_mo_427165
namespace BanakhCover

abbrev Tag := ℕ → Bool

variable {X : Type} [TopologicalSpace X]

def Cuts.pullback {Y : Type} [TopologicalSpace Y] (C : Cuts X) {f : Y → X}
    (hf : Continuous f) : Cuts Y :=
  ⟨fun k b => f ⁻¹' C.side k b, fun k b => (C.isOpen_side k b).preimage hf,
    fun k => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (C.disjoint_sides k) hx hy⟩

theorem Cuts.pullback_domain {Y : Type} [TopologicalSpace Y] (C : Cuts X) {f : Y → X}
    (hf : Continuous f) {y : Y} : y ∈ (C.pullback hf).domain ↔ f y ∈ C.domain := by
  simp only [Cuts.domain, Cuts.pullback, mem_iInter, mem_union, mem_preimage]

theorem Cuts.pullback_code {Y : Type} [TopologicalSpace Y] (C : Cuts X) {f : Y → X}
    (hf : Continuous f) (y : Y) : (C.pullback hf).code y = C.code (f y) :=
  rfl

theorem Cuts.ext_side {C D : Cuts X} (h : C.side = D.side) : C = D := by
  cases C
  cases D
  cases h
  rfl

def codedOpen (B : ℕ → Set X) (p : Tag) (n k : ℕ) (b : Bool) : Set X :=
  ⋃ i : {i : ℕ // p (Encodable.encode (n, k, b, i)) = true}, B i.val

theorem codedOpen_isOpen {B : ℕ → Set X} (hB : ∀ i, IsOpen (B i))
    (p : Tag) (n k : ℕ) (b : Bool) : IsOpen (codedOpen B p n k b) :=
  isOpen_iUnion fun i => hB i.val

noncomputable def codedCuts {B : ℕ → Set X} (hB : ∀ i, IsOpen (B i))
    (p : Tag) (n : ℕ) : Cuts X := by
  classical
  exact if h : ∀ k, Disjoint (codedOpen B p n k true) (codedOpen B p n k false) then
    ⟨codedOpen B p n, codedOpen_isOpen hB p n, h⟩
    else ⟨fun _ _ => ∅, fun _ _ => isOpen_empty, fun _ => disjoint_bot_left⟩

theorem exists_code {B : ℕ → Set X} (hB : TopologicalSpace.IsTopologicalBasis (range B))
    (C : ℕ → Cuts X) :
    ∃ p : Tag, ∀ n, codedCuts (fun i => hB.isOpen (mem_range_self i)) p n = C n := by
  classical
  let p : Tag := fun j => if ∃ n k b i, Encodable.encode (n, k, b, i) = j ∧
      B i ⊆ (C n).side k b then true else false
  have coded (n k : ℕ) (b : Bool) : codedOpen B p n k b = (C n).side k b := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp hx
      have he : ∃ n' k' b' i', Encodable.encode (n', k', b', i') =
          Encodable.encode (n, k, b, i) ∧ B i' ⊆ (C n').side k' b' := by
        change (if _ then true else false) = true at hi
        split at hi
        · assumption
        · contradiction
      obtain ⟨n', k', b', i', heq, hsub⟩ := he
      have e := Encodable.encode_injective heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj e
      exact hsub hxi
    · intro hx
      obtain ⟨_, ⟨i, rfl⟩, hxi, hi⟩ := hB.exists_subset_of_mem_open hx ((C n).isOpen_side k b)
      have hcode : p (Encodable.encode (n, k, b, i)) = true := by
        simp only [p, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
        exact ⟨n, k, b, i, rfl, hi⟩
      exact mem_iUnion.mpr ⟨⟨i, hcode⟩, hxi⟩
  refine ⟨p, fun n => ?_⟩
  have hd (k : ℕ) : Disjoint (codedOpen B p n k true) (codedOpen B p n k false) := by
    simpa only [coded] using (C n).disjoint_sides k
  unfold codedCuts
  rw [dif_pos hd]
  exact Cuts.ext_side (funext fun k => funext (coded n k))

theorem exists_example (Q : Type) [TopologicalSpace Q] [TopologicalSpace.MetrizableSpace Q]
    [SecondCountableTopology Q] (K : LargeCompact Q) :
    type_of% @OMA.S_mo_427165.main := by
  classical
  let W := Tag × Q
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis W
  have hBne : B.Nonempty := by
    obtain ⟨V, hV, _, _⟩ := hB.exists_subset_of_mem_open
      (mem_univ (show W from (fun _ => false, K.nonempty.choose))) isOpen_univ
    exact ⟨V, hV⟩
  obtain ⟨basis, hbasis⟩ := hBc.exists_eq_range hBne
  rw [hbasis] at hB
  let hOpen : ∀ i, IsOpen (basis i) := fun i => hB.isOpen (mem_range_self i)
  let layer (p : Tag) (q : Q) : W := (p, q)
  have hl (p : Tag) : Continuous (layer p) := continuous_const.prodMk continuous_id
  let C (p : Tag) (n : ℕ) : Cuts Q := (codedCuts hOpen p n).pullback (hl p)
  choose H hHD hUncovered using fun p : Tag => fusion K (C p)
  let s : Set W := {w | w.2 ∈ H w.1}
  refine ⟨s, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro T hT x hx y hy
    let value : s → W := Subtype.val
    have hfirst : IsPreconnected ((Prod.fst ∘ value) '' T) :=
      hT.image _ (continuous_fst.comp continuous_subtype_val).continuousOn
    have first_eq {z : s} (hz : z ∈ T) : z.val.1 = x.val.1 :=
      hfirst.subsingleton (mem_image_of_mem _ hz) (mem_image_of_mem _ hx)
    have hsecond : IsPreconnected ((Prod.snd ∘ value) '' T) :=
      hT.image _ (continuous_snd.comp continuous_subtype_val).continuousOn
    have hsub : ((Prod.snd ∘ value) '' T) ⊆ H x.val.1 := by
      rintro _ ⟨z, hz, rfl⟩
      change z.val.2 ∈ H x.val.1
      rw [← first_eq hz]
      exact z.property
    apply Subtype.ext
    exact Prod.ext (first_eq hy).symm
      (hHD x.val.1 _ hsub hsecond (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  · rintro ⟨A, hcov, hA⟩
    let f (n : ℕ) : A n → W := (Subtype.val : s → W) ∘ Subtype.val
    have embed (n : ℕ) : IsEmbedding (f n) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    choose D hSub hInj using fun n => countable_separation (embed n) (hA n)
    obtain ⟨p, hp⟩ := exists_code hB D
    let slice (n : ℕ) : Set Q := layer p ⁻¹' range (f n)
    have hslice (n : ℕ) : slice n ⊆ (C p n).domain ∧ (slice n).InjOn (C p n).code := by
      constructor
      · intro q hq
        change q ∈ ((codedCuts hOpen p n).pullback (hl p)).domain
        rw [Cuts.pullback_domain, hp n]
        exact hSub n hq
      · intro x hx y hy e
        have e' : (D n).code (layer p x) = (D n).code (layer p y) := by
          change ((codedCuts hOpen p n).pullback (hl p)).code x =
            ((codedCuts hOpen p n).pullback (hl p)).code y at e
          simpa only [Cuts.pullback_code, hp n] using e
        exact congrArg Prod.snd (hInj n hx hy e')
    obtain ⟨q, hq, hmiss⟩ := hUncovered p slice hslice
    let point : s := ⟨layer p q, hq⟩
    have hmem : point ∈ ⋃ n, A n := hcov.symm ▸ mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    exact hmiss n ⟨⟨point, hn⟩, rfl⟩

end BanakhCover

noncomputable section

open Set Topology CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Poincare.Topology
open scoped ContinuousMap unitInterval

namespace BanakhBarrier

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Chains (X : Type) [TopologicalSpace X] := integralChains X

abbrev chainMap (f : C(X, Y)) : Chains X ⟶ Chains Y :=
  integralChainsFunctor.map (TopCat.ofHom f)

abbrev hmap (n : ℕ) (f : C(X, Y)) : integralHomology X n ⟶ integralHomology Y n :=
  homologyMap (chainMap f) n

theorem hmap_comp (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) :
    hmap n (g.comp f) = hmap n f ≫ hmap n g := by
  change homologyMap (integralChainsFunctor.map (TopCat.ofHom f ≫ TopCat.ofHom g)) n = _
  rw [Functor.map_comp, homologyMap_comp]

theorem hmap_id (n : ℕ) : hmap n (ContinuousMap.id X) = 𝟙 _ := by
  change homologyMap (integralChainsFunctor.map (𝟙 (TopCat.of X))) n = _
  exact (congrArg (fun f => homologyMap f n) (integralChainsFunctor.map_id (TopCat.of X))).trans
    (homologyMap_id _ _)

theorem hmap_homotopic (n : ℕ) {f g : C(X, Y)} (h : f.Homotopy g) :
    hmap n f = hmap n g := by
  let hh : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := h
  exact hh.congr_homologyMap_singularChainComplexFunctor _ n

def inc {A B : Set X} (h : A ⊆ B) : C(A, B) := ⟨Set.inclusion h, continuous_inclusion h⟩

def val (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem inc_val_comp {A B : Set X} (h : A ⊆ B) : (val B).comp (inc h) = val A := rfl

theorem inc_comp {A B D : Set X} (h : A ⊆ B) (g : B ⊆ D) :
    (inc g).comp (inc h) = inc (h.trans g) := rfl

theorem hmap_val_inc (n : ℕ) {A B : Set X} (h : A ⊆ B) (a : integralHomology A n) :
    hmap n (val B) (hmap n (inc h) a) = hmap n (val A) a := by
  rw [← ConcreteCategory.comp_apply, ← hmap_comp, inc_val_comp]

theorem hmap_inc_inc (n : ℕ) {A B D : Set X} (h : A ⊆ B) (g : B ⊆ D)
    (a : integralHomology A n) :
    hmap n (inc g) (hmap n (inc h) a) = hmap n (inc (h.trans g)) a := by
  rw [← ConcreteCategory.comp_apply, ← hmap_comp, inc_comp]

def support (X : Type) [TopologicalSpace X] {n : ℕ} (z : (Chains X).X n) : Set X :=
  ⋃ (s ∈ (integralChainCoordinates X n z).support), range s

theorem compact_support {n : ℕ} (z : (Chains X).X n) : IsCompact (support X z) := by
  classical
  exact (Finset.finite_toSet _).isCompact_biUnion (fun s _ => isCompact_range s.continuous)

theorem support_subset_iff {n : ℕ} (z : (Chains X).X n) {A : Set X} :
    support X z ⊆ A ↔ ∃ a : (Chains A).X n, (chainMap (val A)).f n a = z := by
  change _ ↔ z ∈ LinearMap.range ((integralSubspaceChains A).f n).hom
  rw [integral_subspace_range_iff]
  simp only [support, iUnion_subset_iff]

theorem map_val_inj (A : Set X) (n : ℕ) : Function.Injective ((chainMap (val A)).f n) := by
  intro a b hab
  apply (integralChainCoordinates A n).injective
  have h := congrArg (integralChainCoordinates X n) hab
  simp only [integralChainCoordinates_map] at h
  refine Finsupp.mapDomain_injective ?_ h
  intro f g e
  ext s
  exact congrArg (fun t : C(integralSimplex n, X) => t s) e

theorem d_map {n m : ℕ} (f : C(X, Y)) (z : (Chains X).X n) :
    (Chains Y).d n m ((chainMap f).f n z) = (chainMap f).f m ((Chains X).d n m z) :=
  congrArg (fun g => g z) ((chainMap f).comm n m)

theorem cycles_f {n : ℕ} (f : C(X, Y)) (z : (Chains X).cycles n) :
    (Chains Y).iCycles n (cyclesMap (chainMap f) n z) =
      (chainMap f).f n ((Chains X).iCycles n z) :=
  congrArg (fun g => g z) (cyclesMap_i (chainMap f) n)

theorem homology_f {n : ℕ} (f : C(X, Y)) (z : (Chains X).cycles n) :
    hmap n f ((Chains X).homologyπ n z) =
      (Chains Y).homologyπ n (cyclesMap (chainMap f) n z) :=
  congrArg (fun g => g z) (homologyπ_naturality (chainMap f) n)

theorem with_support {n : ℕ} {A : Set X} (a : integralHomology X n)
    (ha : ∃ z : (Chains X).cycles n, (Chains X).homologyπ n z = a ∧
      support X ((Chains X).iCycles n z) ⊆ A) :
    ∃ b : integralHomology A n, hmap n (val A) b = a := by
  obtain ⟨z, hπ, hs⟩ := ha
  obtain ⟨t, ht⟩ := (support_subset_iff _).mp hs
  let j := (ComplexShape.down ℕ).next n
  have hd0 : (Chains A).d n j t = 0 := by
    apply map_val_inj A j
    rw [← d_map, ht, map_zero]
    exact congrArg (fun g => g z) ((Chains X).iCycles_d n j)
  have hd : ((Chains A).sc n).g t = 0 := hd0
  let w : (Chains A).cycles n := ((Chains A).sc n).cyclesMk t hd
  have hw : (Chains A).iCycles n w = t := ((Chains A).sc n).i_cyclesMk t hd
  refine ⟨(Chains A).homologyπ n w, ?_⟩
  rw [homology_f, ← hπ]
  congr 1
  apply (ModuleCat.mono_iff_injective ((Chains X).iCycles n)).mp inferInstance
  rw [cycles_f, hw, ht]

def Invisible (A : Set X) : Prop :=
  ∃ (n : ℕ) (a : integralHomology ↥(Aᶜ) n), a ≠ 0 ∧ hmap n (val Aᶜ) a = 0

def Irreducible (A : Set X) : Prop :=
  IsClosed A ∧ ∃ (n : ℕ) (a : integralHomology ↥(Aᶜ) n), a ≠ 0 ∧ hmap n (val Aᶜ) a = 0 ∧
    ∀ (B : Set X) (hBA : B ⊂ A), IsClosed B → hmap n (inc (compl_subset_compl.mpr hBA.1)) a = 0

theorem find_irreducible {A : Set X} (hA : IsClosed A) (h : Invisible A) :
    ∃ B ⊆ A, Irreducible B := by
  classical
  obtain ⟨n, a, ha, hz⟩ := h
  let S : Set (Set X) := {K | ∃ hk : K ⊆ A, IsClosed K ∧
    hmap n (inc (compl_subset_compl.mpr hk)) a ≠ 0}
  have hself : A ∈ S := ⟨Subset.rfl, hA, by
    change hmap n (ContinuousMap.id ↥(Aᶜ)) a ≠ 0
    rwa [hmap_id, ModuleCat.id_apply]⟩
  have lower (D : Set (Set X)) (hDS : D ⊆ S) (hchain : IsChain (· ⊆ ·) D)
      (hne : D.Nonempty) : ∃ K ∈ S, ∀ B ∈ D, K ⊆ B := by
    let K := ⋂₀ D
    have cle (B : Set X) (hB : B ∈ D) : K ⊆ B := sInter_subset_of_mem hB
    obtain ⟨B₀, hB₀⟩ := hne
    have hKA : K ⊆ A := (cle _ hB₀).trans (hDS hB₀).choose
    have hKc : IsClosed K := isClosed_sInter fun B hB => ((hDS hB).choose_spec).1
    refine ⟨K, ⟨hKA, hKc, ?_⟩, cle⟩
    intro hKz
    obtain ⟨z, hπ⟩ := (ModuleCat.epi_iff_surjective ((Chains ↥(Aᶜ)).homologyπ n)).mp inferInstance a
    let zK := cyclesMap (chainMap (inc (compl_subset_compl.mpr hKA))) n z
    have hKπ : (Chains ↥(Kᶜ)).homologyπ n zK = 0 := by
      simpa only [← homology_f, hπ, zK] using hKz
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff _ n zK).mp hKπ
    let bX := (chainMap (val Kᶜ)).f (n + 1) b
    have hbs : support X bX ⊆ Kᶜ := (support_subset_iff _).mpr ⟨b, rfl⟩
    have : Nonempty ↥D := ⟨⟨B₀, hB₀⟩⟩
    have hcover : support X bX ⊆ ⋃ B : ↥D, (B.val : Set X)ᶜ := by
      intro x hx
      have hn : ¬ ∀ B ∈ D, x ∈ B := fun h => hbs hx (mem_sInter.mpr h)
      push Not at hn
      obtain ⟨B, hBD, hxB⟩ := hn
      exact mem_iUnion.mpr ⟨⟨B, hBD⟩, hxB⟩
    have hdir : Directed (· ⊆ ·) (fun B : ↥D => (B.val : Set X)ᶜ) := by
      intro B C
      rcases eq_or_ne B C with rfl | hne
      · exact ⟨B, Subset.rfl, Subset.rfl⟩
      rcases hchain B.property C.property (fun e => hne (Subtype.ext e)) with h | h
      · exact ⟨B, Subset.rfl, compl_subset_compl.mpr h⟩
      · exact ⟨C, compl_subset_compl.mpr h, Subset.rfl⟩
    obtain ⟨B, hsB⟩ := (compact_support bX).elim_directed_cover _
      (fun B => ((hDS B.property).choose_spec).1.isOpen_compl) hcover hdir
    obtain ⟨bB, hbB⟩ := (support_subset_iff bX).mp hsB
    let hBA : B.val ⊆ A := (hDS B.property).choose
    let zB := cyclesMap (chainMap (inc (compl_subset_compl.mpr hBA))) n z
    have incl (E : Set X) (hEA : E ⊆ A) :
        (chainMap (val Eᶜ)).f n
          ((Chains ↥(Eᶜ)).iCycles n (cyclesMap (chainMap (inc (compl_subset_compl.mpr hEA))) n z)) =
        (chainMap (val Aᶜ)).f n ((Chains ↥(Aᶜ)).iCycles n z) := by
      rw [cycles_f]
      have eq := congrArg (fun t => t.f n ((Chains ↥(Aᶜ)).iCycles n z))
        (show chainMap (inc (compl_subset_compl.mpr hEA)) ≫ chainMap (val Eᶜ) =
          chainMap (val Aᶜ) by
            rw [← Functor.map_comp]
            rfl)
      exact eq
    have bd : (Chains ↥((B.val : Set X)ᶜ)).d (n + 1) n bB = (Chains ↥((B.val : Set X)ᶜ)).iCycles n zB := by
      apply map_val_inj _ n
      rw [← d_map, hbB]
      change (Chains X).d (n + 1) n ((chainMap (val Kᶜ)).f (n + 1) b) = _
      rw [d_map, hb, incl K hKA]
      exact (incl B.val hBA).symm
    have he := (integralHomologyπ_eq_zero_iff _ n zB).mpr ⟨bB, bd⟩
    rw [← homology_f, hπ] at he
    exact ((hDS B.property).choose_spec).2 he
  obtain ⟨B, hBA, hmin⟩ := zorn_superset_nonempty S lower A hself
  let x := hmap n (inc (compl_subset_compl.mpr hBA)) a
  obtain ⟨_, hBclosed, hBnonzero⟩ := hmin.prop
  refine ⟨B, hBA, hBclosed, n, x, hBnonzero, ?_, ?_⟩
  · rw [hmap_val_inc]
    exact hz
  · intro C hCB hCclosed
    rw [hmap_inc_inc]
    by_contra hc
    exact (not_le_of_gt hCB) (hmin.le_of_le
      (show C ∈ S from ⟨hCB.1.trans hBA, hCclosed, hc⟩) hCB.1)

end BanakhBarrier

end

noncomputable section

open Set Topology CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Poincare.Topology
open scoped ContinuousMap unitInterval

namespace BanakhBarrier

variable {X : Type} [TopologicalSpace X]

theorem open_union_kernel {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (n : ℕ) {a : integralHomology (U ∩ V : Set X) n}
    (ha : a ≠ 0) (haU : hmap n (inc inter_subset_left) a = 0)
    (haV : hmap n (inc inter_subset_right) a = 0) :
    ∃ b : integralHomology (U ∪ V : Set X) (n + 1), b ≠ 0 := by
  let S := integralOpenUnionChainSequence U V
  let hS := integralOpenUnionChainSequence_shortExact U V
  let eI := integralHomeomorphHomologyIso (integralOpenUnionIntersectionHomeomorph U V) n
  let eP := integralOpenUnionHomologyPairIso U V n
  let a' := eI.inv a
  have hin : eI.hom a' = a := by
    simpa only [ConcreteCategory.comp_apply, ModuleCat.id_apply] using
      congrArg (fun f => f a) eI.inv_hom_id
  have hdiff : integralOpenUnionHomologyDifference U V n a = 0 := by
    let m : ModuleCat.of ℤ ℤ ⟶ integralHomology (U ∩ V : Set X) n :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ a)
    have hm : m (1 : ℤ) = a := by
      change (LinearMap.toSpanSingleton ℤ _ a) (1 : ℤ) = a
      exact (LinearMap.toSpanSingleton_apply ℤ _ a 1).trans
        (@one_smul ℤ _ _ (@DistribMulAction.toMulAction ℤ _ _ _ Module.toDistribMulAction) a)
    have hzero : m ≫ integralOpenUnionHomologyDifference U V n = 0 := by
      apply biprod.hom_ext
      · rw [Category.assoc, integralOpenUnionHomologyDifference, biprod.lift_fst, zero_comp]
        ext
        change hmap n (inc inter_subset_left) (m (1 : ℤ)) = 0
        rw [hm]
        exact haU
      · rw [Category.assoc, integralOpenUnionHomologyDifference, biprod.lift_snd, zero_comp]
        ext
        change -(hmap n (inc inter_subset_right) (m (1 : ℤ))) = 0
        rw [hm, haV, neg_zero]
    have hv := congrArg (fun f => f (1 : ℤ)) hzero
    rw [ConcreteCategory.comp_apply, hm] at hv
    exact hv
  have hz : homologyMap S.f n a' = 0 := by
    apply (ModuleCat.mono_iff_injective eP.hom).mp inferInstance
    have h := congrArg (fun f => f a') (integralOpenUnionHomologyDifference_transport U V n)
    simp only [ConcreteCategory.comp_apply] at h
    change eP.hom (homologyMap S.f n a') = _ at h
    rw [show (integralHomeomorphHomologyIso
      (integralOpenUnionIntersectionHomeomorph U V) n).hom a' = a from hin, hdiff] at h
    exact h.trans eP.hom.hom.map_zero.symm
  let T := ShortComplex.mk (hS.δ (n + 1) n (by rfl)) (homologyMap S.f n)
    (hS.δ_comp (n + 1) n (by rfl))
  have ht : T.Exact := hS.homology_exact₁ (n + 1) n (by rfl)
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp ht a' hz
  let eU := integralOpenUnionHomologyIso U V hU hV (n + 1)
  refine ⟨eU.hom b, ?_⟩
  intro hb0
  have hbz : b = 0 := (ModuleCat.mono_iff_injective eU.hom).mp inferInstance
    (hb0.trans eU.hom.hom.map_zero.symm)
  rw [hbz, map_zero] at hb
  apply ha
  have ha'0 : a' = (0 : integralHomology (integralOpenUnionIntersection U V) n) := hb.symm
  rw [← hin, ha'0, map_zero]

abbrev Cube := ℕ → I

def lerp (t x y : I) : I :=
  ⟨(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ), by
    have ht := t.property
    have hx := x.property
    have hy := y.property
    refine ⟨add_nonneg (mul_nonneg (by linarith [ht.2]) hx.1) (mul_nonneg ht.1 hy.1), ?_⟩
    calc
      _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left hy.2 ht.1)
      _ = 1 := by ring⟩

theorem continuous_lerp {W : Type} [TopologicalSpace W] {t x y : W → I}
    (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun w => lerp (t w) (x w) (y w)) :=
  (((continuous_const.sub (continuous_subtype_val.comp ht)).mul
      (continuous_subtype_val.comp hx)).add
    ((continuous_subtype_val.comp ht).mul (continuous_subtype_val.comp hy))).subtype_mk _

theorem lerp_zero (x y : I) : lerp 0 x y = x := by
  apply Subtype.ext
  simp [lerp]

theorem lerp_one (x y : I) : lerp 1 x y = y := by
  apply Subtype.ext
  simp [lerp]

def cubeHomotopy {W : Type} [TopologicalSpace W] (f g : C(W, Cube)) : f.Homotopy g where
  toContinuousMap :=
    ⟨fun p i => lerp p.1 (f p.2 i) (g p.2 i), continuous_pi fun i =>
      continuous_lerp continuous_fst
        ((continuous_apply i).comp (f.continuous.comp continuous_snd))
        ((continuous_apply i).comp (g.continuous.comp continuous_snd))⟩
  map_zero_left x := funext fun i => lerp_zero (f x i) (g x i)
  map_one_left x := funext fun i => lerp_one (f x i) (g x i)

theorem cube_homology_zero (n : ℕ) (hn : n ≠ 0) : IsZero (integralHomology Cube n) := by
  let toUnit : C(Cube, Unit) := ContinuousMap.const _ ()
  let fromUnit : C(Unit, Cube) := ContinuousMap.const _ (fun _ => 0)
  have hUnit : IsZero (integralHomology Unit n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ) n integralCoefficient
      (TopCat.of Unit) hn
  have h := hmap_homotopic n (cubeHomotopy (ContinuousMap.id Cube) (fromUnit.comp toUnit))
  rw [hmap_comp, hUnit.eq_of_tgt (hmap n toUnit) 0, zero_comp] at h
  apply (IsZero.iff_id_eq_zero _).mpr
  simpa only [hmap_id] using h

theorem irreducible_refine {A L R : Set Cube} (hA : Irreducible A)
    (hL : IsClosed L) (hR : IsClosed R) (hunion : L ∪ R = A)
    (hLs : L ⊂ A) (hRs : R ⊂ A) :
    ∃ B ⊆ L ∩ R, Irreducible B := by
  obtain ⟨_, n, a, hane, _, hmin⟩ := hA
  have hEq : Lᶜ ∩ Rᶜ = Aᶜ := by rw [← compl_union, hunion]
  have hα (a : integralHomology ↥(Aᶜ) n)
      (hzL : hmap n (inc (compl_subset_compl.mpr hLs.1)) a = 0)
      (hzR : hmap n (inc (compl_subset_compl.mpr hRs.1)) a = 0)
      (hne : a ≠ 0) : ∃ b : integralHomology (Lᶜ ∪ Rᶜ : Set Cube) (n + 1), b ≠ 0 := by
    generalize_proofs
    let a' := hmap n (inc hEq.ge) a
    have hz : hmap n (inc hEq.le) a' = a := by
      rw [hmap_inc_inc]
      change hmap n (ContinuousMap.id ↥(Aᶜ)) a = a
      rw [hmap_id, ModuleCat.id_apply]
    apply open_union_kernel hL.isOpen_compl hR.isOpen_compl n (a := a')
    · intro hall
      exact hne (by simpa [hall] using hz.symm)
    · rw [hmap_inc_inc]
      exact hzL
    · rw [hmap_inc_inc]
      exact hzR
  have hex : ∃ b : integralHomology ↥((L ∩ R)ᶜ) (n + 1), b ≠ 0 := by
    rw [compl_inter]
    exact hα a (hmin L hLs hL) (hmin R hRs hR) hane
  obtain ⟨b, hb⟩ := hex
  refine find_irreducible (hL.inter hR) ⟨n + 1, b, hb, ?_⟩
  have hzero := cube_homology_zero (n + 1) (by omega)
  rw [hzero.eq_of_tgt (hmap (n + 1) (val (L ∩ R)ᶜ)) 0]
  rfl

end BanakhBarrier

end

noncomputable section
open Set Topology CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Poincare.Topology
open scoped ContinuousMap unitInterval

namespace BanakhBarrier

theorem lerp_same (t x : I) : lerp t x x = x := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (x : ℝ) = (x : ℝ)
  ring

theorem no_obstruction_empty : ¬ Invisible (∅ : Set Cube) := by
  rintro ⟨n, a, ha, hz⟩
  let back : C(Cube, ↥((∅ : Set Cube)ᶜ)) := ⟨fun x => ⟨x, by simp⟩,
    continuous_id.subtype_mk (fun _ => by simp)⟩
  have he : back.comp (val (∅ : Set Cube)ᶜ) = ContinuousMap.id _ := by
    ext x
    rfl
  have h := congrArg (fun f => f a) (hmap_comp n (val (∅ : Set Cube)ᶜ) back)
  rw [he, ConcreteCategory.comp_apply, hz, map_zero] at h
  apply ha
  simpa only [hmap_id, ModuleCat.id_apply] using h

theorem no_obstruction_point (x : Cube) : ¬ Invisible ({x} : Set Cube) := by
  classical
  let U : Set Cube := {x}ᶜ
  rintro ⟨n, a, ha, hz⟩
  change hmap n (val U) a = 0 at hz
  obtain ⟨z, hπ⟩ := (ModuleCat.epi_iff_surjective ((Chains U).homologyπ n)).mp inferInstance a
  let V (j : ℕ) : Set U := {q | ∃ i < j, q.val i ≠ x i}
  have hV (j : ℕ) : IsOpen (V j) := by
    have e : V j = ⋃ i : {i // i < j}, {q : U | q.val i.val ≠ x i.val} := by
      ext q
      simp [V]
    rw [e]
    exact isOpen_iUnion (fun i => (isClosed_eq ((continuous_apply i.val).comp
      continuous_subtype_val) continuous_const).isOpen_compl)
  have hVcover : support U ((Chains U).iCycles n z) ⊆ ⋃ j, V j := by
    intro q _
    have hne : q.val ≠ x := q.property
    obtain ⟨i, hi⟩ : ∃ i, q.val i ≠ x i := Function.ne_iff.mp hne
    exact mem_iUnion.mpr ⟨i + 1, i, Nat.lt_succ_self i, hi⟩
  have hdir : Directed (· ⊆ ·) V := by
    intro j k
    exact ⟨max j k,
      (fun _ ⟨i, hi, hne⟩ => ⟨i, hi.trans_le (le_max_left _ _), hne⟩),
      (fun _ ⟨i, hi, hne⟩ => ⟨i, hi.trans_le (le_max_right _ _), hne⟩)⟩
  obtain ⟨j, hj⟩ := (compact_support ((Chains U).iCycles n z)).elim_directed_cover V hV hVcover hdir
  obtain ⟨b, hb⟩ := with_support a ⟨z, hπ, hj⟩
  let c : I := if x j = 0 then 1 else 0
  have hc : c ≠ x j := by
    by_cases h : x j = 0
    · simp [c, h]
    · simpa [c, h] using Ne.symm h
  let move : C(Cube, Cube) :=
    ⟨fun q => Function.update q j c, continuous_pi (fun i => by
      by_cases h : i = j
      · subst i
        simpa using (continuous_const : Continuous (fun _ : Cube => c))
      · simpa [Function.update_of_ne h] using (continuous_apply i : Continuous _) )⟩
  let g : C(Cube, U) :=
    ⟨fun q => ⟨move q, fun h => hc (by simpa [move] using congrFun h j)⟩,
      move.continuous.subtype_mk _⟩
  let f : C(V j, Cube) := (val U).comp (val (V j))
  let H := cubeHomotopy f (move.comp f)
  have havoid (p : I × V j) : H p ∈ U := by
    obtain ⟨i, hi, hne⟩ := p.2.property
    have hij : i ≠ j := hi.ne
    have hcoord : H p i = f p.2 i := by
      change lerp p.1 (f p.2 i) (Function.update (f p.2) j c i) = f p.2 i
      rw [Function.update_of_ne hij, lerp_same]
    intro h
    exact hne (hcoord.symm.trans (congrFun h i))
  let H' : (val (V j)).Homotopy (g.comp f) :=
    ⟨⟨fun p => ⟨H p, havoid p⟩, H.continuous.subtype_mk _⟩,
      (fun q => Subtype.ext (H.map_zero_left q)),
      (fun q => Subtype.ext (H.map_one_left q))⟩
  have hf : hmap n f b = 0 := by
    simp only [f, hmap_comp, ConcreteCategory.comp_apply, hb, hz]
  have h := congrArg (fun m => m b) (hmap_homotopic n H')
  rw [hb, hmap_comp, ConcreteCategory.comp_apply, hf, map_zero] at h
  exact ha h

end BanakhBarrier
end

noncomputable section
open Set Topology CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Poincare.Topology
open scoped ContinuousMap unitInterval

namespace BanakhBarrier

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def pointChain (x : X) : (Chains X).X 0 :=
  integralSingularGenerator (ContinuousMap.const (integralSimplex 0) x) ⟨1⟩

def pointCycle (x : X) : (Chains X).cycles 0 :=
  ((Chains X).sc 0).cyclesMk (pointChain x) (by
    let j := (ComplexShape.down ℕ).next 0
    have hz : (Chains X).d 0 j = 0 := (Chains X).shape 0 j (by simp)
    change (Chains X).d 0 j (pointChain x) = 0
    rw [hz]
    rfl)

theorem pointCycle_chain (x : X) : (Chains X).iCycles 0 (pointCycle x) = pointChain x :=
  ((Chains X).sc 0).i_cyclesMk _ _

def pointClass (x : X) : integralHomology X 0 := (Chains X).homologyπ 0 (pointCycle x)

theorem pointClass_map (f : C(X, Y)) (x : X) : hmap 0 f (pointClass x) = pointClass (f x) := by
  unfold pointClass
  rw [homology_f]
  congr 1
  apply (ModuleCat.mono_iff_injective ((Chains Y).iCycles 0)).mp inferInstance
  rw [cycles_f, pointCycle_chain, pointCycle_chain]
  exact congrArg (fun m => m (⟨1⟩ : ULift.{0} ℤ))
    (integralSingularGenerator_map (ContinuousMap.const (integralSimplex 0) x) f)

theorem bool_boundary (b : (Chains Bool).X 1) : (Chains Bool).d 1 0 b = 0 := by
  rw [integral_chain_finite_representation 1 b, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  have hsame :
      s.comp (integralSimplexFace 0 0) = s.comp (integralSimplexFace 0 1) := by
    ext t
    have hconn := (isPreconnected_univ : _root_.IsPreconnected (univ : Set (integralSimplex 1))).image
      s s.continuous.continuousOn
    exact hconn.subsingleton (mem_image_of_mem s (mem_univ (integralSimplexFace 0 0 t)))
      (mem_image_of_mem s (mem_univ (integralSimplexFace 0 1 t)))
  have h := integralSingularGenerator_boundary s
  rw [Fin.sum_univ_two, hsame] at h
  have hz : (integralSingularGenerator s ≫ (Chains Bool).d 1 0) = 0 := by
    simpa using h
  exact congrArg (fun m => m (integralChainCoordinates Bool 1 b s)) hz

theorem pointClass_bool_ne : pointClass true ≠ pointClass false := by
  intro h
  have hz : (Chains Bool).homologyπ 0 (pointCycle true - pointCycle false) = 0 := by
    rw [map_sub]
    change pointClass true - pointClass false = 0
    rw [h, sub_self]
  obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff _ 0 _).mp hz
  rw [map_sub, pointCycle_chain, pointCycle_chain, bool_boundary] at hb
  have hc := congrArg (integralChainCoordinates Bool 0) (sub_eq_zero.mp hb.symm)
  let st := ContinuousMap.const (integralSimplex 0) true
  let sf := ContinuousMap.const (integralSimplex 0) false
  change integralChainCoordinates Bool 0 (integralSingularGenerator st ⟨1⟩) =
    integralChainCoordinates Bool 0 (integralSingularGenerator sf ⟨1⟩) at hc
  rw [integralChainCoordinates_generator, integralChainCoordinates_generator] at hc
  have hne : sf ≠ st := fun h => by
    have e := congrArg (fun m : C(integralSimplex 0, Bool) => m (stdSimplex.vertex 0)) h
    exact Bool.noConfusion e
  have he := congrArg (fun c : C(integralSimplex 0, Bool) →₀ ULift.{0} ℤ => (c st).down) hc
  simp [hne] at he

theorem exists_irreducible_cube : ∃ A : Set Cube, Irreducible A := by
  classical
  let A : Set Cube := {q | (q 0 : ℝ) = 1 / 2}
  have hA : IsClosed A := isClosed_eq (continuous_subtype_val.comp (continuous_apply 0))
    continuous_const
  let U := Aᶜ
  let p : U := ⟨fun _ => 0, by change ¬ (0 : ℝ) = 1 / 2; norm_num⟩
  let q : U := ⟨fun _ => 1, by change ¬ (1 : ℝ) = 1 / 2; norm_num⟩
  let side (x : U) : Bool := if (x.val 0 : ℝ) < 1 / 2 then true else false
  let f : C(U, Bool) := ⟨side, (continuous_bool_rng true).mpr (by
    have hcoord : Continuous (fun x : U => (x.val 0 : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val)
    have hl : side ⁻¹' {true} = {x : U | (x.val 0 : ℝ) < 1 / 2} := by
      ext x
      change ((if (x.val 0 : ℝ) < 1 / 2 then true else false) = true) ↔ _
      simp
    have hr : (side ⁻¹' {true})ᶜ = {x : U | (1 / 2 : ℝ) < (x.val 0 : ℝ)} := by
      rw [hl]
      ext x
      change (¬ (x.val 0 : ℝ) < 1 / 2) ↔ (1 / 2 : ℝ) < (x.val 0 : ℝ)
      have hn : (x.val 0 : ℝ) ≠ 1 / 2 := x.property
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn), fun h => not_lt_of_gt h⟩
    exact ⟨isOpen_compl_iff.mp (hr ▸ isOpen_lt continuous_const hcoord),
      hl ▸ isOpen_lt hcoord continuous_const⟩)⟩
  have hp : f p = true := by change (if (0 : ℝ) < 1 / 2 then true else false) = true; norm_num
  have hq : f q = false := by change (if (1 : ℝ) < 1 / 2 then true else false) = false; norm_num
  have hn : pointClass p - pointClass q ≠ 0 := by
    intro he
    have hf := congrArg (fun z => hmap 0 f z) (sub_eq_zero.mp he)
    simp only [pointClass_map, hp, hq] at hf
    exact pointClass_bool_ne hf
  have hi : hmap 0 (val U) (pointClass p - pointClass q) = 0 := by
    rw [map_sub, pointClass_map, pointClass_map, sub_eq_zero]
    let a : C(Unit, Cube) := ContinuousMap.const Unit (p : Cube)
    let b : C(Unit, Cube) := ContinuousMap.const Unit (q : Cube)
    have h := congrArg (fun m => m (pointClass ())) (hmap_homotopic 0 (cubeHomotopy a b))
    simp only [pointClass_map] at h
    exact h
  obtain ⟨B, _, hB⟩ := find_irreducible hA ⟨0, pointClass p - pointClass q, hn, hi⟩
  exact ⟨B, hB⟩

end BanakhBarrier
end

open Set Topology
namespace BanakhBarrier

theorem Irreducible.invisible {A : Set Cube} (h : Irreducible A) : Invisible A := by
  obtain ⟨_, n, a, ha, hz, _⟩ := h
  exact ⟨n, a, ha, hz⟩

theorem Irreducible.nontrivial {A : Set Cube} (hA : Irreducible A) : A.Nontrivial := by
  apply Set.not_subsingleton_iff.mp
  intro h
  by_cases hne : A.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have he : A = {x} := Set.Subset.antisymm (fun y hy => h hy hx) (singleton_subset_iff.mpr hx)
    exact no_obstruction_point x (he ▸ hA.invisible)
  · exact no_obstruction_empty (Set.not_nonempty_iff_eq_empty.mp hne ▸ hA.invisible)

theorem Irreducible.exists_avoid {A D : Set Cube} (hA : Irreducible A)
    (hD : IsTotallyDisconnected D) : ∃ B : Set Cube, Irreducible B ∧ B ⊆ A ∧ Disjoint B D := by
  classical
  have avoid (u v : Set Cube) (hu : IsOpen u) (hv : IsOpen v)
      (hduv : A ∩ D ⊆ u ∪ v) (hdis : A ∩ (u ∩ v) = ∅)
      (hnu : (A ∩ u).Nonempty) (hnv : (A ∩ v).Nonempty) :
      ∃ B : Set Cube, Irreducible B ∧ B ⊆ A ∧ Disjoint B D := by
    let L := A \ u
    let R := A \ v
    have hL : IsClosed L := hA.1.inter hu.isClosed_compl
    have hR : IsClosed R := hA.1.inter hv.isClosed_compl
    have hcover : L ∪ R = A := by
      ext x
      constructor
      · rintro (hx | hx) <;> exact hx.1
      · intro hx
        by_cases xu : x ∈ u
        · exact Or.inr ⟨hx, fun xv => by
            have hc : x ∈ A ∩ (u ∩ v) := ⟨hx, xu, xv⟩
            rw [hdis] at hc
            exact hc⟩
        · exact Or.inl ⟨hx, xu⟩
    have hLs : L ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      obtain ⟨x, hx, hxu⟩ := hnu
      exact (h hx).2 hxu
    have hRs : R ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      obtain ⟨x, hx, hxv⟩ := hnv
      exact (h hx).2 hxv
    obtain ⟨B, hB, hI⟩ := irreducible_refine hA hL hR hcover hLs hRs
    refine ⟨B, hI, fun _ hx => (hB hx).1.1, disjoint_left.mpr ?_⟩
    intro x hx hxd
    have h' := hB hx
    exact (hduv ⟨h'.1.1, hxd⟩).elim h'.1.2 h'.2.2
  by_cases hND : (A ∩ D).Nonempty
  · by_cases hdense : A ⊆ closure (A ∩ D)
    · have hp : ¬ IsPreconnected (A ∩ D) := by
        intro hc
        have hs := hD (A ∩ D) inter_subset_right hc
        obtain ⟨x, hx⟩ := hND
        have hsub : A ∩ D ⊆ {x} := fun y hy => hs hy hx
        have hSingle : A.Subsingleton :=
          (Set.subsingleton_singleton : ({x} : Set Cube).Subsingleton).anti
            (hdense.trans (closure_minimal hsub isClosed_singleton))
        exact (Set.not_subsingleton_iff.mpr hA.nontrivial) hSingle
      rw [isPreconnected_iff_subset_of_disjoint] at hp
      push Not at hp
      obtain ⟨u, v, hu, hv, huvc, huv, hnu, hnv⟩ := hp
      rw [Set.not_subset] at hnu hnv
      obtain ⟨x, hx, hxu⟩ := hnu
      obtain ⟨y, hy, hyv⟩ := hnv
      have hdis : A ∩ (u ∩ v) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro z ⟨hza, hzu, hzv⟩
        obtain ⟨w, hw⟩ := (mem_closure_iff_nhds.mp (hdense hza)) _ ((hu.inter hv).mem_nhds ⟨hzu, hzv⟩)
        have hm : w ∈ (A ∩ D) ∩ (u ∩ v) := ⟨hw.2, hw.1⟩
        rw [huv] at hm
        exact hm
      exact avoid u v hu hv huvc hdis
        ⟨y, hy.1, (huvc hy).resolve_right hyv⟩
        ⟨x, hx.1, (huvc hx).resolve_left hxu⟩
    · rw [Set.not_subset] at hdense
      obtain ⟨x, hx, hxc⟩ := hdense
      obtain ⟨v, hv, hxv, hvc⟩ :=
        BanakhCover.closed_refinement isClosed_closure.isOpen_compl hxc
      have hsub : A ∩ D ⊆ (closure v)ᶜ := fun y hy hc => (hvc hc) (subset_closure hy)
      obtain ⟨y, hy⟩ := hND
      apply avoid (closure v)ᶜ v isClosed_closure.isOpen_compl hv
        (hsub.trans subset_union_left) _ ⟨y, hy.1, hsub hy⟩ ⟨x, hx, hxv⟩
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.2.1 (subset_closure h.2.2)
  · exact ⟨A, hA, Subset.rfl, disjoint_left.mpr fun x ha hd => hND ⟨x, ha, hd⟩⟩

theorem Irreducible.not_small {A : Set Cube} (hA : Irreducible A) :
    ¬ BanakhCover.Small A := by
  classical
  rintro ⟨T, hTc, hcover, hd⟩
  by_cases hT : T.Nonempty
  · obtain ⟨e, hTe⟩ := hTc.exists_eq_range hT
    have refine_one (n : ℕ) (P : {P : Set Cube // Irreducible P}) :
        ∃ Q : {Q : Set Cube // Irreducible Q}, Q.val ⊆ P.val ∧ Disjoint Q.val (e n) := by
      obtain ⟨Q, hQ, hQP, hdQ⟩ := P.property.exists_avoid (hd (e n) (hTe.symm ▸ mem_range_self n))
      exact ⟨⟨Q, hQ⟩, hQP, hdQ⟩
    choose next hnext hdis using refine_one
    let seq (n : ℕ) : {P : Set Cube // Irreducible P} :=
      Nat.rec ⟨A, hA⟩ (fun i P => next i P) n
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun i => (seq i).val) (fun i => hnext i (seq i))
      (fun i => (seq i).property.nontrivial.nonempty) hA.1.isCompact
      (fun i => (seq i).property.1)
    have hxA : x ∈ A := mem_iInter.mp hx 0
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp (hcover hxA)
    obtain ⟨n, rfl⟩ := mem_range.mp (hTe ▸ hB)
    exact disjoint_left.mp (hdis n (seq n)) (mem_iInter.mp hx (n + 1)) hxB
  · obtain ⟨x, hx⟩ := hA.nontrivial.nonempty
    obtain ⟨B, hB, _⟩ := mem_sUnion.mp (hcover hx)
    exact hT ⟨B, hB⟩

end BanakhBarrier

theorem OMA.solution : type_of% @OMA.S_mo_427165.main := by
  obtain ⟨A, hA⟩ := BanakhBarrier.exists_irreducible_cube
  exact BanakhCover.exists_example BanakhBarrier.Cube
    ⟨A, hA.1, hA.1.isCompact, hA.not_small⟩
