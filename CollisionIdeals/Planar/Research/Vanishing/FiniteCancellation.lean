import CollisionIdeals.Planar.Research.Vanishing.StrictCancellationTarget
import CollisionIdeals.Planar.Research.Vanishing.FiniteBoundary
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Source finiteness excludes the planar boundary-cancellation state

Module-finiteness of the polynomial source over its coordinate-image algebra
makes every conjugate source coordinate integral, hence regular at a centered
valuation ring. This excludes the source pole in the strict cancellation
state. Source finiteness is an explicit hypothesis; finiteness of the generic
field extension or of its normalization does not supply this hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial

private theorem image_mem_valuationSubring_of_finite
    {B A N : Type*} [CommRing B] [CommRing A] [Field N]
    [Algebra B A] [Algebra B N] [Module.Finite B A]
    (φ : A →ₐ[B] N) (V : ValuationSubring N)
    (hB : ∀ b : B, algebraMap B N b ∈ V) (a : A) : φ a ∈ V := by
  let f : B →+* V := (algebraMap B N).codRestrict V.toSubring hB
  letI : Algebra B V := f.toAlgebra
  letI : IsScalarTower B V N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : IsIntegral B (φ a) := (IsIntegral.of_finite B a).map φ
  have hiv : IsIntegral V (φ a) := hi.tower_top
  obtain ⟨x, hx⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)).mp hiv
  rw [← hx]
  exact x.property

section Boundary

variable {F : PlanarPolynomialMap} {N : Type} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]

@[reducible] local instance finiteCancellationBaseAlgebra :
    Algebra (PolynomialImageAlgebra F) N :=
  polynomialNormalExtensionBaseAlgebra (F := F) (N := N)

@[reducible] local instance finiteCancellationNormalizationCommRing :
    CommRing (PolynomialNormalizationInExtensionRing (F := F) (N := N)) :=
  Subalgebra.toCommRing (integralClosure (PolynomialImageAlgebra F) N)

/-- A finite planar source has regular conjugate polynomials in the actual
centered boundary valuation ring. No Keller or purity input is needed. -/
theorem conjugateSource_mem_boundaryValuationRing_of_source_finite
    [Module.Finite (PolynomialImageAlgebra F) PlanePolynomial]
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N))
    (g : D.cover.normalClosure.galoisGroup) (p : PlanePolynomial) :
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    polynomialConjugateSourceMap D.cover.normalClosure g p ∈
      (D.valuationAt E).valuationRing := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  have hB (b : PolynomialImageAlgebra F) :
      algebraMap (PolynomialImageAlgebra F) N b ∈ (D.valuationAt E).valuationRing := by
    obtain ⟨centerMap, hCenter, _⟩ := D.valuation_centered E
    let t : PolynomialNormalizationInExtensionRing (F := F) (N := N) :=
      ⟨algebraMap (PolynomialImageAlgebra F) N b, isIntegral_algebraMap⟩
    have h := (centerMap t).property
    rw [hCenter] at h
    exact h
  change polynomialConjugateSourceMapOverImage D.cover.normalClosure g p ∈ _
  exact image_mem_valuationSubring_of_finite
    (polynomialConjugateSourceMapOverImage D.cover.normalClosure g)
    (D.valuationAt E).valuationRing hB p

/-- Source finiteness excludes the actual strict positive boundary state,
by excluding its polar source coordinate. The source-finiteness hypothesis
is stronger than finiteness of the function-field extension. -/
theorem not_strictPositiveBoundaryCancellationAt_of_source_finite
    [Module.Finite (PolynomialImageAlgebra F) PlanePolynomial]
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N))
    (g : D.cover.normalClosure.galoisGroup) :
    ¬ StrictPositiveBoundaryCancellationAt D E g := by
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing :=
    (D.valuationAt E).topDiscrete
  let V := (D.valuationAt E).valuationRing
  let v := discreteValuationOfSubring V
  let φ := polynomialConjugateSourceMap D.cover.normalClosure g
  have hφ : Function.Injective φ :=
    g.injective.comp (D.cover.normalClosure.embedding.injective.comp
      (IsFractionRing.injective PlanePolynomial (PolynomialMapSourceFunctionField F)))
  intro h
  obtain ⟨i, hi⟩ := h.2.1
  have hPole : 1 < v (φ (X i)) :=
    (valuationCoordinateWeights_pos_iff v φ hφ i).mp hi
  have hRegular : φ (X i) ∈ V :=
    conjugateSource_mem_boundaryValuationRing_of_source_finite D E g (X i)
  exact (not_lt_of_ge ((discreteValuationOfSubring_le_one_iff V _).mpr hRegular)) hPole

end Boundary

/-- Keller finite separability supplies the finite normalization. The
displayed surjectivity transfers its module-finiteness to the planar source. -/
theorem planarSource_finite_of_normalizationToIntermediate_surjective
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hSurjective : Function.Surjective
      (normalizationToIntermediate
        (B := PolynomialImageAlgebra F) (A := PlanePolynomial)
        (E := PolynomialMapSourceFunctionField F))) :
    Module.Finite (PolynomialImageAlgebra F) PlanePolynomial := by
  letI := polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  letI := polynomialSourceFunctionField_isSeparable_of_isKeller F hKeller
  exact polynomialSource_finite_of_normalizationToIntermediate_surjective F hSurjective

/-- Surjectivity of the actual normalization-to-source map excludes the
strict boundary state, through the proved finite-normalization transfer. -/
theorem not_strictPositiveBoundaryCancellationAt_of_normalizationToIntermediate_surjective
    {F : PlanarPolynomialMap} {N : Type} [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    (hKeller : IsPlanarKeller F)
    (hSurjective : Function.Surjective
      (normalizationToIntermediate
        (B := PolynomialImageAlgebra F) (A := PlanePolynomial)
        (E := PolynomialMapSourceFunctionField F)))
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N))
    (g : D.cover.normalClosure.galoisGroup) :
    ¬ StrictPositiveBoundaryCancellationAt D E g := by
  letI := planarSource_finite_of_normalizationToIntermediate_surjective F hKeller hSurjective
  exact not_strictPositiveBoundaryCancellationAt_of_source_finite D E g

/-- The wired planar endpoint: finite normalization and surjectivity give
source finiteness, so the existing empty-boundary endgame proves vanishing.
Surjectivity and the two geometric literature inputs remain explicit. -/
theorem planarVanishing_of_normalizationToIntermediate_surjective
    (hPurity : BranchPurityA2)
    (hFiniteEtaleRigidity : AffinePlaneFiniteEtaleRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hSurjective : Function.Surjective
      (normalizationToIntermediate
        (B := PolynomialImageAlgebra F) (A := PlanePolynomial)
        (E := PolynomialMapSourceFunctionField F))) :
    obstructionIdeal F = ⊥ := by
  letI := planarSource_finite_of_normalizationToIntermediate_surjective F hKeller hSurjective
  exact planarVanishing_of_source_finite hPurity hFiniteEtaleRigidity hKeller

/-- The unrestricted planar vanishing statement follows from the exact
universal normalization-surjectivity premise, with no degree restriction.
This reduction does not assert that premise for every Keller map. -/
theorem planarVanishing_of_normalizationSurjectivity
    (hPurity : BranchPurityA2)
    (hFiniteEtaleRigidity : AffinePlaneFiniteEtaleRigidity)
    (hSurjective : ∀ (F : PlanarPolynomialMap), IsPlanarKeller F →
      Function.Surjective
        (normalizationToIntermediate
          (B := PolynomialImageAlgebra F) (A := PlanePolynomial)
          (E := PolynomialMapSourceFunctionField F))) :
    PlanarVanishing := by
  intro F hKeller
  exact planarVanishing_of_normalizationToIntermediate_surjective
    hPurity hFiniteEtaleRigidity F hKeller (hSurjective F hKeller)

end

end CollisionIdeals.Planar
