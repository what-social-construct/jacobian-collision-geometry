import CollisionIdeals.Planar.Research.Vanishing.AxisInjectivity
import CollisionIdeals.Planar.Research.Vanishing.PolynomialInverseValuation
import CollisionIdeals.Planar.Research.Vanishing.StrictCancellationTarget
import CollisionIdeals.Planar.Research.Vanishing.Ramification
import CollisionIdeals.General.Normalization.Construction
import CollisionIdeals.Planar.Research.Vanishing.FiniteSeparableComparison
import CollisionIdeals.Planar.Research.Vanishing.FiniteCancellation

/-!
# Coordinate-axis bounds at a polar sheet

Gwoździewicz, *Injectivity on one line*, Theorem 1.1
(https://arxiv.org/abs/alg-geom/9305008), supplies the explicit hypothesis
`CoordinateAxisInjectivityRigidity` over the complex numbers. Restriction
to an axis bounds the original weighted degrees on any sheet with a pole.
The ramification corollaries use the original target coordinates throughout.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial

/-- The coordinate-axis specialization of Gwoździewicz's one-line theorem. -/
def CoordinateAxisInjectivityRigidity : Prop :=
  ∀ (F : PlanarPolynomialMap), IsPlanarKeller F → ∀ i : Fin 2,
    Function.Injective (fun t : ℂ => fun j : Fin 2 =>
      (coordinateAxisRestriction i (F j)).eval t) → IsPolynomialAutomorphism F

/-- If a Keller map fails to be an automorphism, each output has weighted
degree at least twice the weight of any positive-weight axis. At least one
output has degree at least three times that weight. -/
theorem weightedDegrees_of_not_isPolynomialAutomorphism
    (hLine : CoordinateAxisInjectivityRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hNonauto : ¬ IsPolynomialAutomorphism F)
    (w : Fin 2 → ℤ) (i : Fin 2) (hi : 0 < w i) (m n : ℤ)
    (hm : weightedTotalDegree' w (F 0) = (m : WithBot ℤ))
    (hn : weightedTotalDegree' w (F 1) = (n : WithBot ℤ)) :
    2 * w i ≤ m ∧ 2 * w i ≤ n ∧ 3 * w i ≤ max m n := by
  have hAxis := fun h => hNonauto (hLine F hKeller i h)
  have hTwo (j : Fin 2) (d : ℤ)
      (hd : weightedTotalDegree' w (F j) = (d : WithBot ℤ)) : 2 * w i ≤ d := by
    by_contra! hsmall
    have h1 := coordinateAxisRestriction_natDegree_le_of_weightedDegree
      i w (F j) 1 d hi hd.le (by simpa using hsmall)
    exact hAxis (injective_on_coordinateAxis_of_component_natDegree_le_one F hKeller i j h1)
  refine ⟨hTwo 0 m hm, hTwo 1 n hn, ?_⟩
  by_contra! hsmall
  have hp := coordinateAxisRestriction_natDegree_le_of_weightedDegree
    i w (F 0) 2 m hi hm.le (by norm_num; omega)
  have hq := coordinateAxisRestriction_natDegree_le_of_weightedDegree
    i w (F 1) 2 n hi hn.le (by norm_num; omega)
  rcases coordinateAxisRestriction_quadratic_elimination i (F 0) (F 1) hp hq with h | ⟨a, ha⟩
  · exact hAxis (injective_on_coordinateAxis_of_component_natDegree_le_one F hKeller i 0 h)
  · apply hAxis
    apply injective_on_coordinateAxis_of_linear_combination_natDegree_le_one
      F hKeller i (-a) 1 (Or.inr one_ne_zero)
    simpa [MvPolynomial.algHom_C, sub_eq_add_neg, add_comm] using ha

/-- Bounds on the original outputs at a pole in any discrete valuation ring
with regular target values. The valuation can lie above an unramified prime. -/
theorem weightedDegrees_of_coordinate_pole
    (hLine : CoordinateAxisInjectivityRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    {N : Type*} [Field N] [Algebra ℂ N] (φ : PlanePolynomial →ₐ[ℂ] N)
    (hφ : Function.Injective φ) (V : ValuationSubring N) [IsDiscreteValuationRing V]
    (hGround : ∀ c : ℂ, algebraMap ℂ N c ∈ V)
    (hRegular : ∀ j : Fin 2, φ (F j) ∈ V) (i : Fin 2) (hPole : φ (X i) ∉ V) :
    let w := valuationCoordinateWeights (discreteValuationOfSubring V) φ
    ∀ m n : ℤ, weightedTotalDegree' w (F 0) = (m : WithBot ℤ) →
      weightedTotalDegree' w (F 1) = (n : WithBot ℤ) →
      2 * w i ≤ m ∧ 2 * w i ≤ n ∧ 3 * w i ≤ max m n := by
  intro w m n hm hn
  have hpos := (valuationCoordinateWeights_pos_iff (discreteValuationOfSubring V) φ hφ i).mpr
    (lt_of_not_ge (fun h => hPole ((discreteValuationOfSubring_le_one_iff V _).mp h)))
  apply weightedDegrees_of_not_isPolynomialAutomorphism hLine F hKeller _ w i hpos m n hm hn
  intro hAuto
  exact hPole (sourceCoordinates_mem_valuationSubring_of_hasPolynomialLeftInverse
    hAuto.hasPolynomialLeftInverse φ V hGround hRegular i)

/-- At a fixed prime of the left source, any conjugate coordinate outside
a discrete valuation ring containing that local ring forces the same degree bounds.
This includes all extensions of each height-one source valuation. -/
theorem weightedDegrees_of_conjugate_coordinate_pole_at_source
    (hLine : CoordinateAxisInjectivityRigidity)
    {F : PlanarPolynomialMap} (hKeller : IsPlanarKeller F)
    {N : Type} [Field N] [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalClosureData F N) (Q : PrimeSpectrum PlanePolynomial)
    (V : ValuationSubring N) [IsDiscreteValuationRing V]
    (hCenter : ∀ z ∈ Localization.subalgebra.ofField (PolynomialMapSourceFunctionField F)
      Q.asIdeal.primeCompl Q.asIdeal.primeCompl_le_nonZeroDivisors, D.embedding z ∈ V)
    (g : D.galoisGroup) (i : Fin 2) :
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    let φ := polynomialConjugateSourceMap D g
    let w := valuationCoordinateWeights (discreteValuationOfSubring V) φ
    φ (X i) ∉ V → ∀ m n : ℤ,
      weightedTotalDegree' w (F 0) = (m : WithBot ℤ) →
      weightedTotalDegree' w (F 1) = (n : WithBot ℤ) →
      2 * w i ≤ m ∧ 2 * w i ≤ n ∧ 3 * w i ≤ max m n := by
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  dsimp only
  intro hPole m n hm hn
  let φ := polynomialConjugateSourceMap D g
  have hφ : Function.Injective φ := g.injective.comp (D.embedding.injective.comp
    (IsFractionRing.injective PlanePolynomial (PolynomialMapSourceFunctionField F)))
  have hpos := (valuationCoordinateWeights_pos_iff (discreteValuationOfSubring V) φ hφ i).mpr
    (lt_of_not_ge (fun h => hPole ((discreteValuationOfSubring_le_one_iff V _).mp h)))
  apply weightedDegrees_of_not_isPolynomialAutomorphism hLine F hKeller _ _ i hpos m n hm hn
  intro hAuto
  exact hPole (conjugateCoordinates_mem_valuationSubring_of_isPolynomialAutomorphism_at_source
    hAuto D Q V hCenter g i)

/-- Every ramified divisor supplies a strict positive cancellation in the
original target frame. -/
theorem exists_strictPositiveBoundaryCancellationAt_of_ramified
    (hLine : CoordinateAxisInjectivityRigidity)
    {F : PlanarPolynomialMap} {N : Type} [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (hKeller : IsPlanarKeller F)
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N)) :
    ∃ g, StrictPositiveBoundaryCancellationAt D E g := by
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing := (D.valuationAt E).topDiscrete
  let V := (D.valuationAt E).valuationRing
  obtain ⟨g, σ, hσ, hMoved, ⟨i, hi⟩, m, n, hm, hn, _, _⟩ :=
    exists_boundary_weighted_initial_residue_certificate D hKeller E
  let φ := polynomialConjugateSourceMap D.cover.normalClosure g
  have hφ : Function.Injective φ := g.injective.comp (D.cover.normalClosure.embedding.injective.comp
    (IsFractionRing.injective PlanePolynomial (PolynomialMapSourceFunctionField F)))
  have hPole : φ (X i) ∉ V := fun h =>
    (not_lt_of_ge ((discreteValuationOfSubring_le_one_iff V _).mpr h))
      ((valuationCoordinateWeights_pos_iff _ φ hφ i).mp hi)
  have hGround (c : ℂ) : algebraMap ℂ N c ∈ V := ground_mem_boundaryValuationRing D E c
  obtain ⟨h0, h1, _⟩ := weightedDegrees_of_coordinate_pole hLine F hKeller φ hφ V
    hGround (conjugateTarget_mem_boundaryValuationRing D E g) i hPole m n hm hn
  have hTwice := mul_pos (by decide : (0 : ℤ) < 2) hi
  exact ⟨g, strictPositiveBoundaryCancellationAt_of_positive_degrees D hKeller E g
    ⟨σ, hσ, hMoved⟩ ⟨i, hi⟩ m n hm hn (hTwice.trans_le h0) (hTwice.trans_le h1)⟩

/-- The implication from the remaining strict cancellation exclusion uses
purity and finite étale rigidity on the canonical normal cover. -/
theorem planarVanishing_of_strictHigherOrderCancellationExclusion
    (hLine : CoordinateAxisInjectivityRigidity) (hPurity : BranchPurityA2)
    (hRigidity : AffinePlaneFiniteEtaleRigidity) (hExclude : StrictHigherOrderCancellationExclusion) :
    PlanarVanishing := by
  apply planarVanishing_of_canonicalNoCodimensionOneRamification hPurity hRigidity
  intro F hKeller
  let D := polynomialNormalizationDiagramOfCover (polynomialNormalizedCoverOfIsKeller F hKeller)
  intro q hq
  by_contra hRam
  let E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := PolynomialCanonicalNormalClosure F) :=
    ⟨q, hq, hRam⟩
  obtain ⟨g, hg⟩ := exists_strictPositiveBoundaryCancellationAt_of_ramified hLine D hKeller E
  exact hExclude F _ D hKeller E g hg

/-- An automorphism identifies its coordinate image with the whole source.
The resulting affine finiteness excludes a strict polar state. -/
theorem strictHigherOrderCancellationExclusion_of_planarJacobianConjecture
    (hJC : PlanarJacobianConjecture) : StrictHigherOrderCancellationExclusion := by
  intro F N _ _ D hKeller E g
  have hSurj : Function.Surjective (algebraMap (PolynomialImageAlgebra F) PlanePolynomial) := by
    intro x
    obtain ⟨p, hp⟩ := (hJC F hKeller).2 x
    exact ⟨⟨x, p, by simpa only [coordinateAlgHom, aeval_eq_bind₁] using hp⟩, rfl⟩
  letI : Module.Finite (PolynomialImageAlgebra F) PlanePolynomial :=
    Module.Finite.of_surjective (Algebra.linearMap (PolynomialImageAlgebra F) PlanePolynomial) hSurj
  exact not_strictPositiveBoundaryCancellationAt_of_source_finite D E g

/-- The original strict cancellation problem accounts for the entire
ramification route to JC(2) with the three stated literature inputs. -/
theorem strictHigherOrderCancellationExclusion_iff_planarJacobianConjecture
    (hLine : CoordinateAxisInjectivityRigidity) (hPurity : BranchPurityA2)
    (hRigidity : AffinePlaneFiniteEtaleRigidity) :
    StrictHigherOrderCancellationExclusion ↔ PlanarJacobianConjecture :=
  ⟨fun h => planarVanishing_iff_planarJacobianConjecture.mp
    (planarVanishing_of_strictHigherOrderCancellationExclusion hLine hPurity hRigidity h),
    strictHigherOrderCancellationExclusion_of_planarJacobianConjecture⟩

end

end CollisionIdeals.Planar
