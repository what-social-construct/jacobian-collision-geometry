import CollisionIdeals.Planar.Research.Vanishing.BoundaryInitialResidue

/-!
# The strict positive-degree boundary-cancellation target

This file records a research target, not a proof of planar vanishing. The
state is tied to one actual ramified divisor of the finite normalization and
one inertia-moved conjugate sheet. Both target coordinates are regular in
that same DVR, while a source coordinate has a pole and both sharp weighted
target degrees are positive with strictly positive Jacobian defect.

The leading initial-form zeros are already derived in
`BoundaryInitialResidue`; they are not a polynomial leading-power identity.
The open exclusion below asks whether the *successive* cancellations needed
to keep both target values regular can occur at such a divisor. It covers
only the positive-positive strict branch. Other degree profiles remain
separate from this target and from `PlanarVanishing`.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial
open scoped WithZero

/-- The strict positive-positive cancellation state at an actual ramified
divisor. The inertia condition marks the moved sheet; all valuations and
regularity assertions use the same centered DVR. This is a predicate, not
an assertion that such a state exists. -/
def StrictPositiveBoundaryCancellationAt
    {F : PlanarPolynomialMap} {N : Type} [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N))
    (g : D.cover.normalClosure.galoisGroup) : Prop :=
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing :=
    (D.valuationAt E).topDiscrete
  let V := (D.valuationAt E).valuationRing
  let v := discreteValuationOfSubring V
  let φ := polynomialConjugateSourceMap D.cover.normalClosure g
  let w := valuationCoordinateWeights v φ
  (∃ σ : D.cover.normalClosure.galoisGroup,
    σ ∈ inertiaGroupAt (PolynomialMapBaseFunctionField F) V ∧
    σ ∉ D.cover.normalClosure.intermediateFixingSubgroup.map
      (MulAut.conj g).toMonoidHom) ∧
  (∃ i : Fin 2, 0 < w i) ∧
  (∀ j : Fin 2, φ (F j) ∈ V) ∧
  ∃ m n : ℤ,
    weightedTotalDegree' w (F 0) = (m : WithBot ℤ) ∧
    weightedTotalDegree' w (F 1) = (n : WithBot ℤ) ∧
    0 < m ∧ 0 < n ∧ w 0 + w 1 < m + n

/-- The proved part of the strict-case reduction: for an already selected
inertia-moved polar sheet, positivity of both sharp target degrees forces
strict defect. Centeredness supplies regularity of both target values.
This theorem does not assert that both degrees are positive. -/
theorem strictPositiveBoundaryCancellationAt_of_positive_degrees
    {F : PlanarPolynomialMap} {N : Type} [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (hKeller : IsPlanarKeller F)
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N))
    (g : D.cover.normalClosure.galoisGroup) :
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing :=
      (D.valuationAt E).topDiscrete
    let V := (D.valuationAt E).valuationRing
    let v := discreteValuationOfSubring V
    let φ := polynomialConjugateSourceMap D.cover.normalClosure g
    let w := valuationCoordinateWeights v φ
    (∃ σ : D.cover.normalClosure.galoisGroup,
      σ ∈ inertiaGroupAt (PolynomialMapBaseFunctionField F) V ∧
      σ ∉ D.cover.normalClosure.intermediateFixingSubgroup.map
        (MulAut.conj g).toMonoidHom) →
    (∃ i : Fin 2, 0 < w i) →
    ∀ m n : ℤ,
      weightedTotalDegree' w (F 0) = (m : WithBot ℤ) →
      weightedTotalDegree' w (F 1) = (n : WithBot ℤ) →
      0 < m → 0 < n → StrictPositiveBoundaryCancellationAt D E g := by
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing :=
    (D.valuationAt E).topDiscrete
  let V := (D.valuationAt E).valuationRing
  let v := discreteValuationOfSubring V
  let φ := polynomialConjugateSourceMap D.cover.normalClosure g
  let w := valuationCoordinateWeights v φ
  change (∃ σ : D.cover.normalClosure.galoisGroup,
      σ ∈ inertiaGroupAt (PolynomialMapBaseFunctionField F) V ∧
      σ ∉ D.cover.normalClosure.intermediateFixingSubgroup.map
        (MulAut.conj g).toMonoidHom) →
    (∃ i : Fin 2, 0 < w i) →
    ∀ m n : ℤ,
      weightedTotalDegree' w (F 0) = (m : WithBot ℤ) →
      weightedTotalDegree' w (F 1) = (n : WithBot ℤ) →
      0 < m → 0 < n → StrictPositiveBoundaryCancellationAt D E g
  intro hMoved hPole m n hPdeg hQdeg hm hn
  have hNe : m + n ≠ w 0 + w 1 :=
    not_boundary_balance_of_positive_degrees
      D hKeller E g hPole m n hPdeg hQdeg hm hn
  obtain ⟨c, hc, hJ⟩ := hKeller
  have hPbound : ∀ a ∈ (F 0).support, Finsupp.weight w a ≤ m :=
    fun a ha => weight_le_of_weightedTotalDegree'_eq_int w (F 0) hPdeg ha
  have hQbound : ∀ a ∈ (F 1).support, Finsupp.weight w a ≤ n :=
    fun a ha => weight_le_of_weightedTotalDegree'_eq_int w (F 1) hQdeg ha
  have hNonneg : w 0 + w 1 ≤ m + n :=
    jacobianDefect_nonneg_of_constant F c hc hJ w m n hPbound hQbound
  have hStrict : w 0 + w 1 < m + n := by omega
  exact ⟨hMoved, hPole,
    (fun j => conjugateTarget_mem_boundaryValuationRing D E g j),
    m, n, hPdeg, hQdeg, hm, hn, hStrict⟩

/-- Every actual ramified divisor supplies a moved polar sheet with regular
target values and finite sharp weighted degrees. On that selected sheet,
either a degree is nonpositive or the proved wrapper reaches the strict
positive-positive state. The theorem does not exclude either branch. -/
theorem exists_strict_or_nonpositive_at_ramified_divisor
    {F : PlanarPolynomialMap} {N : Type} [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (hKeller : IsPlanarKeller F)
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N)) :
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing :=
      (D.valuationAt E).topDiscrete
    let V := (D.valuationAt E).valuationRing
    let v := discreteValuationOfSubring V
    ∃ g σ : D.cover.normalClosure.galoisGroup,
      σ ∈ inertiaGroupAt (PolynomialMapBaseFunctionField F) V ∧
      σ ∉ D.cover.normalClosure.intermediateFixingSubgroup.map
        (MulAut.conj g).toMonoidHom ∧
      let φ := polynomialConjugateSourceMap D.cover.normalClosure g
      let w := valuationCoordinateWeights v φ
      (∃ i : Fin 2, 0 < w i) ∧
      (∀ j : Fin 2, φ (F j) ∈ V) ∧
      ∃ m n : ℤ,
        weightedTotalDegree' w (F 0) = (m : WithBot ℤ) ∧
        weightedTotalDegree' w (F 1) = (n : WithBot ℤ) ∧
        (0 < m ∨ 0 < n) ∧
        (m ≤ 0 ∨ n ≤ 0 ∨ StrictPositiveBoundaryCancellationAt D E g) := by
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing :=
    (D.valuationAt E).topDiscrete
  let V := (D.valuationAt E).valuationRing
  let v := discreteValuationOfSubring V
  obtain ⟨g, σ, hσ, hMoved, hPole, m, n, hPdeg, hQdeg, hPositive, _⟩ :=
    exists_boundary_weighted_initial_residue_certificate D hKeller E
  let φ := polynomialConjugateSourceMap D.cover.normalClosure g
  let w := valuationCoordinateWeights v φ
  refine ⟨g, σ, hσ, hMoved, hPole,
    (fun j => conjugateTarget_mem_boundaryValuationRing D E g j),
    m, n, hPdeg, hQdeg, hPositive, ?_⟩
  by_cases hm : 0 < m
  · by_cases hn : 0 < n
    · exact Or.inr (Or.inr
        (strictPositiveBoundaryCancellationAt_of_positive_degrees D hKeller E g
          ⟨σ, hσ, hMoved⟩ hPole m n hPdeg hQdeg hm hn))
    · exact Or.inr (Or.inl (le_of_not_gt hn))
  · exact Or.inl (le_of_not_gt hm)

/-- Open Keller-specific strict-case target. Defining this proposition adds
no axiom and supplies no proof of it. In particular, the existing boundary
certificate does not establish positivity of *both* target degrees. -/
def StrictHigherOrderCancellationExclusion : Prop :=
  ∀ (F : PlanarPolynomialMap) (N : Type) [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalizationDiagram (F := F) (N := N)),
    IsPlanarKeller F →
    ∀ (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N))
      (g : D.cover.normalClosure.galoisGroup),
      ¬ StrictPositiveBoundaryCancellationAt D E g

end

end CollisionIdeals.Planar
