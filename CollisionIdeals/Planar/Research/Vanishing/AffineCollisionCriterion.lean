import CollisionIdeals.Planar.Research.Vanishing.CollisionIntegrality
import CollisionIdeals.Planar.Research.Vanishing.FiniteCancellation
import CollisionIdeals.Planar.Research.Vanishing.FiniteSeparableComparison
import CollisionIdeals.Planar.Research.Vanishing.InvariantBaseJacobianConjecture

/-!
# The affine intersection and the planar vanishing criterion

The source-finiteness criterion is algebraic. The direction from the
invariant-base condition to collision vanishing uses finite étale
rigidity on the normalization of the target plane.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

variable {F : PlanarPolynomialMap} {N : Type} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]
variable [Algebra.IsSeparable (PolynomialMapBaseFunctionField F) N]

/-- Finiteness of the polynomial source over its image is equivalent to
equality of the all-conjugate intersection with the image ring. -/
theorem conjugateIntersection_eq_bot_iff_source_finite
    (D : PolynomialNormalClosureData F N) :
    polynomialConjugateInvariantBaseAlgebra D = ⊥ ↔
      Module.Finite (PolynomialImageAlgebra F) PlanePolynomial := by
  rw [conjugateIntersection_eq_bot_iff_invariantBase_surjective D]
  constructor
  · exact polynomialSource_finite_of_invariantBase_surjective D
  · intro hFinite
    letI := hFinite
    exact invariantBase_surjective_of_source_finite D

/-- Collision vanishing puts every fixed element in the marked source.
Source intersection then identifies the target inside its fraction field. -/
theorem conjugateIntersection_eq_bot_of_obstructionIdeal_eq_bot
    (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F)
    (hVanishing : obstructionIdeal F = ⊥) :
    polynomialConjugateInvariantBaseAlgebra D = ⊥ :=
  (conjugateIntersection_eq_bot_iff_invariantBase_surjective D).mpr
    ((polynomialConjugateInvariantAlgebra_source_regular_iff_surjective D hKeller).mp
      (polynomialConjugateInvariantAlgebra_source_regular_of_obstructionIdeal_eq_bot D hVanishing))

/-- Finite étale rigidity supplies the intersection-to-vanishing direction. -/
theorem planarObstructionIdeal_eq_bot_iff_conjugateIntersection
    (hRigidity : AffinePlaneFiniteEtaleRigidity)
    (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F) :
    obstructionIdeal F = ⊥ ↔ polynomialConjugateInvariantBaseAlgebra D = ⊥ :=
  ⟨conjugateIntersection_eq_bot_of_obstructionIdeal_eq_bot D hKeller, fun h =>
    Research.planarVanishing_of_invariantBase_surjective hRigidity D hKeller
      ((conjugateIntersection_eq_bot_iff_invariantBase_surjective D).mp h)⟩

/-- The canonical invariant-base assertion is equivalent to full JC(2)
under affine-plane finite étale rigidity alone. -/
theorem planarInvariantBase_iff_jacobianConjecture_of_finiteEtaleRigidity
    (hRigidity : AffinePlaneFiniteEtaleRigidity) :
    PlanarInvariantBase ↔ PlanarJacobianConjecture := by
  refine ⟨?_, planarInvariantBase_of_jacobianConjecture⟩
  intro hBase F hKeller
  exact (planarPolynomialAutomorphism_iff_obstructionIdeal_eq_bot_of_isKeller F hKeller).mpr
    (Research.planarVanishing_of_invariantBase_surjective hRigidity
      (polynomialCanonicalNormalClosureData F hKeller) hKeller (hBase F hKeller))

end

end CollisionIdeals.Planar
