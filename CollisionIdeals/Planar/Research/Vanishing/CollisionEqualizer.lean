import CollisionIdeals.General.Galois.PolynomialCollisionEvaluation
import CollisionIdeals.General.Keller.SourceIntersection
import CollisionIdeals.Planar.Basic

/-!
# Descent of source polynomials through the planar collision ring

The two source maps to the affine collision ring agree on a polynomial exactly
when it lies in the coordinate-image algebra. Evaluating the collision
identity on conjugate sheets places the polynomial in the target field.
The source-intersection theorem then recovers a target polynomial.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

/-- The coordinate-image algebra is the equalizer of the two source maps
to the affine collision ring of a planar Keller map. -/
theorem collisionLeft_eq_collisionRight_iff_mem_imageAlgebra
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (a : PlanePolynomial) :
    collisionLeft F a = collisionRight F a ↔ a ∈ PolynomialImageAlgebra F := by
  constructor
  · intro h
    let K := PolynomialMapBaseFunctionField F
    let L := PolynomialMapSourceFunctionField F
    let N := PolynomialCanonicalNormalClosure F
    let D := polynomialCanonicalNormalClosureData F hKeller
    letI : FiniteDimensional K N := D.finiteNormal
    letI : IsGalois K N := polynomialCanonicalNormalClosure_isGalois F hKeller
    let x := algebraMap PlanePolynomial L a
    have hFixed : ∀ g : D.galoisGroup, g (D.embedding x) = D.embedding x := by
      intro g
      have heq := congrArg (polynomialCollisionFactorOverImage D g) h
      simpa only [polynomialCollisionFactorOverImage_left,
        polynomialCollisionFactorOverImage_right] using heq.symm
    obtain ⟨t, ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
      (F := K) (E := N) (D.embedding x)).mpr hFixed
    apply (polynomialSource_mem_range_baseField_iff_of_isKeller F hKeller a).mp
    exact ⟨t, D.embedding.injective ((D.embedding.commutes t).trans ht)⟩
  · intro ha
    letI := polynomialImageCollisionAlgebra F
    let b : PolynomialImageAlgebra F := ⟨a, ha⟩
    apply (collisionImageTensorEquiv F).injective
    rw [collisionImageTensorEquiv_collisionLeft, collisionImageTensorEquiv_collisionRight]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul
      (A := PlanePolynomial) (B := PlanePolynomial) b

end

end CollisionIdeals.Planar
