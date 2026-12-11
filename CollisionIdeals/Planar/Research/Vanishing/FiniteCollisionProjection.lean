import CollisionIdeals.General.GenericFiber.FunctionField
import CollisionIdeals.Planar.ExplicitSecant
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finiteness of the affine collision projection

The first collision projection is obtained by base change from the polynomial
source over its coordinate-image algebra. For a planar Keller map, the
explicit secant projector splits off the diagonal copy of the source, so
module-finiteness of the first projection can be tested on the residual ring.
-/

set_option autoImplicit false

namespace CollisionIdeals

open scoped TensorProduct

noncomputable section

/-- Finiteness of the polynomial source over its image base changes to
finiteness of the full affine collision algebra over the left source. -/
theorem planarCollisionRing_finite_left_of_source_finite
    (F : PlanarPolynomialMap) [Module.Finite (polynomialMapImageAlgebra F) PlanePolynomial] :
    letI : Algebra PlanePolynomial (CollisionRing F) := (collisionLeft F).toRingHom.toAlgebra
    Module.Finite PlanePolynomial (CollisionRing F) := by
  let B := polynomialMapImageAlgebra F
  let A := PlanePolynomial
  let C := CollisionRing F
  letI : Algebra B C := polynomialImageCollisionAlgebra F
  letI : Algebra A C := (collisionLeft F).toRingHom.toAlgebra
  let e : C ≃ₐ[A] A ⊗[B] A :=
    { (collisionImageTensorEquiv F).toRingEquiv with
      commutes' := fun a => collisionImageTensorEquiv_collisionLeft F a }
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- The diagonal summand is the left polynomial source. The explicit
secant projector therefore places the entire finiteness question on the
off-diagonal affine quotient. -/
theorem planarCollisionRing_finite_left_iff_offDiagonalRing_finite_left
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    letI : Algebra PlanePolynomial (CollisionRing F) := (collisionLeft F).toRingHom.toAlgebra
    letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
      ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
    Module.Finite PlanePolynomial (CollisionRing F) ↔
      Module.Finite PlanePolynomial (OffDiagonalRing F) := by
  obtain ⟨c, hc, hJ⟩ := hKeller
  let A := PlanePolynomial
  let C := CollisionRing F
  let O := OffDiagonalRing F
  letI : Algebra A C := (collisionLeft F).toRingHom.toAlgebra
  letI : Algebra A O := ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
  let q := Planar.ExplicitSecant.collisionProjector F c hc
  let split := collisionRingEquivDiagonalProdOffDiagonal F q
    (Planar.ExplicitSecant.collisionProjector_isProjector F c hc hJ)
  let e : C ≃ₐ[A] A × O :=
    { split.trans (diagonalQuotientEquiv.prodCongr (RingEquiv.refl O)) with
      commutes' := fun a => by
        apply Prod.ext
        · change diagonalEval (leftRename a) = a
          exact diagonalEval_leftRename a
        · rfl }
  constructor
  · intro h
    letI := h
    letI := Module.Finite.equiv e.toLinearEquiv
    exact Module.Finite.of_surjective (LinearMap.snd A A O) (fun z => ⟨(0, z), rfl⟩)
  · intro h
    letI := h
    exact Module.Finite.equiv e.symm.toLinearEquiv

end

end CollisionIdeals
