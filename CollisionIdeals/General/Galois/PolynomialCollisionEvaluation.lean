import CollisionIdeals.General.Galois.PolynomialCollisionPair
import CollisionIdeals.General.GenericFiber.FunctionField

/-!
# The polynomial collision evaluation over its image algebra

The existing ground-field evaluation is
`collisionLift (polynomialGaloisCollisionPair D 1 g)`.  This file only
packages that same map over the coordinate-image algebra, so that a later
generic base change can compare it with `genericCollisionFactorMap`.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

universe u

variable {k : Type u} [Field k] {n : ℕ}
variable {F : PolynomialSelfMap k n}
variable {N : Type u} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]

/-- Evaluation on the marked source sheet and its `g`-conjugate, as a
homomorphism over the coordinate-image algebra. -/
noncomputable def polynomialCollisionFactorOverImage
    (D : PolynomialNormalClosureData F N) (g : D.galoisGroup) :
    letI : Algebra (PolynomialImageAlgebra F) (CollisionRing F) :=
      polynomialImageCollisionAlgebra F
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    CollisionRing F →ₐ[PolynomialImageAlgebra F] N := by
  letI : Algebra (PolynomialImageAlgebra F) (CollisionRing F) :=
    polynomialImageCollisionAlgebra F
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra k N :=
    polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  let φ : CollisionRing F →ₐ[k] N :=
    collisionLift (polynomialGaloisCollisionPair D 1 g)
  refine { φ.toRingHom with commutes' := ?_ }
  intro b
  change φ (collisionLeft F (b : PolynomialSourceCoordinateRing k n)) =
    algebraMap (PolynomialImageAlgebra F) N b
  rw [← AlgHom.comp_apply, collisionLift_comp_left]
  change (polynomialConjugateSourceMapOverImage D 1)
    (b : PolynomialSourceCoordinateRing k n) =
      algebraMap (PolynomialImageAlgebra F) N b
  exact (polynomialConjugateSourceMapOverImage D 1).commutes b

/-- The image-algebra map is only a scalar-structure wrapper of the existing
ground-field collision evaluation; it has the same underlying function. -/
theorem polynomialCollisionFactorOverImage_apply
    (D : PolynomialNormalClosureData F N) (g : D.galoisGroup)
    (c : CollisionRing F) :
    letI : Algebra (PolynomialImageAlgebra F) (CollisionRing F) :=
      polynomialImageCollisionAlgebra F
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    letI : Algebra k N :=
      polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    polynomialCollisionFactorOverImage D g c =
      collisionLift (polynomialGaloisCollisionPair D 1 g) c := by
  rfl

@[simp] theorem polynomialCollisionFactorOverImage_left
    (D : PolynomialNormalClosureData F N) (g : D.galoisGroup)
    (a : PolynomialSourceCoordinateRing k n) :
    letI : Algebra (PolynomialImageAlgebra F) (CollisionRing F) :=
      polynomialImageCollisionAlgebra F
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    polynomialCollisionFactorOverImage D g (collisionLeft F a) =
      D.embedding (algebraMap (PolynomialSourceCoordinateRing k n)
        (PolynomialMapSourceFunctionField F) a) := by
  letI : Algebra (PolynomialImageAlgebra F) (CollisionRing F) :=
    polynomialImageCollisionAlgebra F
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra k N :=
    polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  rw [polynomialCollisionFactorOverImage_apply,
    ← AlgHom.comp_apply, collisionLift_comp_left]
  simp

@[simp] theorem polynomialCollisionFactorOverImage_right
    (D : PolynomialNormalClosureData F N) (g : D.galoisGroup)
    (a : PolynomialSourceCoordinateRing k n) :
    letI : Algebra (PolynomialImageAlgebra F) (CollisionRing F) :=
      polynomialImageCollisionAlgebra F
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    polynomialCollisionFactorOverImage D g (collisionRight F a) =
      g (D.embedding (algebraMap (PolynomialSourceCoordinateRing k n)
        (PolynomialMapSourceFunctionField F) a)) := by
  letI : Algebra (PolynomialImageAlgebra F) (CollisionRing F) :=
    polynomialImageCollisionAlgebra F
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra k N :=
    polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  rw [polynomialCollisionFactorOverImage_apply,
    ← AlgHom.comp_apply, collisionLift_comp_right]
  simp

end

end CollisionIdeals
