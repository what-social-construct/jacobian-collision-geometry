module

public import CollisionIdeals.Planar.OffDiagonalComponents

@[expose] public section

/-!
# The full planar collision ideal

The diagonal prime and the primes of the affine first-colon residual
account for the collision ideal in the polynomial pair ring. A marked
primitive element indexes the residual primes by the irreducible
factors of its marked residual polynomial.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

/-- The affine collision ideal is the intersection of its diagonal prime and
all residual component primes, including an empty residual family in degree one. -/
theorem planarCollisionIdeal_eq_diagonal_inf_iInf_factorPrimes
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (pb : PowerBasis (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))) :
    let J := collisionOffDiagonalIdeal F
    let e := planarOffDiagonalMinimalPrimesEquivMonicFactors F hKeller pb
    collisionIdeal F = diagonalIdeal (R := ℂ) (ι := Fin 2) ⊓
      ⨅ f, (e.symm f).val.comap (Ideal.Quotient.mk J) := by
  obtain ⟨q, hq⟩ := exists_collisionOffDiagonalProjector_of_isPlanarKeller F hKeller
  exact (collisionIdeal_eq_diagonalIdeal_inf_collisionOffDiagonalIdeal F q hq).trans
    (congrArg (diagonalIdeal (R := ℂ) (ι := Fin 2) ⊓ ·)
      (planarCollisionOffDiagonalIdeal_eq_iInf_factorPrimes F hKeller pb))

end

end CollisionIdeals
