import CollisionIdeals.General.Keller.GenericDegreeTwoParity
import CollisionIdeals.Planar.GenericDegreeTwo.FunctionField

/-!
# Planar specialization of the quadratic parity exclusion

The general visible-divisor argument excludes generic degree two in every
complex ambient dimension. This file records its planar form beside the
existing rigidity-based degree-two API without changing that API.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

/-- A planar Keller map cannot have generic function-field degree two. -/
theorem planarGenericDegreeTwo_not_keller_by_parity
    (F : PlanarPolynomialMap)
    (hDegree : planarGenericDegree F = 2) :
    ¬ IsPlanarKeller F :=
  polynomialGenericDegreeTwo_not_keller_by_parity F hDegree

end

end CollisionIdeals
