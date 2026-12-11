import CollisionIdeals.General.Automorphism.GenericDegreeOneConverse
import CollisionIdeals.General.Keller.GenericFiniteness
import CollisionIdeals.Planar.Research.Vanishing.BirationalAutomorphism
import CollisionIdeals.Planar.Research.Vanishing.QuadraticParity

/-!
# The planar Jacobian implication in generic degree at most two

Generic degree two is impossible for a Keller map by the direct quadratic
parity theorem. In generic degree one, the marked function-field extension
is trivial, and the source/intersection criterion gives a polynomial
automorphism. This is a restricted result, not the unrestricted planar
Jacobian conjecture.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

/-- A planar Keller map of generic degree at most two has degree one. -/
theorem planarKeller_genericDegree_eq_one_of_le_two
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hDegree : planarGenericDegree F ≤ 2) :
    planarGenericDegree F = 1 := by
  letI : FiniteDimensional
      (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2)) :=
    polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  have hpos : 0 < planarGenericDegree F := by
    unfold planarGenericDegree
    exact Module.finrank_pos
  have hcase : planarGenericDegree F = 1 ∨ planarGenericDegree F = 2 := by
    omega
  rcases hcase with hOne | hTwo
  · exact hOne
  · exact False.elim ((planarGenericDegreeTwo_not_keller_by_parity F hTwo) hKeller)

/-- The Jacobian-conjecture implication holds for planar maps of generic
degree at most two. This does not address maps of higher generic degree. -/
theorem planarKeller_isPolynomialAutomorphism_of_genericDegree_le_two
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hDegree : planarGenericDegree F ≤ 2) :
    IsPolynomialAutomorphism F := by
  have hOne := planarKeller_genericDegree_eq_one_of_le_two F hKeller hDegree
  exact isPolynomialAutomorphism_of_isKeller_of_functionFieldExtensionTrivial
    F hKeller (polynomialFunctionFieldExtensionTrivial_of_finrank_eq_one F hOne)

end

end CollisionIdeals
