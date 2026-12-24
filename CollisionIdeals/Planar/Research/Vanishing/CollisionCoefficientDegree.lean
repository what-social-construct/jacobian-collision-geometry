import CollisionIdeals.Planar.Research.Vanishing.CoefficientCurveBoundary

/-!
# Generic degree and coefficient denominator curves

For a fixed complex planar Keller map, whole-plane finite étale rigidity
identifies the existence of a coefficient denominator curve with generic
degree greater than one. A prime divisor of the degree of the marked normal
closure suffices to detect this case.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

/-- The index of the pole coefficient already forces generic degree greater
than one. This direction follows from the degree of the characteristic polynomial. -/
theorem planar_one_lt_genericDegree_of_collisionCoefficientCurve
    {F : PlanarPolynomialMap} {hKeller : IsPlanarKeller F} {i : Fin 2} {j : ℕ}
    {h : PolynomialImageAlgebra F} {p : PrimeSpectrum (PolynomialImageAlgebra F)}
    (H : PlanarCollisionCoefficientCurve F hKeller i j h p) :
    1 < planarGenericDegree F := by
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  letI : FiniteDimensional K L := polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  have hj := H.index_lt
  rw [planarGenericRightCollisionCharpoly_eq_map,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective,
    LinearMap.charpoly_natDegree] at hj
  exact lt_of_le_of_lt H.index_pos hj

/-- A coefficient denominator curve exists precisely in generic degree greater
than one. Rigidity enters through the affine obstruction/curve criterion. -/
theorem planar_exists_collisionCoefficientCurve_iff_one_lt_genericDegree
    (hRigidity : AffinePlaneFiniteEtaleRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    (∃ i j h p, PlanarCollisionCoefficientCurve F hKeller i j h p) ↔
      1 < planarGenericDegree F := by
  constructor
  · rintro ⟨i, j, h, p, H⟩
    exact planar_one_lt_genericDegree_of_collisionCoefficientCurve H
  · intro hDegree
    apply (planarObstructionIdeal_ne_bot_iff_exists_collisionCoefficientCurve hRigidity F hKeller).1
    intro hzero
    have hone := (planarObstructionIdeal_eq_bot_iff_genericDegree_eq_one F hKeller).1 hzero
    omega

/-- A prime divisor of the marked normal-closure degree forces a coefficient
denominator curve. The prime may be coprime to the marked source degree. -/
theorem planar_exists_collisionCoefficientCurve_of_prime_dvd_normalClosureDegree
    (hRigidity : AffinePlaneFiniteEtaleRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    {N : Type} [Field N] [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalClosureData F N) {ℓ : ℕ} (hPrime : ℓ.Prime)
    (hDiv : ℓ ∣ Module.finrank (PolynomialMapBaseFunctionField F) N) :
    ∃ i j h p, PlanarCollisionCoefficientCurve F hKeller i j h p := by
  apply (planar_exists_collisionCoefficientCurve_iff_one_lt_genericDegree hRigidity F hKeller).2
  letI := D.finiteIntermediate
  have hpos : 0 < planarGenericDegree F := Module.finrank_pos
  by_contra! hle
  have hOne : planarGenericDegree F = 1 := by omega
  have hTrivial := D.extensionTrivial_of_intermediateExtensionTrivial
    (polynomialFunctionFieldExtensionTrivial_of_finrank_eq_one F hOne)
  have hNormalOne : Module.finrank (PolynomialMapBaseFunctionField F) N = 1 := by
    simpa using (D.extensionEquivBase hTrivial).toLinearEquiv.finrank_eq.symm
  rw [hNormalOne] at hDiv
  exact hPrime.ne_one (Nat.dvd_one.mp hDiv)

end CollisionIdeals.Planar
