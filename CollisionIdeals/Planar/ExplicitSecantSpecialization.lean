import CollisionIdeals.Planar.ExplicitSecant

/-!
# Specialization of one divided-difference column

The ordered planar secant uses the intermediate point `(y₀, x₁)`.
When the corresponding pair of coordinates agrees, its divided difference
is a partial derivative at the left endpoint in column zero and at the
right endpoint in column one. These identities hold in any target ring.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar.ExplicitSecant

open MvPolynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- If the first input coordinates agree, the first divided difference
equals the first partial at the left endpoint. -/
theorem map_first_eq_leftRename_pderiv_of_diagonalGenerator_eq_zero
    (φ : PairRing R (Fin 2) →+* S) (p : SourceRing R (Fin 2))
    (h : φ (diagonalGenerator (R := R) 0) = 0) :
    φ (first p) = φ (leftRename (pderiv 0 p)) := by
  have hx : φ (X (Sum.inl (0 : Fin 2))) = φ (X (Sum.inr (0 : Fin 2))) := by
    simpa only [diagonalGenerator, map_sub, sub_eq_zero] using h
  induction p using MvPolynomial.induction_on' with
  | monomial v r =>
      rw [show first (monomial v r) = firstCoefficient v r by
        rw [first, sum_monomial_eq]
        simp [firstCoefficient]]
      rw [firstCoefficient, map_mul, map_mul, map_pow, map_powDifferenceFactor,
        ← hx, powDifferenceFactor_self, pderiv_zero_monomial_fin_two]
      simp only [map_mul, map_nsmul, map_pow, leftRename_C, leftRename_X]
  | add p q hp hq =>
      simp only [first_add, map_add, hp, hq]

/-- If the second input coordinates agree, the second divided difference
equals the second partial at the right endpoint. -/
theorem map_second_eq_rightRename_pderiv_of_diagonalGenerator_eq_zero
    (φ : PairRing R (Fin 2) →+* S) (p : SourceRing R (Fin 2))
    (h : φ (diagonalGenerator (R := R) 1) = 0) :
    φ (second p) = φ (rightRename (pderiv 1 p)) := by
  have hx : φ (X (Sum.inl (1 : Fin 2))) = φ (X (Sum.inr (1 : Fin 2))) := by
    simpa only [diagonalGenerator, map_sub, sub_eq_zero] using h
  induction p using MvPolynomial.induction_on' with
  | monomial v r =>
      rw [show second (monomial v r) = secondCoefficient v r by
        rw [second, sum_monomial_eq]
        simp [secondCoefficient]]
      rw [secondCoefficient, map_mul, map_mul, map_pow, map_powDifferenceFactor,
        hx, powDifferenceFactor_self, pderiv_one_monomial_fin_two]
      simp only [map_mul, map_nsmul, map_pow, rightRename_C, rightRename_X]
  | add p q hp hq =>
      simp only [second_add, map_add, hp, hq]

end

end CollisionIdeals.Planar.ExplicitSecant
