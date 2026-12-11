import CollisionIdeals.Planar.ExplicitSecant

/-!
# The intermediate point in the explicit planar secant

The two columns of the ordered telescoping divided difference represent
separate steps: from the left point to the corner given by the right first
coordinate and the left second coordinate, and then to the right point.
Both identities hold in the original polynomial pair ring.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar.ExplicitSecant

open MvPolynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- Put a polynomial in the first coordinate of the right point and the
second coordinate of the left point. -/
def cornerRename : SourceRing R (Fin 2) →ₐ[R] PairRing R (Fin 2) :=
  rename (fun i : Fin 2 => if i = 0 then Sum.inr i else Sum.inl i)

@[simp] theorem cornerRename_C (r : R) :
    cornerRename (C r) = C r := by
  simp [cornerRename]

@[simp] theorem cornerRename_X_zero :
    cornerRename (R := R) (X 0) = X (Sum.inr 0) := by
  simp [cornerRename]

@[simp] theorem cornerRename_X_one :
    cornerRename (R := R) (X 1) = X (Sum.inl 1) := by
  simp [cornerRename]

private theorem leftRename_sub_cornerRename_monomial (v : Fin 2 →₀ ℕ) (r : R) :
    leftRename (monomial v r) - cornerRename (monomial v r) =
      first (monomial v r) * diagonalGenerator (R := R) 0 := by
  rw [show first (monomial v r) = firstCoefficient v r by
        rw [first, sum_monomial_eq]
        simp [firstCoefficient], firstCoefficient, monomial_fin_two]
  simp only [map_mul, map_pow, leftRename_C, leftRename_X, cornerRename_C,
    cornerRename_X_zero, cornerRename_X_one]
  have hx := powDifferenceFactor_spec
    (A := PairRing R (Fin 2)) (X (Sum.inl 0)) (X (Sum.inr 0)) (v 0)
  calc
    _ = (C r : PairRing R (Fin 2)) *
          (X (Sum.inl 0) ^ v 0 - X (Sum.inr 0) ^ v 0) * X (Sum.inl 1) ^ v 1 := by ring
    _ = _ := by rw [hx]; simp only [diagonalGenerator]; ring

private theorem cornerRename_sub_rightRename_monomial (v : Fin 2 →₀ ℕ) (r : R) :
    cornerRename (monomial v r) - rightRename (monomial v r) =
      second (monomial v r) * diagonalGenerator (R := R) 1 := by
  rw [show second (monomial v r) = secondCoefficient v r by
        rw [second, sum_monomial_eq]
        simp [secondCoefficient], secondCoefficient, monomial_fin_two]
  simp only [map_mul, map_pow, rightRename_C, rightRename_X, cornerRename_C,
    cornerRename_X_zero, cornerRename_X_one]
  have hy := powDifferenceFactor_spec
    (A := PairRing R (Fin 2)) (X (Sum.inl 1)) (X (Sum.inr 1)) (v 1)
  calc
    _ = (C r : PairRing R (Fin 2)) * X (Sum.inr 0) ^ v 0 *
          (X (Sum.inl 1) ^ v 1 - X (Sum.inr 1) ^ v 1) := by ring
    _ = _ := by rw [hy]; simp only [diagonalGenerator]; ring

/-- The first column accounts for the step from the left point to the
corner. -/
theorem leftRename_sub_cornerRename (p : SourceRing R (Fin 2)) :
    leftRename p - cornerRename p = first p * diagonalGenerator (R := R) 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial v r => exact leftRename_sub_cornerRename_monomial v r
  | add p q hp hq =>
    simp only [map_add, first_add, add_mul]
    calc
      _ = (leftRename p - cornerRename p) + (leftRename q - cornerRename q) := by ring
      _ = _ := by rw [hp, hq]

/-- The second column accounts for the step from the corner to the right
point. -/
theorem cornerRename_sub_rightRename (p : SourceRing R (Fin 2)) :
    cornerRename p - rightRename p = second p * diagonalGenerator (R := R) 1 := by
  induction p using MvPolynomial.induction_on' with
  | monomial v r => exact cornerRename_sub_rightRename_monomial v r
  | add p q hp hq =>
    simp only [map_add, second_add, add_mul]
    calc
      _ = (cornerRename p - rightRename p) + (cornerRename q - rightRename q) := by ring
      _ = _ := by rw [hp, hq]

end

end CollisionIdeals.Planar.ExplicitSecant
