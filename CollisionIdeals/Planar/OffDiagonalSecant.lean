import CollisionIdeals.Planar.ExplicitSecant
import Mathlib.Tactic.LinearCombination

/-!
# The secant rows on the affine off-diagonal quotient

The two coordinate differences are unimodular on the actual residual
quotient of a planar Keller map. The collision equations therefore force
both divided-difference rows to be multiples of the same row
`(-Δ₁, Δ₀)`. This holds before localization and descends to every affine
component quotient. It does not assert that the two row scalars have no
common zero.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

/-- The two differences have a Bézout identity in the actual affine
off-diagonal quotient, not merely after taking a fraction field. -/
theorem offDiagonal_coordinateDifferences_bezout
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
    ∃ u v : OffDiagonalRing F,
      u * π (diagonalGenerator 0) + v * π (diagonalGenerator 1) = 1 := by
  let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
  obtain ⟨q, hq⟩ := exists_collisionOffDiagonalProjector_of_isPlanarKeller F hKeller
  have htop := diagonal_sup_collisionOffDiagonalIdeal_eq_top F q hq
  have h1 := (Ideal.eq_top_iff_one _).mp htop
  obtain ⟨d, hd, z, hz, hdz⟩ := Submodule.mem_sup.mp h1
  rw [diagonalIdeal_fin_two_eq_span_pair, Ideal.mem_span_pair] at hd
  obtain ⟨u, v, huv⟩ := hd
  have hz0 : π z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hd1 : π d = 1 := by
    simpa only [map_add, hz0, add_zero, map_one] using congrArg π hdz
  refine ⟨π u, π v, ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, huv, hd1]

/-- Each divided-difference row kills the coordinate-difference vector
in the actual residual quotient. This identity only needs the collision
equations. -/
theorem offDiagonal_secant_row_eq_zero (F : PlanarPolynomialMap) (i : Fin 2) :
    let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
    π (ExplicitSecant.first (F i)) * π (diagonalGenerator 0) +
      π (ExplicitSecant.second (F i)) * π (diagonalGenerator 1) = 0 := by
  let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
  change π (ExplicitSecant.first (F i)) * π (diagonalGenerator 0) +
    π (ExplicitSecant.second (F i)) * π (diagonalGenerator 1) = 0
  rw [← map_mul, ← map_mul, ← map_add, ← ExplicitSecant.equation]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (collisionIdeal_le_collisionOffDiagonalIdeal F
      (Ideal.subset_span (Set.mem_range_self i)))

/-- The secant matrix factors as one column times `(-Δ₁, Δ₀)` on the
affine residual quotient. The coefficients are actual quotient elements.
Applying any quotient map gives the same factorization on a component. -/
theorem offDiagonal_secant_rows_factor
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
    ∃ t : Fin 2 → OffDiagonalRing F, ∀ i : Fin 2,
      π (ExplicitSecant.first (F i)) = -(t i * π (diagonalGenerator 1)) ∧
      π (ExplicitSecant.second (F i)) = t i * π (diagonalGenerator 0) := by
  let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
  let a := π (diagonalGenerator (R := ℂ) 0)
  let b := π (diagonalGenerator (R := ℂ) 1)
  obtain ⟨u, v, huv⟩ := offDiagonal_coordinateDifferences_bezout F hKeller
  change u * a + v * b = 1 at huv
  let t (i : Fin 2) :=
    u * π (ExplicitSecant.second (F i)) - v * π (ExplicitSecant.first (F i))
  refine ⟨t, fun i => ?_⟩
  let x := π (ExplicitSecant.first (F i))
  let y := π (ExplicitSecant.second (F i))
  have hRow : x * a + y * b = 0 := offDiagonal_secant_row_eq_zero F i
  change x = -((u * y - v * x) * b) ∧ y = (u * y - v * x) * a
  constructor
  · calc
      x = x * (u * a + v * b) := by rw [huv, mul_one]
      _ = -((u * y - v * x) * b) := by linear_combination u * hRow
  · calc
      y = y * (u * a + v * b) := by rw [huv, mul_one]
      _ = (u * y - v * x) * a := by linear_combination v * hRow

/-- The factorization also holds in the coordinate ring of a chosen
component (take `Q` to be its minimal prime), or any further quotient. -/
theorem offDiagonal_secant_rows_factor_quotient
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (Q : Ideal (OffDiagonalRing F)) :
    let π := (Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk (collisionOffDiagonalIdeal F))
    ∃ t : Fin 2 → OffDiagonalRing F ⧸ Q, ∀ i : Fin 2,
      π (ExplicitSecant.first (F i)) = -(t i * π (diagonalGenerator 1)) ∧
      π (ExplicitSecant.second (F i)) = t i * π (diagonalGenerator 0) := by
  obtain ⟨t, ht⟩ := offDiagonal_secant_rows_factor F hKeller
  refine ⟨fun i => Ideal.Quotient.mk Q (t i), fun i => ⟨?_, ?_⟩⟩
  · simpa only [map_neg, map_mul, RingHom.comp_apply] using
      congrArg (Ideal.Quotient.mk Q) (ht i).1
  · simpa only [map_mul, RingHom.comp_apply] using
      congrArg (Ideal.Quotient.mk Q) (ht i).2

end

end CollisionIdeals.Planar
