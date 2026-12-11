import CollisionIdeals.General.ResidualCollision.GenericBaseChange
import CollisionIdeals.Planar.OffDiagonalSecantRank
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# A denominator for the ordered rank-zero locus

If the second source coordinate is a polynomial in the first with
coefficients in the target image after clearing a denominator `b`, then
`b` vanishes in every quotient imposing rank zero. This is conditional
on the supplied polynomial identity, not a primitive-coordinate theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial
open ExplicitSecant

private theorem comp_image_eq_of_apply_coordinates_eq
    {T : Type*} [CommRing T] [Algebra ℂ T]
    (F : PlanarPolynomialMap) (f g : PlanePolynomial →ₐ[ℂ] T)
    (h : ∀ i : Fin 2, f (F i) = g (F i)) :
    f.toRingHom.comp (algebraMap (polynomialMapImageAlgebra F) PlanePolynomial) =
      g.toRingHom.comp (algebraMap (polynomialMapImageAlgebra F) PlanePolynomial) := by
  have hcomp : f.comp (coordinateAlgHom F) = g.comp (coordinateAlgHom F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, coordinateAlgHom_X] using h i
  apply RingHom.ext
  intro d
  obtain ⟨q, hq⟩ := d.2
  change f (d : PlanePolynomial) = g (d : PlanePolynomial)
  rw [← hq]
  exact AlgHom.congr_fun hcomp q

/-- A target-image coefficient clearing the identity for the second
coordinate is zero on the scheme cut out by the four secant entries. -/
theorem offDiagonal_image_eq_zero_of_secant_entries_zero_of_aeval
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (b : polynomialMapImageAlgebra F) (p : Polynomial (polynomialMapImageAlgebra F))
    (hp : Polynomial.aeval (X (0 : Fin 2) : PlanePolynomial) p =
      (b : PlanePolynomial) * X 1)
    (J : Ideal (OffDiagonalRing F))
    (hJ : let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
      ∀ i : Fin 2, π (first (F i)) ∈ J ∧ π (second (F i)) ∈ J) :
    letI : Algebra (polynomialMapImageAlgebra F) (OffDiagonalRing F) :=
      polynomialImageOffDiagonalAlgebra F
    Ideal.Quotient.mk J (algebraMap (polynomialMapImageAlgebra F) (OffDiagonalRing F) b) = 0 := by
  let B := polynomialMapImageAlgebra F
  let O := OffDiagonalRing F
  let T := O ⧸ J
  letI : Algebra B O := polynomialImageOffDiagonalAlgebra F
  let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
  let q := Ideal.Quotient.mk J
  let φ : PairRing ℂ (Fin 2) →ₐ[ℂ] T :=
    (Ideal.Quotient.mkₐ ℂ J).comp (Ideal.Quotient.mkₐ ℂ (collisionOffDiagonalIdeal F))
  let l := φ.comp leftRename
  let r := φ.comp rightRename
  let z := φ.comp cornerRename
  have hZero (i : Fin 2) : φ (first (F i)) = 0 ∧ φ (second (F i)) = 0 :=
    ⟨Ideal.Quotient.eq_zero_iff_mem.mpr (hJ i).1,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJ i).2⟩
  have hZr (i : Fin 2) : z (F i) = r (F i) := by
    have h := congrArg φ (cornerRename_sub_rightRename (F i))
    simpa only [z, r, AlgHom.comp_apply, map_sub, map_mul, (hZero i).2, zero_mul,
      sub_eq_zero] using h
  have hLz (i : Fin 2) : l (F i) = z (F i) := by
    have h := congrArg φ (leftRename_sub_cornerRename (F i))
    simpa only [l, z, AlgHom.comp_apply, map_sub, map_mul, (hZero i).1, zero_mul,
      sub_eq_zero] using h
  have hBaseZr := comp_image_eq_of_apply_coordinates_eq F z r hZr
  have hBaseLz := comp_image_eq_of_apply_coordinates_eq F l z hLz
  have hX0 : z (X 0) = r (X 0) := by
    simp only [z, r, AlgHom.comp_apply, cornerRename_X_zero, rightRename_X]
  have hX1 : z (X 1) - r (X 1) = q (π (diagonalGenerator 1)) := by
    change φ (cornerRename (X 1)) - φ (rightRename (X 1)) = φ (diagonalGenerator 1)
    simp only [diagonalGenerator, cornerRename_X_one, rightRename_X, map_sub]
  have heval : z (Polynomial.aeval (X (0 : Fin 2) : PlanePolynomial) p) =
      r (Polynomial.aeval (X (0 : Fin 2) : PlanePolynomial) p) := by
    let a : B →+* PlanePolynomial := algebraMap B PlanePolynomial
    change z.toRingHom (p.eval₂ a (X 0)) = r.toRingHom (p.eval₂ a (X 0))
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    change p.eval₂ (z.toRingHom.comp a) (z (X 0)) =
      p.eval₂ (r.toRingHom.comp a) (r (X 0))
    rw [show z.toRingHom.comp a = r.toRingHom.comp a from hBaseZr, hX0]
  rw [hp, map_mul, map_mul] at heval
  have hbZr : z (b : PlanePolynomial) = r (b : PlanePolynomial) :=
    RingHom.congr_fun hBaseZr b
  have hbLz : l (b : PlanePolynomial) = z (b : PlanePolynomial) :=
    RingHom.congr_fun hBaseLz b
  rw [← hbZr] at heval
  have hprod : z (b : PlanePolynomial) * q (π (diagonalGenerator 1)) = 0 := by
    rw [← hX1, mul_sub, sub_eq_zero]
    exact heval
  have hunit : IsUnit (q (π (diagonalGenerator 1))) :=
    offDiagonal_coordinateDifferences_isUnit_of_secant_entries_zero F hKeller J hJ 1
  change l (b : PlanePolynomial) = 0
  rw [hbLz]
  exact hunit.mul_right_cancel (hprod.trans (zero_mul _).symm)

end

end CollisionIdeals.Planar
