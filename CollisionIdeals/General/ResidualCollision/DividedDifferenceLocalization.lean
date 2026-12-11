import CollisionIdeals.General.ResidualCollision.DividedDifferenceCoprime
import CollisionIdeals.General.ResidualCollision.LocalizationRelPrime
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Localize the first variable of a bivariate divided difference

Reading `U` as the polynomial variable and `T` as a coefficient gives
`k[T,U] ≃ k[T][U]`. Localizing the coefficients at the nonzero elements
of `k[T]` preserves relative primality. The resulting ring `k(T)[U]`
is a PID, where relative primality yields a Bézout relation.
-/

set_option autoImplicit false

namespace CollisionIdeals

open Polynomial

noncomputable section

/-- The canonical passage from `k[T,U]` to `k(T)[U]`. -/
def bivariateLocalizeFirst (k : Type*) [CommRing k] :
    MvPolynomial (Fin 2) k →+* (FractionRing (k[X]))[X] :=
  (Polynomial.mapRingHom (algebraMap (k[X]) (FractionRing (k[X])))).comp
    (Polynomial.Bivariate.equivMvPolynomial k).symm.toRingEquiv.toRingHom

@[simp]
theorem bivariateLocalizeFirst_X_zero (k : Type*) [CommRing k] :
    bivariateLocalizeFirst k (MvPolynomial.X 0) =
      C (algebraMap (k[X]) (FractionRing (k[X])) X) := by
  change ((Polynomial.Bivariate.equivMvPolynomial k).symm (MvPolynomial.X 0)).map
    (algebraMap (k[X]) (FractionRing (k[X]))) = _
  rw [← Polynomial.Bivariate.equivMvPolynomial_C_X (R := k),
    AlgEquiv.symm_apply_apply, Polynomial.map_C]

@[simp]
theorem bivariateLocalizeFirst_X_one (k : Type*) [CommRing k] :
    bivariateLocalizeFirst k (MvPolynomial.X 1) = X := by
  change ((Polynomial.Bivariate.equivMvPolynomial k).symm (MvPolynomial.X 1)).map
    (algebraMap (k[X]) (FractionRing (k[X]))) = _
  rw [← Polynomial.Bivariate.equivMvPolynomial_X (R := k),
    AlgEquiv.symm_apply_apply, Polynomial.map_X]

/-- After localizing the first variable, coprime derivatives give an
actual Bézout relation for the two divided differences. -/
theorem isCoprime_localized_bivariateDividedDifference_of_derivative
    {k : Type*} [Field k] [CharZero k]
    (p q : k[X]) (h : IsCoprime p.derivative q.derivative) :
    IsCoprime (bivariateLocalizeFirst k (bivariateDividedDifference p))
      (bivariateLocalizeFirst k (bivariateDividedDifference q)) := by
  let R := (k[X])[X]
  let L := FractionRing (k[X])
  let S := L[X]
  letI : Algebra R S := Polynomial.algebra
  let M : Submonoid R := (nonZeroDivisors (k[X])).map Polynomial.C
  letI : IsLocalization M S := Polynomial.isLocalization _ L
  letI : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  let e := (Polynomial.Bivariate.equivMvPolynomial k).symm
  have hRel : IsRelPrime (e (bivariateDividedDifference p))
      (e (bivariateDividedDifference q)) := by
    intro d hdP hdQ
    have hp : e.symm d ∣ bivariateDividedDifference p := by
      simpa only [e.symm_apply_apply] using map_dvd e.symm hdP
    have hq : e.symm d ∣ bivariateDividedDifference q := by
      simpa only [e.symm_apply_apply] using map_dvd e.symm hdQ
    simpa only [e.apply_symm_apply] using
      (isRelPrime_bivariateDividedDifference_of_derivative p q h hp hq).map e
  have hInj : Function.Injective (algebraMap R S) :=
    Polynomial.map_injective (IsFractionRing.injective (k[X]) L)
  change IsCoprime (algebraMap R S (e (bivariateDividedDifference p)))
    (algebraMap R S (e (bivariateDividedDifference q)))
  exact (isRelPrime_algebraMap_of_isLocalization M hInj hRel).isCoprime

end

end CollisionIdeals
