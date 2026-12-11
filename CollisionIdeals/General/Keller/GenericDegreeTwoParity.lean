import CollisionIdeals.General.Galois.QuadraticSquareRoot
import CollisionIdeals.General.Galois.OddFactorLocalization
import CollisionIdeals.General.Keller.DivisorVisibility
import CollisionIdeals.General.Keller.PolynomialImageUnits
import CollisionIdeals.General.Normalization.DivisorialValuation
import CollisionIdeals.General.Normalization.QuadraticDVRParity
import CollisionIdeals.General.Normalization.QuadraticUFDParity
import CollisionIdeals.General.Normalization.UnramifiedUniformizer
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Generic degree two is incompatible with the Keller condition

The quadratic squareclass has an odd base divisor. A visible unramified
source divisor above it retains odd order, contradicting its square root in
the source function field. The argument does not depend on ambient dimension.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CollisionIdeals

noncomputable section

/-- An odd base factor cannot become a square in the source function field
of a complex Keller map. The contradiction takes place at an actual visible
source divisor, not at a divisor of the normal closure. -/
theorem no_square_of_visible_odd_factor_general
    {n : ℕ} (F : PolynomialSelfMap ℂ n) (hKeller : IsKeller F)
    (π r t : PolynomialImageAlgebra F) (m : ℕ)
    (hπ : Irreducible π) (hr : ¬ π ∣ r)
    (hFactor : t = π ^ (2 * m + 1) * r)
    (z : PolynomialMapSourceFunctionField F)
    (hz : z ^ 2 =
      algebraMap (PolynomialImageAlgebra F)
        (PolynomialMapSourceFunctionField F) t) : False := by
  classical
  let B := PolynomialImageAlgebra F
  let A := SourceRing ℂ (Fin n)
  let L := PolynomialMapSourceFunctionField F
  letI : Algebra.FiniteType B A := polynomialSource_finiteType_overImage F
  let e := (AlgEquiv.ofInjective (coordinateAlgHom F)
    (coordinateAlgHom_injective_of_isKeller F hKeller)).toMulEquiv
  letI : UniqueFactorizationMonoid B :=
    MulEquiv.uniqueFactorizationMonoid e inferInstance
  obtain ⟨q, hq, hcontract, hunram⟩ :=
    exists_visible_source_divisor_of_isKeller F hKeller π hπ.prime
  letI : q.asIdeal.IsPrime := q.isPrime
  let R := Localization.AtPrime q.asIdeal
  letI : IsDiscreteValuationRing R := heightOne_isDiscreteValuationRing q hq
  have hπR : Irreducible (algebraMap B R π) :=
    unramified_prime_generator_is_uniformizer q.asIdeal π hcontract hunram
  obtain ⟨u, hu⟩ :=
    exists_unit_odd_factor_atPrime q.asIdeal π r t m hcontract hr hFactor
  have hBL (b : B) :
      algebraMap B L b = algebraMap A L (algebraMap B A b) := by
    rfl
  have hloc :
      z ^ 2 = algebraMap R L ((algebraMap B R π) ^ (2 * m + 1) * (u : R)) := by
    calc
      z ^ 2 = algebraMap B L t := hz
      _ = algebraMap A L (algebraMap B A t) := hBL t
      _ = algebraMap R L (algebraMap A R (algebraMap B A t)) :=
        IsScalarTower.algebraMap_apply A R L _
      _ = algebraMap R L ((algebraMap B R π) ^ (2 * m + 1) * (u : R)) := by
        rw [hu]
        rfl
  exact no_square_eq_odd_uniformizer_mul_unit
    (algebraMap B R π) hπR u m z hloc

/-- A complex polynomial Keller map cannot have function-field degree two,
in any ambient dimension. -/
theorem polynomialGenericDegreeTwo_not_keller_by_parity
    {n : ℕ} (F : PolynomialSelfMap ℂ n)
    (hDegree : Module.finrank
      (PolynomialMapBaseFunctionField F)
      (PolynomialMapSourceFunctionField F) = 2) :
    ¬ IsKeller F := by
  classical
  intro hKeller
  let B := PolynomialImageAlgebra F
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  let e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] B :=
    AlgEquiv.ofInjective (coordinateAlgHom F)
      (coordinateAlgHom_injective_of_isKeller F hKeller)
  letI : UniqueFactorizationMonoid B :=
    MulEquiv.uniqueFactorizationMonoid e.toMulEquiv inferInstance
  have hfin : Module.finrank K L = 2 := hDegree
  letI : FiniteDimensional K L :=
    FiniteDimensional.of_finrank_pos (by rw [hfin]; decide)
  obtain ⟨α, d, hSquare, hNonsquare, _⟩ :=
    exists_quadratic_square_root K L hfin
  have hdnsq : ¬ IsSquare d := by
    rintro ⟨x, hx⟩
    exact hNonsquare ⟨x, by simpa only [pow_two] using hx.symm⟩
  obtain ⟨a, b, hb, hfrac, p, hOdd⟩ :=
    exists_odd_factor_of_not_square_fraction
      (R := B) (K := K)
      (polynomialImageAlgebra_unit_isSquare_of_isKeller F hKeller) d hdnsq
  have hd0 : d ≠ 0 := by
    intro hd
    exact hdnsq (hd ▸ IsSquare.zero)
  have ha : a ≠ 0 := by
    intro ha
    apply hd0
    rw [ha, map_zero, zero_div] at hfrac
    exact hfrac
  obtain ⟨π, r, m, hπ, hFactor, hr⟩ :=
    exists_odd_power_factor_of_odd_bcount (a * b) (mul_ne_zero ha hb) p hOdd
  have hbL : algebraMap B L b ≠ 0 := by
    simpa only [map_zero] using
      (polynomialMapImageAlgebraToFunctionField_injective F).ne hb
  have hfracL : algebraMap K L d =
      algebraMap B L a / algebraMap B L b := by
    rw [hfrac, map_div₀,
      ← IsScalarTower.algebraMap_apply B K L,
      ← IsScalarTower.algebraMap_apply B K L]
  have hField : (α * algebraMap B L b) ^ 2 =
      algebraMap B L (a * b) := by
    calc
      (α * algebraMap B L b) ^ 2 =
          α ^ 2 * (algebraMap B L b) ^ 2 := mul_pow _ _ _
      _ = (algebraMap B L a / algebraMap B L b) *
          (algebraMap B L b) ^ 2 := by rw [hSquare, hfracL]
      _ = algebraMap B L (a * b) := by
        rw [map_mul, pow_two, ← mul_assoc, div_mul_cancel₀ _ hbL]
  exact no_square_of_visible_odd_factor_general F hKeller π r (a * b) m
    hπ hr hFactor (α * algebraMap B L b) hField

end

end CollisionIdeals
