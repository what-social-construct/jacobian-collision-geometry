import Mathlib.RingTheory.Adjoin.Polynomial
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Clearing a coordinate denominator

A polynomial expression in a source element over the base fraction field
gives a polynomial relation over the actual base after multiplying by one
nonzero base denominator.
-/

set_option autoImplicit false

namespace CollisionIdeals

open Polynomial

/-- If `y` is polynomial in `x` over the base fraction field, a nonzero
element of the base times `y` is polynomial in `x` over the base itself. -/
theorem exists_smul_eq_aeval_of_algebraMap_mem_adjoin_singleton
    {B A K L : Type*} [CommRing B] [IsDomain B] [CommRing A] [Field K] [Field L]
    [Algebra B K] [IsFractionRing B K] [Algebra A L] [IsFractionRing A L]
    [Algebra B A] [Algebra B L] [Algebra K L]
    [IsScalarTower B A L] [IsScalarTower B K L]
    (x y : A) (h : algebraMap A L y ∈ Algebra.adjoin K {algebraMap A L x}) :
    ∃ b : B, b ≠ 0 ∧ ∃ p : B[X], aeval x p = algebraMap B A b * y := by
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval K (algebraMap A L x) h
  obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors B) q
  let p := IsLocalization.integerNormalization (nonZeroDivisors B) q
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, p, ?_⟩
  apply IsFractionRing.injective A L
  calc
    algebraMap A L (aeval x p) = aeval (algebraMap A L x) p :=
      (aeval_algebraMap_apply L x p).symm
    _ = aeval (algebraMap A L x) (p.map (algebraMap B K)) :=
      (aeval_map_algebraMap K (algebraMap A L x) p).symm
    _ = aeval (algebraMap A L x) ((b : B) • q) := by rw [show p.map (algebraMap B K) = _ from hb]
    _ = algebraMap A L (algebraMap B A b * y) := by
      rw [← IsScalarTower.algebraMap_smul K, map_smul, hq, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply B K L, IsScalarTower.algebraMap_apply B A L]

end CollisionIdeals
