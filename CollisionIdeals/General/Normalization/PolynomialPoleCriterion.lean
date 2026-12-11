import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Leading coefficients of polynomial relations at a pole

An equation over a valuation ring whose leading coefficient is a unit can
be made monic. Its roots are integral, hence regular in that valuation ring.
Consequently, a pole forces the leading coefficient of every polynomial
relation with regular coefficients to be a nonunit.

This is the local algebraic test needed for a primitive eliminant of a
selected collision coordinate. It does not construct that eliminant or
derive a unit leading coefficient from the Keller condition.
-/

set_option autoImplicit false

namespace CollisionIdeals

open Polynomial

universe u v w

variable {R : Type u} {Γ₀ : Type v} {O : Type w}
variable [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
variable [CommRing O] [Algebra O R]

/-- The leading coefficient times any root of a regular-coefficient
polynomial is itself valuation-regular. In multiplicative notation this is
`v(a_d) * v(x) ≤ 1`; thus a larger pole forces a smaller leading-coefficient
value. -/
theorem valuation_le_one_leadingCoeff_mul_root
    {v : Valuation R Γ₀} (hv : Valuation.Integers v O)
    (f : Polynomial O) (x : R)
    (hRoot : f.eval₂ (algebraMap O R) x = 0) :
    v (algebraMap O R f.leadingCoeff * x) ≤ 1 := by
  by_cases hf : f = 0
  · simp [hf]
  have hIntegral : IsIntegral O (algebraMap O R f.leadingCoeff * x) := by
    refine ⟨f.integralNormalization, f.monic_integralNormalization hf, ?_⟩
    apply Polynomial.integralNormalization_eval₂_eq_zero (algebraMap O R) hRoot
    intro a ha
    exact hv.hom_inj (by simpa using ha)
  exact hv.isIntegral_iff_v_le_one.mp hIntegral

/-- A root of a polynomial relation with unit leading coefficient is
regular in the valuation ring of the relation's coefficients. -/
theorem valuation_le_one_of_root_of_isUnit_leadingCoeff
    {v : Valuation R Γ₀} (hv : Valuation.Integers v O)
    (f : Polynomial O) (x : R)
    (hLead : IsUnit f.leadingCoeff)
    (hRoot : f.eval₂ (algebraMap O R) x = 0) :
    v x ≤ 1 := by
  have hIntegral : IsIntegral O x := by
    refine ⟨hLead.unit⁻¹ • f,
      monic_of_isUnit_leadingCoeff_inv_smul hLead, ?_⟩
    simp only [Units.smul_def, eval₂_smul, hRoot, mul_zero]
  exact hv.isIntegral_iff_v_le_one.mp hIntegral

/-- If a root has a pole, no regular-coefficient relation for it can have
a unit leading coefficient. -/
theorem not_isUnit_leadingCoeff_of_root_pole
    {v : Valuation R Γ₀} (hv : Valuation.Integers v O)
    (f : Polynomial O) (x : R)
    (hPole : 1 < v x)
    (hRoot : f.eval₂ (algebraMap O R) x = 0) :
    ¬ IsUnit f.leadingCoeff := by
  intro hLead
  exact (not_le_of_gt hPole)
    (valuation_le_one_of_root_of_isUnit_leadingCoeff hv f x hLead hRoot)

end CollisionIdeals
