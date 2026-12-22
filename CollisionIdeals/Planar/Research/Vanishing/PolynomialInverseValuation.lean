import CollisionIdeals.General.Automorphism.Criteria
import CollisionIdeals.General.Galois.CollisionVanishing
import CollisionIdeals.Planar.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Regularity of inverse coordinates at a source divisor

A polynomial left inverse expresses both source coordinates as polynomials
in the outputs. At any valuation that contains the constants and the two
output values, both source coordinates therefore belong to the valuation ring.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

open MvPolynomial

noncomputable section

/-- A polynomial inverse expression for each coordinate preserves regularity
at any valuation of the evaluation field. -/
theorem sourceCoordinates_mem_valuationSubring_of_hasPolynomialLeftInverse
    {F : PlanarPolynomialMap} (hF : HasPolynomialLeftInverse F)
    {N : Type*} [Field N] [Algebra ℂ N]
    (φ : PlanePolynomial →ₐ[ℂ] N) (V : ValuationSubring N)
    (hConstants : ∀ c : ℂ, algebraMap ℂ N c ∈ V)
    (hOutputs : ∀ j : Fin 2, φ (F j) ∈ V) (i : Fin 2) :
    φ (X i) ∈ V := by
  obtain ⟨G, hG⟩ := hF
  rw [← hG i, ← aeval_eq_bind₁, comp_aeval_apply]
  exact MvPolynomial.eval₂_mem (fun e _ => hConstants ((G i).coeff e)) hOutputs

/-- All conjugate source coordinates of a planar polynomial automorphism
are regular in any valuation ring containing the marked source local ring.
The statement applies in particular to every height-one source prime. -/
theorem conjugateCoordinates_mem_valuationSubring_of_isPolynomialAutomorphism_at_source
    {F : PlanarPolynomialMap} (hF : IsPolynomialAutomorphism F)
    {N : Type} [Field N] [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalClosureData F N) (Q : PrimeSpectrum PlanePolynomial)
    (V : ValuationSubring N)
    (hCenter : ∀ z ∈ Localization.subalgebra.ofField (PolynomialMapSourceFunctionField F)
      Q.asIdeal.primeCompl Q.asIdeal.primeCompl_le_nonZeroDivisors, D.embedding z ∈ V)
    (g : D.galoisGroup) (i : Fin 2) :
    g (D.embedding (algebraMap PlanePolynomial (PolynomialMapSourceFunctionField F)
      (X i))) ∈ V := by
  rw [polynomialConjugate_coordinate_eq_of_obstructionIdeal_eq_bot D
    (obstructionIdeal_eq_bot_of_isPolynomialAutomorphism hF) g i]
  exact hCenter _ (Subalgebra.algebraMap_mem _ (X i))

end

end CollisionIdeals.Planar
