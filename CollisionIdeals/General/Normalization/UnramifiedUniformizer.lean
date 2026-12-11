import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# A visible unramified prime gives a local uniformizer

This is the local ideal-theoretic bridge needed by the quadratic parity
argument. It refers to the actual source local ring, not the normal closure.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

/-- If an unramified source prime lies over the principal base prime `(b)`,
then `b` becomes a uniformizer in the source DVR at that prime. -/
theorem unramified_prime_generator_is_uniformizer
    {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.EssFiniteType B A]
    (q : Ideal A) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)]
    [IsDiscreteValuationRing (Localization.AtPrime q)]
    (b : B) (hcontract : q.under B = Ideal.span {b})
    (hunram : Algebra.IsUnramifiedAt B q) :
    Irreducible (algebraMap B (Localization.AtPrime q) b) := by
  have hmax :=
    ((Algebra.isUnramifiedAt_iff_map_eq B (q.under B) q).mp hunram).2
  rw [hcontract, Ideal.map_span, Set.image_singleton] at hmax
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax.symm

end

end CollisionIdeals
