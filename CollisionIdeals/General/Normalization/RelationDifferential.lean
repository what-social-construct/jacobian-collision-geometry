import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Differentiating an actual polynomial relation

The relation need not be monic or be the minimal polynomial over the
coefficient ring. This applies to a cleared primitive coordinate relation
even when the source coordinate is not integral over that ring.

The cancellation test uses an additive subgroup of the ambient module,
so it applies to a valuation lattice without assuming the evaluated
derivative is a scalar in the valuation ring.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

variable {k B A M : Type*}
  [CommRing k] [CommRing B] [CommRing A] [AddCommGroup M]
  [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  [Module k M] [Module B M] [Module A M] [IsScalarTower B A M]

/-- Differentiate the base coefficients and then evaluate at the source element. -/
def relationCoefficientTerm (d : Derivation k A M) (z : A) (H : Polynomial B) : M :=
  PolynomialModule.eval z ((d.compAlgebraMap B).mapCoeffs H)

theorem relationCoefficientTerm_add_derivative_smul_eq_zero
    (d : Derivation k A M) (z : A) (H : Polynomial B)
    (hH : Polynomial.aeval z H = 0) :
    relationCoefficientTerm d z H + Polynomial.aeval z H.derivative • d z = 0 := by
  have h := d.apply_aeval_eq z H
  rw [hH, map_zero] at h
  exact h.symm

/-- Nonzero derivative permits cancellation in the ambient module. The
coefficient term must be a derivative multiple of an element of the
specified lattice, not merely an element of that lattice. -/
theorem derivation_mem_iff_relationCoefficientTerm_divisible
    [IsDomain A] [Module.IsTorsionFree A M]
    (d : Derivation k A M) (z : A) (H : Polynomial B)
    (hH : Polynomial.aeval z H = 0)
    (hj : Polynomial.aeval z H.derivative ≠ 0) (Λ : AddSubgroup M) :
    d z ∈ Λ ↔ ∃ v ∈ Λ, Polynomial.aeval z H.derivative • v =
      relationCoefficientTerm d z H := by
  have h := relationCoefficientTerm_add_derivative_smul_eq_zero d z H hH
  have heq : Polynomial.aeval z H.derivative • d z =
      -relationCoefficientTerm d z H := eq_neg_of_add_eq_zero_right h
  constructor
  · intro hz
    refine ⟨-d z, Λ.neg_mem hz, ?_⟩
    rw [smul_neg, heq, neg_neg]
  · rintro ⟨v, hv, hν⟩
    have hcancel : Polynomial.aeval z H.derivative • d z =
        Polynomial.aeval z H.derivative • (-v) := by
      rw [smul_neg, hν, heq]
    have hz : d z = -v := smul_right_injective M hj hcancel
    rw [hz]
    exact Λ.neg_mem hv

end

end CollisionIdeals
