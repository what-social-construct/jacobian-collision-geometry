import CollisionIdeals.General.Keller.Normalization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Square units in Keller coordinate algebras

For a Keller polynomial self-map over an algebraically closed field, the
coordinate-image algebra is a polynomial ring. Every unit of that ring is a
constant, hence a square. This is the coefficient-field input for quadratic
UFD parity arguments.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

private theorem mvPolynomial_unit_isSquare_of_isAlgClosed
    {k : Type*} [Field k] [IsAlgClosed k] {ι : Type*}
    (u : (MvPolynomial ι k)ˣ) :
    IsSquare (u : MvPolynomial ι k) := by
  obtain ⟨c, -, hc⟩ :=
    MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self c
  refine ⟨MvPolynomial.C z, ?_⟩
  rw [hc, hz, map_mul]

/-- Every unit of the coordinate-image algebra of a Keller map over an
algebraically closed field is a square. -/
theorem polynomialImageAlgebra_unit_isSquare_of_isKeller
    {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (F : PolynomialSelfMap k n) (hKeller : IsKeller F)
    (u : (PolynomialImageAlgebra F)ˣ) :
    IsSquare (u : PolynomialImageAlgebra F) := by
  let e : MvPolynomial (Fin n) k ≃ₐ[k] PolynomialImageAlgebra F :=
    AlgEquiv.ofInjective (coordinateAlgHom F)
      (coordinateAlgHom_injective_of_isKeller F hKeller)
  let v : (MvPolynomial (Fin n) k)ˣ := u.map e.symm.toRingHom
  have hv : IsSquare (v : MvPolynomial (Fin n) k) :=
    mvPolynomial_unit_isSquare_of_isAlgClosed v
  have := hv.map e.toRingHom
  change IsSquare (e (e.symm (u : PolynomialImageAlgebra F))) at this
  simpa using this

end

end CollisionIdeals
