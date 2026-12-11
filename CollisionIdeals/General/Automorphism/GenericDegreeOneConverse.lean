import CollisionIdeals.General.Automorphism.GenericDegreeOne

/-!
# Generic degree one gives a trivial function-field extension

The converse to the degree-one implication in `GenericDegreeOne` is a
linear-algebra fact: the nonzero vector `1` spans a one-dimensional field
extension.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace CollisionIdeals

noncomputable section

universe u v

variable {R : Type u} [CommRing R] [IsDomain R]
variable {ι κ : Type v}

/-- If the induced function-field extension has degree one, its canonical
base-field embedding is surjective. -/
theorem polynomialFunctionFieldExtensionTrivial_of_finrank_eq_one
    (F : κ → SourceRing R ι)
    (hDegree : Module.finrank
      (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := R) (ι := ι)) = 1) :
    PolynomialFunctionFieldExtensionTrivial F := by
  let K := PolynomialBaseFunctionField F
  let L := PolynomialSourceFunctionField (R := R) (ι := ι)
  have hfin : Module.finrank K L = 1 := hDegree
  letI : FiniteDimensional K L :=
    FiniteDimensional.of_finrank_pos (by rw [hfin]; decide)
  intro z
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).mp hfin z
  exact ⟨c, by simpa [Algebra.smul_def] using hc⟩

end

end CollisionIdeals
