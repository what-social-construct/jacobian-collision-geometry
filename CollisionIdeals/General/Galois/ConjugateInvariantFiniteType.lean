import CollisionIdeals.General.Galois.ConjugateInvariants
import CollisionIdeals.General.Normalization.Finiteness
import Mathlib.RingTheory.Adjoin.Tower

/-!
# Finite type of the all-conjugate fixed algebra

The actual all-conjugate algebra is of finite type over the Noetherian
coordinate-image algebra and finite as a module over its fixed algebra.
Artin--Tate therefore makes that same fixed algebra of finite type over
the coordinate-image algebra. If the base maps onto the fixed algebra,
module-finiteness transfers to the all-conjugate algebra and to the original
polynomial source.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

universe u

private theorem finite_of_surjective_algebraMap
    (B I : Type*) [CommRing B] [CommRing I] [Algebra B I]
    (h : Function.Surjective (algebraMap B I)) : Module.Finite B I :=
  Module.Finite.of_surjective (Algebra.linearMap B I) h

private theorem finite_of_injective_algHom
    {B A E : Type*} [CommRing B] [CommRing A] [CommRing E]
    [Algebra B A] [Algebra B E] [IsNoetherianRing B] [Module.Finite B E]
    (f : A →ₐ[B] E) (hf : Function.Injective f) : Module.Finite B A :=
  Module.Finite.of_injective f.toLinearMap hf

variable {k : Type u} [Field k] {n : ℕ}
variable {F : PolynomialSelfMap k n}
variable {N : Type u} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Artin--Tate applied to the actual fixed subalgebra. This is finite
type over the coordinate-image algebra, not module-finiteness over it. -/
theorem polynomialConjugateInvariantAlgebra_finiteType
    (D : PolynomialNormalClosureData F N) :
    Algebra.FiniteType (PolynomialImageAlgebra F)
      (polynomialConjugateInvariantAlgebra D) := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI := polynomialImageAlgebra_isNoetherianRing F
  letI := polynomialConjugateAlgebra_finiteType D
  letI := polynomialConjugateAlgebra_finite_over_invariants D
  letI : IsScalarTower (PolynomialImageAlgebra F)
      (polynomialConjugateInvariantAlgebra D) (polynomialConjugateAlgebra D) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨fg_of_fg_of_fg (PolynomialImageAlgebra F)
    (polynomialConjugateInvariantAlgebra D) (polynomialConjugateAlgebra D)
    Algebra.FiniteType.out Module.Finite.fg_top
    (fun _ _ h => Subtype.ext h)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Surjectivity onto the fixed algebra transfers finite generation as a
module from the invariant algebra to the target ring. -/
theorem polynomialConjugateAlgebra_finite_of_invariantBase_surjective
    (D : PolynomialNormalClosureData F N)
    (hSurjective : Function.Surjective
      (algebraMap (PolynomialImageAlgebra F) (polynomialConjugateInvariantAlgebra D))) :
    Module.Finite (PolynomialImageAlgebra F) (polynomialConjugateAlgebra D) := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI := finite_of_surjective_algebraMap
    (PolynomialImageAlgebra F) (polynomialConjugateInvariantAlgebra D)
    hSurjective
  letI := polynomialConjugateAlgebra_finite_over_invariants D
  letI : IsScalarTower (PolynomialImageAlgebra F)
      (polynomialConjugateInvariantAlgebra D) (polynomialConjugateAlgebra D) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.trans (polynomialConjugateInvariantAlgebra D)
    (polynomialConjugateAlgebra D)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The marked polynomial source embeds in the all-conjugate algebra.
When the base maps onto the fixed algebra this inclusion exhibits the
source as a submodule of a finite module over a Noetherian ring. -/
theorem polynomialSource_finite_of_invariantBase_surjective
    (D : PolynomialNormalClosureData F N)
    (hSurjective : Function.Surjective
      (algebraMap (PolynomialImageAlgebra F) (polynomialConjugateInvariantAlgebra D))) :
    Module.Finite (PolynomialImageAlgebra F) (PolynomialSourceCoordinateRing k n) := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI := polynomialImageAlgebra_isNoetherianRing F
  letI := polynomialConjugateAlgebra_finite_of_invariantBase_surjective D hSurjective
  let f : PolynomialSourceCoordinateRing k n →ₐ[PolynomialImageAlgebra F]
      polynomialConjugateAlgebra D :=
    (polynomialConjugateSourceMapOverImage D 1).codRestrict
      (polynomialConjugateAlgebra D) (polynomialConjugateAlgebra_polynomial_mem D 1)
  apply finite_of_injective_algHom (B := PolynomialImageAlgebra F)
    (A := PolynomialSourceCoordinateRing k n) (E := polynomialConjugateAlgebra D) f
  intro x y hxy
  apply IsFractionRing.injective (PolynomialSourceCoordinateRing k n)
    (PolynomialMapSourceFunctionField F)
  apply D.embedding.injective
  exact congrArg Subtype.val hxy

end

end CollisionIdeals
