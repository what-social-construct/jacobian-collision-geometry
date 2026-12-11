import CollisionIdeals.General.Galois.PolynomialCollisionImage
import CollisionIdeals.General.Galois.ConjugateInvariantField
import CollisionIdeals.General.Galois.ConjugateInvariantFiniteType
import CollisionIdeals.General.Keller.ConjugateInvariantSource
import CollisionIdeals.Planar.Basic
import CollisionIdeals.Planar.Research.Vanishing.FiniteCollisionProjection

/-!
# Descent from integral right coordinates in the affine collision ring

Evaluate a collision on the marked sheet and any conjugate sheet. A monic
relation for a right coordinate over the left polynomial ring then holds
for that coordinate on every conjugate sheet. Normality of the marked
polynomial ring and the Keller source-intersection theorem give descent
of every element of the fixed algebra to the target.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial

/-- Two monic relations in the affine collision ring suffice to identify the
fixed algebra with the target. The coefficients may be arbitrary polynomials
in the marked left coordinates. -/
theorem invariantBase_surjective_of_collisionRight_isIntegral
    {F : PlanarPolynomialMap} {N : Type} [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    [Algebra.IsSeparable (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F)
    (hRight : letI : Algebra PlanePolynomial (CollisionRing F) :=
        (collisionLeft F).toRingHom.toAlgebra
      ∀ i : Fin 2, IsIntegral PlanePolynomial (collisionRight F (X i))) :
    Function.Surjective (algebraMap (PolynomialImageAlgebra F)
      (polynomialConjugateInvariantAlgebra D)) := by
  letI : Algebra PlanePolynomial (CollisionRing F) := (collisionLeft F).toRingHom.toAlgebra
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra PlanePolynomial N :=
    (polynomialConjugateSourceMapOverImage D 1).toRingHom.toAlgebra
  have hIntegral (x : N) (hx : x ∈ polynomialConjugateAlgebra D) :
      IsIntegral PlanePolynomial x := by
    refine Algebra.adjoin_induction (p := fun x _ => IsIntegral PlanePolynomial x)
      ?_ ?_ (fun _ _ _ _ => IsIntegral.add) (fun _ _ _ _ => IsIntegral.mul) hx
    · rintro _ ⟨⟨g, i⟩, rfl⟩
      have hi := (hRight i).map (polynomialCollisionFactorOverSource D g)
      change IsIntegral PlanePolynomial
        (polynomialCollisionFactorOverImage D g (collisionRight F (X i))) at hi
      rw [polynomialCollisionFactorOverImage_right] at hi
      exact hi
    · intro b
      rw [← (polynomialConjugateSourceMapOverImage D 1).commutes b]
      exact isIntegral_algebraMap
  intro z
  apply (polynomialConjugateInvariantAlgebra_mem_source_iff_mem_base D hKeller z).mp
  obtain ⟨t, ht⟩ :=
    (polynomialConjugateInvariantAlgebra_mem_iff_baseField D z.val).mp z.property
  let e : PolynomialMapSourceFunctionField F →ₐ[PlanePolynomial] N :=
    { D.embedding.toRingHom with commutes' := fun _ => rfl }
  let s := algebraMap (PolynomialMapBaseFunctionField F) (PolynomialMapSourceFunctionField F) t
  have hs : e s = (z.val : N) := (D.embedding.commutes t).trans ht
  have hi : IsIntegral PlanePolynomial s :=
    (isIntegral_algHom_iff e e.injective).mp (hs ▸ hIntegral _ z.val.property)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨a, (congrArg e ha).trans hs⟩

variable {F : PlanarPolynomialMap} {N : Type} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]
variable [Algebra.IsSeparable (PolynomialMapBaseFunctionField F) N]

private theorem subalgebra_eq_bot_iff_surjective_of_equiv
    {B K I : Type*} [CommRing B] [CommRing K] [CommRing I] [Algebra B K] [Algebra B I]
    (S : Subalgebra B K) (e : S ≃ₐ[B] I) :
    S = ⊥ ↔ Function.Surjective (algebraMap B I) := by
  constructor
  · intro h z
    obtain ⟨b, hb⟩ := Algebra.mem_bot.mp (h.le (e.symm z).property)
    refine ⟨b, e.symm.injective ?_⟩
    rw [e.symm.commutes]
    exact Subtype.ext hb
  · intro h
    apply bot_unique
    intro x hx
    let t : S := ⟨x, hx⟩
    obtain ⟨b, hb⟩ := h (e t)
    have he : algebraMap B S b = t :=
      e.injective ((e.commutes b).trans hb)
    exact Algebra.mem_bot.mpr ⟨b, congrArg (fun a : S => (a : K)) he⟩

/-- Inside the target field, the bottom subalgebra is the image of the target
ring. The fixed-field comparison identifies this equality with surjectivity. -/
theorem conjugateIntersection_eq_bot_iff_invariantBase_surjective
    (D : PolynomialNormalClosureData F N) :
    polynomialConjugateInvariantBaseAlgebra D = ⊥ ↔
      Function.Surjective (algebraMap (PolynomialImageAlgebra F)
        (polynomialConjugateInvariantAlgebra D)) := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra (PolynomialImageAlgebra F) (polynomialConjugateAlgebra D) :=
    Subalgebra.algebra (polynomialConjugateAlgebra D)
  letI : Algebra (PolynomialImageAlgebra F) (polynomialConjugateInvariantAlgebra D) :=
    Subalgebra.algebra (polynomialConjugateInvariantAlgebra D)
  exact subalgebra_eq_bot_iff_surjective_of_equiv
    (polynomialConjugateInvariantBaseAlgebra D) (polynomialConjugateInvariantBaseEquiv D)

/-- A criterion for the actual intersection in the target function field.
The two right coordinates satisfy monic equations over the left source in
the affine collision ring exactly when the intersection equals the base. -/
theorem conjugateIntersection_eq_bot_iff_collisionRight_isIntegral
    (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F) :
    letI : Algebra PlanePolynomial (CollisionRing F) := (collisionLeft F).toRingHom.toAlgebra
    polynomialConjugateInvariantBaseAlgebra D = ⊥ ↔
      ∀ i : Fin 2, IsIntegral PlanePolynomial (collisionRight F (X i)) := by
  letI : Algebra PlanePolynomial (CollisionRing F) := (collisionLeft F).toRingHom.toAlgebra
  rw [conjugateIntersection_eq_bot_iff_invariantBase_surjective D]
  constructor
  · intro h
    letI := polynomialSource_finite_of_invariantBase_surjective D h
    letI := planarCollisionRing_finite_left_of_source_finite F
    exact fun i => IsIntegral.of_finite PlanePolynomial (collisionRight F (X i))
  · exact invariantBase_surjective_of_collisionRight_isIntegral D hKeller

/-- The explicit secant splitting reduces the intersection criterion to
module-finiteness of the off-diagonal quotient over the left plane. -/
theorem conjugateIntersection_eq_bot_iff_offDiagonal_finite_left
    (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F) :
    letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
      ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
    polynomialConjugateInvariantBaseAlgebra D = ⊥ ↔
      Module.Finite PlanePolynomial (OffDiagonalRing F) := by
  letI : Algebra PlanePolynomial (CollisionRing F) := (collisionLeft F).toRingHom.toAlgebra
  letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
    ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
  rw [← planarCollisionRing_finite_left_iff_offDiagonalRing_finite_left F hKeller]
  constructor
  · intro h
    letI := polynomialSource_finite_of_invariantBase_surjective D
      ((conjugateIntersection_eq_bot_iff_invariantBase_surjective D).mp h)
    exact planarCollisionRing_finite_left_of_source_finite F
  · intro h
    letI := h
    exact (conjugateIntersection_eq_bot_iff_collisionRight_isIntegral D hKeller).mpr
      (fun i => IsIntegral.of_finite PlanePolynomial (collisionRight F (X i)))

end

end CollisionIdeals.Planar
