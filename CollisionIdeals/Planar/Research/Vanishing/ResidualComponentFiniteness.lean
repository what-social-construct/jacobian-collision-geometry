import CollisionIdeals.Planar.OffDiagonalComponents
import CollisionIdeals.Planar.Research.Vanishing.AffineCollisionCriterion
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Finiteness on the affine planar residual components

A reduced Noetherian algebra embeds in the finite product of the coordinate
rings of its irreducible components. Over the left polynomial source this
makes module-finiteness equivalent to finiteness of each individual residual
component. The marked residual polynomial labels these components in every
generic degree, including the empty family in degree one.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

private abbrev quotientFiniteOver (A S : Type*) [CommRing A] [CommRing S] [Algebra A S]
    (P : Ideal S) : Prop := Module.Finite A (S ⧸ P)

private theorem finite_iff_finite_minimalPrime_quotients
    (A S : Type*) [CommRing A] [CommRing S] [Algebra A S]
    [IsNoetherianRing A] [IsNoetherianRing S] [IsReduced S] :
    Module.Finite A S ↔ ∀ P : minimalPrimes S, Module.Finite A (S ⧸ P.val) := by
  classical
  constructor
  · intro h P
    letI := h
    exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ A P.val).toLinearMap
      (Ideal.Quotient.mkₐ_surjective A P.val)
  · intro h
    letI : Finite (minimalPrimes S) := minimalPrimes.finite_of_isNoetherianRing S
    letI := h
    let f : S →ₗ[A] ((P : minimalPrimes S) → S ⧸ P.val) :=
      LinearMap.pi fun P => (Ideal.Quotient.mkₐ A P.val).toLinearMap
    apply Module.Finite.of_injective f
    intro x y hxy
    have hmem : x - y ∈ sInf (minimalPrimes S) := by
      apply Ideal.mem_sInf.mpr
      intro P hP
      exact Ideal.Quotient.eq.mp (congrFun hxy (⟨P, hP⟩ : minimalPrimes S))
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
    change x - y ∈ nilradical S at hmem
    rw [nilradical_eq_zero] at hmem
    exact sub_eq_zero.mp hmem

/-- Finiteness of the closed subscheme cut out by a residual ideal under
projection to the left polynomial source. -/
abbrev planarResidualQuotientFiniteOverLeft (F : PlanarPolynomialMap)
    (P : Ideal (OffDiagonalRing F)) : Prop :=
  letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
    ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
  quotientFiniteOver PlanePolynomial (OffDiagonalRing F) P

/-- The off-diagonal algebra is finite over the left plane exactly when all
its affine irreducible components are finite over that plane. -/
theorem planarOffDiagonal_finite_left_iff_minimalPrimes_finite
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
      ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
    Module.Finite PlanePolynomial (OffDiagonalRing F) ↔
      ∀ P : minimalPrimes (OffDiagonalRing F), planarResidualQuotientFiniteOverLeft F P.val := by
  letI : IsReduced (OffDiagonalRing F) := planarOffDiagonalRing_isReduced F hKeller
  letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
    ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
  exact finite_iff_finite_minimalPrime_quotients PlanePolynomial (OffDiagonalRing F)

/-- The marked monic residual factors index the affine components in the
componentwise finiteness criterion. -/
theorem planarOffDiagonal_finite_left_iff_factorComponents_finite
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (pb : PowerBasis (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))) :
    letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
      ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
    let e := planarOffDiagonalMinimalPrimesEquivMonicFactors F hKeller pb
    Module.Finite PlanePolynomial (OffDiagonalRing F) ↔
      ∀ f, planarResidualQuotientFiniteOverLeft F (e.symm f).val := by
  letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
    ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
  let e := planarOffDiagonalMinimalPrimesEquivMonicFactors F hKeller pb
  refine (planarOffDiagonal_finite_left_iff_minimalPrimes_finite F hKeller).trans ⟨?_, ?_⟩
  · exact fun h f => h (e.symm f)
  · intro h P
    obtain ⟨f, rfl⟩ := e.symm.surjective P
    exact h f

/-- Finite étale rigidity converts finiteness on every affine residual
component into vanishing. The converse follows from the invariant-base
intersection and requires no rigidity input. -/
theorem planarObstructionIdeal_eq_bot_iff_factorComponents_finite
    (hRigidity : AffinePlaneFiniteEtaleRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (pb : PowerBasis (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))) :
    letI : Algebra PlanePolynomial (OffDiagonalRing F) :=
      ((collisionToOffDiagonal F).comp (collisionLeft F)).toRingHom.toAlgebra
    let e := planarOffDiagonalMinimalPrimesEquivMonicFactors F hKeller pb
    obstructionIdeal F = ⊥ ↔
      ∀ f, planarResidualQuotientFiniteOverLeft F (e.symm f).val := by
  let D := polynomialCanonicalNormalClosureData F hKeller
  exact (planarObstructionIdeal_eq_bot_iff_conjugateIntersection hRigidity D hKeller).trans
    ((conjugateIntersection_eq_bot_iff_offDiagonal_finite_left D hKeller).trans
      (planarOffDiagonal_finite_left_iff_factorComponents_finite F hKeller pb))

end

end CollisionIdeals.Planar
