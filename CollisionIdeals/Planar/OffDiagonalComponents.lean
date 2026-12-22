module

public import CollisionIdeals.General.ResidualCollision.GenericFiberComponents
public import CollisionIdeals.General.ResidualCollision.RootFactors
public import CollisionIdeals.Planar.OffDiagonalGeneric
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

/-!
# Irreducible components of the affine planar residual

The minimal primes of the actual affine first-colon residual correspond
to the monic irreducible divisors of the marked residual polynomial.
Flatness over the target coordinate image rules out vertical components;
the generic computation then labels every affine component. This does not
assert that the components exist, that their projection is finite, or that
the obstruction vanishes.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace CollisionIdeals

noncomputable section

open Polynomial
open scoped TensorProduct

attribute [local instance high] Algebra.toModule

/-- Every irreducible component of the planar off-diagonal residual
dominates the target: its generic point contracts to the zero ideal. -/
theorem planarOffDiagonalMinimalPrime_comap_eq_bot
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (Q : Ideal (OffDiagonalRing F)) (hQ : Q ∈ minimalPrimes (OffDiagonalRing F)) :
    let B := polynomialMapImageAlgebra F
    letI : Algebra B (OffDiagonalRing F) := polynomialImageOffDiagonalAlgebra F
    Q.comap (algebraMap B (OffDiagonalRing F)) = ⊥ := by
  let B := polynomialMapImageAlgebra F
  let O := OffDiagonalRing F
  letI : Algebra B O := polynomialImageOffDiagonalAlgebra F
  letI : Module.Flat B O := planarOffDiagonalRing_flat_over_image F hKeller
  exact minimalPrime_comap_eq_bot_of_flat (R := B) hQ

/-- Extend a minimal prime of the actual residual to the generic fiber,
then read its monic irreducible factor in the marked-root presentation. -/
def planarOffDiagonalMinimalPrimesEquivMonicFactors
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (pb : PowerBasis (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))) :
    minimalPrimes (OffDiagonalRing F) ≃
      {f : (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))[X] //
        f.Monic ∧ Irreducible f ∧ f ∣ minpolyDiv (PolynomialBaseFunctionField F) pb.gen} := by
  let B := polynomialMapImageAlgebra F
  let K := PolynomialBaseFunctionField F
  let L := PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2)
  let O := OffDiagonalRing F
  letI : Algebra B O := polynomialImageOffDiagonalAlgebra F
  letI : Module.Flat B O := planarOffDiagonalRing_flat_over_image F hKeller
  let T := K ⊗[B] O
  let p := minpolyDiv K pb.gen
  let D := AdjoinRoot p
  have hp : p.Monic := minpolyDiv_monic pb.isIntegral_gen
  let e : T ≃ₐ[K] D := planarGenericOffDiagonalEquivMarkedRoot F hKeller pb
  letI : Module.Finite K L := pb.finite
  letI : Module.Finite L D := hp.finite_adjoinRoot
  letI : Module.Finite K D := Module.Finite.trans L D
  letI : Module.Finite K T := Module.Finite.of_surjective
    e.symm.toLinearMap e.symm.surjective
  letI : IsArtinianRing T := IsArtinianRing.of_finite K T
  exact (flatGenericFiberMinimalPrimesEquiv B O).symm.trans
    ((artinianMinimalPrimesEquivPrimeSpectrum T).trans
      ((PrimeSpectrum.comapEquiv e.toRingEquiv).toEquiv.trans
        (adjoinRootPrimeSpectrumEquivMonicFactors p hp.ne_zero)))

/-- The affine residual scheme has exactly one irreducible component for
each monic irreducible factor of the marked residual polynomial. No
nonemptiness assumption is required (e.g., the degree-one residual). -/
def planarOffDiagonalComponentsEquivMonicFactors
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (pb : PowerBasis (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))) :
    irreducibleComponents (PrimeSpectrum (OffDiagonalRing F)) ≃
      {f : (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))[X] //
        f.Monic ∧ Irreducible f ∧ f ∣ minpolyDiv (PolynomialBaseFunctionField F) pb.gen} :=
  (minimalPrimes.equivIrreducibleComponents (OffDiagonalRing F)).symm.toEquiv.trans
    (planarOffDiagonalMinimalPrimesEquivMonicFactors F hKeller pb)

/-- The first-colon ideal is the intersection of the affine component
primes indexed by the monic irreducible factors. The ideals are pulled
back to the actual polynomial pair ring. -/
theorem planarCollisionOffDiagonalIdeal_eq_iInf_factorPrimes
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (pb : PowerBasis (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))) :
    let J := collisionOffDiagonalIdeal F
    let e := planarOffDiagonalMinimalPrimesEquivMonicFactors F hKeller pb
    J = ⨅ f, (e.symm f).val.comap (Ideal.Quotient.mk J) := by
  let J := collisionOffDiagonalIdeal F
  let e := planarOffDiagonalMinimalPrimesEquivMonicFactors F hKeller pb
  change J = ⨅ f, (e.symm f).val.comap (Ideal.Quotient.mk J)
  calc
    J = sInf J.minimalPrimes := by
      rw [Ideal.sInf_minimalPrimes, (planarCollisionOffDiagonalIdeal_isRadical F hKeller).radical]
    _ = ⨅ f, (e.symm f).val.comap (Ideal.Quotient.mk J) := by
      rw [Ideal.minimalPrimes_eq_comap]
      apply le_antisymm
      · refine le_iInf fun f => ?_
        exact sInf_le (Set.mem_image_of_mem _ (e.symm f).2)
      · apply le_sInf
        rintro _ ⟨Q, hQ, rfl⟩
        simpa only [Equiv.symm_apply_apply] using
          (iInf_le (fun f => (e.symm f).val.comap (Ideal.Quotient.mk J)) (e ⟨Q, hQ⟩))

end

end CollisionIdeals
