module

public import CollisionIdeals.Planar.AffineResidualDecomposition

@[expose] public section

/-!
# The prime decomposition of the planar collision ideal
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000

namespace CollisionIdeals.Palomar.PaperTwo

noncomputable section

open Polynomial
open scoped TensorProduct

attribute [local instance high] Algebra.toModule

/-- Paper II, Theorem 4.4. The affine first-colon residual has the generic
marked-root presentation. Contraction identifies its minimal primes with
the irreducible factors of the residual polynomial, and their pullbacks
together with the diagonal recover the full collision ideal. -/
theorem planarAffineResidualDecomposition
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (pb : PowerBasis (PolynomialBaseFunctionField F)
      (PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2))) :
    let B := polynomialMapImageAlgebra F
    let K := PolynomialBaseFunctionField F
    let L := PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2)
    let J := collisionOffDiagonalIdeal F
    let O := OffDiagonalRing F
    letI : Algebra B O := polynomialImageOffDiagonalAlgebra F
    let T := K ⊗[B] O
    letI : Algebra O T := Algebra.TensorProduct.rightAlgebra
    let h := minpolyDiv K pb.gen
    let D := AdjoinRoot h
    ∃ (φ : T ≃ₐ[K] D)
      (label : minimalPrimes O ≃ {f : L[X] // f.Monic ∧ Irreducible f ∧ f ∣ h}),
      let component := fun f => (label.symm f).val.comap (Ideal.Quotient.mk J)
      (∀ P : PrimeSpectrum D, ∃ Q : minimalPrimes O,
        Q.val = (P.asIdeal.comap φ.toRingHom).comap
          (algebraMap O T) ∧
        Ideal.span {(label Q).val} = P.asIdeal.comap (AdjoinRoot.mk h)) ∧
      (∀ Q : minimalPrimes O, Q.val.comap (algebraMap B O) = ⊥) ∧
      J = (⨅ f, component f) ∧
      collisionIdeal F = diagonalIdeal (R := ℂ) (ι := Fin 2) ⊓ ⨅ f, component f := by
  let B := polynomialMapImageAlgebra F
  let K := PolynomialBaseFunctionField F
  let L := PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2)
  let O := OffDiagonalRing F
  letI : Algebra B O := polynomialImageOffDiagonalAlgebra F
  let T := K ⊗[B] O
  let h := minpolyDiv K pb.gen
  let D := AdjoinRoot h
  have hh := minpolyDiv_monic pb.isIntegral_gen
  let φ := planarGenericOffDiagonalEquivMarkedRoot F hKeller pb
  let label := planarOffDiagonalMinimalPrimesEquivMonicFactors F hKeller pb
  refine ⟨φ, label, ?_, fun Q => planarOffDiagonalMinimalPrime_comap_eq_bot F hKeller Q Q.2,
    planarCollisionOffDiagonalIdeal_eq_iInf_factorPrimes F hKeller pb,
    planarCollisionIdeal_eq_diagonal_inf_iInf_factorPrimes F hKeller pb⟩
  intro P
  letI : Module.Flat B O := planarOffDiagonalRing_flat_over_image F hKeller
  letI : Module.Finite K L := pb.finite
  letI : Module.Finite L D := hh.finite_adjoinRoot
  letI : Module.Finite K D := Module.Finite.trans L D
  letI : Module.Finite K T :=
    Module.Finite.of_surjective φ.symm.toLinearMap φ.symm.surjective
  letI : IsArtinianRing T := IsArtinianRing.of_finite K T
  let primes : minimalPrimes O ≃ PrimeSpectrum D :=
    (flatGenericFiberMinimalPrimesEquiv B O).symm.trans
      ((artinianMinimalPrimesEquivPrimeSpectrum T).trans
        (PrimeSpectrum.comapEquiv φ.toRingEquiv).toEquiv)
  refine ⟨primes.symm P, rfl, ?_⟩
  change Ideal.span {((adjoinRootPrimeSpectrumEquivMonicFactors h hh.ne_zero)
    (primes (primes.symm P))).val} = _
  rw [primes.apply_symm_apply]
  exact adjoinRootPrimeSpectrumEquivMonicFactors_span h hh.ne_zero P

end

end CollisionIdeals.Palomar.PaperTwo
