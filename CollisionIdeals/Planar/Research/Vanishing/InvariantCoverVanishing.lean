import CollisionIdeals.Planar.Research.Vanishing.InvariantNormalizationBaseChange
import CollisionIdeals.Planar.Research.Vanishing.Ramification

/-!
# Vanishing from the étale conjugate cover

The normalization pulls back to the all-conjugate cover over the invariant
target open. When the base maps onto the invariant algebra, this open is the
entire target. The conjugate cover then supplies étaleness of the normalization
and affine-plane finite-étale rigidity trivializes its function field.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar.Research

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

variable {F : PlanarPolynomialMap} {N : Type} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]

@[reducible] local instance invariantCoverBaseAlgebra : Algebra (PolynomialImageAlgebra F) N :=
  polynomialNormalExtensionBaseAlgebra (F := F) (N := N)

@[reducible] local instance invariantCoverConjugateAlgebra (D : PolynomialNormalClosureData F N) :
    Algebra (PolynomialImageAlgebra F) (polynomialConjugateAlgebra D) :=
  Subalgebra.algebra (polynomialConjugateAlgebra D)

@[reducible] local instance invariantCoverInvariantAlgebra (D : PolynomialNormalClosureData F N) :
    Algebra (PolynomialImageAlgebra F) (polynomialConjugateInvariantAlgebra D) :=
  Subalgebra.algebra (polynomialConjugateInvariantAlgebra D)

@[reducible] local instance invariantCoverOverInvariants (D : PolynomialNormalClosureData F N) :
    Algebra (polynomialConjugateInvariantAlgebra D) (polynomialConjugateAlgebra D) :=
  Subalgebra.toAlgebra (polynomialConjugateInvariantAlgebra D)

/-- Surjectivity onto the actual invariant algebra identifies the full
normalization map with the étale all-conjugate cover over that algebra. -/
theorem normalization_etale_of_invariantBase_surjective
    (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F)
    (hInvariant : Function.Surjective
      (algebraMap (PolynomialImageAlgebra F) (polynomialConjugateInvariantAlgebra D))) :
    Etale (polynomialNormalizationInExtensionToBase (F := F) (N := N)) := by
  let B : Type := PolynomialImageAlgebra F
  let I : Type := polynomialConjugateInvariantAlgebra D
  let E : Type := polynomialConjugateAlgebra D
  let j := Spec.map (CommRingCat.ofHom (algebraMap B I))
  let r := Spec.map (CommRingCat.ofHom (algebraMap I E))
  let p := polynomialNormalizationInExtensionToBase (F := F) (N := N)
  have hInjective : Function.Injective (algebraMap B I) := by
    letI : Algebra (PolynomialImageAlgebra F) (PolynomialMapBaseFunctionField F) :=
      OreLocalization.instAlgebra
    intro x y hxy
    apply IsFractionRing.injective (PolynomialImageAlgebra F) (PolynomialMapBaseFunctionField F)
    apply (algebraMap (PolynomialMapBaseFunctionField F) N).injective
    exact congrArg (fun z : I => (z.val : N)) hxy
  letI : IsIso j := isIso_SpecMap_iff.mpr ⟨hInjective, hInvariant⟩
  have hr : Etale r :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr (conjugateAlgebra_etale_over_invariants D hKeller))
  let e := polynomialConjugateNormalizationBaseChangeIso D hKeller
  letI : Etale (pullback.snd p j) := by
    apply (MorphismProperty.cancel_left_of_respectsIso (P := @Etale) e.hom _).mp
    rw [polynomialConjugateNormalizationBaseChangeIso_hom_snd D hKeller]
    exact hr
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @Etale) (pullback.fst p j) p).mp
  rw [pullback.condition]
  exact Etale.etale_comp _ _

/-- The étale conjugate cover gives planar obstruction vanishing using only
the finite-étale rigidity input once the invariant algebra equals the base. -/
theorem planarVanishing_of_invariantBase_surjective
    (hRigidity : AffinePlaneFiniteEtaleRigidity)
    (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F)
    (hInvariant : Function.Surjective
      (algebraMap (PolynomialImageAlgebra F) (polynomialConjugateInvariantAlgebra D))) :
    obstructionIdeal F = ⊥ := by
  letI : FiniteDimensional (PolynomialMapBaseFunctionField F) N := D.finiteNormal
  letI : Algebra.IsIntegral (PolynomialMapBaseFunctionField F) N :=
    ⟨fun z => IsIntegral.of_finite (PolynomialMapBaseFunctionField F) z⟩
  letI : Algebra.IsSeparable (PolynomialMapBaseFunctionField F) N :=
    ⟨fun z => IsSeparable.of_integral (F := PolynomialMapBaseFunctionField F) z⟩
  let C : PlanarNormalizedCover (F := F) (N := N) :=
    { normalClosure := D
      finiteIntermediateModel := polynomialIntermediateNormalization_finite_of_isKeller F hKeller
      finiteNormalClosureModel := polynomialNormalClosureNormalization_finite D
      intermediateOpen := polynomialSourceToIntermediateNormalization_isOpenImmersion_of_isKeller
        F hKeller }
  have hTrivial := hRigidity C (normalization_etale_of_invariantBase_surjective
    D hKeller hInvariant)
  exact obstructionIdeal_eq_bot_of_functionFieldExtensionTrivial F
    (KellerEtaleBridge.toKellerFlatBridge F (kellerEtaleBridge F) hKeller)
    (D.functionFieldExtensionTrivial_of_extensionTrivial hTrivial)

end

end CollisionIdeals.Planar.Research
