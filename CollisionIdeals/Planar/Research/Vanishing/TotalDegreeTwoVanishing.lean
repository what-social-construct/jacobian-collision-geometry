import CollisionIdeals.Planar.Research.Vanishing.TotalDegreeTwoStage
import CollisionIdeals.Planar.Research.Vanishing.FiniteCancellation

/-!
# From the degree-bounded Keller frames to planar vanishing

For a planar Keller map whose coordinate polynomials have total degree at
most two, the preserved stages prove source finiteness. This excludes strict
boundary cancellation. The étale cover then yields collision vanishing with
affine-plane finite-étale rigidity as the sole geometric input.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

/-- The finite-stage argument excludes strict cancellation at every ramified
divisor for a planar Keller map of coordinate total degree at most two. -/
theorem not_strictPositiveBoundaryCancellationAt_of_totalDegree_le_two
    {F : PlanarPolynomialMap} {N : Type} [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    (hKeller : IsPlanarKeller F) (hDegree : ∀ j : Fin 2, (F j).totalDegree ≤ 2)
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N))
    (g : D.cover.normalClosure.galoisGroup) :
    ¬ StrictPositiveBoundaryCancellationAt D E g := by
  letI := planarKellerSource_finite_of_totalDegree_le_two F hKeller hDegree
  exact not_strictPositiveBoundaryCancellationAt_of_source_finite D E g

/-- The finite stable stages give collision vanishing for planar Keller
maps of coordinate total degree at most two, by finite-étale rigidity. -/
theorem planarVanishing_of_totalDegree_le_two
    (hRigidity : AffinePlaneFiniteEtaleRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hDegree : ∀ j : Fin 2, (F j).totalDegree ≤ 2) :
    obstructionIdeal F = ⊥ := by
  let D := polynomialCanonicalNormalClosureData F hKeller
  exact Research.planarVanishing_of_invariantBase_surjective hRigidity D hKeller
    (planarKellerInvariantBase_surjective_of_totalDegree_le_two D hKeller hDegree)

end

end CollisionIdeals.Planar
