import CollisionIdeals.Planar.Research.Vanishing.InertiaCoordinates
import CollisionIdeals.General.Galois.Sheets

/-!
# Nontrivial inertia forces a common coordinate pole on two sheets

A moved sheet has a coordinate outside the valuation ring. Since inertia
stabilizes that ring, its translate has the same coordinate outside it.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

open scoped Pointwise

noncomputable section

variable {F : PlanarPolynomialMap} {N : Type} [Field N]
  [Algebra (PolynomialMapBaseFunctionField F) N]

@[reducible] local instance polarPairBaseAlgebra : Algebra (PolynomialImageAlgebra F) N :=
  polynomialNormalExtensionBaseAlgebra (F := F) (N := N)

variable (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F)
  (V : ValuationSubring N) [Algebra ℂ V]
  (hGround : ∀ c : ℂ, (algebraMap ℂ V c : N) =
    algebraMap (PolynomialMapBaseFunctionField F) N
      (algebraMap ℂ (PolynomialMapBaseFunctionField F) c))

include hKeller hGround

/-- At a valuation with nontrivial inertia, some inertia element moves a sheet
to a distinct sheet on which the same source coordinate has a pole. -/
theorem exists_inertia_moved_pair_with_coordinate_poles
    (hI : inertiaGroupAt (PolynomialMapBaseFunctionField F) V ≠ ⊥) :
    ∃ (g σ : D.galoisGroup) (i : Fin 2), σ ∈ inertiaGroupAt (PolynomialMapBaseFunctionField F) V ∧
      ((σ * g : D.galoisGroup) : GaloisSheets D.intermediateFixingSubgroup) ≠
        (g : GaloisSheets D.intermediateFixingSubgroup) ∧
      polynomialConjugateSourceMapOverImage D g (MvPolynomial.X i) ∉ V ∧
      polynomialConjugateSourceMapOverImage D (σ * g) (MvPolynomial.X i) ∉ V := by
  let I := inertiaGroupAt (PolynomialMapBaseFunctionField F) V
  let H := D.intermediateFixingSubgroup
  obtain ⟨s, hs⟩ := exists_sheet_moved_of_normalCore_eq_bot I H
    D.intermediateFixingSubgroup_normalCore_eq_bot hI
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
  change ¬ ∀ σ : I, (σ : D.galoisGroup) • (g : GaloisSheets H) = _ at hs
  push_neg at hs
  obtain ⟨σ, hMoved⟩ := hs
  have hOutside : (σ : D.galoisGroup) ∉ H.map (MulAut.conj g).toMonoidHom := by
    rw [← MulAction.stabilizer_quotient H, ← MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      MulAction.mem_stabilizer_iff]
    simpa using hMoved
  obtain ⟨i, hi⟩ := exists_coordinate_not_mem_of_inertia_moves_conjugateSheet
    D hKeller V hGround g σ σ.property hOutside
  refine ⟨g, σ, i, σ.property, hMoved, hi, ?_⟩
  have hV : (σ : D.galoisGroup) • V = V :=
    inertiaGroupAt_le_decompositionGroup (PolynomialMapBaseFunctionField F) V σ.property
  intro h
  apply hi
  apply (ValuationSubring.smul_mem_pointwise_smul_iff (g := (σ : D.galoisGroup))).mp
  rw [hV]
  exact h

/-- If, for each coordinate, any two sheets with a pole in that coordinate
coincide in the coset space, valuation inertia is trivial. -/
theorem inertiaGroupAt_eq_bot_of_unique_polar_sheet_per_coordinate
    (hUnique : ∀ (i : Fin 2) (g g' : D.galoisGroup),
      polynomialConjugateSourceMapOverImage D g (MvPolynomial.X i) ∉ V →
      polynomialConjugateSourceMapOverImage D g' (MvPolynomial.X i) ∉ V →
      (g : GaloisSheets D.intermediateFixingSubgroup) =
        (g' : GaloisSheets D.intermediateFixingSubgroup)) :
    inertiaGroupAt (PolynomialMapBaseFunctionField F) V = ⊥ := by
  by_contra hI
  obtain ⟨g, σ, i, _, hMoved, hg, hσg⟩ :=
    exists_inertia_moved_pair_with_coordinate_poles D hKeller V hGround hI
  exact hMoved (hUnique i (σ * g) g hσg hg)

end

end CollisionIdeals.Planar
