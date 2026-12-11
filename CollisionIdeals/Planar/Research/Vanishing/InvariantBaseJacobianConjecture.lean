import CollisionIdeals.Planar.Research.Vanishing.BoundaryCriterion
import CollisionIdeals.Planar.Research.Vanishing.GaloisRigidity
import CollisionIdeals.Planar.Statements.JacobianConjecture

/-!
# The invariant-base target and the planar Jacobian conjecture

For the canonical marked normal closure of each planar Keller map, the
proposed invariant-base target is surjectivity of the canonical map
B → E^G. This represents E^G = B, since the map is the inclusion
of the coordinate-image algebra into the actual fixed algebra.

The target is equivalent to the existing PlanarJacobianConjecture
relative to the explicit branch-purity and affine-plane finite-etale
rigidity interfaces. Only the target-to-conjecture direction uses these
geometric inputs. Neither direction assumes Ax--Grothendieck, and this
file does not prove the invariant-base target universally.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

/-- Every planar Keller map has no extra elements in the fixed algebra of
its canonical all-conjugate algebra. This is a theorem target, not an axiom
or a proved universal assertion. -/
def PlanarInvariantBase : Prop :=
  ∀ (F : PlanarPolynomialMap) (hKeller : IsKeller F),
    letI : Algebra (PolynomialImageAlgebra F) (PolynomialCanonicalNormalClosure F) :=
      polynomialNormalExtensionBaseAlgebra
        (F := F) (N := PolynomialCanonicalNormalClosure F)
    let D := polynomialCanonicalNormalClosureData F hKeller
    letI : Algebra (PolynomialImageAlgebra F) (polynomialConjugateAlgebra D) :=
      Subalgebra.algebra (polynomialConjugateAlgebra D)
    letI : Algebra (PolynomialImageAlgebra F) (polynomialConjugateInvariantAlgebra D) :=
      Subalgebra.algebra (polynomialConjugateInvariantAlgebra D)
    Function.Surjective
      (algebraMap (PolynomialImageAlgebra F)
        (polynomialConjugateInvariantAlgebra D))

variable {F : PlanarPolynomialMap} {N : Type} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]
variable [Algebra.IsSeparable (PolynomialMapBaseFunctionField F) N]

/-- Polynomial automorphy forces the fixed algebra to equal the target
base, with no geometric theorem input. -/
theorem invariantBase_surjective_of_planarAutomorphism
    (D : PolynomialNormalClosureData F N) (hKeller : IsKeller F)
    (hAuto : IsPolynomialAutomorphism F) :
    Function.Surjective
      (algebraMap (PolynomialImageAlgebra F)
        (polynomialConjugateInvariantAlgebra D)) := by
  have hObstruction : obstructionIdeal F = ⊥ :=
    obstructionIdeal_eq_bot_of_isPolynomialAutomorphism hAuto
  have hBoundary :
      polynomialConjugateInvariantBoundaryIdeal D hKeller = ⊤ :=
    polynomialConjugateInvariantBoundaryIdeal_eq_top_of_obstructionIdeal_eq_bot
      D hKeller hObstruction
  exact (polynomialConjugateInvariantAlgebra_surjective_iff_boundary_eq_top
    D hKeller).mpr hBoundary

/-- Invariant-base equality implies automorphy through the existing
boundary endpoint and derived planar Galois rigidity. Purity and
finite-etale rigidity remain explicit hypotheses; Ax--Grothendieck is
not used. -/
theorem planarAutomorphism_of_invariantBase_surjective
    (hPurity : BranchPurityA2)
    (hFiniteEtaleRigidity : AffinePlaneFiniteEtaleRigidity)
    (D : PolynomialNormalClosureData F N) (hKeller : IsKeller F)
    (hInvariant :
      Function.Surjective
        (algebraMap (PolynomialImageAlgebra F)
          (polynomialConjugateInvariantAlgebra D))) :
    IsPolynomialAutomorphism F := by
  have hBoundary :
      polynomialConjugateInvariantBoundaryIdeal D hKeller = ⊤ :=
    (polynomialConjugateInvariantAlgebra_surjective_iff_boundary_eq_top
      D hKeller).mp hInvariant
  have hObstruction : obstructionIdeal F = ⊥ :=
    planarVanishing_of_conjugateInvariantBoundary_eq_top
      hPurity hFiniteEtaleRigidity D hKeller hBoundary
  have hNormal :
      Normal (PolynomialMapBaseFunctionField F)
        (PolynomialMapSourceFunctionField F) :=
    polynomialSource_normal_of_obstructionIdeal_eq_bot D hObstruction
  exact (Research.complexKellerGaloisRigidity_two_of_geometry
    hPurity hFiniteEtaleRigidity) F hKeller hNormal

/-- The map-by-map invariant-base criterion. The geometric inputs are used
only from right to left. -/
theorem planarAutomorphism_iff_invariantBase_surjective
    (hPurity : BranchPurityA2)
    (hFiniteEtaleRigidity : AffinePlaneFiniteEtaleRigidity)
    (D : PolynomialNormalClosureData F N) (hKeller : IsKeller F) :
    IsPolynomialAutomorphism F ↔
      Function.Surjective
        (algebraMap (PolynomialImageAlgebra F)
          (polynomialConjugateInvariantAlgebra D)) :=
  ⟨invariantBase_surjective_of_planarAutomorphism D hKeller,
    planarAutomorphism_of_invariantBase_surjective
      hPurity hFiniteEtaleRigidity D hKeller⟩

/-- The existing full planar Jacobian conjecture implies the canonical
invariant-base target without any external geometric input. -/
theorem planarInvariantBase_of_jacobianConjecture
    (hJC : PlanarJacobianConjecture) :
    PlanarInvariantBase := by
  intro F hKeller
  letI := polynomialCanonicalNormalClosure_isSeparable F hKeller
  exact invariantBase_surjective_of_planarAutomorphism
    (polynomialCanonicalNormalClosureData F hKeller)
    hKeller (hJC F hKeller)

/-- The universal invariant-base target implies full JC(2) relative to
the two explicit geometric inputs, without Ax--Grothendieck. -/
theorem planarJacobianConjecture_of_invariantBase
    (hPurity : BranchPurityA2)
    (hFiniteEtaleRigidity : AffinePlaneFiniteEtaleRigidity)
    (hInvariant : PlanarInvariantBase) :
    PlanarJacobianConjecture := by
  intro F hKeller
  letI := polynomialCanonicalNormalClosure_isSeparable F hKeller
  exact planarAutomorphism_of_invariantBase_surjective
    hPurity hFiniteEtaleRigidity
    (polynomialCanonicalNormalClosureData F hKeller)
    hKeller (hInvariant F hKeller)

/-- Conditional equivalence between the precise invariant-base target and
the active full planar Jacobian-conjecture statement. This is a reduction,
not a proof of either proposition. -/
theorem planarInvariantBase_iff_jacobianConjecture_of_geometry
    (hPurity : BranchPurityA2)
    (hFiniteEtaleRigidity : AffinePlaneFiniteEtaleRigidity) :
    PlanarInvariantBase ↔ PlanarJacobianConjecture :=
  ⟨planarJacobianConjecture_of_invariantBase hPurity hFiniteEtaleRigidity,
    planarInvariantBase_of_jacobianConjecture⟩

end

end CollisionIdeals.Planar
