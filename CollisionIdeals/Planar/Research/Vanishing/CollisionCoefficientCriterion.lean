import CollisionIdeals.Planar.Research.Vanishing.CollisionCoordinateCharpoly
import CollisionIdeals.General.Normalization.TargetPoleWitness
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# A characteristic-polynomial criterion for planar source finiteness

Finiteness makes every coefficient of right multiplication by a source
polynomial descend to the target. For the two source coordinates, regularity
of the nonleading coefficients is equivalent to finiteness and can be tested
in the height-one local rings of the marked source.
-/

set_option autoImplicit false

open scoped TensorProduct
open Polynomial

noncomputable section

/-- A monic annihilator over the base makes all eigenvalues integral and
hence makes the coefficients of the characteristic polynomial integral. -/
private theorem integral_charpoly_coeff_of_annihilator
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (q : R[X]) (hq : q.Monic)
    (hzero : aeval f (q.map (algebraMap R K)) = 0) (i : ℕ) :
    IsIntegral R (f.charpoly.coeff i) := by
  let C := AlgebraicClosure K
  let g := f.baseChange C
  let H := Module.End.baseChangeHom K C V
  have hC : aeval g (q.map (algebraMap R C)) = 0 := by
    rw [IsScalarTower.algebraMap_eq R K C, ← Polynomial.map_map,
      Polynomial.aeval_map_algebraMap]
    change aeval (H f) (q.map (algebraMap R K)) = 0
    rw [Polynomial.aeval_algHom_apply, hzero, map_zero]
  have hRoots (z : C) (hz : g.charpoly.IsRoot z) : IsIntegral R z := by
    have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly g z).mpr hz
    have hm := Module.End.isRoot_of_hasEigenvalue he
    refine ⟨q, hq, ?_⟩
    change aeval z q = 0
    rw [← Polynomial.eval_map_algebraMap]
    exact hm.dvd (minpoly.dvd C g hC)
  have hi : IsIntegral R (g.charpoly.coeff i) :=
    Polynomial.isIntegral_coeff_of_factors _
      (by rw [g.charpoly_monic.leadingCoeff]; exact isIntegral_one)
      (IsAlgClosed.splits _) hRoots i
  rw [show g.charpoly = f.charpoly.map (algebraMap K C) from f.charpoly_baseChange C,
    Polynomial.coeff_map] at hi
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K C)
    (algebraMap K C).injective).mp hi

namespace CollisionIdeals

attribute [local instance high] Algebra.toModule

/-- Every coefficient of the right-coordinate characteristic polynomial is a
target polynomial whenever the given source polynomial is integral over the
target. This applies to every source polynomial for a finite source. -/
theorem planarGenericRightCollisionCharpoly_coeff_mem_target_of_isIntegral
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (p : PlanePolynomial)
    (hp : IsIntegral (PolynomialImageAlgebra F) p) (j : ℕ) :
    (planarGenericRightCollisionCharpoly F hKeller p).coeff j ∈
      Set.range (algebraMap (PolynomialImageAlgebra F) (PolynomialMapSourceFunctionField F)) := by
  let B := PolynomialImageAlgebra F
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  let x := algebraMap PlanePolynomial L p
  letI : FiniteDimensional K L :=
    polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  letI : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv
    (AlgEquiv.ofInjective (coordinateAlgHom F)
      (coordinateAlgHom_injective_of_isKeller F hKeller)).toRingEquiv
  obtain ⟨q, hq, hzero⟩ := hp
  change aeval p q = 0 at hzero
  have hx : aeval (Algebra.lmul K L x) (q.map (algebraMap B K)) = 0 := by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_map_algebraMap,
      show x = algebraMap PlanePolynomial L p from rfl,
      Polynomial.aeval_algebraMap_apply, hzero, map_zero, map_zero]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (integral_charpoly_coeff_of_annihilator (Algebra.lmul K L x) q hq hx j)
  refine ⟨b, ?_⟩
  rw [planarGenericRightCollisionCharpoly_eq_map, Polynomial.coeff_map,
    IsScalarTower.algebraMap_apply B K L, hb]

/-- On a planar Keller map, source regularity of the two finite lists of
nonleading coefficients is equivalent to source finiteness. -/
theorem planarSource_finite_iff_genericRightCollisionCharpoly_coeff_source_regular
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    Module.Finite (PolynomialImageAlgebra F) PlanePolynomial ↔
      ∀ i : Fin 2,
        let P := planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)
        ∀ j < P.natDegree, P.coeff j ∈
          Set.range (algebraMap PlanePolynomial (PolynomialMapSourceFunctionField F)) := by
  constructor
  · intro h i P j _
    letI := h
    obtain ⟨b, hb⟩ := planarGenericRightCollisionCharpoly_coeff_mem_target_of_isIntegral
      F hKeller (MvPolynomial.X i) (IsIntegral.of_finite _ _) j
    exact ⟨b.1, hb⟩
  · exact planarSource_finite_of_genericRightCollisionCharpoly_coeff_source_regular F hKeller

/-- After generic base change, the two right-coordinate characteristic
polynomials have source-regular nonleading coefficients exactly when
every such coefficient belongs to every height-one source local ring. -/
theorem planarGenericRightCollisionCharpoly_coeff_source_regular_iff_heightOne
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    (∀ i : Fin 2,
      let P := planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)
      ∀ j < P.natDegree, P.coeff j ∈
        Set.range (algebraMap PlanePolynomial (PolynomialMapSourceFunctionField F))) ↔
    (∀ i : Fin 2,
      let P := planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)
      ∀ j < P.natDegree, ∀ Q : PrimeSpectrum PlanePolynomial, Q.asIdeal.primeHeight = 1 →
        P.coeff j ∈ Localization.subalgebra.ofField (PolynomialMapSourceFunctionField F)
          Q.asIdeal.primeCompl Q.asIdeal.primeCompl_le_nonZeroDivisors) := by
  constructor
  · intro h i P j hj Q _
    obtain ⟨a, ha⟩ := h i j hj
    rw [← ha]
    exact Subalgebra.algebraMap_mem _ a
  · intro h i P j hj
    by_contra hPole
    obtain ⟨Q, hHeight, hOutside⟩ :=
      exists_heightOne_local_pole (B := PlanePolynomial) _ hPole
    exact hOutside (h i j hj Q hHeight)

end CollisionIdeals

end
