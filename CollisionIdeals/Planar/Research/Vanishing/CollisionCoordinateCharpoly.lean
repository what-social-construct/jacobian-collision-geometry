import CollisionIdeals.General.Keller.GenericFiniteness
import CollisionIdeals.General.Keller.SourceIntersection
import CollisionIdeals.Planar.GenericCollisionFinite
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Characteristic polynomials of right-hand collision coordinates

The target-generic collision algebra identifies with the tensor square
of the source field over the target field. Over the left source field,
multiplication by a right-hand polynomial is the scalar extension of
multiplication by the same polynomial on the source field.
If every nonleading coefficient of each of the two right-coordinate
characteristic polynomials is regular on the marked source, the Keller
source-intersection theorem places it in the target. The resulting monic
relations give source finiteness.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace CollisionIdeals

open scoped TensorProduct

noncomputable section

attribute [local instance high] Algebra.toModule

/-- The generic collision isomorphism takes the actual right-hand polynomial
to the right factor of the tensor square of the function fields. -/
theorem planarGenericCollisionEquiv_collisionRight
    (F : PlanarPolynomialMap)
    (hSurjective : Function.Surjective (polynomialGenericSourceTensorMap F))
    (p : PlanePolynomial) :
    let B := PolynomialImageAlgebra F
    let K := PolynomialMapBaseFunctionField F
    let L := PolynomialMapSourceFunctionField F
    letI : Algebra B (CollisionRing F) := polynomialImageCollisionAlgebra F
    polynomialGenericCollisionEquiv F hSurjective
      ((1 : K) ⊗ₜ[B] collisionRight F p) =
      (1 : L) ⊗ₜ[K] algebraMap PlanePolynomial L p := by
  let B := PolynomialImageAlgebra F
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  letI : Algebra B (CollisionRing F) := polynomialImageCollisionAlgebra F
  let e := polynomialGenericSourceEquiv F hSurjective
  change Algebra.TensorProduct.congr e e (baseChangeSelfTensorEquiv B PlanePolynomial K
    ((1 : K) ⊗ₜ[B] (collisionImageTensorEquiv F (collisionRight F p)))) = _
  rw [collisionImageTensorEquiv_collisionRight, baseChangeSelfTensorEquiv_tmul]
  change polynomialGenericSourceTensorMap F ((1 : K) ⊗ₜ[B] (1 : PlanePolynomial)) ⊗ₜ[K]
    polynomialGenericSourceTensorMap F ((1 : K) ⊗ₜ[B] p) = _
  rw [polynomialGenericSourceTensorMap_tmul F 1 (1 : PlanePolynomial),
    polynomialGenericSourceTensorMap_tmul F 1 p, map_one, map_one, one_mul, one_mul]

/-- The characteristic polynomial over the left source field of multiplication
by a right-hand polynomial in the generic collision algebra. -/
def planarGenericRightCollisionCharpoly
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (p : PlanePolynomial) :
    Polynomial (PolynomialMapSourceFunctionField F) := by
  let B := PolynomialImageAlgebra F
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  letI : FiniteDimensional K L := polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  letI : Algebra B (CollisionRing F) := polynomialImageCollisionAlgebra F
  let e := polynomialGenericCollisionEquiv F
    (polynomialGenericSourceTensorMap_surjective_of_finrank_pos F (Module.finrank_pos (R := K) (M := L)))
  exact (Algebra.lmul L (L ⊗[K] L) (e ((1 : K) ⊗ₜ[B] collisionRight F p))).charpoly

/-- The characteristic polynomial on the collision tensor square descends
to the characteristic polynomial on the single function-field extension. -/
theorem planarGenericRightCollisionCharpoly_eq_map
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (p : PlanePolynomial) :
    let K := PolynomialMapBaseFunctionField F
    let L := PolynomialMapSourceFunctionField F
    letI : FiniteDimensional K L := polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
    planarGenericRightCollisionCharpoly F hKeller p =
      (Algebra.lmul K L (algebraMap PlanePolynomial L p)).charpoly.map (algebraMap K L) := by
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  let B := PolynomialImageAlgebra F
  letI : Algebra B (CollisionRing F) := polynomialImageCollisionAlgebra F
  letI : FiniteDimensional K L := polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  have hs := polynomialGenericSourceTensorMap_surjective_of_finrank_pos F
    (Module.finrank_pos (R := K) (M := L))
  change (Algebra.lmul L (L ⊗[K] L)
    (polynomialGenericCollisionEquiv F hs ((1 : K) ⊗ₜ[B] collisionRight F p))).charpoly = _
  rw [planarGenericCollisionEquiv_collisionRight F hs p, ← Algebra.baseChange_lmul,
    LinearMap.charpoly_baseChange]

/-- A monic lift to the target ring of the characteristic polynomial computed
on a right-hand collision coordinate makes that coordinate integral over the
target already in the original polynomial source. -/
theorem isIntegral_of_planarGenericRightCollisionCharpoly_lift
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (p : PlanePolynomial)
    (q : Polynomial (PolynomialImageAlgebra F)) (hq : q.Monic)
    (hLift : q.map (algebraMap (PolynomialImageAlgebra F) (PolynomialMapSourceFunctionField F)) =
      planarGenericRightCollisionCharpoly F hKeller p) :
    IsIntegral (PolynomialImageAlgebra F) p := by
  let B := PolynomialImageAlgebra F
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  let x : L := algebraMap PlanePolynomial L p
  letI : FiniteDimensional K L :=
    polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  let m := Algebra.lmul K L x
  have hRoot : Polynomial.aeval x m.charpoly = 0 := by
    apply Algebra.lmul_injective (R := K)
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact m.aeval_self_charpoly
  refine ⟨q, hq, IsFractionRing.injective PlanePolynomial L ?_⟩
  change algebraMap PlanePolynomial L (Polynomial.aeval p q) = algebraMap PlanePolynomial L 0
  rw [map_zero, ← Polynomial.aeval_algebraMap_apply L p q,
    ← Polynomial.eval_map_algebraMap, hLift, planarGenericRightCollisionCharpoly_eq_map,
    Polynomial.eval_map_algebraMap]
  exact hRoot

/-- Lifting the two coordinate characteristic polynomials to monic target
polynomials suffices for module-finiteness over the original target ring. -/
theorem planarSource_finite_of_genericRightCollisionCharpoly_lifts
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hLift : ∀ i : Fin 2, ∃ q : Polynomial (PolynomialImageAlgebra F), q.Monic ∧
      q.map (algebraMap (PolynomialImageAlgebra F) (PolynomialMapSourceFunctionField F)) =
        planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)) :
    Module.Finite (PolynomialImageAlgebra F) PlanePolynomial := by
  let B := PolynomialImageAlgebra F
  have hX (i : Fin 2) : IsIntegral B (MvPolynomial.X i : PlanePolynomial) := by
    obtain ⟨q, hq, h⟩ := hLift i
    exact isIntegral_of_planarGenericRightCollisionCharpoly_lift F hKeller _ q hq h
  letI : Algebra.IsIntegral B PlanePolynomial := by
    constructor
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change IsIntegral B (algebraMap B PlanePolynomial (algebraMap ℂ B c))
      exact isIntegral_algebraMap
    | add _ _ hp hq => exact hp.add hq
    | mul_X _ i hp => exact hp.mul (hX i)
  letI := polynomialSource_finiteType_overImage F
  exact Algebra.IsIntegral.finite

/-- It suffices to check polynomial-source regularity of the nonleading
coefficients for the two collision coordinates. The scalar-extension
formula puts the coefficients in the target field, so source intersection
puts each regular coefficient in the target ring. -/
theorem planarSource_finite_of_genericRightCollisionCharpoly_coeff_source_regular
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hRegular : ∀ i : Fin 2,
      let P := planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)
      ∀ j < P.natDegree, P.coeff j ∈
        Set.range (algebraMap PlanePolynomial (PolynomialMapSourceFunctionField F))) :
    Module.Finite (PolynomialImageAlgebra F) PlanePolynomial := by
  let B := PolynomialImageAlgebra F
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  letI : FiniteDimensional K L :=
    polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  apply planarSource_finite_of_genericRightCollisionCharpoly_lifts F hKeller
  intro i
  let x : L := algebraMap PlanePolynomial L (MvPolynomial.X i)
  let m := Algebra.lmul K L x
  let P := planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)
  have hMap : P = m.charpoly.map (algebraMap K L) :=
    planarGenericRightCollisionCharpoly_eq_map F hKeller _
  have hMonic : P.Monic := hMap ▸ m.charpoly_monic.map _
  have hLifts : P ∈ Polynomial.lifts (algebraMap B L) := by
    apply (Polynomial.lifts_iff_coeff_lifts P).mpr
    intro j
    rcases lt_trichotomy j P.natDegree with hj | rfl | hj
    · obtain ⟨a, ha⟩ := hRegular i j hj
      have hField : algebraMap PlanePolynomial L a ∈ Set.range (algebraMap K L) := by
        refine ⟨m.charpoly.coeff j, ?_⟩
        rw [ha]
        change algebraMap K L (m.charpoly.coeff j) = P.coeff j
        rw [hMap, Polynomial.coeff_map]
      have haB := (polynomialSource_mem_range_baseField_iff_of_isKeller F hKeller a).mp hField
      refine ⟨⟨a, haB⟩, ?_⟩
      rw [IsScalarTower.algebraMap_apply B PlanePolynomial L]
      exact ha
    · exact ⟨1, (map_one _).trans hMonic.coeff_natDegree.symm⟩
    · exact ⟨0, (map_zero _).trans (Polynomial.coeff_eq_zero_of_natDegree_lt hj).symm⟩
  obtain ⟨q, hq, _, hqMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hLifts hMonic
  exact ⟨q, hqMonic, hq⟩

end

end CollisionIdeals
