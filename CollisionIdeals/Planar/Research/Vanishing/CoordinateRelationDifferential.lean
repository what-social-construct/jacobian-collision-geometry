import CollisionIdeals.General.Normalization.RelationDifferential
import CollisionIdeals.Planar.Research.Vanishing.CoordinateRelations
import CollisionIdeals.Planar.Research.Vanishing.BaseFrame

/-!
# The Keller differential of the actual coordinate relations

The coefficient terms are computed using the existing polynomial Keller
frame, whose restriction to the coordinate-image algebra is the target
partial. Differentiation gives a source-ring identity and its transport to
every conjugate sheet. Transport is equivariance, not Galois fixedness.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial

/-- The existing two polynomial target derivations, indexed together. -/
def coordinateRelationFrame (F : PlanarPolynomialMap) (c : ℂ) (k : Fin 2) :
    Derivation ℂ PlanePolynomial PlanePolynomial :=
  Fin.cases (planarKellerFirstFrame F c) (fun _ => planarKellerSecondFrame F c) k

@[simp] theorem coordinateRelationFrame_zero (F : PlanarPolynomialMap) (c : ℂ) :
    coordinateRelationFrame F c 0 = planarKellerFirstFrame F c := rfl

@[simp] theorem coordinateRelationFrame_one (F : PlanarPolynomialMap) (c : ℂ) :
    coordinateRelationFrame F c 1 = planarKellerSecondFrame F c := rfl

/-- The target-coefficient derivative term for one actual source coordinate. -/
def coordinateRelationCoefficientTerm (F : PlanarPolynomialMap) (c : ℂ)
    (H : Polynomial (polynomialMapImageAlgebra F)) (i k : Fin 2) : PlanePolynomial :=
  relationCoefficientTerm (coordinateRelationFrame F c k) (X i) H

theorem coordinateRelationCoefficientTerm_eq
    (F : PlanarPolynomialMap) (c : ℂ)
    (H : Polynomial (polynomialMapImageAlgebra F)) (i k : Fin 2)
    (hH : Polynomial.aeval (X i : PlanePolynomial) H = 0) :
    coordinateRelationCoefficientTerm F c H i k =
      -Polynomial.aeval (X i : PlanePolynomial) H.derivative *
        coordinateRelationFrame F c k (X i) := by
  simpa only [smul_eq_mul, neg_mul] using
    eq_neg_of_add_eq_zero_left
      (relationCoefficientTerm_add_derivative_smul_eq_zero
        (coordinateRelationFrame F c k) (X i : PlanePolynomial) H hH)

/-- The inverse-Jacobian frame is dual to source differentiation. -/
theorem coordinateRelationFrame_inverse_jacobian
    (F : PlanarPolynomialMap) (c : ℂ) (hc : c ≠ 0)
    (hJ : planarJacobianDet F = C c) (i l : Fin 2) :
    coordinateRelationFrame F c 0 (X i) * pderiv l (F 0) +
      coordinateRelationFrame F c 1 (X i) * pderiv l (F 1) =
      if i = l then 1 else 0 := by
  have hdet : C c⁻¹ * planarJacobianDet F = 1 := by
    rw [hJ, ← map_mul, inv_mul_cancel₀ hc, map_one]
  simp only [planarJacobianDet, jacobianDet_fin_two] at hdet
  fin_cases i <;> fin_cases l <;>
    simp [planarKellerFirstFrame, planarKellerSecondFrame]
  all_goals first | (solve | ring) | (convert hdet using 1; ring)

/-- Entrywise form of `N * J_F = -diag(j_0,j_1)`, in the original source ring. -/
theorem coordinateRelationCoefficientTerm_mul_jacobian
    (F : PlanarPolynomialMap) (c : ℂ) (hc : c ≠ 0)
    (hJ : planarJacobianDet F = C c)
    (H : Polynomial (polynomialMapImageAlgebra F)) (i l : Fin 2)
    (hH : Polynomial.aeval (X i : PlanePolynomial) H = 0) :
    coordinateRelationCoefficientTerm F c H i 0 * pderiv l (F 0) +
      coordinateRelationCoefficientTerm F c H i 1 * pderiv l (F 1) =
      if i = l then -Polynomial.aeval (X i : PlanePolynomial) H.derivative else 0 := by
  rw [coordinateRelationCoefficientTerm_eq F c H i 0 hH,
    coordinateRelationCoefficientTerm_eq F c H i 1 hH]
  rw [mul_assoc, mul_assoc, ← mul_add,
    coordinateRelationFrame_inverse_jacobian F c hc hJ i l]
  split_ifs <;> simp

/-- The generic scale already constructed for each actual relation proves
its evaluated derivative is nonzero in the original polynomial source. -/
theorem coordinateRelation_derivative_ne_zero_of_generic_scale
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (H : Polynomial (polynomialMapImageAlgebra F)) (i : Fin 2)
    (u : PolynomialBaseFunctionField F) (hu : u ≠ 0)
    (hscale : let K := PolynomialBaseFunctionField F
      let L := PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2)
      algebraMap PlanePolynomial L (Polynomial.aeval (X i : PlanePolynomial) H.derivative) =
        algebraMap K L u * Polynomial.aeval (algebraMap PlanePolynomial L (X i))
          (minpoly K (algebraMap PlanePolynomial L (X i))).derivative) :
    Polynomial.aeval (X i : PlanePolynomial) H.derivative ≠ 0 := by
  let K := PolynomialBaseFunctionField F
  let L := PolynomialSourceFunctionField (R := ℂ) (ι := Fin 2)
  letI : Algebra.IsSeparable K L :=
    polynomialSourceFunctionField_isSeparable_of_isKeller F hKeller
  have hm : Polynomial.aeval (algebraMap PlanePolynomial L (X i))
      (minpoly K (algebraMap PlanePolynomial L (X i))).derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K _).aeval_derivative_ne_zero (minpoly.aeval K _)
  change algebraMap PlanePolynomial L
      (Polynomial.aeval (X i : PlanePolynomial) H.derivative) =
    algebraMap K L u * Polynomial.aeval (algebraMap PlanePolynomial L (X i))
      (minpoly K (algebraMap PlanePolynomial L (X i))).derivative at hscale
  intro hj
  rw [hj, map_zero] at hscale
  have huL : algebraMap K L u ≠ 0 := by
    simpa only [map_zero] using (algebraMap K L).injective.ne hu
  exact (mul_ne_zero huL hm) hscale.symm

section Conjugates

attribute [local instance] polynomialNormalExtensionGroundImageTower

variable {F : PlanarPolynomialMap} {N : Type} [Field N]
  [Algebra (PolynomialMapBaseFunctionField F) N]

/-- The already constructed normal-closure extensions of the same frame. -/
def coordinateRelationNormalFrame (D : PolynomialNormalClosureData F N)
    (c : ℂ) (k : Fin 2) :
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    Derivation ℂ N N :=
  Fin.cases (planarKellerFirstFrameNormal D c)
    (fun _ => planarKellerSecondFrameNormal D c) k

theorem coordinateRelationNormalFrame_conjugate_polynomial
    (D : PolynomialNormalClosureData F N) (c : ℂ) (hc : c ≠ 0)
    (hJ : planarJacobianDet F = C c) (k : Fin 2)
    (g : D.galoisGroup) (p : PlanePolynomial) :
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    coordinateRelationNormalFrame D c k (polynomialConjugateSourceMap D g p) =
      polynomialConjugateSourceMap D g (coordinateRelationFrame F c k p) := by
  fin_cases k
  · exact planarKellerFirstFrameNormal_conjugate_polynomial D c hc hJ g p
  · exact planarKellerSecondFrameNormal_conjugate_polynomial D c hc hJ g p

/-- Differentiating at any conjugate coordinate retains its own evaluated
derivative. This does not identify derivatives on distinct sheets. -/
theorem coordinateRelation_conjugate_differential
    (D : PolynomialNormalClosureData F N) (c : ℂ)
    (H : Polynomial (polynomialMapImageAlgebra F)) (i k : Fin 2)
    (hH : Polynomial.aeval (X i : PlanePolynomial) H = 0) (g : D.galoisGroup) :
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    relationCoefficientTerm (coordinateRelationNormalFrame D c k)
        (polynomialConjugateSourceMap D g (X i)) H +
      Polynomial.aeval (polynomialConjugateSourceMap D g (X i)) H.derivative *
        coordinateRelationNormalFrame D c k
          (polynomialConjugateSourceMap D g (X i)) = 0 := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  letI : IsScalarTower ℂ (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionGroundImageTower
  have hz : Polynomial.aeval (polynomialConjugateSourceMap D g (X i)) H = 0 := by
    change Polynomial.aeval ((polynomialConjugateSourceMapOverImage D g) (X i)) H = 0
    rw [Polynomial.aeval_algHom_apply (polynomialConjugateSourceMapOverImage D g)]
    rw [hH, map_zero]
  exact relationCoefficientTerm_add_derivative_smul_eq_zero
    (coordinateRelationNormalFrame D c k) _ H hz

/-- The coefficient term transports to its own conjugate value, just as
the evaluated derivative does. It is not asserted to be independent of `g`. -/
theorem coordinateRelation_conjugate_coefficientTerm
    (D : PolynomialNormalClosureData F N) (c : ℂ) (hc : c ≠ 0)
    (hJ : planarJacobianDet F = C c)
    (H : Polynomial (polynomialMapImageAlgebra F)) (i k : Fin 2)
    (hH : Polynomial.aeval (X i : PlanePolynomial) H = 0) (g : D.galoisGroup) :
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    relationCoefficientTerm (coordinateRelationNormalFrame D c k)
        (polynomialConjugateSourceMap D g (X i)) H =
      polynomialConjugateSourceMap D g (coordinateRelationCoefficientTerm F c H i k) := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  have h := coordinateRelation_conjugate_differential D c H i k hH g
  have hν := eq_neg_of_add_eq_zero_left h
  rw [coordinateRelationNormalFrame_conjugate_polynomial D c hc hJ] at hν
  change relationCoefficientTerm (coordinateRelationNormalFrame D c k)
      (polynomialConjugateSourceMap D g (X i)) H =
    -(Polynomial.aeval ((polynomialConjugateSourceMapOverImage D g) (X i)) H.derivative *
      polynomialConjugateSourceMap D g (coordinateRelationFrame F c k (X i))) at hν
  rw [Polynomial.aeval_algHom_apply (polynomialConjugateSourceMapOverImage D g)] at hν
  rw [hν, coordinateRelationCoefficientTerm_eq F c H i k hH, map_mul, map_neg]
  rw [neg_mul]
  rfl

/-- The actual conjugate relation tests an arbitrary additive lattice,
including a valuation ring. Nonzero generic derivative alone does not
establish the coefficient divisibility on the right. -/
theorem coordinateRelation_conjugate_derivation_mem_iff
    (D : PolynomialNormalClosureData F N) (c : ℂ) (hc : c ≠ 0)
    (hJ : planarJacobianDet F = C c)
    (H : Polynomial (polynomialMapImageAlgebra F)) (i k : Fin 2)
    (hH : Polynomial.aeval (X i : PlanePolynomial) H = 0)
    (hj : Polynomial.aeval (X i : PlanePolynomial) H.derivative ≠ 0)
    (g : D.galoisGroup) (Λ : AddSubgroup N) :
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    coordinateRelationNormalFrame D c k
        (polynomialConjugateSourceMap D g (X i)) ∈ Λ ↔
      ∃ v ∈ Λ, polynomialConjugateSourceMap D g
          (Polynomial.aeval (X i : PlanePolynomial) H.derivative) * v =
        polynomialConjugateSourceMap D g (coordinateRelationCoefficientTerm F c H i k) := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  letI : IsScalarTower ℂ (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionGroundImageTower
  have hz : Polynomial.aeval (polynomialConjugateSourceMap D g (X i)) H = 0 := by
    change Polynomial.aeval ((polynomialConjugateSourceMapOverImage D g) (X i)) H = 0
    rw [Polynomial.aeval_algHom_apply (polynomialConjugateSourceMapOverImage D g)]
    rw [hH, map_zero]
  have hjN : Polynomial.aeval (polynomialConjugateSourceMap D g (X i)) H.derivative ≠ 0 := by
    change Polynomial.aeval ((polynomialConjugateSourceMapOverImage D g) (X i))
      H.derivative ≠ 0
    rw [Polynomial.aeval_algHom_apply (polynomialConjugateSourceMapOverImage D g)]
    change g (D.embedding (algebraMap PlanePolynomial
      (PolynomialMapSourceFunctionField F) (Polynomial.aeval (X i : PlanePolynomial)
        H.derivative))) ≠ 0
    simpa only [map_zero] using g.injective.ne (D.embedding.injective.ne
      ((IsFractionRing.injective PlanePolynomial _).ne hj))
  have hDerivative :
      Polynomial.aeval (polynomialConjugateSourceMap D g (X i)) H.derivative =
        polynomialConjugateSourceMap D g
          (Polynomial.aeval (X i : PlanePolynomial) H.derivative) := by
    change Polynomial.aeval ((polynomialConjugateSourceMapOverImage D g) (X i))
      H.derivative = (polynomialConjugateSourceMapOverImage D g)
        (Polynomial.aeval (X i : PlanePolynomial) H.derivative)
    exact Polynomial.aeval_algHom_apply (polynomialConjugateSourceMapOverImage D g) _ _
  simpa only [smul_eq_mul, hDerivative,
    coordinateRelation_conjugate_coefficientTerm D c hc hJ H i k hH g] using
    derivation_mem_iff_relationCoefficientTerm_divisible
      (coordinateRelationNormalFrame D c k)
      (polynomialConjugateSourceMap D g (X i)) H hz hjN Λ

end Conjugates

end

end CollisionIdeals.Planar
