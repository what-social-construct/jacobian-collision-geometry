import CollisionIdeals.General.Galois.PolynomialDescent

/-!
# A nontrivial fixing subgroup selects a generic collision image

The actual polynomial collision ring evaluates on the marked source sheet
and a conjugate sheet. If the marked fixing subgroup is nontrivial, one
right coordinate of such an image lies outside the marked left function
field. No claim of finite étaleness or boundary regularity is made here.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace CollisionIdeals

noncomputable section

open MvPolynomial

universe u

variable {k : Type u} [Field k] {n : ℕ}
variable {F : PolynomialSelfMap k n}
variable {N : Type u} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]

/-- A nontrivial fixing subgroup yields a concrete homomorphism from the
polynomial collision ring whose right coordinate does not descend to the
marked left function field. -/
theorem exists_collisionMap_rightCoordinate_outside_markedField
    [PerfectField (PolynomialMapBaseFunctionField F)]
    (D : PolynomialNormalClosureData F N)
    (hH : D.intermediateFixingSubgroup ≠ ⊥) :
    ∃ (g : D.galoisGroup) (i : Fin n),
      letI : Algebra (PolynomialImageAlgebra F) N :=
        polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
      letI : Algebra k N :=
        polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
      let φ : CollisionRing F →ₐ[k] N :=
        collisionLift (polynomialGaloisCollisionPair D 1 g)
      φ (collisionRight F (X i)) ∉ D.intermediateField := by
  classical
  have hNotNormal :
      ¬ Normal (PolynomialMapBaseFunctionField F)
        (PolynomialMapSourceFunctionField F) := by
    intro hNormal
    exact hH ((D.normal_iff_intermediateFixingSubgroup_eq_bot).mp hNormal)
  have hNotAll := (polynomialSource_normal_iff_conjugate_coordinates_mem D).not.mp
    hNotNormal
  push_neg at hNotAll
  obtain ⟨g, i, hi⟩ := hNotAll
  refine ⟨g, i, ?_⟩
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra k N :=
    polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  let φ : CollisionRing F →ₐ[k] N :=
    collisionLift (polynomialGaloisCollisionPair D 1 g)
  change φ (collisionRight F (X i)) ∉ D.intermediateField
  have hφ : φ (collisionRight F (X i)) =
      g (D.embedding
        (algebraMap (SourceRing k (Fin n))
          (PolynomialMapSourceFunctionField F) (X i))) := by
    change
      (collisionLift (polynomialGaloisCollisionPair D 1 g))
        (collisionRight F (X i)) = _
    rw [← AlgHom.comp_apply, collisionLift_comp_right]
    simp
  rw [hφ]
  exact hi

end

end CollisionIdeals
