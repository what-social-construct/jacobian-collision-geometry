import CollisionIdeals.General.Galois.PolynomialCollisionEvaluation

/-!
# The selected polynomial collision image

Evaluation on the marked and a conjugate sheet is an algebra map over the
left polynomial source.  Its range is the actual selected polynomial image,
before generic base change or normalization.  No Keller hypothesis is used.
-/

set_option autoImplicit false

namespace CollisionIdeals

open MvPolynomial

noncomputable section

universe u

variable {k : Type u} [Field k] {n : ℕ}
variable {F : PolynomialSelfMap k n}
variable {N : Type u} [Field N]
variable [Algebra (PolynomialMapBaseFunctionField F) N]

private theorem collisionRight_coordinates_generate_over_left
    (F : PolynomialSelfMap k n) :
    letI : Algebra (PolynomialSourceCoordinateRing k n) (CollisionRing F) :=
      (collisionLeft F).toRingHom.toAlgebra
    Algebra.adjoin (PolynomialSourceCoordinateRing k n)
        (Set.range fun i : Fin n => collisionRight F (X i)) = ⊤ := by
  letI : Algebra (PolynomialSourceCoordinateRing k n) (CollisionRing F) :=
    (collisionLeft F).toRingHom.toAlgebra
  let S : Subalgebra (PolynomialSourceCoordinateRing k n) (CollisionRing F) :=
    Algebra.adjoin (PolynomialSourceCoordinateRing k n)
      (Set.range fun i : Fin n => collisionRight F (X i))
  apply top_unique
  intro c hc
  clear hc
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  change (Ideal.Quotient.mkₐ k (collisionIdeal F) p) ∈ S
  induction p using MvPolynomial.induction_on with
  | C r =>
      have h : (Ideal.Quotient.mkₐ k (collisionIdeal F)) (C r) =
          collisionLeft F (C r) := by simp [collisionLeft]
      rw [h]
      exact S.algebraMap_mem _
  | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
  | mul_X p j hp =>
      rw [map_mul]
      cases j with
      | inl i =>
          have h : (Ideal.Quotient.mkₐ k (collisionIdeal F)) (X (Sum.inl i)) =
              collisionLeft F (X i) := by simp [collisionLeft, leftRename]
          rw [h]
          exact S.mul_mem hp (S.algebraMap_mem _)
      | inr i =>
          have h : (Ideal.Quotient.mkₐ k (collisionIdeal F)) (X (Sum.inr i)) =
              collisionRight F (X i) := by simp [collisionRight, rightRename]
          rw [h]
          exact S.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The collision evaluation, now regarded as a map over the marked left
source. -/
noncomputable def polynomialCollisionFactorOverSource
    (D : PolynomialNormalClosureData F N) (g : D.galoisGroup) :
    letI : Algebra (PolynomialSourceCoordinateRing k n) (CollisionRing F) :=
      (collisionLeft F).toRingHom.toAlgebra
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    letI : Algebra (PolynomialSourceCoordinateRing k n) N :=
      (polynomialConjugateSourceMapOverImage D 1).toRingHom.toAlgebra
    CollisionRing F →ₐ[PolynomialSourceCoordinateRing k n] N := by
  letI : Algebra (PolynomialSourceCoordinateRing k n) (CollisionRing F) :=
    (collisionLeft F).toRingHom.toAlgebra
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra (PolynomialSourceCoordinateRing k n) N :=
    (polynomialConjugateSourceMapOverImage D 1).toRingHom.toAlgebra
  letI : Algebra (PolynomialImageAlgebra F) (CollisionRing F) :=
    polynomialImageCollisionAlgebra F
  refine { (polynomialCollisionFactorOverImage D g).toRingHom with commutes' := ?_ }
  intro a
  change polynomialCollisionFactorOverImage D g (collisionLeft F a) =
    polynomialConjugateSourceMapOverImage D 1 a
  rw [polynomialCollisionFactorOverImage_left,
    polynomialConjugateSourceMapOverImage_apply]
  simp

/-- The image algebra of a selected pair of polynomial sheets, over the
marked left source.  This is not yet its finite normalization. -/
noncomputable def polynomialSelectedCollisionImage
    (D : PolynomialNormalClosureData F N) (g : D.galoisGroup) :
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    letI : Algebra (PolynomialSourceCoordinateRing k n) N :=
      (polynomialConjugateSourceMapOverImage D 1).toRingHom.toAlgebra
    Subalgebra (PolynomialSourceCoordinateRing k n) N := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra (PolynomialSourceCoordinateRing k n) N :=
    (polynomialConjugateSourceMapOverImage D 1).toRingHom.toAlgebra
  letI : Algebra (PolynomialSourceCoordinateRing k n) (CollisionRing F) :=
    (collisionLeft F).toRingHom.toAlgebra
  exact (polynomialCollisionFactorOverSource D g).range

/-- The selected image is generated over the marked left polynomial source
by the right coordinates of the conjugate sheet. -/
theorem polynomialSelectedCollisionImage_eq_adjoin
    (D : PolynomialNormalClosureData F N) (g : D.galoisGroup) :
    letI : Algebra (PolynomialImageAlgebra F) N :=
      polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
    letI : Algebra (PolynomialSourceCoordinateRing k n) N :=
      (polynomialConjugateSourceMapOverImage D 1).toRingHom.toAlgebra
    polynomialSelectedCollisionImage D g =
      Algebra.adjoin (PolynomialSourceCoordinateRing k n)
        (Set.range fun i : Fin n =>
          g (D.embedding
            (algebraMap (PolynomialSourceCoordinateRing k n)
              (PolynomialMapSourceFunctionField F) (X i)))) := by
  letI : Algebra (PolynomialImageAlgebra F) N :=
    polynomialNormalExtensionBaseAlgebra (F := F) (N := N)
  letI : Algebra (PolynomialSourceCoordinateRing k n) N :=
    (polynomialConjugateSourceMapOverImage D 1).toRingHom.toAlgebra
  letI : Algebra (PolynomialSourceCoordinateRing k n) (CollisionRing F) :=
    (collisionLeft F).toRingHom.toAlgebra
  let φ := polynomialCollisionFactorOverSource D g
  change φ.range = _
  have hφright (i : Fin n) : φ (collisionRight F (X i)) =
      g (D.embedding
        (algebraMap (PolynomialSourceCoordinateRing k n)
          (PolynomialMapSourceFunctionField F) (X i))) := by
    change polynomialCollisionFactorOverImage D g (collisionRight F (X i)) = _
    exact polynomialCollisionFactorOverImage_right D g (X i)
  calc
    φ.range = (⊤ : Subalgebra (PolynomialSourceCoordinateRing k n) (CollisionRing F)).map φ :=
      (Algebra.map_top φ).symm
    _ = (Algebra.adjoin (PolynomialSourceCoordinateRing k n)
          (Set.range fun i : Fin n => collisionRight F (X i))).map φ := by
      rw [collisionRight_coordinates_generate_over_left F]
    _ = Algebra.adjoin (PolynomialSourceCoordinateRing k n)
          (φ '' (Set.range fun i : Fin n => collisionRight F (X i))) :=
      AlgHom.map_adjoin φ _
    _ = _ := by
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hφright i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨collisionRight F (X i), ⟨i, rfl⟩, hφright i⟩

end

end CollisionIdeals
