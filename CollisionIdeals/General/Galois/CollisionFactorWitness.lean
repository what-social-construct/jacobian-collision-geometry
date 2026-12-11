import CollisionIdeals.General.Galois.Descent
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# A nontrivial fixing subgroup gives a nontrivial generic collision image

For a marked normal closure, nontriviality of the subgroup fixing the marked
source field gives a conjugate source element outside that field. The two
marked embeddings define a homomorphism out of the generic self-tensor
algebra, and the right generator maps to this non-descent witness.
-/

set_option autoImplicit false

namespace CollisionIdeals.NormalClosureData

noncomputable section

open scoped TensorProduct

universe u v w

variable {K : Type u} {L : Type v} {N : Type w}
  [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]

/-- If the subgroup fixing the marked field is nontrivial, some conjugate
of a marked field element lies outside that field. -/
theorem exists_conjugate_outside_markedField
    [PerfectField K] (D : NormalClosureData K L N)
    (hH : D.intermediateFixingSubgroup ≠ ⊥) :
    ∃ (g : D.galoisGroup) (x : L),
      g (D.embedding x) ∉ D.intermediateField := by
  classical
  have hNotNormal : ¬ Normal K L := by
    intro hNormal
    exact hH ((D.normal_iff_intermediateFixingSubgroup_eq_bot).mp hNormal)
  by_contra hNone
  apply hNotNormal
  apply (D.normal_iff_conjugate_mem).mpr
  intro g x
  by_contra hx
  exact hNone ⟨g, x, hx⟩

/-- The generic collision algebra maps to the normal closure by evaluating
its left factor at the marked source and its right factor on sheet `g`. -/
noncomputable def genericCollisionFactorMap
    (D : NormalClosureData K L N) (g : D.galoisGroup) :
    letI : Algebra L N := D.embedding.toRingHom.toAlgebra
    L ⊗[K] L →ₐ[L] N := by
  letI : Algebra L N := D.embedding.toRingHom.toAlgebra
  letI : IsScalarTower K L N :=
    IsScalarTower.of_algebraMap_eq fun x => (D.embedding.commutes x).symm
  let f : L ⊗[K] L →ₐ[K] N :=
    Algebra.TensorProduct.lift D.embedding
      (g.toAlgHom.comp D.embedding) (fun _ _ => mul_comm _ _)
  refine { f with commutes' := ?_ }
  intro x
  simp [f]
  change D.embedding x = D.embedding x
  rfl

@[simp] theorem genericCollisionFactorMap_right
    (D : NormalClosureData K L N) (g : D.galoisGroup) (x : L) :
    letI : Algebra L N := D.embedding.toRingHom.toAlgebra
    D.genericCollisionFactorMap g (1 ⊗ₜ[K] x) = g (D.embedding x) := by
  simp [genericCollisionFactorMap]

end

end CollisionIdeals.NormalClosureData
