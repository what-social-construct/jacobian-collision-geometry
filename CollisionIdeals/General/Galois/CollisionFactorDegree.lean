import CollisionIdeals.General.Galois.CollisionFactorWitness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.Field.IsField
import Mathlib.RingTheory.Ideal.Maps

/-!
# Degree of a selected generic collision image

When a conjugate source element does not descend to the marked source
field, the image of its generic collision map is a proper finite field
extension of the left source field. This gives a field quotient of the
generic collision algebra, without yet identifying an integral component
of the original polynomial collision scheme.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace CollisionIdeals.NormalClosureData

noncomputable section

open scoped TensorProduct

universe u v w

variable {K : Type u} {L : Type v} {N : Type w}
  [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]

/-- The selected generic collision image is a field, as an intermediate
subalgebra of a finite extension of the left source field. -/
theorem genericCollisionFactorMap_range_isField
    (D : NormalClosureData K L N) (g : D.galoisGroup) :
    letI : Algebra L N := D.embedding.toRingHom.toAlgebra
    IsField (D.genericCollisionFactorMap g).range := by
  letI : Algebra L N := D.embedding.toRingHom.toAlgebra
  letI : IsScalarTower K L N :=
    IsScalarTower.of_algebraMap_eq fun x => (D.embedding.commutes x).symm
  letI : FiniteDimensional K N := D.finiteNormal
  letI : FiniteDimensional L N :=
    Module.Finite.of_restrictScalars_finite K L N
  letI : Algebra.IsAlgebraic L N := Algebra.IsAlgebraic.of_finite L N
  exact Subalgebra.isField_of_algebraic
    (A := (D.genericCollisionFactorMap g).range)

/-- The selected generic collision map cuts out a maximal ideal of the
generic collision algebra, so its field image is a literal field quotient. -/
theorem genericCollisionFactorMap_ker_isMaximal
    (D : NormalClosureData K L N) (g : D.galoisGroup) :
    letI : Algebra L N := D.embedding.toRingHom.toAlgebra
    (RingHom.ker (D.genericCollisionFactorMap g)).IsMaximal := by
  letI : Algebra L N := D.embedding.toRingHom.toAlgebra
  let φ := D.genericCollisionFactorMap g
  letI : Field φ.range :=
    IsField.toField (D.genericCollisionFactorMap_range_isField g)
  have hmax : (RingHom.ker φ.rangeRestrict).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective φ.rangeRestrict
      (AlgHom.rangeRestrict_surjective φ)
  simpa only [AlgHom.ker_rangeRestrict] using hmax

/-- A right conjugate outside the marked field makes the selected generic
collision field quotient have left-source degree greater than one. -/
theorem one_lt_genericCollisionFactorMap_range_finrank
    (D : NormalClosureData K L N) (g : D.galoisGroup) (x : L)
    (hx : g (D.embedding x) ∉ D.intermediateField) :
    letI : Algebra L N := D.embedding.toRingHom.toAlgebra
    1 < Module.finrank L (D.genericCollisionFactorMap g).range := by
  classical
  letI : Algebra L N := D.embedding.toRingHom.toAlgebra
  letI : IsScalarTower K L N :=
    IsScalarTower.of_algebraMap_eq fun x => (D.embedding.commutes x).symm
  letI : FiniteDimensional K N := D.finiteNormal
  letI : FiniteDimensional L N :=
    Module.Finite.of_restrictScalars_finite K L N
  let E : Subalgebra L N := (D.genericCollisionFactorMap g).range
  have hne : E ≠ ⊥ := by
    intro hbot
    have hmem : g (D.embedding x) ∈ E := by
      exact ⟨1 ⊗ₜ[K] x, D.genericCollisionFactorMap_right g x⟩
    rw [hbot, Algebra.mem_bot] at hmem
    obtain ⟨y, hy⟩ := hmem
    apply hx
    exact (AlgHom.mem_fieldRange).mpr ⟨y, hy⟩
  have hne1 : Module.finrank L E ≠ 1 := by
    intro h
    exact hne (Subalgebra.finrank_eq_one_iff.mp h)
  exact (Nat.one_lt_iff_ne_zero_and_ne_one).mpr
    ⟨Nat.ne_of_gt Module.finrank_pos, hne1⟩

/-- A nontrivial marked fixing subgroup selects a generic collision field
quotient of degree greater than one over the left source field. -/
theorem exists_higherDegreeGenericCollisionFactor_of_fixing_ne_bot
    [PerfectField K] (D : NormalClosureData K L N)
    (hH : D.intermediateFixingSubgroup ≠ ⊥) :
    ∃ g : D.galoisGroup,
      letI : Algebra L N := D.embedding.toRingHom.toAlgebra
      1 < Module.finrank L (D.genericCollisionFactorMap g).range := by
  obtain ⟨g, x, hx⟩ := D.exists_conjugate_outside_markedField hH
  exact ⟨g, D.one_lt_genericCollisionFactorMap_range_finrank g x hx⟩

end

end CollisionIdeals.NormalClosureData
