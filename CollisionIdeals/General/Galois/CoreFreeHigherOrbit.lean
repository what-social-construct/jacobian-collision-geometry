import CollisionIdeals.General.Galois.NormalClosure
import CollisionIdeals.General.Galois.InertiaQuotient

/-!
# A higher-degree double-coset witness from a nontrivial fixing subgroup

For the marked normal closure of a finite extension, the fixing subgroup
`H` is core-free. If `H` is nontrivial, its action on the conjugate sheets
has an orbit of size greater than one. The index below is the group-side
degree `[H : H ∩ gHg⁻¹]` of the associated double-coset factor. Identifying
that factor with an actual generic collision component is separate.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

universe uK uL uN

namespace NormalClosureData

variable {K : Type uK} {L : Type uL} {N : Type uN}
variable [Field K] [Field L] [Field N]
variable [Algebra K L] [Algebra K N] [PerfectField K]

/-- A nontrivial marked fixing subgroup has a double-coset representative
whose orbit index is greater than one. This is a group-side witness, not yet
a constructed component of the collision algebra. -/
theorem exists_higherOrbit_of_fixing_ne_bot
    (D : NormalClosureData K L N)
    (hH : D.intermediateFixingSubgroup ≠ ⊥) :
    ∃ g : D.galoisGroup,
      1 < inertiaQuotientIndex D.intermediateFixingSubgroup
        (D.intermediateFixingSubgroup.map (MulAut.conj g).toMonoidHom) := by
  letI : Finite D.galoisGroup := D.finiteGaloisGroup
  exact exists_conjugate_one_lt_inertiaQuotientIndex
    D.intermediateFixingSubgroup D.intermediateFixingSubgroup
    D.intermediateFixingSubgroup_normalCore_eq_bot hH

end NormalClosureData

end

end CollisionIdeals
