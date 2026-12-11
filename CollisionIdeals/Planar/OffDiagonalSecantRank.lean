import CollisionIdeals.Planar.OffDiagonalSecant
import CollisionIdeals.Planar.ExplicitSecantCorner
import CollisionIdeals.Planar.ExplicitSecantSpecialization

/-!
# Rank zero in the ordered affine secant

On a field-valued point of the actual off-diagonal quotient, the ordered
secant matrix has rank at most one. Its entries all vanish precisely when
the mixed corner `(y₀, x₁)` is a third point in the same fiber, with both
endpoint coordinate differences nonzero. This describes the rank-zero
locus on every component; it does not exclude that locus.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial
open ExplicitSecant

/-- At an actual off-diagonal point, rank zero of the ordered secant is
equivalent to a third same-image point at the mixed corner. In the
reverse direction the collision equations recover the second column
from the first. -/
theorem offDiagonal_secant_entries_zero_iff_mixed_corner
    {E : Type*} [Field E]
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (ψ : OffDiagonalRing F →+* E) :
    let φ := ψ.comp (Ideal.Quotient.mk (collisionOffDiagonalIdeal F))
    (∀ i : Fin 2, φ (first (F i)) = 0 ∧ φ (second (F i)) = 0) ↔
      φ (diagonalGenerator 0) ≠ 0 ∧ φ (diagonalGenerator 1) ≠ 0 ∧
      ∀ i : Fin 2, φ (leftRename (F i)) = φ (cornerRename (F i)) := by
  let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
  let φ := ψ.comp π
  change (∀ i : Fin 2, φ (first (F i)) = 0 ∧ φ (second (F i)) = 0) ↔
    φ (diagonalGenerator 0) ≠ 0 ∧ φ (diagonalGenerator 1) ≠ 0 ∧
    ∀ i : Fin 2, φ (leftRename (F i)) = φ (cornerRename (F i))
  obtain ⟨c, hc, hJ⟩ := hKeller
  have hcE : φ (C c) ≠ 0 := by
    exact (map_ne_zero_iff (φ.comp C) (φ.comp C).injective).mpr hc
  have hJL := congrArg (fun p : PlanePolynomial => φ (leftRename p)) hJ
  have hJR := congrArg (fun p : PlanePolynomial => φ (rightRename p)) hJ
  simp only [jacobianDet_fin_two, map_sub, map_mul, leftRename_C] at hJL
  simp only [jacobianDet_fin_two, map_sub, map_mul, rightRename_C] at hJR
  constructor
  · intro hsec
    refine ⟨?_, ?_, ?_⟩
    · intro ha
      have h0 := (map_first_eq_leftRename_pderiv_of_diagonalGenerator_eq_zero
        φ (F 0) ha).symm.trans (hsec 0).1
      have h1 := (map_first_eq_leftRename_pderiv_of_diagonalGenerator_eq_zero
        φ (F 1) ha).symm.trans (hsec 1).1
      apply hcE
      simpa only [h0, h1, zero_mul, mul_zero, sub_self] using hJL.symm
    · intro hb
      have h0 := (map_second_eq_rightRename_pderiv_of_diagonalGenerator_eq_zero
        φ (F 0) hb).symm.trans (hsec 0).2
      have h1 := (map_second_eq_rightRename_pderiv_of_diagonalGenerator_eq_zero
        φ (F 1) hb).symm.trans (hsec 1).2
      apply hcE
      simpa only [h0, h1, zero_mul, mul_zero, sub_self] using hJR.symm
    · intro i
      have h := congrArg φ (leftRename_sub_cornerRename (F i))
      simp only [map_sub, map_mul, (hsec i).1, zero_mul] at h
      exact sub_eq_zero.mp h
  · rintro ⟨ha, hb, hcorner⟩ i
    have hFirst := congrArg φ (leftRename_sub_cornerRename (F i))
    simp only [map_sub, map_mul, hcorner i, sub_self] at hFirst
    have h0 : φ (first (F i)) = 0 := (mul_eq_zero.mp hFirst.symm).resolve_right ha
    have hRow : π (first (F i)) * π (diagonalGenerator 0) +
        π (second (F i)) * π (diagonalGenerator 1) = 0 :=
      offDiagonal_secant_row_eq_zero F i
    have hSecond := congrArg ψ hRow
    simp only [map_add, map_mul, map_zero] at hSecond
    change φ (first (F i)) * φ (diagonalGenerator 0) +
      φ (second (F i)) * φ (diagonalGenerator 1) = 0 at hSecond
    rw [h0, zero_mul, zero_add] at hSecond
    exact ⟨h0, (mul_eq_zero.mp hSecond).resolve_right hb⟩

/-- On any quotient imposing rank zero, both coordinate differences
are units. In particular this applies to the scheme cut out by the
four entries on a chosen component. -/
theorem offDiagonal_coordinateDifferences_isUnit_of_secant_entries_zero
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (J : Ideal (OffDiagonalRing F))
    (hJ : let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
      ∀ i : Fin 2, π (first (F i)) ∈ J ∧ π (second (F i)) ∈ J) :
    let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
    ∀ j : Fin 2, IsUnit (Ideal.Quotient.mk J (π (diagonalGenerator j))) := by
  classical
  let π := Ideal.Quotient.mk (collisionOffDiagonalIdeal F)
  change ∀ j : Fin 2, IsUnit (Ideal.Quotient.mk J (π (diagonalGenerator j)))
  intro j
  let d := Ideal.Quotient.mk J (π (diagonalGenerator j))
  change IsUnit d
  by_contra hUnit
  let I := Ideal.span {d}
  have hI : I ≠ ⊤ := fun h => hUnit (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P, hP, hIP⟩ := I.exists_le_maximal hI
  letI : P.IsMaximal := hP
  letI : Field ((OffDiagonalRing F ⧸ J) ⧸ P) := Ideal.Quotient.field P
  let ψ := (Ideal.Quotient.mk P).comp (Ideal.Quotient.mk J)
  have hEntries (i : Fin 2) : ψ (π (first (F i))) = 0 ∧
      ψ (π (second (F i))) = 0 := by
    change Ideal.Quotient.mk P (Ideal.Quotient.mk J (π (first (F i)))) = 0 ∧
      Ideal.Quotient.mk P (Ideal.Quotient.mk J (π (second (F i)))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJ i).1,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJ i).2, map_zero]
    exact ⟨rfl, rfl⟩
  have hDiff : ψ (π (diagonalGenerator j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hIP (Ideal.subset_span (Set.mem_singleton d)))
  obtain ⟨h0, h1, _⟩ := (offDiagonal_secant_entries_zero_iff_mixed_corner F hKeller ψ).mp hEntries
  fin_cases j
  · exact h0 hDiff
  · exact h1 hDiff

end

end CollisionIdeals.Planar
