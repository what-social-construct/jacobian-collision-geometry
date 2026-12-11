import CollisionIdeals.General.ResidualCollision.BivariateDividedDifference
import CollisionIdeals.General.ResidualCollision.DiagonalDegree
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Basic

/-!
# Coprime derivatives prevent a common divided-difference factor

Over a characteristic-zero field, a nonconstant polynomial's bivariate
divided difference keeps its total degree on the diagonal. Every factor
of that divided difference therefore keeps its total degree as well.
If the two diagonal derivatives are coprime, the diagonal of a common
factor is a unit, so the factor itself is a nonzero constant.

The conclusion is relative primality in two variables, not a Bézout
identity in the bivariate polynomial ring.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

variable {k : Type*} [Field k] [CharZero k]

theorem diagonalPolynomial_bivariateDividedDifference (p : Polynomial k) :
    diagonalPolynomial k (bivariateDividedDifference p) = p.derivative :=
  bivariateDividedDifference_diagonal p

/-- For a nonconstant polynomial, the diagonal already attains the
total-degree upper bound of the divided difference. -/
theorem bivariateDividedDifference_totalDegree_eq (p : Polynomial k) :
    (bivariateDividedDifference p).totalDegree = p.natDegree - 1 := by
  apply le_antisymm (bivariateDividedDifference_totalDegree_le p)
  by_cases hp : 0 < p.natDegree
  · have hd : p.derivative.natDegree = p.natDegree - 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_derivative_eq p hp)
    have h := diagonalPolynomial_natDegree_le_totalDegree (bivariateDividedDifference p)
    rwa [diagonalPolynomial_bivariateDividedDifference, hd] at h
  · have hzero : p.natDegree = 0 := Nat.eq_zero_of_not_pos hp
    simp [hzero]

/-- A factor of a divided difference with nonzero diagonal keeps its
degree when specialized to that diagonal. -/
theorem diagonalPolynomial_natDegree_eq_totalDegree_of_dvd_bivariateDividedDifference
    {p : Polynomial k} (hp : p.derivative ≠ 0)
    {h : MvPolynomial (Fin 2) k} (hh : h ∣ bivariateDividedDifference p) :
    (diagonalPolynomial k h).natDegree = h.totalDegree := by
  have hpPos : 0 < p.natDegree := Nat.pos_of_ne_zero
    (fun hz => hp (Polynomial.derivative_of_natDegree_zero hz))
  have hd : p.derivative.natDegree = p.natDegree - 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_derivative_eq p hpPos)
  obtain ⟨r, hr⟩ := hh
  have hNonzero : diagonalPolynomial k (h * r) ≠ 0 := by
    rwa [← hr, diagonalPolynomial_bivariateDividedDifference]
  have hDegree : (diagonalPolynomial k (h * r)).natDegree = (h * r).totalDegree := by
    rw [← hr, diagonalPolynomial_bivariateDividedDifference,
      bivariateDividedDifference_totalDegree_eq, hd]
  exact (diagonalPolynomial_natDegree_eq_totalDegree_of_mul h r hNonzero hDegree).1

/-- If the derivatives have a Bézout relation, any common factor of
the two bivariate divided differences is a unit. One of the original
polynomials is allowed to be constant. -/
theorem isRelPrime_bivariateDividedDifference_of_derivative
    (p q : Polynomial k) (hCoprime : IsCoprime p.derivative q.derivative) :
    IsRelPrime (bivariateDividedDifference p) (bivariateDividedDifference q) := by
  intro h hp hq
  have hDp : diagonalPolynomial k h ∣ p.derivative := by
    simpa only [diagonalPolynomial_bivariateDividedDifference] using
      map_dvd (diagonalPolynomial k) hp
  have hDq : diagonalPolynomial k h ∣ q.derivative := by
    simpa only [diagonalPolynomial_bivariateDividedDifference] using
      map_dvd (diagonalPolynomial k) hq
  have hUnit := hCoprime.isUnit_of_dvd' hDp hDq
  have hSome : p.derivative ≠ 0 ∨ q.derivative ≠ 0 := by
    by_contra! hz
    obtain ⟨a, b, hab⟩ := hCoprime
    simpa only [hz.1, hz.2, mul_zero, add_zero, zero_ne_one] using hab
  have hPreserved : (diagonalPolynomial k h).natDegree = h.totalDegree := by
    rcases hSome with hP | hQ
    · exact diagonalPolynomial_natDegree_eq_totalDegree_of_dvd_bivariateDividedDifference hP hp
    · exact diagonalPolynomial_natDegree_eq_totalDegree_of_dvd_bivariateDividedDifference hQ hq
  have hZero : h.totalDegree = 0 :=
    hPreserved.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hUnit)
  obtain ⟨c, rfl⟩ : ∃ c : k, h = MvPolynomial.C c :=
    ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hZero⟩
  have hc : IsUnit (Polynomial.C c) := by
    simpa only [diagonalPolynomial_C] using hUnit
  exact (Polynomial.isUnit_C.mp hc).map MvPolynomial.C

end

end CollisionIdeals
