import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Degree under diagonal restriction

Substituting the same indeterminate for both variables cannot increase
total degree. Over a domain, if a nonzero diagonal restriction attains
the total degree of a product, both factors attain their own total degrees.
-/

set_option autoImplicit false

namespace CollisionIdeals

open Polynomial

section CommSemiring

variable (k : Type*) [CommSemiring k]

/-- Restrict a bivariate polynomial to the diagonal (T=U). -/
noncomputable def diagonalPolynomial : MvPolynomial (Fin 2) k →ₐ[k] k[X] :=
  MvPolynomial.aeval (fun _ => Polynomial.X)

@[simp]
theorem diagonalPolynomial_X (i : Fin 2) :
    diagonalPolynomial k (MvPolynomial.X i) = Polynomial.X := by
  simp [diagonalPolynomial]

@[simp]
theorem diagonalPolynomial_C (r : k) :
    diagonalPolynomial k (MvPolynomial.C r) = Polynomial.C r := by
  simp [diagonalPolynomial, Polynomial.algebraMap_eq]

variable {k}

/-- Diagonal substitution cannot increase the degree of a bivariate
polynomial. -/
theorem diagonalPolynomial_natDegree_le_totalDegree (p : MvPolynomial (Fin 2) k) :
    (diagonalPolynomial k p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [diagonalPolynomial, MvPolynomial.aeval_monomial]
  simp only [Polynomial.algebraMap_eq, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.le_totalDegree hd)

end CommSemiring

section IsDomain

variable {k : Type*} [CommSemiring k] [IsDomain k]

/-- When the diagonal restriction of a product is nonzero and keeps
its total degree, both factors also keep their total degrees. -/
theorem diagonalPolynomial_natDegree_eq_totalDegree_of_mul
    (p q : MvPolynomial (Fin 2) k) (hnz : diagonalPolynomial k (p * q) ≠ 0)
    (h : (diagonalPolynomial k (p * q)).natDegree = (p * q).totalDegree) :
    (diagonalPolynomial k p).natDegree = p.totalDegree ∧
      (diagonalPolynomial k q).natDegree = q.totalDegree := by
  have hp : p ≠ 0 := fun he => hnz (by simp [he])
  have hq : q ≠ 0 := fun he => hnz (by simp [he])
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain hp hq] at h
  have hp' := diagonalPolynomial_natDegree_le_totalDegree p
  have hq' := diagonalPolynomial_natDegree_le_totalDegree q
  have hmul := Polynomial.natDegree_mul_le (p := diagonalPolynomial k p)
    (q := diagonalPolynomial k q)
  omega

end IsDomain

end CollisionIdeals
