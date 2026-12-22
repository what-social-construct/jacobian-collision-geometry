import CollisionIdeals.General.Normalization.WeightedDegreeBounds
import CollisionIdeals.Planar.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Monomial

/-! A signed support bound controls the degree on each positive-weight
coordinate axis, even when the other coordinate has negative weight. -/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial

/-- Pull a plane polynomial back to the axis parametrized by the coordinate `i`. -/
def coordinateAxisRestriction (i : Fin 2) : PlanePolynomial →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun j => if j = i then Polynomial.X else 0)

@[simp] theorem coordinateAxisRestriction_X (i j : Fin 2) :
    coordinateAxisRestriction i (X j) = if j = i then Polynomial.X else 0 := by
  simp [coordinateAxisRestriction]

/-- Restriction retains precisely the pure powers of the axis coordinate. -/
theorem coordinateAxisRestriction_coeff (i : Fin 2) (p : PlanePolynomial) (n : ℕ) :
    (coordinateAxisRestriction i p).coeff n = coeff (Finsupp.single i n) p := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [MvPolynomial.algHom_C, Polynomial.algebraMap_eq, Polynomial.coeff_C, MvPolynomial.coeff_C]
    by_cases hn : n = 0
    · subst n
      simp
    · have hs : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i n :=
        Ne.symm (Finsupp.single_ne_zero.mpr hn)
      simp [hn, hs]
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, coordinateAxisRestriction_X]
    by_cases hji : j = i
    · subst j
      simp only [↓reduceIte]
      cases n with
      | zero => simp [coeff_mul_X']
      | succ n =>
        rw [Polynomial.coeff_mul_X, hp, Finsupp.single_add, coeff_mul_X]
    · simp [hji, coeff_mul_X', Finsupp.mem_support_iff]

/-- A weight bound below `(d+1) * w i` rules out pure powers of degree greater
than `d` on the axis of positive weight `w i`. -/
theorem coordinateAxisRestriction_natDegree_le_of_weightedDegree
    (i : Fin 2) (w : Fin 2 → ℤ) (p : PlanePolynomial) (d : ℕ) (m : ℤ)
    (hw : 0 < w i) (hm : weightedTotalDegree' w p ≤ (m : WithBot ℤ))
    (hcut : m < ((d : ℤ) + 1) * w i) :
    (coordinateAxisRestriction i p).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coordinateAxisRestriction_coeff]
  by_contra hne
  have hmem := MvPolynomial.mem_support_iff.mpr hne
  have hbound := (weightedTotalDegree'_le_coe_int_iff w p m).mp hm _ hmem
  rw [Finsupp.weight_single, nsmul_eq_mul] at hbound
  have hn' : (d : ℤ) + 1 ≤ (n : ℤ) := by omega
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hn' hw.le).trans hbound)) hcut

/-- Two quadratic-or-lower restrictions admit an affine-or-lower first
coordinate, either as given or by one linear target shear. -/
theorem coordinateAxisRestriction_quadratic_elimination
    (i : Fin 2) (p q : PlanePolynomial)
    (hp : (coordinateAxisRestriction i p).natDegree ≤ 2)
    (hq : (coordinateAxisRestriction i q).natDegree ≤ 2) :
    (coordinateAxisRestriction i p).natDegree ≤ 1 ∨
      ∃ a : ℂ, (coordinateAxisRestriction i (q - C a * p)).natDegree ≤ 1 := by
  let P := coordinateAxisRestriction i p
  let Q := coordinateAxisRestriction i q
  by_cases hc : P.coeff 2 = 0
  · exact Or.inl (Polynomial.natDegree_le_pred hp hc)
  · refine Or.inr ⟨Q.coeff 2 / P.coeff 2, ?_⟩
    rw [map_sub, map_mul, MvPolynomial.algHom_C]
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    change (Q - Polynomial.C (Q.coeff 2 / P.coeff 2) * P).coeff n = 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hn' : n = 2
    · subst n
      rw [div_mul_cancel₀ _ hc, sub_self]
    · have hlt : 2 < n := by omega
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero.mp hq n hlt,
        Polynomial.natDegree_le_iff_coeff_eq_zero.mp hp n hlt, mul_zero, sub_zero]

end

end CollisionIdeals.Planar
