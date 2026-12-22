import CollisionIdeals.Planar.Research.Vanishing.AxisWeightedDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Injectivity on a coordinate axis

A planar Keller map restricts to a parametrized curve whose two
derivatives generate the unit ideal. A linear combination with coefficients
not both zero and degree at most one gives an injective parametrization,
including when the combination is constant.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

open MvPolynomial
noncomputable section

/-- Differentiating along an axis commutes with restriction to it. -/
theorem derivative_coordinateAxisRestriction (i : Fin 2) (p : PlanePolynomial) :
    (coordinateAxisRestriction i p).derivative = coordinateAxisRestriction i (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [coordinateAxisRestriction, Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    by_cases hj : j = i
    · subst j
      simpa [coordinateAxisRestriction, Derivation.leibniz, smul_eq_mul,
        Polynomial.derivative_mul, Pi.single_apply, add_comm, mul_comm] using hp
    · simp [coordinateAxisRestriction, Derivation.leibniz, smul_eq_mul, hj]

private theorem axisDerivatives_isCoprime (F : PlanarPolynomialMap)
    (hKeller : IsPlanarKeller F) (i : Fin 2) :
    IsCoprime (coordinateAxisRestriction i (F 0)).derivative
      (coordinateAxisRestriction i (F 1)).derivative := by
  obtain ⟨c, hc, hJ⟩ := hKeller
  rw [jacobianDet_fin_two] at hJ
  let ρ := coordinateAxisRestriction i
  have hJ' : ρ (pderiv 0 (F 0)) * ρ (pderiv 1 (F 1)) -
      ρ (pderiv 1 (F 0)) * ρ (pderiv 0 (F 1)) = Polynomial.C c := by
    simpa only [map_sub, map_mul, ρ, coordinateAxisRestriction, aeval_C,
      Polynomial.algebraMap_eq] using congrArg ρ hJ
  have hInv : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  rw [derivative_coordinateAxisRestriction, derivative_coordinateAxisRestriction]
  change IsCoprime (ρ (pderiv i (F 0))) (ρ (pderiv i (F 1)))
  fin_cases i
  · change IsCoprime (ρ (pderiv 0 (F 0))) (ρ (pderiv 0 (F 1)))
    refine ⟨Polynomial.C c⁻¹ * ρ (pderiv 1 (F 1)),
        -(Polynomial.C c⁻¹ * ρ (pderiv 1 (F 0))), ?_⟩
    linear_combination Polynomial.C c⁻¹ * hJ' + hInv
  · change IsCoprime (ρ (pderiv 1 (F 0))) (ρ (pderiv 1 (F 1)))
    refine ⟨-(Polynomial.C c⁻¹ * ρ (pderiv 0 (F 1))),
        Polynomial.C c⁻¹ * ρ (pderiv 0 (F 0)), ?_⟩
    linear_combination Polynomial.C c⁻¹ * hJ' + hInv

private theorem eval_injective_of_isUnit_derivative (p : Polynomial ℂ)
    (h : IsUnit p.derivative) : Function.Injective (fun t => p.eval t) := by
  obtain ⟨a, ha, ha'⟩ := Polynomial.isUnit_iff.mp h
  have hDer : (p - Polynomial.C a * Polynomial.X).derivative = 0 := by
    simp [Polynomial.derivative_mul, ← ha']
  obtain hConst := Polynomial.eq_C_of_derivative_eq_zero hDer
  intro s t hst
  have hEq := (congrArg (Polynomial.eval s) hConst).trans
    (by simpa only [Polynomial.eval_C] using (congrArg (Polynomial.eval t) hConst).symm)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    hst] at hEq
  exact mul_left_cancel₀ ha.ne_zero (sub_right_inj.mp hEq)

private theorem injective_axis_pair_of_affine_combination
    (p q : Polynomial ℂ) (hcop : IsCoprime p.derivative q.derivative)
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hDegree : (Polynomial.C a * p + Polynomial.C b * q).natDegree ≤ 1) :
    Function.Injective (fun t : ℂ => (p.eval t, q.eval t)) := by
  obtain ⟨s, k, hForm⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hDegree
  intro t u hEq
  have hp := congrArg Prod.fst hEq
  have hq := congrArg Prod.snd hEq
  change p.eval t = p.eval u at hp
  change q.eval t = q.eval u at hq
  by_cases hs : s = 0
  · subst s
    have hDer := congrArg Polynomial.derivative hForm
    simp [Polynomial.derivative_mul] at hDer
    obtain ⟨A, B, hAB⟩ := hcop
    cases hab with
    | inl ha =>
      have hunit : IsUnit (Polynomial.C a) := (isUnit_iff_ne_zero.mpr ha).map Polynomial.C
      have hmul : (Polynomial.C a * B - Polynomial.C b * A) * q.derivative = Polynomial.C a := by
        linear_combination Polynomial.C a * hAB - A * hDer
      exact eval_injective_of_isUnit_derivative q
        (isUnit_of_mul_isUnit_right (hmul.symm ▸ hunit)) hq
    | inr hb =>
      have hunit : IsUnit (Polynomial.C b) := (isUnit_iff_ne_zero.mpr hb).map Polynomial.C
      have hmul : (Polynomial.C b * A - Polynomial.C a * B) * p.derivative = Polynomial.C b := by
        linear_combination Polynomial.C b * hAB - B * hDer
      exact eval_injective_of_isUnit_derivative p
        (isUnit_of_mul_isUnit_right (hmul.symm ▸ hunit)) hp
  · have ht := congrArg (Polynomial.eval t) hForm
    have hu := congrArg (Polynomial.eval u) hForm
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at ht hu
    rw [hp, hq, hu] at ht
    exact mul_left_cancel₀ hs (add_right_cancel ht.symm)

/-- If some nontrivial linear combination of the two restricted outputs has
degree at most one, the map is injective on the specified coordinate axis. -/
theorem injective_on_coordinateAxis_of_linear_combination_natDegree_le_one
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (i : Fin 2)
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hDegree : (Polynomial.C a * coordinateAxisRestriction i (F 0) +
      Polynomial.C b * coordinateAxisRestriction i (F 1)).natDegree ≤ 1) :
    Function.Injective (fun t : ℂ => fun j : Fin 2 => (coordinateAxisRestriction i (F j)).eval t) := by
  intro t u h
  apply injective_axis_pair_of_affine_combination _ _ (axisDerivatives_isCoprime F hKeller i)
    a b hab hDegree
  exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- One restricted component of degree at most one suffices for injectivity
on the specified coordinate axis. -/
theorem injective_on_coordinateAxis_of_component_natDegree_le_one
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (i j : Fin 2)
    (hDegree : (coordinateAxisRestriction i (F j)).natDegree ≤ 1) :
    Function.Injective (fun t : ℂ => fun k : Fin 2 => (coordinateAxisRestriction i (F k)).eval t) := by
  fin_cases j
  · exact injective_on_coordinateAxis_of_linear_combination_natDegree_le_one F hKeller i
      1 0 (Or.inl one_ne_zero) (by simpa using hDegree)
  · exact injective_on_coordinateAxis_of_linear_combination_natDegree_le_one F hKeller i
      0 1 (Or.inr one_ne_zero) (by simpa using hDegree)

end
end CollisionIdeals.Planar
