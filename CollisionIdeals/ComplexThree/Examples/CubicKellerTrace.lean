import CollisionIdeals.ComplexThree.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The three sheets of the explicit cubic Keller map on a target line

For the explicit map in Paper I, the line `(s,0,0)` has the persistent
point `(0,0,s)` and the two points `(-1/(2m),3m,26m²)` with `m² = -s`.
We verify the fiber classification and compute the actual algebra trace
in the split three-sheet algebra. The general rank-three trace splitting
is not reproved here.

The marked-root description is in Mboya--Mboya--Kinyanjui,
arXiv:2611.34216v1, Section 7.2, Equation (7):
https://arxiv.org/html/2611.34216v1#S7.SS2 .
The identities and fiber classification below are checked independently.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CollisionIdeals.CubicKellerTrace

noncomputable section

variable {R : Type*} [CommRing R]

/-- The coordinate formula of the explicit map, usable over any commutative ring. -/
def mapFormula (p : Fin 3 → R) : Fin 3 → R :=
  let x := p 0
  let y := p 1
  let z := p 2
  ![(1 + x * y)^3 * z + y^2 * (1 + x * y) * (4 + 3 * x * y),
    y + 3 * x * (1 + x * y)^2 * z + 3 * x * y^2 * (4 + 3 * x * y),
    2 * x - 3 * x^2 * y - x^3 * z]

/-- The actual polynomial self-map `F₀` of complex affine three-space. -/
def F0 : ComplexThreePolynomialMap := mapFormula (fun i => MvPolynomial.X i)

/-- Evaluation of the actual polynomial map is the displayed coordinate formula. -/
theorem aeval_F0 (p : Fin 3 → ℂ) :
    (fun i => MvPolynomial.aeval p (F0 i)) = mapFormula p := by
  ext i
  fin_cases i <;> simp [F0, mapFormula]

/-- The simple root at infinity persists for every parameter value. -/
def infinityPoint (s : R) : Fin 3 → R := ![0, 0, s]

@[simp] theorem mapFormula_infinityPoint (s : R) :
    mapFormula (infinityPoint s) = ![s, 0, 0] := by
  ext i
  fin_cases i <;> simp [mapFormula, infinityPoint]

variable {K : Type*} [Field K] [CharZero K]

/-- A finite sheet with marked affine root `m`. -/
def finitePoint (m : K) : Fin 3 → K := ![-1 / (2 * m), 3 * m, 26 * m^2]

theorem mapFormula_finitePoint (m : K) (hm : m ≠ 0) :
    mapFormula (finitePoint m) = ![-m^2, 0, 0] := by
  ext i
  fin_cases i <;> simp [mapFormula, finitePoint] <;> field_simp [hm] <;> ring

/-- These are all the points of the fiber, not just three candidate points. -/
theorem fiber_line_iff (s : K) (p : Fin 3 → K) :
    mapFormula p = ![s, 0, 0] ↔
      p = infinityPoint s ∨
        ∃ m : K, m ≠ 0 ∧ m^2 = -s ∧ p = finitePoint m := by
  constructor
  · intro hp
    have h0 := congrFun hp 0
    have h1 := congrFun hp 1
    have h2 := congrFun hp 2
    simp only [mapFormula, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h0 h1 h2
    change 2 * p 0 - 3 * (p 0)^2 * p 1 - (p 0)^3 * p 2 = 0 at h2
    by_cases hx : p 0 = 0
    · left
      have hy : p 1 = 0 := by simpa [hx] using h1
      have hz : p 2 = s := by simpa [hx, hy] using h0
      ext i
      fin_cases i <;> simp [infinityPoint, hx, hy, hz]
    · right
      let m := -1 / (2 * p 0)
      have hm : m ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hx)
      have hxy : 2 * p 0 * p 1 + 3 = 0 := by
        have hmul : 2 * p 0 * (2 * p 0 * p 1 + 3) = 0 := by
          linear_combination (p 0)^2 * h1 + 3 * (1 + p 0 * p 1)^2 * h2
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hx)
      have hy : p 1 = 3 * m := by
        have hydiv : p 1 = -3 / (2 * p 0) := by
          apply (eq_div_iff (mul_ne_zero (show (2 : K) ≠ 0 by norm_num) hx)).mpr
          linear_combination hxy
        calc
          p 1 = -3 / (2 * p 0) := hydiv
          _ = 3 * m := by dsimp [m]; ring
      have hz : p 2 = 26 * m^2 := by
        apply mul_left_cancel₀ (pow_ne_zero 3 hx)
        have heq : (p 0)^3 * p 2 = 2 * p 0 - 3 * (p 0)^2 * p 1 := by
          linear_combination -h2
        rw [heq, hy]
        dsimp [m]
        field_simp [hx]
        ring
      have hpoint : p = finitePoint m := by
        ext i
        fin_cases i
        · change p 0 = -1 / (2 * m)
          dsimp [m]
          field_simp [hx]
        · exact hy
        · exact hz
      refine ⟨m, hm, ?_, hpoint⟩
      rw [hpoint, mapFormula_finitePoint m hm] at hp
      have hs := congrFun hp 0
      simp only [Matrix.cons_val_zero] at hs
      linear_combination -hs
  · rintro (rfl | ⟨m, hm, hs, rfl⟩)
    · exact mapFormula_infinityPoint s
    · rw [mapFormula_finitePoint m hm, hs, neg_neg]

/-- Over a field containing one finite root, these three points exhaust
the nondegenerate geometric fiber. -/
theorem fiber_line_three_points (s m : K) (hs : s ≠ 0) (hm : m^2 = -s)
    (p : Fin 3 → K) :
    mapFormula p = ![s, 0, 0] ↔ p = infinityPoint s ∨
      p = finitePoint m ∨ p = finitePoint (-m) := by
  have hm0 : m ≠ 0 := by
    intro h
    apply hs
    simpa [h] using hm.symm
  rw [fiber_line_iff]
  constructor
  · rintro (h | ⟨r, hr, hrs, hp⟩)
    · exact Or.inl h
    · have hsq : r^2 = m^2 := hrs.trans hm.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inr (Or.inl (h ▸ hp))
      · exact Or.inr (Or.inr (h ▸ hp))
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨m, hm0, hm, h⟩
    · exact Or.inr ⟨-m, neg_ne_zero.mpr hm0, by simpa only [neg_sq] using hm, h⟩

/-- The three-sheet classification directly for the polynomial map `F₀`. -/
theorem F0_fiber_line_three_points (s m : ℂ) (hs : s ≠ 0) (hm : m^2 = -s)
    (p : Fin 3 → ℂ) :
    (fun i => MvPolynomial.aeval p (F0 i)) = ![s, 0, 0] ↔
      p = infinityPoint s ∨ p = finitePoint m ∨ p = finitePoint (-m) := by
  rw [aeval_F0]
  exact fiber_line_three_points s m hs hm p

/-- Both finite sheets have the same square of the first coordinate. -/
theorem finitePoint_x_sq (s m : K) (hs : s ≠ 0) (hm : m^2 = -s) :
    (finitePoint m 0)^2 = -1 / (4 * s) := by
  change (-1 / (2 * m))^2 = _
  rw [div_pow, neg_sq, one_pow, mul_pow, hm]
  field_simp [hs]
  ring

/-- The first-coordinate function on the split generic fiber, including
the persistent sheet. -/
def splitX (m : K) : K × K × K :=
  (infinityPoint (-(m^2)) 0, finitePoint m 0, finitePoint (-m) 0)

omit [CharZero K] in
/-- The trace is the actual algebra trace of the three split sheets. -/
theorem trace_split (a b c : K) :
    Algebra.trace K (K × K × K) (a, b, c) = a + b + c := by
  simp only [Algebra.trace_prod_apply, Algebra.trace_self_apply]
  ring

/-- The requested normalized trace identity, for `s ≠ 0`. -/
theorem normalizedTrace_x_sq (s m : K) (hs : s ≠ 0) (hm : m^2 = -s) :
    Algebra.trace K (K × K × K) ((splitX m)^2) / 3 = -1 / (6 * s) := by
  change Algebra.trace K (K × K × K)
      ((infinityPoint (-(m^2)) 0)^2, (finitePoint m 0)^2,
        (finitePoint (-m) 0)^2) / 3 = _
  rw [trace_split, finitePoint_x_sq s m hs hm,
    finitePoint_x_sq s (-m) hs (by simpa only [neg_sq] using hm)]
  simp only [infinityPoint, Matrix.cons_val_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  field_simp [hs]
  ring

end

end CollisionIdeals.CubicKellerTrace
