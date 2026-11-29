import CollisionIdeals.ComplexThree.Examples.CubicKellerTrace
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Algebra

/-!
# The pole obstructing extension on the simple-root model

The persistent section is `(0,0,s)`. We construct restriction from the
actual polynomial-source local ring at `(0,0,0)` to `K[s]_(s)` and then to
`K(s)`. The normalized average `-1/(6s)` is not in the latter local ring.
Consequently no regular source germ can be the value of an extended
averaging operator on `x²`. Linearity and idempotence are not needed for
this obstruction: already the one required value cannot be regular.

This does not deny extension on the finite model retaining all roots.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CollisionIdeals.CubicKellerTrace

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

abbrev LineField := FractionRing (Polynomial K)

def lineParameter : LineField K := algebraMap (Polynomial K) (LineField K) Polynomial.X

omit [CharZero K] in
theorem lineParameter_ne_zero : lineParameter K ≠ 0 := by
  simp [lineParameter]

def boundaryAverage : LineField K := -1 / (6 * lineParameter K)

omit [CharZero K] in
/-- Multiplication by the parameter removes the displayed denominator. -/
theorem lineParameter_mul_boundaryAverage :
    lineParameter K * boundaryAverage K = -1 / 6 := by
  dsimp [boundaryAverage]
  field_simp [lineParameter_ne_zero K]

def lineOriginIdeal : Ideal (Polynomial K) := RingHom.ker (Polynomial.evalRingHom (0 : K))

instance lineOriginIdeal_isPrime : (lineOriginIdeal K).IsPrime := RingHom.ker_isPrime _

abbrev LineGerm := Localization.AtPrime (lineOriginIdeal K)

omit [CharZero K] in
private theorem lineDenominator_ne_zero (q : (lineOriginIdeal K).primeCompl) :
    (q : Polynomial K) ≠ 0 := by
  intro h
  have hq := q.property
  exact hq (by simp [h])

def lineGermToField : LineGerm K →+* LineField K :=
  IsLocalization.lift (M := (lineOriginIdeal K).primeCompl)
    (g := algebraMap (Polynomial K) (LineField K)) fun q =>
    IsUnit.mk0 _ (by simpa only [map_zero] using
      ((IsFractionRing.injective (Polynomial K) (LineField K)).ne
        (lineDenominator_ne_zero K q)))

omit [CharZero K] in
@[simp] theorem lineGermToField_algebraMap (p : Polynomial K) :
    lineGermToField K (algebraMap (Polynomial K) (LineGerm K) p) =
      algebraMap (Polynomial K) (LineField K) p := IsLocalization.lift_eq _ p

omit [CharZero K] in
theorem lineGermToField_injective : Function.Injective (lineGermToField K) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (lineOriginIdeal K).primeCompl (lineGermToField K)).mpr
  intro p q
  constructor
  · exact congrArg (lineGermToField K)
  · intro h
    simp only [lineGermToField_algebraMap] at h
    rw [(IsFractionRing.injective (Polynomial K) (LineField K)) h]

def lineResidue : LineGerm K →+* K :=
  IsLocalization.lift (M := (lineOriginIdeal K).primeCompl)
    (g := Polynomial.evalRingHom (0 : K)) fun q =>
    IsUnit.mk0 _ (show Polynomial.eval 0 (q : Polynomial K) ≠ 0 from q.property)

omit [CharZero K] in
@[simp] theorem lineResidue_algebraMap (p : Polynomial K) :
    lineResidue K (algebraMap (Polynomial K) (LineGerm K) p) =
      Polynomial.eval 0 p := IsLocalization.lift_eq _ p

/-- The pole is excluded from the actual local ring `K[s]_(s)`, not just
from its polynomial subring. -/
theorem boundaryAverage_not_mem_lineGerm :
    boundaryAverage K ∉ Set.range (lineGermToField K) := by
  rintro ⟨a, ha⟩
  have hmul : 6 * algebraMap (Polynomial K) (LineGerm K) Polynomial.X * a = -1 := by
    apply lineGermToField_injective K
    simp only [map_mul, map_ofNat, map_neg, map_one, lineGermToField_algebraMap, ha]
    change 6 * lineParameter K * boundaryAverage K = -1
    dsimp [boundaryAverage]
    field_simp [lineParameter_ne_zero K]
  have hres := congrArg (lineResidue K) hmul
  norm_num only [map_mul, map_ofNat, map_neg, map_one, lineResidue_algebraMap,
    Polynomial.eval_X, mul_zero, zero_mul] at hres

abbrev SourcePolynomial := MvPolynomial (Fin 3) K

def sourceOriginIdeal : Ideal (SourcePolynomial K) :=
  RingHom.ker (MvPolynomial.aeval (fun _ : Fin 3 => (0 : K))).toRingHom

instance sourceOriginIdeal_isPrime : (sourceOriginIdeal K).IsPrime := RingHom.ker_isPrime _

abbrev SourceGerm := Localization.AtPrime (sourceOriginIdeal K)

/-- Restriction to the persistent section of the explicit map. -/
def sectionPolynomial : SourcePolynomial K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (![0, 0, Polynomial.X] : Fin 3 → Polynomial K)

omit [CharZero K] in
theorem sectionPolynomial_eval_zero (p : SourcePolynomial K) :
    Polynomial.eval 0 (sectionPolynomial K p) =
      MvPolynomial.aeval (fun _ : Fin 3 => (0 : K)) p := by
  have h : (Polynomial.aeval (0 : K)).comp (sectionPolynomial K) =
      MvPolynomial.aeval (fun _ : Fin 3 => (0 : K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [sectionPolynomial]
  exact AlgHom.congr_fun h p

/-- Pullback of actual source germs to the local ring of the section. -/
def sectionGerm : SourceGerm K →+* LineGerm K :=
  IsLocalization.lift (M := (sourceOriginIdeal K).primeCompl)
    (g := (algebraMap (Polynomial K) (LineGerm K)).comp (sectionPolynomial K).toRingHom)
    fun q => by
      have hq : sectionPolynomial K (q : SourcePolynomial K) ∈
          (lineOriginIdeal K).primeCompl := by
        change Polynomial.eval 0 (sectionPolynomial K (q : SourcePolynomial K)) ≠ 0
        rw [sectionPolynomial_eval_zero]
        exact q.property
      exact IsLocalization.map_units (LineGerm K) ⟨_, hq⟩

def genericSection : SourceGerm K →+* LineField K :=
  (lineGermToField K).comp (sectionGerm K)

def sourceXGerm : SourceGerm K :=
  algebraMap (SourcePolynomial K) (SourceGerm K) (MvPolynomial.X 0)

/-- No regular germ near the point of the persistent section over zero
has the required generic average as its restriction. -/
theorem no_regular_source_germ_for_average :
    ¬ ∃ a : SourceGerm K, genericSection K a = boundaryAverage K := by
  rintro ⟨a, ha⟩
  exact boundaryAverage_not_mem_lineGerm K ⟨sectionGerm K a, ha⟩

/-- Any extension of the generic averaging projector would have to take
`x²` to a regular source germ with this section value. Even an arbitrary
function on the source germs cannot have that required value. -/
theorem no_averaging_projector_extension (E : SourceGerm K → SourceGerm K) :
    genericSection K (E ((sourceXGerm K)^2)) ≠ boundaryAverage K := by
  intro h
  exact no_regular_source_germ_for_average K ⟨_, h⟩

section SplittingField

variable {L : Type*} [Field L] [CharZero L] [Algebra (LineField K) L]

omit [CharZero K] in
/-- The split-fiber calculation is the pullback of this specific rational
function on the target line. -/
theorem normalizedTrace_x_sq_eq_boundaryAverage (m : L)
    (hm : m^2 = -algebraMap (LineField K) L (lineParameter K)) :
    Algebra.trace L (L × L × L) ((splitX m)^2) / 3 =
      algebraMap (LineField K) L (boundaryAverage K) := by
  rw [normalizedTrace_x_sq _ m
    (by simpa only [map_zero] using ((algebraMap (LineField K) L).injective.ne
      (lineParameter_ne_zero K))) hm]
  simp only [boundaryAverage, map_div₀, map_neg, map_one, map_mul, map_ofNat]

/-- The obstruction directly against the normalized trace in a splitting
field. Thus an operator agreeing generically with the averaging projector
cannot give a regular value on `x²` near the point over `s = 0`. -/
theorem no_averaging_projector_extension_split (m : L)
    (hm : m^2 = -algebraMap (LineField K) L (lineParameter K))
    (E : SourceGerm K → SourceGerm K) :
    algebraMap (LineField K) L
        (genericSection K (E ((sourceXGerm K)^2))) ≠
      Algebra.trace L (L × L × L) ((splitX m)^2) / 3 := by
  intro h
  rw [normalizedTrace_x_sq_eq_boundaryAverage K m hm] at h
  exact no_averaging_projector_extension K E
    ((algebraMap (LineField K) L).injective h)

end SplittingField

end

end CollisionIdeals.CubicKellerTrace
