import CollisionIdeals.Planar.Research.Vanishing.CollisionCoefficientCurve
import CollisionIdeals.Planar.Research.Vanishing.AffineCollisionCriterion
import CollisionIdeals.Planar.Research.Vanishing.ConjugateNormalizationOpen
import CollisionIdeals.General.Keller.ConjugateInvariantPole

/-!
# A coefficient denominator cuts out an omitted target curve

The generic right-coordinate coefficients belong to the actual invariant
algebra in the target function field. A pole certificate for one of those
coefficients therefore puts the whole corresponding irreducible curve in the
complement of the invariant open.
-/

set_option autoImplicit false

namespace CollisionIdeals

open Polynomial AlgebraicGeometry

noncomputable section

variable {F : PlanarPolynomialMap} {N : Type} [Field N]
  [Algebra (PolynomialMapBaseFunctionField F) N]

local notation "B₀" => PolynomialImageAlgebra F
local notation "K₀" => PolynomialMapBaseFunctionField F
local notation "L₀" => PolynomialMapSourceFunctionField F

variable [Algebra.IsSeparable (PolynomialMapBaseFunctionField F) N]

@[reducible] local instance : Algebra B₀ K₀ := OreLocalization.instAlgebra
local instance : SMul B₀ K₀ := Algebra.toSMul
local instance : Module B₀ K₀ := Algebra.toModule

@[reducible] local instance : Algebra B₀ N :=
  polynomialNormalExtensionBaseAlgebra (F := F) (N := N)

@[reducible] local instance (D : PolynomialNormalClosureData F N) :
    Algebra B₀ (polynomialConjugateInvariantAlgebra D) :=
  Subalgebra.algebra (polynomialConjugateInvariantAlgebra D)

local instance (D : PolynomialNormalClosureData F N) :
    SMul B₀ (polynomialConjugateInvariantAlgebra D) := Algebra.toSMul
local instance (D : PolynomialNormalClosureData F N) :
    Module B₀ (polynomialConjugateInvariantAlgebra D) := Algebra.toModule

@[reducible] local instance (D : PolynomialNormalClosureData F N) :
    Algebra B₀ (polynomialConjugateInvariantBaseAlgebra D) :=
  Subalgebra.algebra (polynomialConjugateInvariantBaseAlgebra D)

local instance (D : PolynomialNormalClosureData F N) :
    SMul B₀ (polynomialConjugateInvariantBaseAlgebra D) := Algebra.toSMul
local instance (D : PolynomialNormalClosureData F N) :
    Module B₀ (polynomialConjugateInvariantBaseAlgebra D) := Algebra.toModule

@[reducible] local instance (D : PolynomialNormalClosureData F N) :
    Algebra (polynomialConjugateInvariantAlgebra D) N :=
  ((polynomialConjugateAlgebra D).val.comp
    (polynomialConjugateInvariantAlgebra D).val).toAlgebra

local instance (D : PolynomialNormalClosureData F N) :
    SMul (polynomialConjugateInvariantAlgebra D) N := Algebra.toSMul

local instance (D : PolynomialNormalClosureData F N) :
    SMul (polynomialConjugateInvariantAlgebra D) (polynomialConjugateAlgebra D) := Algebra.toSMul

/-- On the invariant target open every right-coordinate characteristic
coefficient is represented by an element of its own ring of functions. -/
theorem planarGenericRightCollisionCharpoly_coeff_mem_invariants
    (D : PolynomialNormalClosureData F N) (hKeller : IsPlanarKeller F)
    (p : PlanePolynomial) (j : ℕ) :
    ∃ z : polynomialConjugateInvariantAlgebra D,
      algebraMap K₀ L₀ ((polynomialConjugateInvariantBaseEquiv D).symm z : K₀) =
        (planarGenericRightCollisionCharpoly F hKeller p).coeff j := by
  let C := polynomialConjugateInvariantAlgebra D
  let E := polynomialConjugateAlgebra D
  let x : L₀ := algebraMap PlanePolynomial L₀ p
  letI : FiniteDimensional K₀ L₀ :=
    polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
  letI : Algebra C K₀ := polynomialConjugateInvariantAlgebraBaseFieldAlgebra D
  letI : SMul C K₀ := Algebra.toSMul
  letI : IsScalarTower C K₀ N := polynomialConjugateInvariantAlgebra_baseField_normalTower D
  letI : IsScalarTower C E N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsFractionRing C K₀ := polynomialConjugateInvariantAlgebra_isFractionRing D
  letI : IsIntegrallyClosed C := Planar.Research.conjugateInvariantAlgebra_isIntegrallyClosed D hKeller
  letI : Algebra.IsIntegral C E := polynomialConjugateAlgebra_isIntegral_over_invariants D
  have hxE : D.embedding x ∈ E := by
    simpa only [polynomialConjugateSourceMapOverImage_apply, AlgEquiv.one_apply] using
      polynomialConjugateAlgebra_polynomial_mem D 1 p
  let y : E := ⟨D.embedding x, hxE⟩
  obtain ⟨q, hq, hy⟩ := Algebra.IsIntegral.isIntegral (R := C) y
  change aeval y q = 0 at hy
  have hxN : aeval (D.embedding x) q = 0 := by
    change aeval (algebraMap E N y) q = 0
    rw [Polynomial.aeval_algebraMap_apply, hy, map_zero]
  have hx : aeval x (q.map (algebraMap C K₀)) = 0 := by
    apply D.embedding.injective
    calc
      D.embedding (aeval x (q.map (algebraMap C K₀))) =
          aeval (D.embedding x) (q.map (algebraMap C K₀)) :=
        (Polynomial.aeval_algHom_apply D.embedding x _).symm
      _ = aeval (D.embedding x) q := Polynomial.aeval_map_algebraMap K₀ _ q
      _ = D.embedding 0 := hxN.trans (map_zero D.embedding).symm
  have hm : aeval (Algebra.lmul K₀ L₀ x) (q.map (algebraMap C K₀)) = 0 := by
    rw [Polynomial.aeval_algHom_apply, hx, map_zero]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (integral_charpoly_coeff_of_annihilator (Algebra.lmul K₀ L₀ x) q hq hm j)
  refine ⟨z, ?_⟩
  rw [planarGenericRightCollisionCharpoly_eq_map, Polynomial.coeff_map]
  exact congrArg (algebraMap K₀ L₀) hz

/-- Every prime on the curve of a coefficient denominator is omitted from
the actual invariant target open. The pole and the curve use the same
positive-power coefficient and the same principal height-one prime. -/
theorem PlanarCollisionCoefficientCurve.zeroLocus_subset_boundary
    {hKeller : IsPlanarKeller F} {i : Fin 2} {j : ℕ}
    {h : B₀} {p : PrimeSpectrum B₀}
    (H : PlanarCollisionCoefficientCurve F hKeller i j h p)
    (D : PolynomialNormalClosureData F N) :
    PrimeSpectrum.zeroLocus ({h} : Set B₀) ⊆
      (polynomialConjugateInvariantTargetOpen D hKeller : Set (Spec (.of B₀)))ᶜ := by
  obtain ⟨r, a, b, hr, ha, hb, _, hab⟩ := H.fraction
  obtain ⟨z, hz⟩ := planarGenericRightCollisionCharpoly_coeff_mem_invariants D hKeller
    (MvPolynomial.X i) j
  let e := polynomialConjugateInvariantBaseEquiv D
  have he : (e.symm z : K₀) = r :=
    (algebraMap K₀ L₀).injective (hz.trans hr.symm)
  have hC : algebraMap B₀ (polynomialConjugateInvariantAlgebra D) a =
      algebraMap B₀ (polynomialConjugateInvariantAlgebra D) b * z := by
    apply e.symm.injective
    rw [map_mul, e.symm.commutes, e.symm.commutes]
    apply Subtype.ext
    change algebraMap B₀ K₀ a = algebraMap B₀ K₀ b * (e.symm z : K₀)
    rwa [he]
  have ha' : a ∉ p.asIdeal := by rwa [H.ideal_eq, Ideal.mem_span_singleton]
  have hb' : b ∈ p.asIdeal := by rwa [H.ideal_eq, Ideal.mem_span_singleton]
  have hp := not_mem_invariantTargetOpen_of_pole_certificate D hKeller z p a b ha' hb' hC
  have hJ : polynomialConjugateInvariantBoundaryIdeal D hKeller ≤ p.asIdeal := by
    change p ∈ PrimeSpectrum.zeroLocus (polynomialConjugateInvariantBoundaryIdeal D hKeller : Set B₀)
    rw [polynomialConjugateInvariantBoundaryIdeal_zeroLocus]
    exact hp
  rw [← polynomialConjugateInvariantBoundaryIdeal_zeroLocus]
  intro q hq
  apply hJ.trans
  rw [H.ideal_eq]
  exact Ideal.span_le.mpr hq

/-- The generic point of the selected denominator curve is a minimal prime
of the reduced boundary of the same invariant target open. -/
theorem PlanarCollisionCoefficientCurve.minimalPrime_boundary
    {hKeller : IsPlanarKeller F} {i : Fin 2} {j : ℕ}
    {h : B₀} {p : PrimeSpectrum B₀}
    (H : PlanarCollisionCoefficientCurve F hKeller i j h p)
    (D : PolynomialNormalClosureData F N) :
    p.asIdeal ∈ (polynomialConjugateInvariantBoundaryIdeal D hKeller).minimalPrimes := by
  let J := polynomialConjugateInvariantBoundaryIdeal D hKeller
  have hJp : J ≤ p.asIdeal := by
    change p ∈ PrimeSpectrum.zeroLocus (polynomialConjugateInvariantBoundaryIdeal D hKeller : Set B₀)
    rw [polynomialConjugateInvariantBoundaryIdeal_zeroLocus]
    apply H.zeroLocus_subset_boundary D
    rw [PrimeSpectrum.mem_zeroLocus, H.ideal_eq]
    exact Ideal.subset_span
  refine ⟨⟨p.isPrime, hJp⟩, ?_⟩
  intro q hq hqp
  by_contra hn
  haveI : q.IsPrime := hq.1
  have hq0 : q ≠ ⊥ := fun h =>
    polynomialConjugateInvariantBoundaryIdeal_ne_bot D hKeller (le_bot_iff.mp (h ▸ hq.2))
  have h1 : 1 ≤ q.primeHeight := by
    have h := Ideal.primeHeight_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hq0)
    simpa only [← Ideal.height_eq_primeHeight, Ideal.height_bot, zero_add] using h
  have h2 := Ideal.primeHeight_add_one_le_of_lt (lt_of_le_not_ge hqp hn)
  rw [H.height_one] at h2
  exact (by decide : ¬ (1 + 1 : ℕ∞) ≤ 1) ((add_le_add h1 (le_refl 1)).trans h2)

end

end CollisionIdeals

namespace CollisionIdeals.Planar

/-- The affine collision obstruction persists exactly when a positive-power
coefficient supplies an irreducible target curve. Whole-plane finite étale
rigidity is used in passing from source finiteness to vanishing. -/
theorem planarObstructionIdeal_ne_bot_iff_exists_collisionCoefficientCurve
    (hRigidity : AffinePlaneFiniteEtaleRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    obstructionIdeal F ≠ ⊥ ↔ ∃ i j h p, PlanarCollisionCoefficientCurve F hKeller i j h p := by
  letI := polynomialCanonicalNormalClosure_isSeparable F hKeller
  let D := polynomialCanonicalNormalClosureData F hKeller
  exact (not_congr ((planarObstructionIdeal_eq_bot_iff_conjugateIntersection hRigidity D hKeller).trans
    (conjugateIntersection_eq_bot_iff_source_finite D))).trans
    (planarSource_not_finite_iff_exists_collisionCoefficientCurve F hKeller)

/-- A prescribed complex planar Keller map fails to be an automorphism
exactly when a coefficient denominator supplies such a curve. -/
theorem planar_not_isPolynomialAutomorphism_iff_exists_collisionCoefficientCurve
    (hRigidity : AffinePlaneFiniteEtaleRigidity)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    ¬ IsPolynomialAutomorphism F ↔ ∃ i j h p, PlanarCollisionCoefficientCurve F hKeller i j h p :=
  (not_congr (planarPolynomialAutomorphism_iff_obstructionIdeal_eq_bot_of_isKeller F hKeller)).trans
    (planarObstructionIdeal_ne_bot_iff_exists_collisionCoefficientCurve hRigidity F hKeller)

end CollisionIdeals.Planar
