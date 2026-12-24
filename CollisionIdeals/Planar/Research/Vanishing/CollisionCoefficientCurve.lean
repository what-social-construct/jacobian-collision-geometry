import CollisionIdeals.Planar.Research.Vanishing.CollisionCoefficientCriterion

/-!
# A target curve from a planar collision coefficient

A pole of a positive-power coefficient singles out a height-one prime in the
target and an irreducible equation for its closure. The fraction identity
keeps the coefficient, numerator and denominator at this same prime.
-/

set_option autoImplicit false

noncomputable section

namespace CollisionIdeals

/-- A positive-power, nonleading coefficient of a right-coordinate characteristic
polynomial has a pole along the target divisor cut out by `h`, with generic point `p`. -/
structure PlanarCollisionCoefficientCurve
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (i : Fin 2) (j : ℕ)
    (h : PolynomialImageAlgebra F) (p : PrimeSpectrum (PolynomialImageAlgebra F)) : Prop where
  index_pos : 0 < j
  index_lt : j < (planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)).natDegree
  irreducible : Irreducible h
  ideal_eq : p.asIdeal = Ideal.span {h}
  height_one : p.asIdeal.primeHeight = 1
  fraction : ∃ (r : PolynomialMapBaseFunctionField F) (a b : PolynomialImageAlgebra F),
    algebraMap (PolynomialMapBaseFunctionField F) (PolynomialMapSourceFunctionField F) r =
        (planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)).coeff j ∧
      ¬ h ∣ a ∧ h ∣ b ∧ b ≠ 0 ∧
      algebraMap (PolynomialImageAlgebra F) (PolynomialMapBaseFunctionField F) a =
        algebraMap (PolynomialImageAlgebra F) (PolynomialMapBaseFunctionField F) b * r

/-- Choosing any irreducible denominator factor that does not divide the
numerator gives the curve of that very factor, with generic point `(h)`. -/
theorem exists_planarCollisionCoefficientCurve_of_denominator_factor
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) (i : Fin 2) (j : ℕ)
    (hjpos : 0 < j) (hjlt : j <
      (planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)).natDegree)
    (r : PolynomialMapBaseFunctionField F) (h a b : PolynomialImageAlgebra F)
    (hr : algebraMap (PolynomialMapBaseFunctionField F) (PolynomialMapSourceFunctionField F) r =
      (planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)).coeff j)
    (hh : Irreducible h) (ha : ¬ h ∣ a) (hb : h ∣ b) (hb0 : b ≠ 0)
    (hab : algebraMap (PolynomialImageAlgebra F) (PolynomialMapBaseFunctionField F) a =
      algebraMap (PolynomialImageAlgebra F) (PolynomialMapBaseFunctionField F) b * r) :
    ∃ p, PlanarCollisionCoefficientCurve F hKeller i j h p := by
  let B := PolynomialImageAlgebra F
  let e := (AlgEquiv.ofInjective (coordinateAlgHom F)
    (coordinateAlgHom_injective_of_isKeller F hKeller)).toMulEquiv
  letI : UniqueFactorizationMonoid B := MulEquiv.uniqueFactorizationMonoid e inferInstance
  letI : IsNoetherianRing B := polynomialImageAlgebra_isNoetherianRing F
  have hhPrime : Prime h := hh.prime
  let p : PrimeSpectrum B := ⟨Ideal.span {h}, (Ideal.span_singleton_prime hhPrime.ne_zero).mpr hhPrime⟩
  exact ⟨p, hjpos, hjlt, hh, rfl, heightOne_prime_of_prime_element h hhPrime,
    r, a, b, hr, ha, hb, hb0, hab⟩

/-- The target-field representative of the coefficient is outside the local
ring at the generic point of this curve. -/
theorem PlanarCollisionCoefficientCurve.exists_coefficient_local_pole
    {F : PlanarPolynomialMap} {hKeller : IsPlanarKeller F} {i : Fin 2} {j : ℕ}
    {h : PolynomialImageAlgebra F} {p : PrimeSpectrum (PolynomialImageAlgebra F)}
    (H : PlanarCollisionCoefficientCurve F hKeller i j h p) :
    ∃ r : PolynomialMapBaseFunctionField F,
      algebraMap (PolynomialMapBaseFunctionField F) (PolynomialMapSourceFunctionField F) r =
          (planarGenericRightCollisionCharpoly F hKeller (MvPolynomial.X i)).coeff j ∧
        r ∉ Localization.subalgebra.ofField (PolynomialMapBaseFunctionField F)
          p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors := by
  obtain ⟨r, a, b, hr, ha, hb, _, hab⟩ := H.fraction
  refine ⟨r, hr, not_mem_localization_of_pole_certificate p r a b ?_ ?_ hab⟩
  · rwa [H.ideal_eq, Ideal.mem_span_singleton]
  · rwa [H.ideal_eq, Ideal.mem_span_singleton]

/-- The target generator has an irreducible equation in the two target variables.
Substituting the Keller coordinates into that equation gives the original generator. -/
theorem PlanarCollisionCoefficientCurve.exists_targetEquation
    {F : PlanarPolynomialMap} {hKeller : IsPlanarKeller F} {i : Fin 2} {j : ℕ}
    {h : PolynomialImageAlgebra F} {p : PrimeSpectrum (PolynomialImageAlgebra F)}
    (H : PlanarCollisionCoefficientCurve F hKeller i j h p) :
    ∃ f : PlanePolynomial, Irreducible f ∧ coordinateAlgHom F f = (h : PlanePolynomial) := by
  let e := AlgEquiv.ofInjective (coordinateAlgHom F) (coordinateAlgHom_injective_of_isKeller F hKeller)
  refine ⟨e.symm h, (MulEquiv.irreducible_iff e.symm).mpr H.irreducible, ?_⟩
  exact congrArg (fun z : PolynomialImageAlgebra F => (z : PlanePolynomial)) (e.apply_symm_apply h)

/-- A complex planar Keller source fails to be finite over its target exactly
when an actual characteristic coefficient has a target divisor of poles. -/
theorem planarSource_not_finite_iff_exists_collisionCoefficientCurve
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F) :
    ¬ Module.Finite (PolynomialImageAlgebra F) PlanePolynomial ↔
      ∃ i j h p, PlanarCollisionCoefficientCurve F hKeller i j h p := by
  classical
  let B := PolynomialImageAlgebra F
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  constructor
  · intro hNonfinite
    by_contra hNone
    apply hNonfinite
    apply (planarSource_finite_iff_genericRightCollisionCharpoly_positive_coeff_source_regular
      F hKeller).mpr
    intro i P j hjpos hjlt
    by_contra hOutside
    apply hNone
    letI : FiniteDimensional K L := polynomialSourceFunctionField_finiteDimensional_of_isKeller F hKeller
    let r : K := (Algebra.lmul K L (algebraMap PlanePolynomial L (MvPolynomial.X i))).charpoly.coeff j
    have hr : algebraMap K L r = P.coeff j := by
      rw [show P = _ from planarGenericRightCollisionCharpoly_eq_map F hKeller _, Polynomial.coeff_map]
    have hrOutside : r ∉ Set.range (algebraMap B K) := by
      rintro ⟨c, hc⟩
      apply hOutside
      exact ⟨c.1, (IsScalarTower.algebraMap_apply B K L c).trans
        ((congrArg (algebraMap K L) hc).trans hr)⟩
    letI : IsNoetherianRing B := polynomialImageAlgebra_isNoetherianRing F
    let e := (AlgEquiv.ofInjective (coordinateAlgHom F)
      (coordinateAlgHom_injective_of_isKeller F hKeller)).toMulEquiv
    letI : UniqueFactorizationMonoid B := MulEquiv.uniqueFactorizationMonoid e inferInstance
    obtain ⟨h, a, b, p, hh, hp, hheight, ha, hb, hb0, hab⟩ :=
      exists_prime_factor_pole_certificate (B := B) r hrOutside
    exact ⟨i, j, h, p, hjpos, hjlt, hh, hp, hheight, r, a, b, hr, ha, hb, hb0, hab⟩
  · rintro ⟨i, j, h, p, H⟩ hFinite
    letI := hFinite
    obtain ⟨r, a, b, hr, ha, hb, _, hab⟩ := H.fraction
    obtain ⟨c, hc⟩ := planarGenericRightCollisionCharpoly_coeff_mem_target_of_isIntegral
      F hKeller (MvPolynomial.X i) (IsIntegral.of_finite _ _) j
    have hcr : algebraMap B K c = r := by
      apply (algebraMap K L).injective
      rw [← IsScalarTower.algebraMap_apply B K L, hc, hr]
    have hac : a = b * c := by
      apply IsFractionRing.injective B K
      rw [map_mul, hcr]
      exact hab
    apply ha
    rw [hac]
    exact dvd_mul_of_dvd_left hb c

end CollisionIdeals

end
