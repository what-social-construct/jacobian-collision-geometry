import CollisionIdeals.Planar.Research.Vanishing.TwoSidedCancellation
import CollisionIdeals.Planar.Research.Vanishing.StrictCancellationTarget

/-!
# Normalizing a nonpositive target degree by a linear shear

When one sharp signed target degree is positive and the other is
nonpositive, an invertible linear target shear makes both degrees equal
to the positive one. The Jacobian, coordinate-image algebra, and
regularity in a fixed valuation ring are preserved. The resulting
weighted defect is strict.

This changes the target coordinate frame, not the source sheet or its
valuation. It does not exclude a boundary pole: the two new leading
forms coincide, and the inverse shear recovers the old degree profile.
-/

set_option autoImplicit false

namespace CollisionIdeals.Planar

noncomputable section

open MvPolynomial

/-- A nonpositive sharp degree can be replaced by the positive degree
using one of the existing invertible linear target shears. The same
valuation ring and source evaluation are used throughout. -/
theorem exists_strict_positive_target_frame_of_nonpositive_degree
    {N : Type*} [Field N] [Algebra ℂ N]
    (V : ValuationSubring N) (φ : PlanePolynomial →ₐ[ℂ] N)
    (F : PlanarPolynomialMap) (hKeller : IsPlanarKeller F)
    (hGround : ∀ c : ℂ, algebraMap ℂ N c ∈ V)
    (hRegular : ∀ j : Fin 2, φ (F j) ∈ V)
    (w : Fin 2 → ℤ) (m n : ℤ)
    (hPdeg : weightedTotalDegree' w (F 0) = (m : WithBot ℤ))
    (hQdeg : weightedTotalDegree' w (F 1) = (n : WithBot ℤ))
    (hProfile : (0 < m ∧ n ≤ 0) ∨ (0 < n ∧ m ≤ 0)) :
    ∃ G : PlanarPolynomialMap,
      IsPlanarKeller G ∧
      (coordinateAlgHom G).range = (coordinateAlgHom F).range ∧
      (∀ j : Fin 2, φ (G j) ∈ V) ∧
      (G = targetSubtract F (-1) 1 ∨ G = targetSubtractFirst F (-1) 1) ∧
      ∃ d : ℤ,
        weightedTotalDegree' w (G 0) = (d : WithBot ℤ) ∧
        weightedTotalDegree' w (G 1) = (d : WithBot ℤ) ∧
        0 < d ∧ w 0 + w 1 < d + d := by
  obtain ⟨c, hc, hJ⟩ := hKeller
  have hPbound : ∀ a ∈ (F 0).support, Finsupp.weight w a ≤ m :=
    fun a ha => weight_le_of_weightedTotalDegree'_eq_int w (F 0) hPdeg ha
  have hQbound : ∀ a ∈ (F 1).support, Finsupp.weight w a ≤ n :=
    fun a ha => weight_le_of_weightedTotalDegree'_eq_int w (F 1) hQdeg ha
  have hDefect : w 0 + w 1 ≤ m + n :=
    jacobianDefect_nonneg_of_constant F c hc hJ w m n hPbound hQbound
  rcases hProfile with ⟨hm, hn⟩ | ⟨hn, hm⟩
  · let G := targetSubtract F (-1) 1
    refine ⟨G, targetSubtract_isKeller F ⟨c, hc, hJ⟩ (-1) 1,
      coordinateAlgHom_targetSubtract_range F (-1) 1,
      targetSubtract_mem_valuationRing V φ F hGround hRegular (-1) 1,
      Or.inl rfl, m, ?_, ?_, hm, by omega⟩
    · simpa [G, targetSubtract] using hPdeg
    · have hsum := weightedTotalDegree'_add_eq_right_of_lt_int
        w (F 1) (F 0) n m hQdeg hPdeg (by omega)
      simpa [G, targetSubtract] using hsum
  · let G := targetSubtractFirst F (-1) 1
    refine ⟨G, targetSubtractFirst_isKeller F ⟨c, hc, hJ⟩ (-1) 1,
      coordinateAlgHom_targetSubtractFirst_range F (-1) 1,
      targetSubtractFirst_mem_valuationRing V φ F hGround hRegular (-1) 1,
      Or.inr rfl, n, ?_, ?_, hn, by omega⟩
    · have hsum := weightedTotalDegree'_add_eq_right_of_lt_int
        w (F 0) (F 1) m n hPdeg hQdeg (by omega)
      simpa [G, targetSubtractFirst] using hsum
    · simpa [G, targetSubtractFirst] using hQdeg

/-- At an actual ramified divisor, some *target frame* has two positive
sharp degrees and strict Jacobian defect. The frame is either the
original pair or one invertible linear shear, evaluated on the same
inertia-moved source sheet and in the same boundary DVR. This is a
necessary-condition certificate, not an exclusion theorem. -/
theorem exists_strict_positive_target_frame_at_ramified_divisor
    {F : PlanarPolynomialMap} {N : Type} [Field N]
    [Algebra (PolynomialMapBaseFunctionField F) N]
    (D : PolynomialNormalizationDiagram (F := F) (N := N))
    (hKeller : IsPlanarKeller F)
    (E : PolynomialRamifiedCodimensionOnePoint (F := F) (N := N)) :
    letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
    letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing :=
      (D.valuationAt E).topDiscrete
    let V := (D.valuationAt E).valuationRing
    let v := discreteValuationOfSubring V
    ∃ g σ : D.cover.normalClosure.galoisGroup,
      σ ∈ inertiaGroupAt (PolynomialMapBaseFunctionField F) V ∧
      σ ∉ D.cover.normalClosure.intermediateFixingSubgroup.map
        (MulAut.conj g).toMonoidHom ∧
      let φ := polynomialConjugateSourceMap D.cover.normalClosure g
      let w := valuationCoordinateWeights v φ
      (∃ i : Fin 2, 0 < w i) ∧
      ∃ G : PlanarPolynomialMap,
        IsPlanarKeller G ∧
        (coordinateAlgHom G).range = (coordinateAlgHom F).range ∧
        (∀ j : Fin 2, φ (G j) ∈ V) ∧
        (G = F ∨ G = targetSubtract F (-1) 1 ∨
          G = targetSubtractFirst F (-1) 1) ∧
        ∃ d₀ d₁ : ℤ,
          weightedTotalDegree' w (G 0) = (d₀ : WithBot ℤ) ∧
          weightedTotalDegree' w (G 1) = (d₁ : WithBot ℤ) ∧
          0 < d₀ ∧ 0 < d₁ ∧ w 0 + w 1 < d₀ + d₁ := by
  letI : Algebra ℂ N := polynomialNormalExtensionGroundAlgebra (F := F) (N := N)
  letI : IsDiscreteValuationRing (D.valuationAt E).valuationRing :=
    (D.valuationAt E).topDiscrete
  let V := (D.valuationAt E).valuationRing
  let v := discreteValuationOfSubring V
  obtain ⟨g, σ, hσ, hMoved, hPole, m, n, hPdeg, hQdeg, hPositive, _⟩ :=
    exists_boundary_weighted_initial_residue_certificate D hKeller E
  let φ := polynomialConjugateSourceMap D.cover.normalClosure g
  let w := valuationCoordinateWeights v φ
  have hRegular : ∀ j : Fin 2, φ (F j) ∈ V :=
    fun j => conjugateTarget_mem_boundaryValuationRing D E g j
  have hGround : ∀ c : ℂ, algebraMap ℂ N c ∈ V :=
    fun c => ground_mem_boundaryValuationRing D E c
  have hFrame (hProfile : (0 < m ∧ n ≤ 0) ∨ (0 < n ∧ m ≤ 0)) :
      ∃ G : PlanarPolynomialMap,
        IsPlanarKeller G ∧
        (coordinateAlgHom G).range = (coordinateAlgHom F).range ∧
        (∀ j : Fin 2, φ (G j) ∈ V) ∧
        (G = targetSubtract F (-1) 1 ∨ G = targetSubtractFirst F (-1) 1) ∧
        ∃ d : ℤ,
          weightedTotalDegree' w (G 0) = (d : WithBot ℤ) ∧
          weightedTotalDegree' w (G 1) = (d : WithBot ℤ) ∧
          0 < d ∧ w 0 + w 1 < d + d :=
    exists_strict_positive_target_frame_of_nonpositive_degree
      V φ F hKeller hGround hRegular w m n hPdeg hQdeg hProfile
  by_cases hm : 0 < m
  · by_cases hn : 0 < n
    · have hNe := not_boundary_balance_of_positive_degrees
        D hKeller E g hPole m n hPdeg hQdeg hm hn
      change m + n ≠ w 0 + w 1 at hNe
      obtain ⟨c, hc, hJ⟩ := hKeller
      have hPbound : ∀ a ∈ (F 0).support, Finsupp.weight w a ≤ m :=
        fun a ha => weight_le_of_weightedTotalDegree'_eq_int w (F 0) hPdeg ha
      have hQbound : ∀ a ∈ (F 1).support, Finsupp.weight w a ≤ n :=
        fun a ha => weight_le_of_weightedTotalDegree'_eq_int w (F 1) hQdeg ha
      have hNonneg : w 0 + w 1 ≤ m + n :=
        jacobianDefect_nonneg_of_constant F c hc hJ w m n hPbound hQbound
      have hStrict : w 0 + w 1 < m + n := by omega
      exact ⟨g, σ, hσ, hMoved, hPole, F, ⟨c, hc, hJ⟩, rfl,
        hRegular, Or.inl rfl, m, n, hPdeg, hQdeg, hm, hn, hStrict⟩
    · obtain ⟨G, hGKeller, hRange, hGRegular, hShape,
          d, hd₀, hd₁, hdPos, hStrict⟩ :=
        hFrame (Or.inl ⟨hm, le_of_not_gt hn⟩)
      exact ⟨g, σ, hσ, hMoved, hPole, G, hGKeller, hRange,
        hGRegular, Or.inr hShape, d, d, hd₀, hd₁, hdPos, hdPos, hStrict⟩
  · have hn : 0 < n := hPositive.resolve_left hm
    obtain ⟨G, hGKeller, hRange, hGRegular, hShape,
        d, hd₀, hd₁, hdPos, hStrict⟩ :=
      hFrame (Or.inr ⟨hn, le_of_not_gt hm⟩)
    exact ⟨g, σ, hσ, hMoved, hPole, G, hGKeller, hRange,
      hGRegular, Or.inr hShape, d, d, hd₀, hd₁, hdPos, hdPos, hStrict⟩

end

end CollisionIdeals.Planar
