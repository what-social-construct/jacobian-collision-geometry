import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.FieldSimp

/-!
# Parity of factors in a unique factorization domain

These lemmas detect a nonsquare associate by an irreducible factor of odd
multiplicity. They use associates, so no choice of normalized factors is needed.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

private theorem multiset_eq_double_of_even_counts {ι : Type*} [DecidableEq ι]
    (s : Multiset ι) (h : ∀ i : ι, Even (s.count i)) :
    ∃ t : Multiset ι, s = t + t := by
  classical
  let f := s.toFinsupp
  let g : ι →₀ ℕ := f.mapRange (fun n => n / 2) (by decide)
  refine ⟨g.toMultiset, ?_⟩
  apply Multiset.ext'
  intro i
  simp only [Multiset.count_add, Finsupp.count_toMultiset]
  obtain ⟨k, hk⟩ := h i
  change s.count i = s.count i / 2 + s.count i / 2
  omega

private theorem associates_square_of_even_counts
    {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    [Nontrivial R] [DecidableEq (Associates R)]
    (a : Associates R) (ha : a ≠ 0)
    (h : ∀ p : {q : Associates R // Irreducible q},
      Even (Associates.bcount p a.factors)) :
    ∃ b : Associates R, a = b ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s : Multiset {q : Associates R // Irreducible q},
      a.factors = WithTop.some s := Associates.factors_eq_some_iff_ne_zero.mpr ha
  have heven : ∀ p : {q : Associates R // Irreducible q}, Even (s.count p) := by
    intro p
    simpa only [hs, Associates.bcount] using h p
  obtain ⟨t, ht⟩ := multiset_eq_double_of_even_counts s heven
  refine ⟨Associates.FactorSet.prod (WithTop.some t), ?_⟩
  calc
    a = Associates.FactorSet.prod (WithTop.some s : Associates.FactorSet R) := by
      rw [← hs]
      exact (Associates.factors_prod a).symm
    _ = Associates.FactorSet.prod (WithTop.some (t + t) : Associates.FactorSet R) := by rw [ht]
    _ = (Associates.FactorSet.prod (WithTop.some t : Associates.FactorSet R)) ^ 2 := by
      rw [Associates.FactorSet.coe_add, Associates.prod_add, pow_two]

/-- If a nonzero associate is not a square, one irreducible factor has odd
multiplicity. -/
theorem exists_odd_factor_of_not_square_associate
    {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    [Nontrivial R] [DecidableEq (Associates R)]
    (a : Associates R) (ha : a ≠ 0)
    (h : ¬ ∃ b : Associates R, a = b ^ 2) :
    ∃ p : {q : Associates R // Irreducible q},
      ¬ Even (Associates.bcount p a.factors) := by
  by_contra hn
  push_neg at hn
  exact h (associates_square_of_even_counts a ha hn)

/-- A square factorization of the associate class of `a*b` makes `a/b` a
square in any fraction field, provided units of the base ring are squares. -/
theorem fraction_isSquare_of_mul_associates_square
    {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (hunit : ∀ u : Rˣ, IsSquare (u : R))
    (a b : R) (hb : b ≠ 0)
    (hsq : ∃ c : Associates R, Associates.mk (a * b) = c ^ 2) :
    IsSquare (algebraMap R K a / algebraMap R K b) := by
  obtain ⟨c, hc⟩ := hsq
  obtain ⟨z, rfl⟩ := Associates.mk_surjective c
  have hassoc : Associated (a * b) (z ^ 2) := by
    apply Associates.mk_eq_mk_iff_associated.mp
    rw [Associates.mk_pow]
    exact hc
  obtain ⟨u, hu⟩ := hassoc
  have humap : algebraMap R K (u : R) ≠ 0 := by
    intro hz
    exact Units.ne_zero u (IsFractionRing.to_map_eq_zero_iff.mp hz)
  have hbmap : algebraMap R K b ≠ 0 := by
    intro hz
    exact hb (IsFractionRing.to_map_eq_zero_iff.mp hz)
  have hsqmul : IsSquare (algebraMap R K (a * b)) := by
    have hunitmap : IsSquare (algebraMap R K (u : R)) :=
      (hunit u).map (algebraMap R K)
    have heq : algebraMap R K (a * b) =
        (algebraMap R K z) ^ 2 / algebraMap R K (u : R) := by
      apply (eq_div_iff humap).2
      simpa only [map_mul, map_pow] using congrArg (algebraMap R K) hu
    rw [heq]
    exact (IsSquare.sq _).div hunitmap
  have heq : algebraMap R K a / algebraMap R K b =
      algebraMap R K (a * b) / (algebraMap R K b) ^ 2 := by
    rw [map_mul]
    field_simp [hbmap]
  rw [heq]
  exact hsqmul.div (IsSquare.sq _)

/-- A nonsquare fraction has a numerator-denominator product with an
irreducible factor of odd multiplicity. This form avoids choosing a gcd or
normalization of fractions. -/
theorem exists_odd_factor_of_not_square_fraction
    {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Nontrivial R] [DecidableEq (Associates R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hunit : ∀ u : Rˣ, IsSquare (u : R))
    (d : K) (hd : ¬ IsSquare d) :
    ∃ a b : R, b ≠ 0 ∧ d = algebraMap R K a / algebraMap R K b ∧
      ∃ p : {q : Associates R // Irreducible q},
        ¬ Even (Associates.bcount p (Associates.mk (a * b)).factors) := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) d
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro ha
    apply hd
    rw [ha, map_zero, zero_div] at hab
    rw [← hab]
    exact ⟨0, by simp⟩
  have hab0 : Associates.mk (a * b) ≠ 0 :=
    Associates.mk_ne_zero.mpr (mul_ne_zero ha0 hb0)
  have hnot : ¬ ∃ c : Associates R, Associates.mk (a * b) = c ^ 2 := by
    intro hsq
    exact hd (hab ▸ fraction_isSquare_of_mul_associates_square hunit a b hb0 hsq)
  exact ⟨a, b, hb0, hab.symm,
    exists_odd_factor_of_not_square_associate _ hab0 hnot⟩

end

end CollisionIdeals
