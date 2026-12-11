import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Odd factors at a visible source prime

If a source prime contracts to the principal base prime `(π)`, any base
factor not divisible by `π` becomes a unit in the source local ring.
This is the localization handoff for an odd UFD factorization.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

/-- An odd factor count in the associate factorization yields a literal odd
power of an irreducible element, with a remainder not divisible by it. -/
theorem exists_odd_power_factor_of_odd_bcount
    {B : Type*} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B]
    [DecidableEq (Associates B)]
    (t : B) (ht : t ≠ 0)
    (p : {q : Associates B // Irreducible q})
    (hOdd : ¬ Even (Associates.bcount p (Associates.mk t).factors)) :
    ∃ (π r : B) (n : ℕ),
      Irreducible π ∧ t = π ^ (2 * n + 1) * r ∧ ¬ π ∣ r := by
  classical
  obtain ⟨π, hπmk⟩ := Associates.mk_surjective p.1
  have hπ : Irreducible π :=
    Associates.irreducible_mk.mp (hπmk.symm ▸ p.2)
  have hfin : FiniteMultiplicity π t :=
    FiniteMultiplicity.of_prime_left
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ) ht
  obtain ⟨r, hFactor, hr⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hCount : Associates.bcount p (Associates.mk t).factors = multiplicity π t := by
    apply Nat.le_antisymm
    · by_contra hle
      have hlt : multiplicity π t < Associates.bcount p (Associates.mk t).factors :=
        Nat.lt_of_not_ge hle
      have hPowAssoc : p.1 ^ (multiplicity π t + 1) ≤ Associates.mk t :=
        (Associates.prime_pow_le_iff_le_bcount
          (Associates.mk_ne_zero.mpr ht) p.2).mpr (Nat.succ_le_iff.mpr hlt)
      rw [← hπmk, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd] at hPowAssoc
      exact (hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)) hPowAssoc
    · have hPow : π ^ multiplicity π t ∣ t := pow_multiplicity_dvd π t
      have hPowAssoc : p.1 ^ multiplicity π t ≤ Associates.mk t := by
        rw [← hπmk, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd]
        exact hPow
      exact (Associates.prime_pow_le_iff_le_bcount
        (Associates.mk_ne_zero.mpr ht) p.2).mp hPowAssoc
  obtain ⟨n, hn⟩ := (Nat.not_even_iff_odd.mp (hCount ▸ hOdd)).exists_bit1
  exact ⟨π, r, n, hπ, hn ▸ hFactor, hr⟩

/-- A base factor outside the principal contraction of a source prime maps
to a unit in the source localization. -/
theorem isUnit_map_atPrime_of_not_dvd
    {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (q : Ideal A) [q.IsPrime]
    (π r : B)
    (hContract : q.under B = Ideal.span {π})
    (hr : ¬ π ∣ r) :
    IsUnit
      (algebraMap A (Localization.AtPrime q) (algebraMap B A r)) := by
  have hrq : algebraMap B A r ∉ q := by
    intro hq
    have hrp : r ∈ q.under B := hq
    rw [hContract, Ideal.mem_span_singleton] at hrp
    exact hr hrp
  exact (IsLocalization.AtPrime.isUnit_to_map_iff
    (Localization.AtPrime q) q (algebraMap B A r)).mpr hrq

/-- An odd factorization in the base becomes an odd uniformizer power times
a unit in the source local ring. The factorization itself is supplied by
the UFD calculation. -/
theorem exists_unit_odd_factor_atPrime
    {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (q : Ideal A) [q.IsPrime]
    (π r t : B) (n : ℕ)
    (hContract : q.under B = Ideal.span {π})
    (hr : ¬ π ∣ r)
    (hFactor : t = π ^ (2 * n + 1) * r) :
    ∃ u : (Localization.AtPrime q)ˣ,
      algebraMap A (Localization.AtPrime q) (algebraMap B A t) =
        (algebraMap A (Localization.AtPrime q) (algebraMap B A π)) ^
          (2 * n + 1) * (u : Localization.AtPrime q) := by
  obtain ⟨u, hu⟩ := isUnit_map_atPrime_of_not_dvd q π r hContract hr
  refine ⟨u, ?_⟩
  rw [hFactor, map_mul, map_pow, map_mul, map_pow]
  exact congrArg _ hu.symm

end

end CollisionIdeals
