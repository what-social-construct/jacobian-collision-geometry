import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.RingTheory.Localization.Defs

/-!
# Relative primality under localization

An injective localization of a ring with gcds preserves relative primality.
Clearing the denominators of a common divisor and its two quotients exhibits
its numerator as a divisor of a denominator times the original gcd.
-/

set_option autoImplicit false

namespace CollisionIdeals

/-- Relatively prime elements of a ring with gcds remain relatively prime
in an injective localization. This does not require a Bézout identity. -/
theorem isRelPrime_algebraMap_of_isLocalization
    {R S : Type*} [CommRing R] [CommRing S] [GCDMonoid R] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S]
    (hinj : Function.Injective (algebraMap R S))
    {p q : R} (h : IsRelPrime p q) :
    IsRelPrime (algebraMap R S p) (algebraMap R S q) := by
  intro z hp hq
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj M z
  obtain ⟨u', v', t, hu', hv'⟩ := IsLocalization.surj₂ M S u v
  have clear (b : R) (w : S) (w' : R)
      (hb : algebraMap R S b = z * w)
      (hw : w * algebraMap R S t = algebraMap R S w') :
      a ∣ ((s : R) * (t : R)) * b := by
    refine ⟨w', hinj ?_⟩
    simp only [map_mul]
    rw [hb, ← hz, ← hw]
    ac_rfl
  have ha : a ∣ ((s : R) * (t : R)) * gcd p q :=
    (dvd_gcd (clear p u u' hu hu') (clear q v v' hv hv')).trans
      (gcd_mul_left' ((s : R) * (t : R)) p q).dvd
  have hgcd : IsUnit (algebraMap R S (gcd p q)) :=
    (gcd_isUnit_iff_isRelPrime.mpr h).map (algebraMap R S)
  have hunit : IsUnit (algebraMap R S (((s : R) * (t : R)) * gcd p q)) := by
    simpa only [map_mul] using
      ((IsLocalization.map_units S s).mul (IsLocalization.map_units S t)).mul hgcd
  have haUnit : IsUnit (algebraMap R S a) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap R S) ha) hunit
  exact isUnit_of_mul_isUnit_left (hz.symm ▸ haUnit)

end CollisionIdeals
