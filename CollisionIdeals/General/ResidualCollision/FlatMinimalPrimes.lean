module

public import Mathlib.RingTheory.Ideal.GoingDown

@[expose] public section

/-!
# Minimal primes of a flat algebra over a domain

Every irreducible component of a flat algebra over a domain dominates the
base: its minimal prime contracts to zero. Going down already supplies the
claim, without any finiteness or reducedness assumption on the algebra.
-/

set_option autoImplicit false

namespace CollisionIdeals

/-- Every minimal prime of a flat algebra over a domain lies over zero. -/
theorem minimalPrime_comap_eq_bot_of_flat
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Flat R S] {Q : Ideal S} (hQ : Q ∈ minimalPrimes S) :
    Q.comap (algebraMap R S) = ⊥ := by
  letI : Q.IsPrime := Ideal.minimalPrimes_isPrime hQ
  obtain ⟨P, hPQ, hP, hUnder⟩ :=
    Q.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal R)) (q := Q.under R) bot_le
  have hQP : Q ≤ P := hQ.2 ⟨hP, bot_le⟩ hPQ
  have hEq : P = Q := le_antisymm hPQ hQP
  subst P
  exact hUnder.over.symm

end CollisionIdeals
