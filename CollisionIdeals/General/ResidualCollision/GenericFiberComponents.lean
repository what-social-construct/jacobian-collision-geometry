module

public import CollisionIdeals.General.ResidualCollision.FlatMinimalPrimes
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

/-!
# Minimal primes of a flat algebra and its generic fiber

Every minimal prime survives localization to the fraction field of the
base. Extension and contraction identify the two sets of minimal primes.
The result needs neither finite generation nor a nonzero total space.
-/

set_option autoImplicit false

namespace CollisionIdeals

open scoped TensorProduct

noncomputable section

/-- Localizing a flat algebra over a domain at the generic point does not
remove any minimal primes. The forward map is contraction. -/
def flatGenericFiberMinimalPrimesEquiv
    (B O : Type*) [CommRing B] [IsDomain B] [CommRing O]
    [Algebra B O] [Module.Flat B O] :
    minimalPrimes (FractionRing B ⊗[B] O) ≃ minimalPrimes O := by
  let T := FractionRing B ⊗[B] O
  letI : Algebra O T := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid O (nonZeroDivisors B)
  letI : IsLocalization M T := IsLocalization.tensorRight (FractionRing B) _
  have hmem (P : Ideal T) : P ∈ minimalPrimes T ↔
      P.comap (algebraMap O T) ∈ minimalPrimes O := by
    have h := Set.ext_iff.mp (IsLocalization.minimalPrimes_map M T (⊥ : Ideal O)) P
    simpa only [Ideal.map_bot, minimalPrimes, Set.mem_preimage] using h
  have hdis (Q : minimalPrimes O) : Disjoint (M : Set O) (Q.1 : Set O) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨b, hb, rfl⟩ hx
    have hzero := minimalPrime_comap_eq_bot_of_flat (R := B) Q.2
    have hbQ : b ∈ Q.1.comap (algebraMap B O) := hx
    rw [hzero, Ideal.mem_bot] at hbQ
    exact nonZeroDivisors.ne_zero hb hbQ
  let extend (Q : minimalPrimes O) := Q.1.map (algebraMap O T)
  have hcontract (Q : minimalPrimes O) :
      (extend Q).comap (algebraMap O T) = Q.1 :=
    IsLocalization.comap_map_of_isPrime_disjoint M T Q.2.1.1 (hdis Q)
  refine ⟨fun P => ⟨P.1.comap (algebraMap O T), (hmem P.1).mp P.2⟩,
    fun Q => ⟨extend Q, (hmem (extend Q)).mpr
      (by simpa only [hcontract Q] using Q.2)⟩, ?_, ?_⟩
  · intro P
    exact Subtype.ext (IsLocalization.map_comap M T P.1)
  · intro Q
    exact Subtype.ext (hcontract Q)

/-- All primes in an Artinian ring are minimal. -/
def artinianMinimalPrimesEquivPrimeSpectrum
    (T : Type*) [CommRing T] [IsArtinianRing T] :
    minimalPrimes T ≃ PrimeSpectrum T where
  toFun P := ⟨P.1, P.2.1.1⟩
  invFun P := ⟨P.asIdeal, ⟨⟨P.isPrime, bot_le⟩, fun Q hQ hle => by
    letI : Q.IsPrime := hQ.1
    exact ((IsArtinianRing.isMaximal_of_isPrime Q).eq_of_le P.isPrime.ne_top hle).ge⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end

end CollisionIdeals
