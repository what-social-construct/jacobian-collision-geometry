module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

@[expose] public section

/-!
# Prime ideals of the remaining-root algebra

Over a field, a prime of `AdjoinRoot p` pulls back to a nonzero
principal prime of the polynomial ring if `p ≠ 0`. Its unique monic
generator is an irreducible divisor of `p`. This description permits
the constant case, where both sets are empty.
-/

set_option autoImplicit false

namespace CollisionIdeals

open Polynomial

noncomputable section

universe u

variable {L : Type u} [Field L]

def monicFactorToPolynomialPrime (p : L[X])
    (f : {f : L[X] // f.Monic ∧ Irreducible f ∧ f ∣ p}) :
    PrimeSpectrum.zeroLocus (R := L[X]) (Ideal.span {p} : Ideal L[X]) :=
  ⟨⟨Ideal.span {f.val},
    (Ideal.span_singleton_prime f.prop.2.1.ne_zero).mpr
      (irreducible_iff_prime.mp f.prop.2.1)⟩,
    Ideal.span_singleton_le_span_singleton.mpr f.prop.2.2⟩

theorem monicFactorToPolynomialPrime_bijective (p : L[X]) (hp : p ≠ 0) :
    Function.Bijective (monicFactorToPolynomialPrime p) := by
  classical
  constructor
  · intro f g h
    apply Subtype.ext
    have hSpan : (Ideal.span {f.val} : Ideal L[X]) = Ideal.span {g.val} :=
      congrArg (fun P => P.val.asIdeal) h
    exact Polynomial.eq_of_monic_of_associated f.prop.1 g.prop.1
      (Ideal.span_singleton_eq_span_singleton.mp hSpan)
  · intro P
    let I := P.val.asIdeal
    let g := Submodule.IsPrincipal.generator I
    have hgSpan : Ideal.span {g} = I := Ideal.span_singleton_generator I
    have hg : g ≠ 0 := by
      intro h
      have hpI : p ∈ I := P.prop (Ideal.subset_span (Set.mem_singleton p))
      rw [← hgSpan, h, Ideal.span_singleton_zero, Ideal.mem_bot] at hpI
      exact hp hpI
    let f := normalize g
    have hfSpan : Ideal.span {f} = I :=
      (Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize g).symm).trans hgSpan
    have hfMonic : f.Monic := monic_normalize hg
    have hfPrime : (Ideal.span {f} : Ideal L[X]).IsPrime := hfSpan ▸ P.val.isPrime
    have hfIrr : Irreducible f := ((Ideal.span_singleton_prime hfMonic.ne_zero).mp hfPrime).irreducible
    have hfDvd : f ∣ p :=
      Ideal.span_singleton_le_span_singleton.mp (hfSpan.symm ▸ P.prop)
    exact ⟨⟨f, hfMonic, hfIrr, hfDvd⟩, Subtype.ext (PrimeSpectrum.ext hfSpan)⟩

/-- The primes of `L[X] / (p)` correspond to the monic irreducible factors
of `p`, with no repeated index for a repeated factor. -/
def adjoinRootPrimeSpectrumEquivMonicFactors (p : L[X]) (hp : p ≠ 0) :
    PrimeSpectrum (AdjoinRoot p) ≃ {f : L[X] // f.Monic ∧ Irreducible f ∧ f ∣ p} :=
  (Ideal.primeSpectrumQuotientOrderIsoZeroLocus (Ideal.span {p})).toEquiv.trans
    (Equiv.ofBijective _ (monicFactorToPolynomialPrime_bijective p hp)).symm

/-- The residual polynomial factor generates the pullback of the prime
along the polynomial quotient map. -/
theorem adjoinRootPrimeSpectrumEquivMonicFactors_span (p : L[X]) (hp : p ≠ 0)
    (P : PrimeSpectrum (AdjoinRoot p)) :
    Ideal.span {((adjoinRootPrimeSpectrumEquivMonicFactors p hp) P).val} =
      P.asIdeal.comap (AdjoinRoot.mk p) := by
  let e := Equiv.ofBijective _ (monicFactorToPolynomialPrime_bijective p hp)
  have h := e.apply_symm_apply
    ((Ideal.primeSpectrumQuotientOrderIsoZeroLocus (Ideal.span {p})) P)
  exact congrArg (fun Q => Q.val.asIdeal) h

end

end CollisionIdeals
