import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Colon

/-!
# Localization of a first-colon ideal

The finite-generation argument begins with a single colon generator:
localization commutes with colon by a principal ideal.  For a finitely
generated second ideal, the general comparison follows by taking the
finite intersection of these principal colons. Applied to the diagonal
ideal, this is the colon-side denominator argument behind the Stacks
Project's flat-base-change lemma for the Noether different (Tag 0BVM).
-/

set_option autoImplicit false

namespace CollisionIdeals

universe u v

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable (M : Submonoid R) [IsLocalization M S]

include M

/-- Localization commutes with colon by one generator. -/
theorem map_colon_span_singleton
    (I : Ideal R) (g : R) :
    (I.colon (Ideal.span {g})).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon
        (Ideal.span {algebraMap R S g}) := by
  apply (IsLocalization.orderEmbedding M S).injective
  ext a
  constructor
  · intro ha
    change algebraMap R S a ∈
      (I.colon (Ideal.span {g})).map (algebraMap R S) at ha
    change algebraMap R S a ∈
      (I.map (algebraMap R S)).colon
        (Ideal.span {algebraMap R S g})
    have ha' :
        ∃ m ∈ M, m * a ∈ I.colon (Ideal.span {g}) :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M S
        (I.colon (Ideal.span {g})) a).mp ha
    obtain ⟨m, hm, hma⟩ := ha'
    rw [Ideal.mem_colon_span_singleton] at hma ⊢
    rw [← map_mul]
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (a * g)).mpr
    exact ⟨m, hm, by simpa only [mul_assoc] using hma⟩
  · intro ha
    change algebraMap R S a ∈
      (I.map (algebraMap R S)).colon
        (Ideal.span {algebraMap R S g}) at ha
    change algebraMap R S a ∈
      (I.colon (Ideal.span {g})).map (algebraMap R S)
    rw [Ideal.mem_colon_span_singleton] at ha
    rw [← map_mul] at ha
    obtain ⟨m, hm, hmag⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (a * g)).mp ha
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff M S
      (I.colon (Ideal.span {g})) a).mpr
    refine ⟨m, hm, ?_⟩
    rw [Ideal.mem_colon_span_singleton]
    simpa only [mul_assoc] using hmag

/-- Localization commutes with colon by a finite set of generators. -/
theorem map_colon_finset
    (I : Ideal R) (t : Finset R) :
    (I.colon (t : Set R)).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon
        ((algebraMap R S) '' (t : Set R)) := by
  classical
  induction t using Finset.induction with
  | empty =>
      simp only [Finset.coe_empty, Set.image_empty, Submodule.colon_empty,
        Ideal.map_top]
  | @insert g t hg ih =>
      have hsingle :
          (I.colon ({g} : Set R)).map (algebraMap R S) =
            (I.map (algebraMap R S)).colon
              ({algebraMap R S g} : Set S) := by
        simpa only [Ideal.colon_span] using
          (map_colon_span_singleton M I g)
      simp only [Finset.coe_insert, Set.insert_eq, Set.image_union,
        Set.image_singleton, Submodule.colon_union]
      rw [IsLocalization.map_inf M S, hsingle, ih]

/-- Localization commutes with colon by an ideal with an explicit finite
generating set. -/
theorem map_colon_span_finset
    (I : Ideal R) (t : Finset R) :
    (I.colon (Ideal.span (t : Set R))).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon
        (Ideal.span ((algebraMap R S) '' (t : Set R))) := by
  simpa only [Ideal.colon_span] using map_colon_finset M I t

end CollisionIdeals
