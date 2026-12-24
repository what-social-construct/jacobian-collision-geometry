# Research source ledger

Sources and applicability checks for planar vanishing, the shared collision
construction, and the separate characteristic-two investigation. This ledger
records what a source can support, which hypotheses must be matched, and
whether its proposed use is a direct dependency or an analogy.

Updated 2026-12-23 with the positive-characteristic plane examples and their
Galois decompositions. The initial inventory of five papers dates to 2026-11-25.

The [bibliography](../../../paper/references.bib) owns citation metadata.
The [semantic parity table](../../../SEMANTIC-PARITY.md) owns notation and
manuscript–Lean correspondences. The [proof spine](Vanishing/PROOF-SPINE.md)
owns the current argument, and the [object bench](Vanishing/OBJECT-BENCH.md)
owns alternative constructions and diagnostic examples.

## Reading and proof status

| Status | Meaning |
| --- | --- |
| Read | The specified statements or proof passages were inspected. This is not an independent verification of the entire paper. |
| Independently checked | A specified argument was checked separately; the entry states its scope. This does not mean Lean checked it. |
| Formalized | The entry identifies a local Lean declaration with a proof. Its hypotheses remain part of the result. |
| Explicit input | A theorem is passed as a hypothesis. A definition of its proposition is not a proof of it. |
| Named axiom | A local `axiom` supplies the statement in the identified older wrapper. This is distinct from an upstream proof by the AXIOM project. |

The five recent papers below are **read**, with selected applicability
arguments checked separately. None has been imported as a Lean theorem or
added to either manuscript by this ledger update.

## Positive characteristic, generic degree and normal closure

Romy Mondello's Theorem 1.2 gives a characteristic-two étale plane map of separable generic degree three with an explicit three-point collision. Borisov, Gabber and Vasiu's Theorem 28.6(2.e) gives a surjective characteristic-three example of generic degree seven. Both satisfy the Adjamagbo condition $p\nmid[L:K]$. Corollary 27.3(2) gives the conditional exclusion over an algebraically closed field of characteristic $p>0$: if the **original** extension $L/K$ is Galois and $p\nmid[L:K]$, the étale endomorphism is an automorphism. [Mondello, Theorem 1.2](https://arxiv.org/html/2608.02634v1#S1) · [Borisov–Gabber–Vasiu, Theorem 28.6](https://arxiv.org/pdf/2609.05746#page=131) · [Corollary 27.3](https://arxiv.org/html/2609.05746v1#S27)

The [sheet calculations](Vanishing/POSITIVE-CHARACTERISTIC-SHEETS.md) give $S_3$ in the cubic example and $A_7$ for the displayed degree-seven specialization. The off-diagonal fields have degrees two and six over $L$, respectively. These written deductions use the papers' equations. The [earlier characteristic-three control](Vanishing/OBJECT-BENCH.md#characteristic-three-control-for-the-global-polynomial-input) has degree three and tame inertia of order two. The [formal trace test](TraceStageAudit.lean) uses invertibility of $[N:K]$ in the base **and** trace integrality of the embedded element. The open complex-plane input concerns finiteness of each affine residual component over the left source.

## Recent papers

| Source and version | Current role | Project destination |
| --- | --- | --- |
| [Steklov, arXiv 2610.16760v2](https://arxiv.org/html/2610.16760v2) | Contradiction mechanism to investigate by analogy | Characteristic-zero coherent boundary modules |
| [Shao, arXiv 2610.31289v1](https://arxiv.org/html/2610.31289v1) | Boundary extension comparison | Integral bounds and torsor extension |
| [Johnson, arXiv 2610.41843v1](https://arxiv.org/html/2610.41843v1) | Galois orbit comparison; main hypothesis does not match our base | Field and group hypothesis checks |
| [Moore and Zhu, arXiv 2611.02398v1](https://arxiv.org/html/2611.02398v1) | Artin–Schreier comparison | Separate characteristic-two research |
| [Watanabe, arXiv 2610.41237v1](https://arxiv.org/html/2610.41237v1) | Projective rigidity comparison | Research background, not a current proof input |

### Steklov on Galois coinvariants

Benjamin Steklov, *Galois coinvariants and fundamental groups of arithmetic
schemes*, v2, 30 October 2026.

- **Passages read:** Theorems A and B and Proposition 2.2, especially its
  rational coinvariant and determinant argument.
- **Hypotheses:** The base field is finitely generated. Theorem A assumes a
  geometrically connected, geometrically unibranch variety and a Galois
  extension whose Galois group has abelianization of finite exponent.
  Proposition 2.2 additionally uses pure representations of nonzero
  Frobenius weight and specified compatibility conditions.
- **Conclusion:** The specified prime-to-characteristic abelian coinvariants
  are finite. With the section required for the nonabelian action,
  characteristic zero gives the FAb
  property: every open subgroup has finite abelianization. This is not
  triviality, and the full coinvariant group can remain infinite.
- **Project use:** Investigate an analogous incompatibility between a finite
  coherent boundary stage and a derivation action. This is our proposed
  coherent argument below, not an application of Proposition 2.2.
- **Applicability check:** Every finite group, including $S_3$ and $C_2$,
  is FAb. A finite sheet representation has root-of-unity eigenvalues,
  so the nonzero-weight criterion does not directly apply to that representation.
- **Lean status:** No adaptation of this paper. Existing support modules are
  [boundary principal parts](../Boundary/PrincipalParts.lean) and their
  [fixed–moving specialization](FixedMovingBoundaryPrincipalParts.lean).

### Shao on integral structure sheaves

Xinyu Shao, *Cohomology of integral structure sheaves for open varieties*,
v1, 22 October 2026.

- **Passages read:** Theorems 1.9/4.1 and 1.14/4.16, the small-group
  definitions in Section 4.3, and Remark 4.17.
- **Setting and conclusion:** The base is a mixed-characteristic perfectoid
  field containing all roots of unity. Theorem 4.1 assumes a normal affinoid
  adic space locally of finite type, a closed subset $D$ of positive codimension,
  and smooth complement. It gives
  $\mathcal O^+(X\setminus D)=\mathcal O^+(X)$ for bounded integral sections,
  not all $\mathcal O$-sections. The derived inverse-limit vanishing is almost.
- **Torsor scope:** Extension concerns sufficiently small subgroups of an
  analytic group with good reduction, on a logarithmic pro-Kummer-étale
  ambient space. It does not assert ordinary unramified extension for
  an arbitrary finite Galois cover.
- **Project use:** Compare extension after integral control with our
  uniform-bound-to-$R_C=T$ argument. Keller-derived bounds and the change
  of geometric setting remain separate tasks.
- **Lean status:** No adaptation. [NormalizationTraceBound.lean](NormalizationTraceBound.lean)
  is our existing algebraic comparison, not Shao's analytic theorem.

### Johnson on large fields

Will Johnson, *A conjecture on Galois groups and large fields*, v1,
30 October 2026.

- **Passages read:** Conjecture 1.2, Theorem 1.3, and the proof sketch.
- **Hypothesis:** A fixed prime $p$ divides the degree of no finite Galois
  extension of the base field. This concerns the absolute Galois group,
  not just one selected finite closure; $p$ need not be the characteristic.
- **Status of conclusions:** General largeness is conjectural. The proved
  abelian-variety density and stated low-genus curve results retain the
  prime-to-$p$ hypothesis and assume the field is perfect.
- **Project use:** The orbit argument is a comparison, not a boundary
  regularity theorem. Nontransitivity alone need not produce a fixed point.
- **Independent applicability check:** Our complex Keller base is
  $K=\mathbb C(P,Q)$, with $P,Q$ algebraically independent. For every
  prime $\ell$, $Z^\ell-P$ is Eisenstein over
  $\mathbb C(Q)[P]$. Since $\mathbb C$ contains the roots of unity,
  $K(P^{1/\ell})/K$ is cyclic of degree $\ell$. Thus this $K$
  fails the proposed hypothesis for every prime. This calculation is ours,
  not a result attributed to Johnson; it is not packaged in Lean here.
- **Lean status:** No adaptation or new assumption.

### Moore and Zhu on Artin–Schreier covers

Robert Moore and Hui June Zhu, *A Global Generic Locus for Elementary Abelian
$p$-covers of $\mathbb P^1$ with two Ramification Points*, v1, 2 November 2026.

- **Passages read:** The introduction, Theorem 1.1, and the scope of the
  characteristic-two case in Proposition 6.4.
- **Setting:** Covers $y^{p^\ell}-y=f(x)$ with two prescribed poles and
  pole orders prime to $p$. Here genericity means minimality of the
  Newton polygon, not generic degree of a polynomial map.
- **Conclusion and range:** A coefficient-space open locus controls
  genericity after reduction at all sufficiently large primes. The
  threshold may depend on the coefficient tuple, and permitted ranks satisfy
  $\ell\mid[k_{\mathfrak p}:\mathbb F_p]$. Proposition 6.4 also treats the special
  case $p=2$, with both pole orders equal to one.
- **Project use:** Artin–Schreier comparison for the separate
  characteristic-two outline. The elementary field substitution
  $t=az$ changes $t^2+at+b=0$ to $z^2+z=b/a^2$ when $a\ne0$.
  If $a$ vanishes at the selected divisor, this is not an integral
  coordinate change there. Actual normalization, pole data, and residue
  inseparability still require proofs.
- **Lean status:** No adaptation; no characteristic-two inertia claim is
  promoted to a theorem by this entry.

### Watanabe on flag varieties

Kiwamu Watanabe, *Odd-Degree Rigidity and a Numerical Characterization of
Complete Flag Varieties*, v1, 30 October 2026.

- **Passages read:** Theorem 1.1, Proposition 2.1, and the main proof outline.
- **Hypotheses and conclusion:** A smooth complex Fano variety with the dimension
  and Picard number of a complete flag variety is isomorphic to that flag
  if it admits a continuous map to it of odd topological degree. The
  conclusion concerns the varieties, not invertibility of the given map.
- **Project use:** A numerical positivity contradiction is methodological
  background. Our affine normalization is not supplied with these
  projective hypotheses. Proposition 2.1 excludes surfaces in certain
  contraction fibers; it does not exclude coordinate poles or inertia.
- **Lean status:** No adaptation. No correspondence with our $S_3$
  normal closure follows from an abstract Weyl-group resemblance.

## Existing theorem inputs and formalization sources

### Geometric endgame inputs

The statements below are separated in
[External/Interfaces.lean](../External/Interfaces.lean). Their use must be
read from the individual theorem, not inferred from an umbrella import.

| Statement | Local status and use | Source record |
| --- | --- | --- |
| `BranchPurityA2` | Explicit input to the current normalized-cover endgame; also supplied by a named axiom in older wrappers. No local proof of the interface. | [Stacks 0BMB](https://stacks.math.columbia.edu/tag/0BMB), statement and proof inspected. Its normal-source, regular-base, quasi-finite, dimension, and codimension-one hypotheses must be matched by a formal adapter. |
| `AffinePlaneFiniteEtaleRigidity` | Explicit input asserting that an étale finite normal-closure cover of the complex affine plane has trivial extension; also a named axiom in older wrappers. | `SGA1` in the bibliography is a background reference. An exact theorem locator and proof adapter are not recorded here as verified. |
| `ComplexKellerGaloisRigidity n` | A theorem-target proposition in [General/Automorphism/GaloisRigidity.lean](../../General/Automorphism/GaloisRigidity.lean), not itself an installed axiom. The planar value is derived from the two inputs above in [Vanishing/GaloisRigidity.lean](Vanishing/GaloisRigidity.lean); dimension three remains separate. | BCW, I, Theorem 2.1(g), gives the matching classical statement; p. 297 attributes the first proof to Campbell and algebraic proofs to Razar and Wright. See the degree-one source audit below; those original proofs were not directly checked. |
| `PlanarAxGrothendieck` | A named axiom in older automorphism wrappers. The new planar normal-case proof instead uses the proved source-intersection theorem. | `Ax1969` in the bibliography; no imported proof is recorded here. |

The named axioms are visible in
[External/Assumptions.lean](../External/Assumptions.lean).
Passing either geometric interface as a hypothesis does not prove it, and
deriving Keller–Galois rigidity from them does not add an independent proof
of those inputs.

### AXIOM adaptation for finite normal closures

- **Source:** [AxiomMath/Stacks, pinned commit
  f8e70c5dd04bfabcb423d5e325461f527c85a5d6](https://github.com/AxiomMath/Stacks/blob/f8e70c5dd04bfabcb423d5e325461f527c85a5d6/StacksCore/FieldTheory/Normal/Closure.lean#L204),
  `IsNormalClosure.finiteDimensional`, corresponding to
  [Stacks 09DT](https://stacks.math.columbia.edu/tag/09DT).
- **Formalized local result:** `finiteDimensional_of_isNormalClosure` in
  [FiniteNormalClosure.lean](../../General/Galois/FiniteNormalClosure.lean):
  a supplied normal closure of a finite field extension is finite.
- **Provenance:** The local file names the upstream declaration and commit,
  adapts the proof to the project's Mathlib, and retains
  [Apache 2.0 terms](../../General/Galois/AXIOM-STACKS-LICENSE).
- **Scope:** This is not a proof of Keller–Galois rigidity, branch purity,
  affine-plane finite-étale rigidity, or Ax–Grothendieck.

### Stacks sources for boundary comparisons

| Source | Relevant statement | Local status and remaining comparison |
| --- | --- | --- |
| [0DWR](https://stacks.math.columbia.edu/tag/0DWR), Lemma 51.2.2 | For a finitely generated support ideal, the open-complement sequence relates sections to support local cohomology. | Statement and proof inspected. For a nontrivial $C$ and our domain $T$, the nonempty $U_C=\mathrm{Spec}T\setminus V(\mathfrak J_C)$ gives the mathematical comparison $R_C/T\simeq H^1_{\mathfrak J_C}(T)$. The comparison between these actual Lean objects is not yet packaged. |
| [0BST](https://stacks.math.columbia.edu/tag/0BST), Lemma 58.12.4 | For a finite group acting on a ring, the inclusion of the full fixed ring into the inertia fixed ring is étale at the contracted prime. | Source proof and a corresponding pinned AXIOM Frontier implementation were inspected; that upstream proof was not replayed or adapted here. This theorem does not place an arbitrary inertia-moved source coordinate in the chosen local ring. |

The inspected upstream inertia candidate is
`MulSemiringAction.exists_etale_away_fixedPoints_inertia` in
[`StacksFrontier/RingTheory/Invariant/Inertia.lean`](https://github.com/AxiomMath/Stacks/blob/f8e70c5dd04bfabcb423d5e325461f527c85a5d6/StacksFrontier/RingTheory/Invariant/Inertia.lean).
It is a candidate formalization source, unlike the already adapted finite
normal-closure lemma above.

At that same pinned commit, two further AXIOM Frontier candidates support
the next coherent checkpoint:

- [The low degree exact sequence](https://github.com/AxiomMath/Stacks/blob/f8e70c5dd04bfabcb423d5e325461f527c85a5d6/StacksFrontier/RingTheory/LocalCohomology/LowDegree/CechSectionsComparison.lean),
  `Stacks.LocalCohomology.exact_lowDegreeSequence`, for a finitely
  generated ideal and a sheaf identified with the restricted module sheaf.
- [The derivation action](https://github.com/AxiomMath/Stacks/blob/f8e70c5dd04bfabcb423d5e325461f527c85a5d6/StacksFrontier/RingTheory/LocalCohomology/DerivationAction.lean),
  `Stacks.LocalCohomology.derivationOperator`, for a commutative ring,
  finitely generated support ideal, and base derivation; it supplies an
  additive operator and Leibniz identity without assuming ideal preservation.

Their statements and selected proof passages have been inspected, not
replayed or imported here. They use AXIOM's derived local-cohomology model.
Our `BoundaryPrincipalParts` uses Mathlib's filtered-Ext model; an
explicit comparison of these representations is still required.

The pinned AXIOM snapshot uses Lean 4.34.0-rc2; this development uses
Lean 4.28.0. Its derived-Ext colimit comparison is therefore not a
drop-in adapter for our older filtered-Ext functor. A genuine comparison
must identify the Ext models and their transition maps before passing
to colimits and matching the actual restriction map.

Other Stacks tags in the bibliography remain source pointers, not an
automatic assertion that their proofs or all project specializations have
been imported. Add a precise entry when using one for a new implication.

## Regular pairs and the affine target boundary

The Hodge sibling's `RegularPairBoundary.lean`, recorded in its source
ledger under SP68, proves a generic cancellation criterion in a
Noetherian domain: $f,g\in J$, $f\ne0$, and injective multiplication by
$g$ on $T/(f)$ exclude every height-one prime containing $J$.
[TargetBoundaryRegularPair.lean](Vanishing/TargetBoundaryRegularPair.lean)
adapts that proof using this project's height-one denominator API. The
specified-element helper is factored from
[HeightOneBoundaryPole.lean](HeightOneBoundaryPole.lean), preserving its
previous existential endpoint. No Hodge project dependency is imported.
The actual target-boundary specialization uses the existing nonzero-class
polar-prime extraction. Its pair witnesses remain hypotheses, as in the
Hodge consumer. The injectivity condition is the nonzerodivisor part of
[Stacks, Definition 10.68.1](https://stacks.math.columbia.edu/tag/00LF);
the local theorem permits units and does not require a nonzero final
quotient, so it is not stated as a regular sequence in the full source
sense.

The constructive check also uses these exact geometric sources:

| Source | Hypotheses and conclusion | Application status |
| --- | --- | --- |
| [Stacks, Lemma 31.17.5, 0BCV](https://stacks.math.columbia.edu/tag/0BCV) | In a separated locally Noetherian scheme, every complement component of a dense affine open has a generic local ring of dimension one. | Statement and proof inspected. The actual target is affine Noetherian integral, and its nonempty affine open is proved in Lean. The source specialization is not imported or packaged here. |
| [Stacks, Lemma 31.17.6, 0BCW](https://stacks.math.columbia.edu/tag/0BCW) | A dense affine open in a Noetherian separated scheme, locally factorial along its complement, is the complement of an effective Cartier divisor. | Statement and proof inspected. Global factoriality of the polynomial target further makes its reduced boundary principal; this deduction is mathematical, not a new Lean principal-presentation theorem. |

Specifically the finitely many height-one boundary primes have distinct
prime equations $s_j$ in $B$. Their product $s$ gives
$\mathfrak b_F=(s)$, $U_F=D(s)$, and $E^G\simeq_B B[1/s]$; the empty
product is one. Separately, the new Lean leaf proves that a principal
ideal containing a nonzero regular pair has a unit generator. Thus the
certificate does not make boundary elimination automatic.

The Hodge ledger's SP66 trace-dual bounds were adapted from this project's
[NormalizationTraceBound.lean](NormalizationTraceBound.lean); they are
not an independent all-section landing input. Its effective de Rham
reference, [Scheiblechner, Theorem 1.1](https://arxiv.org/html/1203.5706v2#S1.SS3),
bounds representatives modulo exact forms. It does not bound the actual
frame orbit modulo $B$. A suitable derivative of a squarefree boundary
element can be coprime to that element, but membership of the derivative
in the actual boundary ideal is still the missing Keller-specific step.

The accompanying diagonal-evaluation diagnostic is a native polynomial
proof in [CollisionFrameRelations.lean](Vanishing/CollisionFrameRelations.lean).
Collapsing all sheet variables onto the marked source kills
$J_{\mathrm{same}}$. An inverse certificate modulo that ideal therefore
already inverts the source polynomial. No kernel equality or new
diagonal quotient is introduced. The statement restricts inverse
certificates, not arbitrary finite derivative reductions; it does not
prove that a target nonunit stays nonunit in the actual $E$.

## Coherent derivation analogy

This is a project argument inspired by Steklov's contradiction mechanism,
not a theorem attributed to his paper. It stays with the existing
characteristic-zero construction.

Let $B\simeq k[u_1,\ldots,u_n]$, where $k$ is a field of characteristic zero.
Suppose a $B$-module $M$ has a nonzero annihilator and additive
operators satisfying

```math
\nabla_i(bm)=\partial_i(b)m+b\nabla_i(m).
```

If $aM=0$, applying this identity shows $\partial_i(a)M=0$.
Thus the annihilator is preserved by every target partial. The proved
[characteristic-zero transversality theorem](../../General/Normalization/BaseTransversality.lean)
forces that nonzero annihilator to be the unit ideal, hence $M=0$.
No commutativity or flatness of the operators is needed for this argument.
A finite module supported on a proper closed boundary supplies a nonzero
annihilator; an explicit uniform annihilator also suffices.

**Formalized mechanism:** [DerivationAnnihilator.lean](../../General/Normalization/DerivationAnnihilator.lean)
proves annihilator preservation as
`derivation_mem_annihilator_of_leibniz`, the characteristic-zero
conclusion as
`subsingleton_of_annihilator_ne_bot_of_polynomial_leibniz`, and its
finite-torsion corollary as
`subsingleton_of_finite_torsion_of_polynomial_leibniz`.
The main conclusion needs no module-finiteness assumption; the corollary
uses Mathlib's existing finite-torsion annihilator theorem.

**Application status:** The generic exclusion takes operators as
hypotheses. The actual section-quotient operators are constructed below;
the filtered-Ext cohomology comparison and frame-stable finite boundary
stage remain open. This is not an imported Steklov theorem.

[FractionalQuotient.lean](../../General/Normalization/FractionalQuotient.lean)
proves elementwise torsion for the standard module quotient of any
algebra embedded over a domain in its fraction field. Each class has a
denominator; the theorem supplies neither one denominator for all classes
nor finite generation. This distinction is essential when applying the
annihilator exclusion.

[ConjugateInvariantSections.lean](../../General/Keller/ConjugateInvariantSections.lean)
uses the original affine target open to identify $E^G$ with its section
algebra over $B$, hence the corresponding standard module quotients.
It proves that $E^G/B$ is torsion without Keller, and under Keller that its
vanishing is equivalent to the actual target boundary being empty.
This is the section-side bridge, not an imported local-cohomology
comparison. The direct quotient route does not take an $H^1$ comparison
as an additional premise.

[InvariantFrame.lean](InvariantFrame.lean) proves that the actual
normal-closure Keller frames preserve both $E$ and the embedded $K$,
hence $E^G$, with the original target-base action.
[InvariantQuotientAction.lean](InvariantQuotientAction.lean) descends
them to the same $E^G/B$ and proves the target-coordinate Leibniz rules.
The existence theorem takes marked normal-closure data and Keller,
not a supplied action. Its algebraic helpers are independently proved in
[DerivationSubalgebra.lean](../../General/Normalization/DerivationSubalgebra.lean)
and [DerivationQuotient.lean](../../General/Normalization/DerivationQuotient.lean).
Preserved finite-stage control and a uniform annihilator are not derived.

[DerivationCyclicStage.lean](../../General/Normalization/DerivationCyclicStage.lean)
and its [actual quotient specialization](Vanishing/CyclicStage.lean)
prove that a nonzero torsion class has some coordinate derivative outside
its finite cyclic span. This is a failure certificate for $Bq$, not a
larger-stage construction or an assertion that nonzero classes exist.

[DerivationOrbit.lean](../../General/Normalization/DerivationOrbit.lean)
uses that same action on the span of all finite frame words. Its
all-orders annihilator criterion reuses the existing polynomial
annihilator theorem, without a coherence or commuting-operator input.
[DerivationJetTest.lean](../../General/Normalization/DerivationJetTest.lean)
independently proves a finite threshold by strong degree induction using
the existing nonzero-partial and degree-drop lemmas: a fixed nonzero
target polynomial killing words through its own total degree forces
vanishing. [The planar specialization](Vanishing/DifferentialOrbit.lean)
retains the actual quotient and frame operators.

[DerivationOrbitStages.lean](../../General/Normalization/DerivationOrbitStages.lean)
proves the separate finite-order estimate $a^{r+1}$ from an initial
annihilator $a$. It gives no degree improvement or fixed all-orders
denominator. The sheaf interpretation remains the standard section
quotient; [Stacks, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
supplies the mathematical support-local-cohomology sequence. The finite
module and ascending-chain facts in
[Stacks, Tag 00IK](https://stacks.math.columbia.edu/tag/00IK) do not assert
that this boundary quotient or its differential orbit is finite.

The low-total-degree stage construction is now independent of a supplied
stability premise. [ConjugatePolynomialPresentation.lean](../../General/Galois/ConjugatePolynomialPresentation.lean)
identifies the range of ground-polynomial evaluation with the original
$E$ restricted to the ground field. The finite family is the existing
conjugate source-coordinate family, not a second algebra.
[FilteredPolynomialDerivation.lean](../../General/Normalization/FilteredPolynomialDerivation.lean)
uses Mathlib's `restrictTotalDegree` and its finite evaluation image;
affine generator values imply preservation by a proved polynomial lift.
[LowTotalDegreeFrame.lean](Vanishing/LowTotalDegreeFrame.lean) derives
those affine values from total coordinate degree at most two and the
existing conjugate-frame identities.

[TotalDegreeTwoStage.lean](Vanishing/TotalDegreeTwoStage.lean) pulls the
finite stage to invariants, projects to the existing quotient, and
uses [DerivationFiniteStage.lean](../../General/Normalization/DerivationFiniteStage.lean)
to apply the torsion annihilator theorem. No finite stage, uniform
denominator, or rigidity theorem is assumed in this application. The
result concerns total polynomial degree, not generic degree. The
ordinary finite-module/coherent-sheaf interpretation on a Noetherian
affine scheme is [Stacks, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ),
whose equivalent conditions were checked directly; no new sheaf model
or literature axiom is used in the module proof. Higher-degree growth
and adapted-stage construction remain separate research questions.

[ConjugateSourceBaseChange.lean](../../General/Keller/ConjugateSourceBaseChange.lean)
uses the original Keller flatness, the fixed-algebra embedding into $K$,
and the generic-source tensor embedding to prove that the original
source restricted to $U_F$ is finite étale. Its module finiteness comes
from an injection into the existing finite $E/E^G$, not a supplied
finiteness premise over $B$. This result is dimension-independent.

[ConjugateNormalizationOpen.lean](Vanishing/ConjugateNormalizationOpen.lean)
derives normality of the invariant open using stalk isomorphisms, then
uses the existing finite delta frame and integral field traces to prove
normality of $E$. It constructs the inclusion $T\hookrightarrow E$ and
the resulting open immersion over the original target. These are native
proofs from the Keller construction, not a new étale-normality axiom.
The scheme comparison does not construct a bounded orbit or establish
boundary emptiness. The general fact that a quasi-finite morphism is
finite over some dense target open is [Stacks, Tag 03I1](https://stacks.math.columbia.edu/tag/03I1);
that source does not identify our particular invariant open or establish
its maximality.

[TargetPoleWitness.lean](../../General/Normalization/TargetPoleWitness.lean)
uses Mathlib's reduced numerator and denominator to construct a height-one
polar prime in a Noetherian UFD. Its localization exclusion only needs a
domain and the coefficient certificate. The general codimension-one
principle for normal Noetherian domains is [Stacks, Tag 031T](https://stacks.math.columbia.edu/tag/031T),
whose statement and proof were checked; the implementation proves its
UFD application directly, without importing that statement as an axiom.
[ConjugateInvariantPole.lean](../../General/Keller/ConjugateInvariantPole.lean)
applies the extraction to the actual invariant quotient, excludes the
constructed prime from $U_F$ by contraction, and derives its target DVR
and local pole. A nonzero class is a contradiction hypothesis, not an
existence assertion for counterexamples.

[InvariantNormalizationBaseChange.lean](Vanishing/InvariantNormalizationBaseChange.lean)
constructs the Cartesian normalization comparison and its image formula.
[ConjugateCommonOpen.lean](Vanishing/ConjugateCommonOpen.lean) derives the
same-local-ring regularity criterion using stalk isomorphisms, fraction
uniqueness, and the existing coordinate generators. These are native
proofs from the constructed maps, not new boundary or ramification
premises. A polar target boundary point is not automatically a ramified
normalization divisor, and none of these comparisons supplies the
Keller-specific uniform derivative bound.

[FractionalNormalization.lean](../../General/Normalization/FractionalNormalization.lean)
uses the existing finite integral closure, standard `LinearMap.range`,
and a fixed field multiplier to construct finite fractional candidates.
[ValuationFiniteStage.lean](../../General/Normalization/ValuationFiniteStage.lean)
proves their common valuation bound, including base additions.
[DerivationFractionalStage.lean](../../General/Normalization/DerivationFractionalStage.lean)
derives the exact quotient-rule defect and next-exponent estimate.
[TransversePoleStep.lean](../../General/Normalization/TransversePoleStep.lean)
constructs unit numerators for successive transverse derivatives in a
local algebra over a characteristic-zero field. These are algebraic
proofs using Mathlib, not new literature assumptions. The separate
invariant-quotient construction above now extracts a target boundary
divisor, DVR, and polar representative. Neither construction supplies
Keller-specific containment of an entire orbit in a fixed candidate.
A target-field DVR pole tower and an inertia-moved sheet at a
normalization divisor remain different objects.

[PolynomialTransverseLocalization.lean](../../General/Normalization/PolynomialTransverseLocalization.lean)
derives a transverse target-coordinate partial at the extracted prime,
constructs its localization extension, and proves compatibility with
the fraction-field extension. Its only geometric comparison is
Mathlib's proved formally étale Kähler differential isomorphism.
[DVRPolePresentation.lean](../../General/Normalization/DVRPolePresentation.lean)
derives a uniformizer and unit-numerator presentation from local
nonmembership, using DVR factorization of the inverse. The
[generic local composition](../../General/Normalization/LocalizedPoleTower.lean)
assembles these with the existing derivative calculation; the
[actual adapter](Vanishing/TargetPoleTower.lean) supplies the derived
target data. Denominator clearing in
[TargetFrameCompatibility.lean](Vanishing/TargetFrameCompatibility.lean)
identifies the field action with the original invariant Keller frame.
These are native algebraic proofs, not new literature inputs or
regularity assumptions on an upstairs boundary local ring. The uniform
orbit bound remains separate.

[DVRPoleEscape.lean](../../General/Normalization/DVRPoleEscape.lean)
uses Mathlib's finite denominator-clearing lemma and DVR factorization
to construct a pole-order bound for a finite base stage, even modulo
the local ring. The derived pole tower eventually exceeds it. This is
a native denominator argument, not an additional valuation-growth
assumption or an application of the recent comparison papers.
[TargetFiniteStage.lean](Vanishing/TargetFiniteStage.lean) pulls actual
finite stages in $N$ back along the original $B$-linear field inclusion.
Existing Mathlib finite-generation and comap lemmas suffice; no new
pullback object or generic adapter definition is introduced. The fixed
fractional normalization images use their existing finiteness theorem.
This proves the conditional finite-stage escape certificate, not a
Keller-specific upper bound, ramification exclusion, or vanishing.

[CollisionFrameRelations.lean](Vanishing/CollisionFrameRelations.lean)
reuses the actual ground-polynomial evaluation and the existing source
and normal-closure Keller frames. Polynomial Leibniz and source duality
prove horizontal same-image generators, stability of their ideal,
containment in the actual evaluation kernel, and stability of that
kernel. No complete kernel presentation or quotient equivalence is
added as an input.
[RelationReductionControl.lean](Vanishing/RelationReductionControl.lean)
uses the existing polynomial automorphism from
[LeadingFaceDiagnostic.lean](Vanishing/LeadingFaceDiagnostic.lean).
Ring identities give its collision-ideal certificates, and the checked
inverse gives membership in one finite target-degree stage. Generic
stage preservation follows from the existing target-coordinate frame
identities. These are native polynomial proofs, not new literature
inputs. They establish a positive control and sound reductions, not the
missing arbitrary-map descent or uniform upper bound.

[TraceStageAudit.lean](TraceStageAudit.lean) proves that trace-integral
elements already in the target field lie in the base image when the
extension degree is a base unit. Its characteristic-zero field-algebra
corollary derives the unit condition. Consequently the fixed-field part
of this old bounded stage has zero class in $E^G/B$; its original role in
the $N/T$ trace strategy is unchanged. The degree in this test is $[N:K]$,
not the generic degree $[L:K]$ or the ambient dimension. No broader
coprimality or polynomial-invertibility conclusion is asserted.

[VisibleSourcePole.lean](Vanishing/VisibleSourcePole.lean) reuses the
original invariant coefficient certificate and
[DivisorVisibility.lean](../../General/Keller/DivisorVisibility.lean).
Contraction of the constructed source prime preserves numerator
avoidance and denominator membership. The identity transports through
the existing $K\to L$ map and the generic fraction-localization
exclusion proves the source-local pole. No new faithful-flatness
theorem, valuation extension, normal-closure local ring, or source
regularity assumption is added. The calculation gives nonregularity
at the visible source divisor, not cancellation of mixed-sheet terms.
Its individual foreign factors generally lie in $N$, not $L$.
An independent importing calculation also specializes
[BaseFrame.lean](Vanishing/BaseFrame.lean), the canonical localization
derivation, and
[TransversePoleStep.lean](../../General/Normalization/TransversePoleStep.lean)
to the actual source Keller frame at $Q$. It verifies the next
unit-numerator formula using a separately chosen transverse target
polynomial, not the original reduced denominator. This adds no source
theorem assumption or duplicate production derivation API.

Use the existing [conormal module and components](../../General/Keller/ConjugateInvariantConormal.lean),
[support local cohomology](../Boundary/PrincipalParts.lean), and
[trace-integral lattice](PrincipalPartsStrategy.lean) when testing this idea.
Keep the following distinctions explicit:

- The conormal components $\mathfrak b_F/\mathfrak b_F^2\to B/\mathfrak b_F$
  measure failure of ideal preservation; they are not connection
  endomorphisms of the conormal module.
- The full pole module need not be finite over $B$. Finite generation as
  a differential module is not finiteness over $B$.
- A finite pole stage need not be preserved by transverse differentiation.
  For example, differentiating $s^{-1}$ produces $-s^{-2}$.
- A field derivation acts on a quotient only after the relevant
  submodules are shown to be stable. In particular, an action on
  $T^\dagger/T$ cannot be inferred from an action on $N$.
- A new application must retain the actual boundary ideal, ambient ring,
  and divisor, and identify the step that specifically uses planar Keller
  geometry rather than only the dimension-independent construction.

## Original collision and multiplier comparison

The archived
[secant and boundary manuscript](../../../manuscript-archive/secant-projectors-and-boundary-inertia-for-planar-keller-maps.tex)
already defines the trace transporter and conditional map
$R_C/T\to T^\dagger/T$, $[r]\mapsto[sr]$, in its trace-landing
comparison. Its conjugate-sheet overlap discussion constructs
$C_F^\circ\to\Gamma(U_g\cap U_{\sigma g},\mathcal O)$ and distinguishes
that factorization from landing for arbitrary boundary sections.
This is project provenance, not a new external theorem input.

[BoundaryMultiplierComparison.lean](BoundaryMultiplierComparison.lean)
recovers the standard quotient map and its ambient multiplication formula.
The trace-dual containment uses
`Submodule.one_le_traceDual_one` in Mathlib's
`RingTheory/DedekindDomain/Different.lean`, after the existing
`traceIntegralSubmodule_eq_traceDual` identification.
[ConjugateInvariantNormalizationQuotient.lean](../../General/Keller/ConjugateInvariantNormalizationQuotient.lean)
independently derives $E^G/B\hookrightarrow N/T$ from the original
embeddings and normal-base integrality. Neither statement imports uniform
landing or an inclusion $E^G\subseteq R_C$.

The original collision-ring identities already prove the local
contradiction in [LocalCollision.lean](Vanishing/LocalCollision.lean).
[InertiaCoordinates.lean](Vanishing/InertiaCoordinates.lean) specializes
it to an inertia-moved sheet. Its regularity at the chosen divisor,
or an appropriate local section-domain adapter for the trace route,
still has to be derived from the full polynomial-source geometry.

## Polynomial pole cancellation

The generic finite-sum source is Mathlib's
`Valuation.map_sum_eq_of_lt` in
`RingTheory/Valuation/Basic.lean`: a uniquely maximal summand determines
the value of the sum. The project
[finite-sum cancellation lemma](../../General/Normalization/ValuationCancellation.lean)
uses this to extract two distinct maximal summands when the sum's value
is smaller than one of its terms.

The [polynomial specialization](../../General/Keller/ValuationCancellation.lean)
uses the already proved nonzero linear occurrence of each Keller source
coordinate. [PolarCancellation.lean](Vanishing/PolarCancellation.lean)
combines this with the original center map and local inertia argument on
the same divisor. These are local project proofs, not imported claims
from the recent papers. They certify repeated dominant polar terms,
not their exclusion; the full higher-degree constant-Jacobian constraint
is not used by the generic polynomial step.

## Weighted Jacobian test

The existing objects are Mathlib's `IsWeightedHomogeneous` and
`weightedHomogeneousComponent` in
`RingTheory/MvPolynomial/WeightedHomogeneous.lean`.
[WeightedComponents.lean](../../General/Normalization/WeightedComponents.lean)
proves signed-integer derivative and top-product comparisons.
In the pinned Mathlib, `EulerIdentity.lean` provides weighted Euler
for natural-number weights; the project
[WeightedEuler.lean](../../General/Normalization/WeightedEuler.lean)
proves the integer-weight statement from the existing derivative
coefficient formula.

[WeightedJacobian.lean](Vanishing/WeightedJacobian.lean) derives the
balanced/strict formula from the full constant-Jacobian equation and
excludes balanced common zeros with nonzero weighted radial vector.
This is a local formalization of the algebraic constraint, not an
imported theorem from a research preprint or a universal pole exclusion.

[LeadingFaceDiagnostic.lean](Vanishing/LeadingFaceDiagnostic.lean)
checks an explicit global polynomial automorphism with common strict
leading-face zeros. Unlike the earlier proper-open diagnostics, it
satisfies the full polynomial Keller condition. Its substitution leaves
a lower polar output, so it is not a ramified valuation above the affine
target. This distinguishes the tested face-level shortcut from the
still-open complete pole argument.

## Cancellation budget and recovered frame calculus

The exact subtraction formula
$J(P,Q^r-\lambda P^s)=rQ^{r-1}c$ is a specialization of the existing
`planarKellerSecondFrame_coordinateAlgHom` in
[BaseFrame.lean](Vanishing/BaseFrame.lean), present in commit
`550715e` (2026-09-19). The inverse-Jacobian frame proposition is
preserved in the [archived planar manuscript](../../../manuscript-archive/secant-projectors-and-boundary-inertia-for-planar-keller-maps.tex).
[PolynomialSubtraction.lean](Vanishing/PolynomialSubtraction.lean)
exposes this specialization and the actual inverse target shear.
No new chain-rule infrastructure or theorem input is introduced.

[Vénéreau, *A parachute for the degree of a polynomial in algebraically independent ones*, v2](https://arxiv.org/html/0704.1561v2)
is the classical comparison. The definition and properties of the
parachute and their chain-rule proof were read. They concern ordinary
total degree over a characteristic-zero field. They are not imported as
a signed-weight theorem or as an automorphism criterion for our map.

The signed-weight argument is independently proved in
[WeightedDegreeBounds.lean](../../General/Normalization/WeightedDegreeBounds.lean)
and [CancellationBudget.lean](Vanishing/CancellationBudget.lean).
It uses sharp finite degrees and the supplied leading-polynomial
relation to obtain $0<rn-k\le D$. The legal target shear gives a
nonnegative decreasing defect; a general power replacement is not
promoted to a Keller pair. The actual initial-residue comparison is now
proved in [BoundaryInitialResidue.lean](Vanishing/BoundaryInitialResidue.lean),
using the same boundary DVR and its residue field. It does not construct
the polynomial leading relation or establish iteration availability.

## Next reduction and the division lemma

[Nguyen Van Chau, *A simple proof of Jung's theorem on polynomial automorphisms of C2* (2003)](https://math.ac.vn/public/uploads/files/0302209.pdf)
states the Division Lemma on p. 209 for polynomial automorphisms. On
p. 213, the reduction step combines that divisibility with the
common-power description of ordinary homogeneous forms with zero
Jacobian. These passages were checked directly. They do not supply
degree divisibility for a map assumed only Keller, nor a signed-weight
division theorem for a boundary valuation.

The local implementation in
[TwoSidedCancellation.lean](Vanishing/TwoSidedCancellation.lean) proves
the step in either orientation once its leading-power relation is
given. [OppositeDegreeExclusion.lean](Vanishing/OppositeDegreeExclusion.lean)
uses signed Euler and the existing derivative-zero criterion to exclude
opposite strict degrees from the zero-leading-Jacobian branch. Neither
imports the automorphism Division Lemma under the Keller hypothesis.

## Finite separable comparison and descendant audit (2026-11-25)

The local descendant
[`galois-obstruction-theory`](../../../../galois-obstruction-theory/PROOF-SPINE.md)
was inspected at its proof spine, manuscript §§2–4, and the Lean modules
`Hodge/Collision/FiniteSeparableDecomposition`,
`Hodge/Collision/IdempotentComparison`,
`Hodge/Boundary/ProjectorExtension`, and
`Jacobian/General/GenericFiber/ResidualBaseChange`.
The applicable lesson is the separation of an extended decomposition
from vanishing of its residual image. The algebraic idempotent square
does not require the descendant's Chow, Betti, or characteristic-class
realizations. No descendant declarations are imported into this project.

The local adaptation in
[FiniteSeparableComparison.lean](Vanishing/FiniteSeparableComparison.lean)
uses the original generic collision and marked-root equivalences. Its
comparison sends the actual affine projector to $(0,1)$ and intertwines
the multiplication projectors. The degree-one criterion uses the
existing dimension $d(d-1)$ and affine generic-detection theorem. All
finite and separable instances are derived from Keller; no new geometric
input is installed.

The targeted module and a separate importing client were checked with
Lean 4.28.0 on 2026-11-25. The client verifies nonvanishing when $d>1$;
the four audited comparison and reduction declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.

[Stacks, §49.6, Tag 0BVK](https://stacks.math.columbia.edu/tag/0BVK)
defines the Noether different as $\mu(\operatorname{Ann}\ker\mu)$.
[Lemma 49.6.8, Tag 0BVU](https://stacks.math.columbia.edu/tag/0BVU)
identifies its support with the non-unramified locus for finite-type
ring maps. These passages were read for the closing boundary outlook,
not imported as new Lean assumptions. The normalization at a height-one
target prime is a different model from the original open source.
Applying this contact test there requires that model and its local
comparison; it cannot be inferred from the already extended affine
Keller projector. The generic Chern-character square in descendant §4
records componentwise ranks. A boundary-localized class still needs a
specified complex, support, and a comparison theorem.

## Degree-one arguments: source audit (2026-11-25)

Use $A=\mathbb C[x,y]$, $B=\mathbb C[P,Q]$, $K=\operatorname{Frac}B$,
and $L=\operatorname{Frac}A$. The distinction is between a theorem that
finishes **after** $L=K$ and a theorem with another sufficient hypothesis.

| Source and exact passage | Hypothesis and conclusion | Fit to the current project |
| --- | --- | --- |
| [Bass–Connell–Wright (1982), I, Theorem 2.1, pp. 294–297](https://doi.org/10.1090/S0273-0979-1982-15032-7) | For a characteristic-zero Keller map, birationality, source finiteness/properness, and a Galois original field extension each imply automorphy. | The birational proof uses $A\cap K=B$. It already appears in [BirationalAutomorphism.lean](Vanishing/BirationalAutomorphism.lean). Finiteness and normality still need proofs when used as routes to degree one. |
| Same paper, I, Proposition 2.3, p. 297, citing Wright, Proposition 2.2 | Local nilpotence of the normalized inverse-Jacobian derivations on the source forces $A=B$. | The actual Keller frames are available. Their polynomial coefficients and commutation do not establish local nilpotence. |
| Formanek (1987), Theorem 1; (1994), Theorem 2, as restated in [Moskowicz, §2](https://arxiv.org/pdf/1606.00426v2) | Ring generation $A=B[w]$ implies automorphy; the field theorem gives $L=K(x)=K(y)$ for planar complex Keller maps. | Keep ring generation separate from field generation. Original publisher copies were inaccessible; the precise restatements were read, not the original proofs. The field theorem remains an explicit premise in the current generic secant-rank API. |
| [Moskowicz (2016), Theorem 3.1, Proposition 3.3, Theorem 4.2](https://arxiv.org/pdf/1606.00426v2) | For $y=u/v$ with $u\in B[x]$ and $0\ne v\in B$, set $R=B[x,1/v]=A[1/v]$. The condition $R^\times\subset K$ yields degree one and is equivalent to automorphy. It suffices that the irreducible factors of $v$ in $B$ remain irreducible in $A$. | A finite denominator-factor test worth examining. Divisor visibility supplies a source factor, not preservation of irreducibility. The proof isolates one evaluated relation derivative; its descent is still required. |
| [Nguyen Van Chau (2008), Theorem 2 and Lemma 1, pp. 248–250](https://www.impan.pl/shop/en/publication/transaction/download/product/85382) | A Keller map is invertible if one component is simple: on a suitable resolved compactification its restrictions to boundary components have degree zero or one. | This concerns degrees of boundary maps, not $[L:K]$. The proof excludes dicritical components using the shape of their non-proper images, then proves properness. Our signed DVR weights do not establish simplicity. |
| [Nguyen Van Chau (2011), Theorems 1–2, pp. 47–48](https://www.impan.pl/shop/en/publication/transaction/download/product/85398) | Irreducibility and rationality of every member of the specified target-line pencil, together with finite fibres and a regular center value, force invertibility. | A geometric route through generic curve fibres. Keller supplies finite fibres and regularity, but not the pencil hypotheses. |
| [Neumann–Norbury (1998), Theorem 2 and the horizontal-component count](https://researchers.ms.unimelb.edu.au/~norbury%40unimelb/papers/rational.pdf) | A rational polynomial with every fibre irreducible is a coordinate; the proof counts horizontal components of a compactification. | This strengthens the familiar Razar sufficient case. Generic irreducibility alone does not meet its hypothesis. |

The BCW statement and proof passages were read in a university-hosted scan
of the original paper; the AMS PDF endpoint was inaccessible. They also
attribute the Galois case to Campbell, with algebraic proofs by Razar and
Wright. Those original proofs were not independently checked in this audit.
The two Chau papers and the Neumann–Norbury proof were read directly.
No cited theorem was installed as a Lean axiom or a new universal premise.

### A single derivative value

The elementary field step can be checked independently. In characteristic
zero, let $\alpha$ be integral over $K$, with minimal polynomial $m$.
If $m'(\alpha)=c\in K$, then $m$ divides $m'-c$. The latter has degree
less than $\deg m$, so it is zero. Characteristic zero now forces
$\deg m=1$. If $\alpha$ generates $L$, this gives $[L:K]=1$.
For a cleared relation $H=a m$ with $0\ne a\in K$, descent of
$H'(\alpha)$ is equivalent to descent of $m'(\alpha)$.
This is an independently checked consequence of minimality, not a claim
that Keller or separability supplies descent. It is implemented in
[DerivativeDegreeOne.lean](../../General/GenericFiber/DerivativeDegreeOne.lean).
An Artin–Schreier polynomial has constant derivative in positive
characteristic, explaining why finite separability alone does not give
the same criterion there.

Verification (2026-11-25, Lean 4.28.0): the leaf module compiles without
warnings. A separate importing client derives actual planar obstruction
vanishing from the supplied primitive-derivative descent and checks its
incompatibility with degree two. The three field declarations and the
client endpoint use only `propext`, `Classical.choice`, and `Quot.sound`.
This verifies the conditional implication, not the derivative descent.

### What the descendant contributes

The descendant's `PROOF-SPINE.md`, `research/Alpoge-Automorphisms.md`,
`Hodge/Boundary/Sheets/InertiaSaturation.lean`, and
`Hodge/Realization/Chow/MultiplicativeResidualRigidity.lean` were read.
They expose the sheet stabilizers and the hypotheses on realization
maps; they do not prove planar degree one. In particular
$\operatorname{Aut}_K(L)=1$ does not imply $L=K$: for the nonnormal cubic
sheet action, $G=S_3$ and an order-two stabilizer $H$ is self-normalizing,
although $[G:H]=3$. Likewise an inertia group contained in one sheet
stabilizer can move another sheet. These are group-theoretic diagnostics,
not polynomial Keller counterexamples. The existing normal-case and
boundary endpoints retain their actual geometric inputs.

The derivative test has a direct sheet expression: after splitting $m$,
$\iota(m'(\alpha))$ is the product of
$\iota(\alpha)-\sigma(\alpha)$ over the other embeddings $\sigma$.
Galois evaluation therefore identifies the candidate with one specific
marked-sheet product. This factorization is independently checked
algebra, not a newly formalized comparison. Its invariance under the
whole Galois group is stronger than invariance of its norm or of
the discriminant of $m$, which is automatic. The existing secant identities do
not yet prove the required invariance.

The most direct source-driven next tests are the evaluated derivative of
the actual $B[x]$ relation, and degree-one restrictions on actual
dicritical components. The former must be connected to the chosen
coordinate presentation; the latter requires a compactification and
comparison with our constructed normalization DVRs. Neither comparison
is supplied by changing notation or selecting a primitive element.

### Actual coordinate comparison

The next independent algebraic step is implemented in
[PrimitiveCoordinateRelation.lean](../../General/Normalization/PrimitiveCoordinateRelation.lean)
and [CoordinateRelations.lean](Vanishing/CoordinateRelations.lean).
For each actual source coordinate, integer normalization of its minimal
polynomial followed by primitive part constructs $H_i\in B[T]$ and a
nonzero $u_i\in K$ with $H_i=u_i m_i$ over $K$. Gauss's lemma gives the
original evaluation kernel $(H_i)$. No coordinate kernel or Formanek
field-generation conclusion is supplied as an extra premise.

[CoordinateRelationSecant.lean](Vanishing/CoordinateRelationSecant.lean)
compares their divided differences in the actual affine collision ring:
$\Theta_0\Theta_1=\operatorname{left}(j_0j_1)(1-p_F)$, where
$j_i=H_i'(x_i)$. This is an independently proved identity, rather than
an application of a cited geometric theorem. Both individual memberships
$j_i\in B$ imply vanishing by the field lemma and source intersection.
The identity does not establish those memberships. Multiplication by
$1-p_F$ is injective precisely when $p_F=0$, so cancellation cannot
provide a vanishing argument. The marked-sheet expression above uses
the embeddings of $K(x_i)$ for $m_i$; if $x_i$ is not primitive for $L$,
enumerating all embeddings of $L$ would repeat factors.

The source build and importing-client checks pass on Lean 4.28.0;
the [proof spine](Vanishing/PROOF-SPINE.md#constructed-coordinate-relations-and-the-affine-secant)
records their scope and the seven standard-axiom dependency audits.

### Differentiated actual relations

[RelationDifferential.lean](../../General/Normalization/RelationDifferential.lean)
applies Mathlib's `Derivation.apply_aeval_eq` to an arbitrary vanishing
relation, retaining the base-coefficient derivative term. It gives an
exact cancellation test in an additive lattice without a monicity or
base-integrality premise. This is an independent algebraic extension
of the earlier monogenic-generator test.

[CoordinateRelationDifferential.lean](Vanishing/CoordinateRelationDifferential.lean)
specializes it to the constructed $H_i$, derives the inverse-Jacobian
coefficient matrix identity, and transports it using the already proved
normal Keller frame. Separability proves the actual evaluated derivatives
nonzero. The conjugate numerator and denominator both change with the
sheet, so these identities provide equivariance, not their global
fixedness. The original local inertia theorem still has its exact
regular-sheet hypothesis and subgroup conclusion.

The object bench computes the divisibility failure for the earlier
open-source control: $\nu=-1$ is regular at $(t)$ but is not a multiple
of $j=2t$ in that DVR. Its two-term complex has boundary support. These
are direct computations in the control, not formalized geometric
comparison theorems for an arbitrary planar Keller map.

## Ledger maintenance

For a new source, record its version or stable tag, exact passage and
hypotheses, intended role, local object or theorem, and the remaining
comparison. Mark a project inference as such. Promote an entry to
independently checked or formalized only with the argument or declaration
identified; keep build evidence in the existing proof and provenance notes.
