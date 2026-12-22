# Object bench: contributions to planar vanishing

The [primary proof spine](PROOF-SPINE.md) now separates established exact
characterizations from the broader goal of deriving
$\mathrm{Obs}(F)=0$ for every planar Keller map. An equivalence
can clarify the findings without proving its conditions universally.
Being defined or nonzero likewise does not close that larger proof.

This bench records mathematical roles; the latest verification results are
recorded in the proof spine. Keep the existing Lean implementations; do not
duplicate objects or move files merely to classify them here.

The [source ledger](../SOURCE-LEDGER.md) records external theorem statements,
their hypotheses and review status, and research analogies. It also records
the proposed coherent derivation argument separately from its source of
inspiration and from the missing Keller-specific application.

## Candidate proof of the first-coordinate premise

The [rank-zero denominator result](PROOF-SPINE.md#the-secant-matrix-on-an-affine-component)
uses $L=K(x_0)$ as an explicit field-theoretic input. One possible
direct proof uses only the one-variable divided differences over
$k=\mathbb C(x_0)$. For nonconstant $R\in k[T]$, the divided difference
$D_R(T,U)=(R(T)-R(U))/(T-U)$ has total degree $\deg R-1$, and its
diagonal restriction $R'$ has that same degree in characteristic zero.
As restriction to the diagonal cannot raise degree, multiplicativity
of degree forces the same degree equality for every factor of $D_R$.
A common factor of $D_P,D_Q$ therefore cannot be nonconstant: its
diagonal restriction divides $P',Q'$, which have a Bézout relation
from the Keller determinant. Gauss's lemma then gives coprimality over
$k(T)[U]$, excluding a second conjugate fixing $k(P,Q)$ and proving the
coordinate premise by separability. This is a proof route to formalize,
not an input wired into the current Lean result.

## Fixed fractional normalization test

The [source and normalization comparison](PROOF-SPINE.md#source-restriction-and-normalization-comparison)
connects this test to the original schemes. The existing source restricted
to $U_F$ is finite étale, by its canonical injection
$E^G\otimes_B A\hookrightarrow E$. In the planar construction the
original finite normalization embeds as $T\hookrightarrow E$, inducing
an open immersion $\mathrm{Spec}E\hookrightarrow Z$ over $Y$.
Neither statement removes the omitted boundary or proves the reverse
bounded-orbit inclusion. The
[constructed-divisor and common-regularity comparison](PROOF-SPINE.md#constructed-target-divisor-and-common-regularity)
now identifies $W=Z\times_YU_F$ and characterizes its points by regularity
of all conjugate coordinates in the same normalization local ring.
Maximality of the finite locus remains separate.

From a hypothetical nonzero class in $E^G/B$, the same comparison starts
with an actual target height-one boundary prime and polar invariant
representative, supplied by reduced-fraction extraction. Its local ring
$B_p$ is a constructed DVR. Every normalization center over $p$ lies
outside the common open and has a nonregular conjugate coordinate. At a
divisorial center this is a pole. This is
not a ramification or inertia assertion, and it does not construct a
uniformly bounded derivative orbit.

[FractionalNormalization.lean](../../../General/Normalization/FractionalNormalization.lean)
constructs $s^{-m}T$ as a standard linear-map range of the same finite
normalization. The candidates are finite over $B$; membership means
integrality after multiplying by the fixed denominator power.
[ValuationFiniteStage.lean](../../../General/Normalization/ValuationFiniteStage.lean)
gives a common valuation bound on every finite base stage, also modulo
the base. Finite generation of an algebra or finiteness over $E^G$ does
not supply this bound over $B$.

[TransversePoleStep.lean](../../../General/Normalization/TransversePoleStep.lean)
constructs successive unit numerators at a supplied local ring with a
transverse derivative. For a target DVR this gives exact pole growth.
The [actual target adapter](TargetPoleTower.lean) now derives that DVR,
its transverse target partial, and the unit-numerator presentation from
the hypothetical nonzero class. The resulting derivatives are the
original invariant-frame iterates under their target-field embedding.
Every order remains outside the same target local ring. This does not
place the orbit in a finite stage. The characteristic-zero coefficient field, not just
characteristic zero of the local ring, is needed for the unit integers.

The exact numerator in
[DerivationFractionalStage.lean](../../../General/Normalization/DerivationFractionalStage.lean)
shows why a one-step clearing denominator only raises the allowed pole
exponent. Testing the basic denominator element obstructs preservation
of the whole shifted lattice by a transverse target partial. This rejects
that preservation argument, not containment of a particular orbit in a
fixed lattice. Such containment is the remaining constructive target.

The [eventual-escape result](TargetFiniteStage.lean) now tests every
fixed finite $B$-stage in the original $N$, including every scalar image
of $T$. The selected ray from a hypothetical nonzero class eventually
misses each stage even modulo $B$. Its direct denominator proof uses
the exact pole presentations, not merely nonregularity at each order
or a supplied unbounded valuation. This formalizes the obstruction to
containment; it does not supply the required Keller-specific bound.

A separate conditional-spine cleanup remains to be packaged. If
$U_F=Y$, the [Cartesian comparison](InvariantNormalizationBaseChange.lean)
makes $\mathrm{Spec}E\to\mathrm{Spec}T$ an isomorphism. The proved
[finite étale cover](../ConjugateCover.lean), after identifying $E^G$ with
$B$, should therefore give étaleness of $T/B$ directly. This matches
the normalization-specific `AffinePlaneFiniteEtaleRigidity` interface
without a purity step. The reduced Lean endpoint has not yet been
packaged, and this route still requires boundary emptiness; it does
not establish it.

## Relation-aware finite-stage search

[CollisionFrameRelations.lean](CollisionFrameRelations.lean) uses the
existing mixed-coordinate evaluation and its standard kernel. The
lifted actual Keller frames kill the same-image generators exactly;
their span ideal and the full evaluation kernel are both stable. Only
containment of the relation ideal in that kernel is proved. Repeated
sheets and component selection must not be silently discarded by
identifying the two ideals.

The positive [reduction control](RelationReductionControl.lean) reuses
the existing higher-degree automorphism. Its explicit collision
identities recover coordinate differences without division, and its
target normal forms put both source coordinates in one finite stage
$W_4(F)$ preserved by all frame words. The generic preservation lemma
works for $W_m(F)\subset B$ for every Keller map; the control is where
membership of the source coordinates is actually established.

For the general invariant representative, the next certificate must
contain actual polynomial reductions with $B$-coefficients. A generic
field basis gives rational coefficients and possible poles, not that
certificate. Likewise a global finite monic normal form for every
mixed-sheet polynomial would already prove $E$ finite over $B$.
Keep this distinction explicit: the new control demonstrates a method,
not a uniform bound for arbitrary Keller maps.

## Regular pairs in the target boundary

[TargetBoundaryRegularPair.lean](TargetBoundaryRegularPair.lean)
checks the Hodge sibling's finite cancellation certificate on the
actual target ideal $\mathfrak b_F$: a nonzero $f\in\mathfrak b_F$
and $g\in\mathfrak b_F$ regular modulo $f$ exclude the actual
height-one polar prime. Pair existence is not supplied by finite
generation, relation-kernel stability, or the Keller frame identities.

The [affine-open source check](../SOURCE-LEDGER.md#regular-pairs-and-the-affine-target-boundary)
has an important consequence: mathematically the actual reduced
boundary is principal, $\mathfrak b_F=(s)$, because the target is a
polynomial UFD and $U_F$ is affine. This geometric identification is
not yet packaged in Lean. The principal-ideal obstruction is proved:
every such pair in $(s)$ forces $s$ to be a unit. All existing boundary
generators otherwise retain the common divisor $s$.

Over $\mathbb C$, for a squarefree candidate $f$, generic directional differentiation
can give $\gcd(f,\partial_vf)=1$; it does not give
$\partial_vf\in\mathfrak b_F$. Test that exact descent rather than
assuming a regular pair exists. The comparison algebra $B[1/x]$
preserves target partials and has boundary $(x)$ but no regular pair
there. It is not the polynomial-source Keller construction; it
isolates the extra source geometry required by a successful argument.

The diagonal-evaluation check in
[CollisionFrameRelations.lean](CollisionFrameRelations.lean) sharpens
this test. Any inverse relation $s(Z_1)P-1\in J_{\mathrm{same}}$
already makes $s$ a unit in the polynomial source. If an actual source
nonunit becomes a unit in $E$, its inverse certificate must therefore
use additional marked-kernel relations. This does not invalidate all
derivative reductions modulo $J_{\mathrm{same}}$.

## Source-local coefficient test

[VisibleSourcePole.lean](VisibleSourcePole.lean) carries the selected
invariant's original pole to a visible source divisor over the same
target prime. Its numerator remains a unit and its denominator lies
in the source-local maximal ideal. Thus source-divisor visibility
does not make the chosen invariant regular: the actual coefficient
identity proves the opposite under the nonzero-class hypothesis.

The invariant itself lies in $L$, but foreign coordinate factors of
its mixed-sheet expression need not. A termwise computation needs a
common local ring in $N$ centered over that source point. Neither
polynomial evaluation in $A_Q$ nor visibility of every conjugate sheet
is implicit in the source-pole endpoint. A complete cancellation
argument must kill the final normalized residue, not merely reduce
larger individual monomial poles. The ordinary transverse derivative
has a nonzero next numerator and does not provide that cancellation.

## Root-factorization comparison

[Tao's account of the cubic example](https://terrytao.wordpress.com/2026/07/21/a-digestion-of-the-jacobian-conjecture-counterexample/comment-page-1/)
separates a distinguished root from the quadratic factor, whose two roots
may still coincide. Our interpretation is a marked sheet with ramification
visible on conjugate sheets. In his July 22 comment, resultant scaling has
weight $n-2$, so this normalization fails at $n=2$. These observations
motivate boundary tests; they supply neither uniform landing nor planar
vanishing. This comparison is research motivation, not an added Lean premise.

## Established criteria and research contributions

| Object / source | Established contribution | Remaining use or test |
| --- | --- | --- |
| All-conjugate algebra and invariants in [ConjugateAlgebra.lean](../../../General/Galois/ConjugateAlgebra.lean), [ConjugateFractionField.lean](../../../General/Galois/ConjugateFractionField.lean), and [ConjugateInvariants.lean](../../../General/Galois/ConjugateInvariants.lean) | Constructs the same $E\subset N$, identifies its fraction field, and restricts the faithful Galois action. $E$ is finite over Mathlib's fixed algebra $E^G$; separability identifies fixed elements with $E\cap K$ inside $N$. | These feed the target-open theorem below. Finiteness over $E^G$ is not finiteness over $B$; faithfulness is not scheme-theoretic freeness. |
| Evaluated canonical projector and fixed-locus certificate in [EvaluatedProjector.lean](../EvaluatedProjector.lean) and [ConjugateFixedLocus.lean](../ConjugateFixedLocus.lean) | The same $p_F$ evaluates to zero/one on identical/distinct domain-valued collision sheets. In the actual $E$ of a planar Keller map, $(\sigma(z)-z:z\in E)=E$ for every $\sigma\ne1$; the fixed quotient is zero and proper-ideal inertia is trivial. No rigidity or degree input is used. | Feeds the cover comparison below. Setwise stabilizers and inertia on the omitted normalization boundary are not excluded. |
| Finite étale cover and tensor comparison in [ConjugateCover.lean](../ConjugateCover.lean), using `GaloisTensor`, `GaloisTrace`, and `GaloisTensorEquiv` | Chinese remainders and a finite trace-dual frame prove projectivity, étaleness, faithful flatness, and the canonical equivalence $E\otimes_{E^G}E\simeq\prod_GE$. Actual-map endpoints assume only Keller and marked normal-closure data; the frame and flatness are derived. | An affine algebraic torsor certificate, not a bundled scheme-level torsor object. Identify the invariant target open with the maximal finite locus. Neither $E^G=B$ nor finiteness over $B$ or obstruction vanishing follows yet. |
| Planar Galois rigidity from geometry in [GaloisRigidity.lean](GaloisRigidity.lean), using [NormalRamification.lean](NormalRamification.lean) and [BirationalAutomorphism.lean](BirationalAutomorphism.lean) | Normality gives $H=1$; a visible inertia-fixed sheet excludes every ramified divisor. Purity and affine-plane finite-etale rigidity give $L=K$, and $A\cap K=B$ then gives polynomial invertibility without Ax--Grothendieck. Also packages obstruction vanishing. | The two geometric theorems remain explicit inputs; `ComplexKellerGaloisRigidity 2` is derived rather than a third premise. Neither full planar vanishing nor dimension-three rigidity is proved. No boundary-emptiness or uniform trace-landing premise is inserted. |
| Target-field realization in [ConjugateInvariantField.lean](../../../General/Galois/ConjugateInvariantField.lean) | The subalgebra pullback along $K\hookrightarrow N$ is canonically equivalent to $E^G$ under separability, and its fraction field is $K$. Both base and normal-closure embeddings are compatible. | This supplies birationality, not the open immersion or $E^G=B$. It introduces no new quotient or boundary ideal. |
| Keller unramifiedness in [ConjugateUnramified.lean](../../../General/Keller/ConjugateUnramified.lean) | Uniqueness of infinitesimal lifts on the conjugate source sheets passes to their generated algebra $E$; finite type upgrades this to unramifiedness over $B$. | Now used for quasi-finite descent and the target open. This does not assert unramifiedness of the whole finite normalization or control its boundary. |
| Fixed-algebra finite type in [ConjugateInvariantFiniteType.lean](../../../General/Galois/ConjugateInvariantFiniteType.lean) | Artin–Tate applies to the existing inclusion $E^G\subset E$ over Noetherian $B$. No Keller or separability hypothesis is used. | Supplies the finite-type hypothesis for quasi-finite descent; not module-finiteness over $B$. |
| Actual target open in [ConjugateInvariantOpen.lean](../../../General/Keller/ConjugateInvariantOpen.lean) | Uses [QuasiFiniteDescent.lean](../../../General/Normalization/QuasiFiniteDescent.lean) and [BirationalOpen.lean](../../../General/Normalization/BirationalOpen.lean) to prove the open immersion under Keller and separability. $U_F$ is its standard open range and is affine. | Supplies the actual reduced boundary below. Scheme-theoretic freeness, flatness of $E/B$, and boundary emptiness are not inferred. |
| Actual target sections modulo the base in [ConjugateInvariantSections.lean](../../../General/Keller/ConjugateInvariantSections.lean) | Canonically identifies $E^G$ with $\Gamma(U_F,\mathcal O)$ over the original $B$, and induces the standard module-quotient equivalence. $E^G/B$ is torsion and vanishes iff the actual boundary is empty. | Use the actual quotient action below to test a preserved finite stage. Torsion is elementwise, not a uniform annihilator; the filtered-Ext cohomology comparison is separate infrastructure, not a new premise. |
| Actual Keller-frame quotient action in [InvariantFrame.lean](../InvariantFrame.lean) and [InvariantQuotientAction.lean](../InvariantQuotientAction.lean) | The existing field frames preserve $E$ and embedded $K$, hence $E^G$, and descend through the original base image. The two additive quotient operators satisfy the existing target-partial Leibniz rules. Existence follows from Keller and marked normal-closure data, without a supplied action or original-extension normality. | Prove preservation of a finite $B$-stage containing the class under study. This does not supply normalization boundary regularity, a uniform annihilator, or vanishing. |
| Cyclic stage test in [CyclicStage.lean](CyclicStage.lean), using [DerivationCyclicStage.lean](../../../General/Normalization/DerivationCyclicStage.lean) | For a nonzero actual quotient class, one constructed coordinate derivative leaves its standard finite span $Bq$. Only the already proved elementwise torsion is used. | The smallest finite candidate fails; no nonzero class or larger-stage bound is asserted. Do not replace the failed test with an assumed preservation condition. |
| Differential orbit and finite jet test in [DifferentialOrbit.lean](DifferentialOrbit.lean), using [DerivationOrbit.lean](../../../General/Normalization/DerivationOrbit.lean) and [DerivationJetTest.lean](../../../General/Normalization/DerivationJetTest.lean) | The standard span of all frame words is preserved by Leibniz. One nonzero all-orders annihilator forces $q=0$. More sharply, a fixed $f(P,Q)$ clearing all words through order $r\ge\deg f$ forces $q=0$, using total target-polynomial degree. | Derive a denominator meeting that finite degree threshold from the global Keller geometry. The criterion does not construct a coherent stage or assume that a nonzero class exists. No commuting-operator premise is used. |
| Finite-order denominator growth in [DerivationOrbitStages.lean](../../../General/Normalization/DerivationOrbitStages.lean), specialized to the same actual quotient | From $aq=0$, proves $a^{r+1}\nabla_wq=0$ for every $|w|\le r$. The actual torsion theorem supplies a single initial $a$, independently of $r$. | The exponent grows with derivative order. For a nonconstant target denominator of degree $d$, its supplied degree $(r+1)d$ exceeds $r$ and does not satisfy the jet criterion. This is not a uniform bound or a consequence of the weighted target-shear budget. |
| Constructed low-total-degree stages in [TotalDegreeTwoStage.lean](TotalDegreeTwoStage.lean), using [LowTotalDegreeFrame.lean](LowTotalDegreeFrame.lean), [FilteredPolynomialDerivation.lean](../../../General/Normalization/FilteredPolynomialDerivation.lean), and [DerivationFiniteStage.lean](../../../General/Normalization/DerivationFiniteStage.lean) | For total coordinate degree at most two, derives affine generator values for both actual Keller frames, constructs finite coefficient-field stages of the original all-conjugate algebra, pulls them to invariants and the actual quotient, and proves every quotient class zero by the finite-torsion annihilator argument. No preserved-stage premise is supplied. | Extend to a suitable finite stage in higher total degree, possibly after passing to the quotient or choosing an adapted filtration. This is not the generic-degree-two theorem or a general planar-vanishing result. A failed ambient degree stage does not imply a failed quotient stage. |
| Fixed-field trace-dual test in [TraceStageAudit.lean](../TraceStageAudit.lean) | Evaluating trace integrality at $1$ gives $[N:K]r\in B$ for an embedded target-field element $r$. Degree invertibility gives $r\in B$; characteristic zero over a field supplies invertibility internally. | The fixed-field part contributes only zero classes to $E^G/B$. Keep the old trace object for the distinct $N/T$ route; an actual secant-to-target-quotient comparison and class detection remain unproved. |
| Common normalization quotient in [ConjugateInvariantNormalizationQuotient.lean](../../../General/Keller/ConjugateInvariantNormalizationQuotient.lean) | The original fixed-algebra embedding descends to a $B$-linear injection $E^G/B\hookrightarrow N/T$, using $K\cap T=B$. | Compare section domains locally or on an appropriate pullback. This neither identifies $E^G/B$ with $R_C/T$ nor supplies an inclusion $E^G\subseteq R_C$. |
| Original multiplier map in [BoundaryMultiplierComparison.lean](../BoundaryMultiplierComparison.lean), using [MultiplierQuotient.lean](../../../General/Normalization/MultiplierQuotient.lean) | Proves $T\subseteq R_C,T^\dagger$, embeds their standard quotients in $N/T$, and constructs $\lambda_{C,s}([r])=[sr]$ for the existing trace-transporter condition. Its ambient composite is multiplication by $s$. | Prove landing for a prescribed nonzero multiplier on all actual sections. The map itself need not be injective; the fixed-field trace test does not rule it out because $s$ may lie outside $K$. |
| Actual reduced boundary in [ConjugateInvariantBoundary.lean](../../../General/Keller/ConjugateInvariantBoundary.lean) | Reuses the generic complement construction in [AffineOpenBoundary.lean](../../../General/Normalization/AffineOpenBoundary.lean). The ideal $\mathfrak b_F$ is radical, nonzero, and finitely generated; its zero locus is the complement of $U_F$, and it is the unit ideal iff that complement is empty. | The principal presentation is not yet packaged. Nonzero is not the same as proper: it does not assert a nonempty boundary. |
| Actual conormal criterion in [ConjugateInvariantConormal.lean](../../../General/Keller/ConjugateInvariantConormal.lean) | Uses [PolynomialConormal.lean](../../../General/Normalization/PolynomialConormal.lean) to transport target partials and applies the existing conormal component to the same $\mathfrak b_F$. In characteristic zero, componentwise vanishing is equivalent to $U_F=\mathrm{Spec}B$, without principality. | Prove the actual Keller-specific vanishing. A principal equation is needed for the one-generator simple-pole presentation, not for this intrinsic criterion. |
| Finite generator test in [FiniteConormalTest.lean](../../../General/Normalization/FiniteConormalTest.lean) | Leibniz and ideal-span induction reduce each conormal component to derivatives of any finite generating set. The actual boundary supplies such a finite set, and its successful test is equivalent to the target open being full. | Prove these generator memberships from the full polynomial source; finite generation alone does not prove them. No new quotient or universal target predicate is introduced. |
| Empty-boundary finiteness in [ConjugateInvariantFiniteness.lean](../../../General/Keller/ConjugateInvariantFiniteness.lean) | [FullOpenAlgebra.lean](../../../General/Normalization/FullOpenAlgebra.lean) converts a full affine open into a bijective base map. Existing finiteness over invariants and the Noetherian submodule argument then give actual source finiteness over $B$. | Conditional on the unit boundary ideal or vanishing conormal components. Generic finiteness and finite algebra generation are not substituted for module-finiteness. |
| Finite-source endpoint in [FiniteBoundary.lean](FiniteBoundary.lean) | [FiniteSource.lean](../../../General/Normalization/FiniteSource.lean) fills the intermediate normalization. Its empty boundary excludes hidden inertia, and the existing purity/finite-etale endpoint gives planar obstruction vanishing. | Both geometric theorem inputs remain explicit. The actual target boundary and the intermediate-normalization boundary are different objects, connected by proved implications rather than identified. |
| Exact obstruction/boundary criterion in [BoundaryCriterion.lean](BoundaryCriterion.lean) | The shared [ConjugateInvariantObstruction.lean](../../../General/Keller/ConjugateInvariantObstruction.lean) evaluates coincident collision/diagonal ideals at conjugate maps, giving source regularity and empty target boundary directly. This completes $\mathrm{Obs}(F)=0\iff\mathfrak b_F=B$, with source-regularity and conormal corollaries. | Only the existing purity and finite-etale rigidity inputs are needed, and only from empty boundary to obstruction vanishing. No Ax--Grothendieck, Keller--Galois rigidity, new ring, or universal vanishing premise is inserted. |
| Direct closure implication in [CollisionVanishing.lean](../../../General/Galois/CollisionVanishing.lean) | Extracts the same conjugate-coordinate equalities into a geometry-independent leaf and proves vanishing implies normality of $L/K$. The invariant-source proof reuses these equalities. | The planar normal-closure equivalence now needs only Keller--Galois rigidity in the converse direction. This removes an unnecessary Ax--Grothendieck input, not the remaining universal-vanishing problem. |
| Canonical finite normalized cover in [General/Keller/Normalization.lean](../../../General/Keller/Normalization.lean) | Constructed from the Keller condition; suffices for the direct conditional endpoint in [Ramification.lean](Ramification.lean). | Prove no height-one ramification. The larger collision-model constructor is not needed for this endpoint. |
| Global source-divisor visibility in [General/Keller/DivisorVisibility.lean](../../../General/Keller/DivisorVisibility.lean) | Uses constant polynomial units, factorization, and Keller flatness to produce a visible unramified source divisor over every height-one base prime. | Control the remaining normal-closure sheets. One visible source prime does not mean all inertia is trivial. |
| Source/base-field intersection in [SourceIntersection.lean](../../../General/Keller/SourceIntersection.lean), applied in [ConjugateInvariantSource.lean](../../../General/Keller/ConjugateInvariantSource.lean) | Visible primes reflect divisibility from $A$ to $B$; fractions then give the classical $A\cap K=B$. Thus $E^G\cap A=B$ inside the marked closure. | The intersection property does not assert $E^G\subseteq A$. Prove source regularity of the fixed elements needed for the boundary argument; do not transfer unit reflection to an arbitrary conjugate overring. |
| Source-regularity characterization in [ConjugateInvariantCriterion.lean](../../../General/Keller/ConjugateInvariantCriterion.lean) | Packages $E^G\subseteq A\iff E^G=B\iff\mathfrak b_F=B$ via the existing source embedding and base-map surjectivity. The criterion uses neither characteristic zero nor a rigidity/purity hypothesis. | Present as an exact criterion. Do not claim source regularity or empty boundary for every Keller map; retain the separate inputs of its conditional vanishing consequence. |
| Visible conjugate center in [General/Normalization/VisibleConjugateCenter.lean](../../../General/Normalization/VisibleConjugateCenter.lean) | Proves center realization by lying-over and Galois transitivity; transports the source divisor into the actual conjugate-center family. With the supplied local-index realization, inertia fixes some sheet. All four declarations passed the targeted build. | Control the other sheets. No center-surjectivity or visibility premise is assumed; the existing diagram/index realization remains explicit in the fixed-sheet corollary. |
| Direct local collision exclusion in [LocalCollision.lean](LocalCollision.lean) and [InertiaCoordinates.lean](InertiaCoordinates.lean) | Residue agreement forces equality of local Keller collision maps. Actual valuation inertia moving a sheet forces some source coordinate outside the valuation ring, without an index realization. | Prove regularity on a moved sheet at each nontrivial-inertia divisor. Neither closure nor regularity of the residual projector supplies this. |
| Finite polynomial cancellation in [ValuationCancellation.lean](../../../General/Keller/ValuationCancellation.lean), specialized in [PolarCancellation.lean](PolarCancellation.lean) | A coordinate pole with regular target forces two distinct equally dominant polar terms in one actual component support. At a supplied ramified divisor, the center map derives target regularity and trivial coefficient values; core-freeness selects a moved sheet and the existing local theorem forces its pole. | Exclude the possible support resonances using the full constant-Jacobian identity. The generic polynomial step uses only its nonsingular linear part; equal dominant values certify collective cancellation, not cancellation of the chosen pair alone. |
| Full leading-Jacobian test in [WeightedJacobian.lean](WeightedJacobian.lean), using the generic signed component and Euler lemmas | A public Jacobian support bound proves $m+n\ge w_x+w_y$ for a nonzero constant Jacobian and signed support bounds. The leading component pair has Jacobian $c$ at equality and zero otherwise. At equality a common zero must have zero weighted radial vector, over any coefficient-field extension. | Excludes the balanced common-torus-zero configuration, not all ramified valuations. The actual tuple below supplies zeros for positive-degree target components; positivity of both degrees and exclusion of successive cancellation are not assumed. |
| Global polynomial negative control in [LeadingFaceDiagnostic.lean](LeadingFaceDiagnostic.lean) | The actual polynomial automorphism $(x+y^2,y+(x+y^2)^2)$ has Jacobian one and common leading zeros at weights $(2,1)$. The displayed substitution cancels both leading forms but leaves a lower polar term. | The strict case genuinely survives the full Keller identity at leading order. Do not identify this with a pole above the affine target or a nontrivial-inertia example. |
| Weighted cancellation budget in [CancellationBudget.lean](CancellationBudget.lean), using [WeightedDegreeBounds.lean](../../../General/Normalization/WeightedDegreeBounds.lean) and [PolynomialSubtraction.lean](PolynomialSubtraction.lean) | Given sharp degrees and the actual leading relation $Q_n^r=\lambda P_m^s$, derives a nonzero residual $R$, its degree $k$, and $0<rn-k\le D$. The exponent-one target shear preserves Keller and the same original image algebra, and gives $0\le D'<D$. | Derive the polynomial leading relation in a legal orientation, rather than only its evaluated residue. Do not assume positive residual degree, a next exponent-one step, or Keller preservation for $r>1$. The exact Jacobian formula is reused frame calculus, not new infrastructure. |
| Actual weighted initial residues in [BoundaryInitialResidue.lean](BoundaryInitialResidue.lean), using [DivisorialWeights.lean](../../../General/Normalization/DivisorialWeights.lean), [ValuationInitialResidue.lean](../../../General/Normalization/ValuationInitialResidue.lean), and [WeightedInitialEvaluation.lean](../../../General/Normalization/WeightedInitialEvaluation.lean) | Normalizes the value group without changing the boundary DVR. The actual moved sheet supplies a positive coordinate weight, finite sharp target degrees with at least one positive, and a nonzero residue-coordinate tuple. Every positive-degree target initial form vanishes at that tuple. | This is an evaluated residue equation, not a polynomial leading-power identity. The valuation of an output sum is not identified with its maximal monomial value, and neither degree is silently required positive. |
| Strict higher-order target in [StrictCancellationTarget.lean](StrictCancellationTarget.lean) | Names the positive-positive strict state at one actual ramified DVR: an inertia-moved sheet has a polar source coordinate; both target outputs are regular there; and $m,n>0$, $m+n>w_x+w_y$. The proved wrapper derives this state once both sharp target degrees are positive. The certificate then gives an exhaustive necessary-condition split: one degree nonpositive or the strict state, always with at least one degree positive. | `StrictHigherOrderCancellationExclusion` is still an open `Prop`, with no axiom or proof. The [coordinate-axis bound](AxisPoleExclusion.lean) now eliminates the nonpositive profile in the original frame using Gwoździewicz’s theorem. Exclusion of the strict state then implies the [planar vanishing target](../../Statements/Vanishing.lean) through branch purity and finite étale rigidity. The Keller automorphism in `LeadingFaceDiagnostic` rules out a leading-zero-only argument. |
| Same-divisor target-frame normalization in [TargetFrameNormalization.lean](TargetFrameNormalization.lean) | A linear target shear changes a positive/nonpositive sharp-degree pair to two equal positive degrees, retaining Keller, the coordinate-image algebra, and regularity at the original divisor. Combined with the actual-divisor certificate, every ramified divisor admits an original or sheared frame with positive-positive strict defect. | This is a necessary-condition reduction, not pole exclusion. The normalization diagram is still typed by the original map; the shear manufactures coincident leading forms, so a future strict-case argument must be invariant under target-frame changes rather than merely reverse the shear. |
| Either target-shear orientation in [TwoSidedCancellation.lean](TwoSidedCancellation.lean) | Adds $(P-\lambda Q^s,Q)$ with inverse, original Jacobian constant, same image algebra, and weighted defect descent. Both orientations keep regular target values in the same supplied valuation ring and leave the source map and weights unchanged. | Prove that at least one orientation is available for the actual boundary state, or exclude that state by the full Keller identity. The swapped diagnostic already rules out using only the second-coordinate orientation. |
| Opposite signed leading degrees in [OppositeDegreeExclusion.lean](OppositeDegreeExclusion.lean) | Euler contraction shows that nonzero opposite-degree homogeneous forms cannot have zero Jacobian. For constant Jacobian, opposite signs therefore force the balanced degree. | Does not exclude opposite signs in the balanced case: the identity at weights $(1,-1)$ is a control. Does not give an exponent-one power relation. |
| Monomial support weights in [General/Keller/MonomialWeights.lean](../../../General/Keller/MonomialWeights.lean) | Each source variable occurs linearly in a Keller component; nonnegative integer weights on all supported monomials imply nonnegative coordinate weights, in every dimension over any field. | The mathematical monomial-valuation application uses the no-cancellation rule. General boundary valuations need not satisfy it; their cancellation is not excluded. |
| Shared local inertia and conjugate-index API in [General/Normalization](../../../General/Normalization) and [General/Galois/RamificationIndex.lean](../../../General/Galois/RamificationIndex.lean) | Supplies the actual local rings and ramification/inertia comparisons for the boundary/conjugate-sheet route; ramification implies nontrivial inertia. The characteristic-zero model/index assembly is verified. | Use the constructed model where this route needs it; it is not a prerequisite of the smaller direct endpoint. These comparisons do not prove inertia trivial. |
| Base transversality in [General/Normalization/BaseTransversality.lean](../../../General/Normalization/BaseTransversality.lean) | Proves that every nonzero proper polynomial ideal in characteristic zero contains an element with some coordinate partial outside the ideal. Targeted build and all six axiom audits passed. | Transfer the contracted base prime through the target polynomial presentation and use the corresponding Keller frame. This dimension-independent fact supplies no boundary regularity. |
| Coherent derivation exclusion in [DerivationAnnihilator.lean](../../../General/Normalization/DerivationAnnihilator.lean) | A supplied additive Leibniz action preserves the module annihilator. For all coordinate partials on a characteristic-zero polynomial algebra, a nonzero annihilator forces the module to be zero; a finite-torsion corollary supplies that annihilator. | Combine the constructed quotient action with genuinely preserved finite-stage control. Neither coherence of the full pole module nor descent to a normalization quotient is asserted. |
| Target-polynomial frame identities in [BaseFrame.lean](BaseFrame.lean) | Prove that the existing first and second Keller frames act as target partial derivatives on arbitrary target polynomials, including on each conjugate sheet in the normal closure. Targeted build and all four axiom audits passed. | Use the frame matching the coordinate selected by base transversality. These identities do not restrict a field derivation to a boundary local ring. |
| Derivation denominator criterion in [FrameDenominator.lean](FrameDenominator.lean) | Clearing generator derivatives is equivalent to clearing all of the finite order, by Leibniz. Nonzero denominators for one frame or a pair are proved. Targeted build and all three axiom audits passed. | Establish local membership of those derivatives; finite local clearing then produces a denominator outside the prime. The existing secant family is not automatically a family of normalization-generator derivatives. |
| Regular transverse derivation in [General/Normalization/DerivationCriterion.lean](../../../General/Normalization/DerivationCriterion.lean) | Proves that a base element in the contracted prime with unit derivative under a derivation of the actual local ring forces local index one. Generic and local criteria passed a targeted Lean build. | Exhibit such a derivation from the actual Keller frame at each boundary divisor. Field-level extension does not prove local regularity. |
| Local index/unramifiedness criterion in [General/Normalization/LocalUnramified.lean](../../../General/Normalization/LocalUnramified.lean) | Checked equivalence at a DVR prime with separable residue extension; checked integral residue-characteristic-zero specialization. | Supply the concrete normalization certificates when specializing. This is independent of inertia-index and Galois-action comparisons. |
| Fixed--moving boundary ideal in [Boundary/Separation.lean](../../Boundary/Separation.lean) | `PlanarBoundarySeparation` feeds the no-divisorial-ramification endgame for the supplied model. | Prove separation from the Keller hypothesis; merely renaming the condition is not progress. |
| Actual section ring $R_C$ in [BoundarySections.lean](../BoundarySections.lean) | Embeds the sections of the fixed--moving open complement into $N$, as a $T$-subalgebra. | Use this actual ring when quantifying over boundary sections, not an arbitrary supplied module. |
| Trace dual and transporter in [PrincipalPartsStrategy.lean](../PrincipalPartsStrategy.lean), specialized in [TraceLanding.lean](../TraceLanding.lean) | Express the required containment for all sections. These are the existing shared objects despite the historical filename. | Prove a nonzero multiplier lands the whole section ring in the trace dual. |
| Trace bound and pole witness in [NormalizationTraceBound.lean](../NormalizationTraceBound.lean) and [BoundaryPoleWitness.lean](../BoundaryPoleWitness.lean) | A uniform nonzero trace multiplier forces $R_C=T$; a removed height-one fixed--moving prime produces a section violating every such multiplier. | Supplies the contradiction once uniform landing is established; does not supply landing. |
| Extended Keller frames in [KellerFrameExtension.lean](../KellerFrameExtension.lean) | Extend the actual source derivations to $N$ and preserve conjugate polynomial sheets. | For the local route, prove regularity of a transverse frame at the boundary DVR; for the trace route, control arbitrary boundary sections, including their inertia-invariant poles. |
| Finite secant-frame lattice and denominator in [SecantFrameCandidate.lean](../SecantFrameCandidate.lean), reduced in [SecantReduction.lean](SecantReduction.lean) | Concrete first-jet coefficients and a proved nonzero denominator ideal. The matrix-only lattice and denominator equalities passed a targeted build and all four public axiom audits: adjugate entries and jets add no generators in dimension two. | Uniform containment in the section-ring trace transporter is **open**; finite denominator clearing is insufficient. The original definitions remain intact for API compatibility. |
| Conditional endpoint in [SecantFrameTraceLanding.lean](../SecantFrameTraceLanding.lean) | Landing for prime-order subgroups implies boundary separation and then obstruction vanishing with the model and literature inputs. | Discharge the landing hypothesis rather than adding another equivalent wrapper. |

The section-localization and denominator-clearing leaves support the actual
pole-witness construction: `BoundarySectionLocalization`,
`LocalizationDenominator`, and `HeightOneBoundaryPole`. They need not become
separate conceptual steps in the final exposition.

For the local frame test, a nonzero denominator is insufficient: a denominator
for the chosen transverse frame must avoid the prime in question. A frame
regular at the divisor but tangent to the base divisor does not satisfy the
unit-derivative condition.

### Concrete boundary-regularity test

Let $t_1,\ldots,t_r$ generate $T$ as a $B$-module, and let $D$
be the extended Keller frame chosen transverse to the contracted base prime.
Reuse the existing object

```math
J_D=\texttt{finiteCoefficientDenominatorIdeal}\bigl(D(t_i)\bigr).
```

Because $D(B)\subseteq B$, the Leibniz rule makes clearing these generator
derivatives sufficient to clear $D(T)$; this is now formalized in
[FrameDenominator.lean](FrameDenominator.lean), with the weaker premise
$D(B)\subseteq T$. The exact local test is
$J_D\not\subseteq\mathfrak q$, not merely $J_D\ne0$. Finite generation
and the quotient rule identify this test with
$D(T_{\mathfrak q})\subseteq T_{\mathfrak q}$.
This equivalence is a mathematical audit, **not yet a packaged Lean theorem**.
The existing `linearOperatorDenominatorIdeal` cannot be substituted: the
Keller frame is not $B$-linear.

For the local diagnostic $s=t^e$, $e>1$, the extended derivative satisfies
$\partial_s(t)=1/(e t^{e-1})$. On the module generators
$1,t,\ldots,t^{e-1}$, its denominator ideal is
$(t^{e-1})$: nonzero but contained in $(t)$. This is a test of the
proposed local inference, not a planar Keller counterexample.

No inspected result compares the secant first-jet family with derivatives of
these normalization-module generators under the global Keller hypothesis.
The comparison is false without that hypothesis, as the diagnostic below
shows. Similarly, the Keller Jacobian determinant is not the monogenic
derivative in the conductor--trace-dual formula.

There is also no automatic normalization shortcut:
[Seidenberg's derivation theorem, §3](https://msp.org/pjm/1966/16-1/pjm-v16-n1-p16-s.pdf)
preserves the integral closure of a Noetherian differential domain **in its
own fraction field** in characteristic zero. Here $\mathrm{Frac}(B)=K$,
whereas $T$ is the integral closure in $N$; applying that theorem to
$B$ does not control $T$. Preservation of a conjugate source ring also
does not show that this ring lies in the boundary localization. A usable
application would have to supply an appropriate differential subring there
with fraction field $N$, not assume such a subring exists.

### Secant comparison audit (2026-09-18)

The following calculation is a mathematical negative control, not a new Lean
theorem and not a Keller counterexample. Set
$B=\mathbb C[s,y]$, $T=\mathbb C[t,y]$, $N=\mathbb C(t,y)$, with
$s=t^2$. For the polynomial map $(t,y)\mapsto(t^2,y)$, the ordered
secant matrix on the moving pair $(t,y),(-t,y)$ is

```math
M=\begin{pmatrix}0&0\\0&1\end{pmatrix},\qquad
\mathrm{adj}(M)=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
```

The true target-dual field derivations satisfy
$D_s(t)=1/(2t)$, $D_s(y)=0$, $D_y(t)=0$, $D_y(y)=1$.
Every first jet of these evaluated matrix entries is zero. Thus the
**evaluated** secant coefficient lattice is just $T$, and its denominator
ideal is the unit ideal. But $1,t$ is a $B$-basis of $T$, and the
denominator ideal for its $D_s$-derivatives is $(t)$. In particular,
the secant lattice does not contain all generator derivatives, even though
its own denominator already avoids $(t)$.

This uses the supplied-derivation `evaluatedSecantFrameCoefficient` pattern,
not the constant-$c$ Keller specialization: the Jacobian determinant of
this map is $2t$, not a nonzero constant. After removing $t=0$, both
target-dual derivations preserve the source ring and the map is étale, yet
they do not preserve $T_{(t)}$. Consequently generic separability,
étaleness on retained sheets, and the secant equations cannot alone supply
the missing generator comparison.

There is a positive but weaker comparison in the actual Keller situation.
The algebra generated by all conjugate source rings is an étale normal
component of their iterated fiber product, has fraction field $N$, and
contains $T$. This follows from étale base change/composition and
normality; normal components are open and closed here.
See [Stacks, étale ring maps](https://stacks.math.columbia.edu/tag/00U0),
[normality under smooth maps](https://stacks.math.columbia.edu/tag/034F), and
[normal components](https://stacks.math.columbia.edu/tag/0357).
The existing frame-preservation identities therefore put generator
derivatives in that conjugate-source algebra, **not** in the finite secant
lattice or in every $T_{\mathfrak q}$. This is a mathematical inference,
not a packaged Lean comparison. The containing algebra need not be finite
over $B$; treating it as a finite order contained in $T$ reverses the
inclusion and cannot justify a conductor argument.

### What the conductor comparison can supply

The three lemmas in [ConductorComparison.lean](ConductorComparison.lean)
passed a targeted build and axiom audit.

For the existing monogenic order $U=B[\alpha]\subseteq T$, let
$\Lambda\subseteq N$ be a $T$-submodule. If the derivatives of the
base coefficients and of $\alpha$ belong to $\Lambda$, the Leibniz rule
gives $D(U)\subseteq\Lambda$. For any $a\in(U:T)$,

```math
aD(t)=D(at)-tD(a)\in\Lambda\qquad(t\in T).
```

Consequently, if $s\Lambda\subseteq T$, then $saD(T)\subseteq T$.
This is an actual comparison using the existing conductor, not an assertion
that $D(T)\subseteq\Lambda$. To use it at $\mathfrak q$, one needs
$s,a\notin\mathfrak q$ and a proved derivative comparison for the chosen
$\alpha$. No current secant identity supplies those conditions. In the
quadratic diagnostic above, $U=T$ and its conductor is already the unit
ideal, but $D_s(t)$ is outside the secant lattice: even a trivial conductor
does not repair the missing generator comparison.

Rescaling the primitive generator illustrates the other failure. Taking
$\alpha=t^3=st$ gives $U=\mathbb C[t^2,t^3,y]$, with conductor
$(t^2)$, while $D_s(\alpha)=3t/2\in T$. The derivative now belongs
to the secant lattice, but the conductor is contained in the boundary prime
$(t)$. Also $D_s(\alpha)\notin U$, so this order is not a differential
order to which the normalization-preservation theorem could be applied.
These are two presentations of the same diagnostic, not new counterexamples
or Lean results.

### Adapted generator and the exact derivative test

Conductor avoidance and derivative regularity are separate. In the present
finite characteristic-zero normalization setting, conductor avoidance can
be arranged structurally. Fix a height-one prime $\mathfrak q\subset T$
and its height-one contraction $\mathfrak p=\mathfrak q\cap B$.
Put $R=B_{\mathfrak p}$ and
$S=T\otimes_B R$. The special fibre of this finite semilocal Dedekind
algebra is a product of principal local Artinian algebras with separable
residue extensions. Over the infinite residue field of $R$, these admit
a common algebra generator. Lifting it and applying Nakayama gives
$S=R[\alpha]$. Scaling by a unit of $R$ puts $\alpha$ in $T$;
finite denominator clearing then gives

```math
c\in B\setminus\mathfrak p,\qquad cT\subseteq B[\alpha].
```

This is a mathematical construction outline, **not yet a Lean constructor**.
It does not say an arbitrary previously chosen primitive generator works.
The conditional cancellation step is now formalized in
[ConductorLocalization.lean](ConductorLocalization.lean): after such a
conductor element becomes a unit, control of $D(\alpha)$ is equivalent
to control of all $D(T)$ in the local lattice.

[GeneratorDerivative.lean](GeneratorDerivative.lean) uses Mathlib's
coefficientwise derivation API. For
$f(X)=\sum_i a_iX^i=\mathrm{minpoly}_B(\alpha)$, it proves

```math
J D(\alpha)=-\nu_D,\qquad
J=f'(\alpha),\qquad \nu_D=\sum_i D(a_i)\alpha^i.
```

For a torsion-free ambient module and $J\ne0$, it proves the exact test
$D(\alpha)\in\Lambda$ iff $\nu_D\in J\Lambda$, and composes it with
the outside-prime conductor criterion. Base regularity only proves
$\nu_D\in\Lambda$. With $\Lambda=T_{\mathfrak q}$, the extra
divisibility is the substantive missing input. In additive DVR notation it
is $v_{\mathfrak q}(\nu_D)\ge v_{\mathfrak q}(J)$; this valuation
translation is mathematical commentary, not a new Lean theorem here.
Both new files passed a targeted build; all seven lemmas have only
`propext`, `Classical.choice`, and `Quot.sound` in their axiom audits.

The distinction has geometric content: in an adapted monogenic neighborhood,
$J$ generates the different, by
[Stacks, Example 49.12.5](https://stacks.math.columbia.edu/tag/0BWI).
Thus locally inverting the conductor does not remove possible ramification
from $J$. In the quadratic diagnostic, $f(X)=X^2-s$,
$\nu_{D_s}=-1$, and $J=2t$. The conductor is the unit ideal, but
$-1\notin 2tT_{(t)}$. This still is not a Keller counterexample.

For a transverse frame, adapted-generator regularity forces index one by
the existing derivation criterion. Conversely, in residue characteristic
zero, index one gives unramifiedness and makes this local monogenic
Jacobian a unit. The derivative test therefore reformulates the local
ramification problem; it does not solve it using generic algebra alone.

In the original trace route, no outside-prime multiplier is required.
`boundarySeparation_of_secantFrameTraceLanding` uses only a nonzero element
of the secant denominator ideal; the pole witness defeats every such
multiplier. The open input there remains the uniform `hLanding` containment.

### Global source visibility and the localized unit-Jacobian test

The global polynomial input in
[General/Keller/DivisorVisibility.lean](../../../General/Keller/DivisorVisibility.lean)
is stronger than preservation of an arbitrary affine source ring. Every
unit in a polynomial ring over a reduced coefficient ring is a constant,
so inclusion of a coefficient subalgebra reflects units. For a Keller map,
an irreducible factor of a prime base element supplies a source divisor;
flat going-down identifies its contracted prime. Unique factorization in
the coordinate-image base extends this to every height-one base prime.
The resulting source divisor is unramified by Keller étaleness.

This is an unconditional **existence** result under `IsKeller`, not another
supplied-visibility interface. It does not assert that every prime of the
normalization has a visible center. In group terms, a nontrivial inertia
subgroup may fix one sheet and move others; existence of a fixed sheet is
not triviality of the subgroup. The source-divisor theorem itself ends at
a source prime. The transport is now proved separately in
[VisibleConjugateCenter.lean](../../../General/Normalization/VisibleConjugateCenter.lean):
lying-over lifts the intermediate prime and Galois transitivity realizes
it as a conjugate center of the selected normalization prime. Its
fixed-sheet corollary uses a supplied diagram and its existing local-index
realization, not a new no-ramification hypothesis. This targeted build
does not test the older unconditional model/index constructor.
All four transport/fixed-sheet declarations passed the axiom audit with
only `propext`, `Classical.choice`, and `Quot.sound`.
The visibility file passed its targeted build and all three public axiom
audits, with only the standard Lean axioms.

The sharper diagnostic uses the proper open source
$A'=\mathbb C[t,t^{-1},u]$ and

```math
(s,z)=\left(t^2,\frac{u}{2t}\right),\qquad
\det\frac{\partial(s,z)}{\partial(t,u)}=1.
```

Its target-dual derivations preserve $A'$, but the normalization of
$B=\mathbb C[s,z]$ in $N=\mathbb C(t,z)$ is
$T=\mathbb C[t,z]$. The derivative $D_s(t)=1/(2t)$ is not regular
at $(t)$, where the extension has ramification index two. The new
visibility theorem excludes this example from its hypotheses: $s=t^2$
is a nonunit of $B$ but a unit of $A'$, so the entire base divisor
$s=0$ is missed. The second coordinate is rational in $(t,u)$, not
a polynomial on the whole affine plane.

[LocalizedJacobianDiagnostic.lean](LocalizedJacobianDiagnostic.lean)
uses the actual fraction field of `PlanePolynomial`. It proves the four
source-coordinate derivative identities, the determinant-one identity,
the first target-frame identities, and nonmembership of $D_s(t)$ in
the polynomial ring $T$. The statements about the open source,
normalization, local nonregularity, and index two above are mathematical
interpretation, not additional Lean conclusions of that file. This is a
negative control for an overly general inference, not a JC counterexample.
Its targeted build and both public axiom audits passed, again with only
`propext`, `Classical.choice`, and `Quot.sound`.

A separate single-sheet shortcut also fails in the nonnormal branch.
If $\alpha$ lies in a proper conjugate field $g(L)\subsetneq N$,
then $B[\alpha]\subseteq g(L)$. A nonzero conductor element $c$
would satisfy $c\in B[\alpha]$ and $ct\in B[\alpha]$ for every
$t\in T$, forcing $T\subseteq g(L)$ and hence
$N=\mathrm{Frac}(T)\subseteq g(L)$, a contradiction. Thus a
normal-closure generator with usable conductor cannot simply be chosen on
one sheet to inherit source derivative regularity. This is a mathematical
audit of that candidate, not a newly formalized theorem.

### Visible--hidden secant test (2026-09-19)

The current `MovedConjugatePair D C` family pairs `g` with `σg` for
`σ ∈ C`. When `C` is contained in inertia, a sheet fixed by inertia
cannot occur in such a moved pair. A genuinely visible--hidden comparison
uses arbitrary distinct sheets, not an unmentioned member of this family.
The underlying `evaluatedSecantMatrix` already accepts arbitrary group
elements; no new coefficient family has been added without a usable bound.

For visible coordinates $a$, hidden coordinates $b$, and the actual
polynomial divided-difference matrix $M$, the identities are

```math
M(a-b)=0,\qquad
(\delta M)(a-b)+M(\delta a-\delta b)=0.
```

The matrix is singular for distinct collision points. Its differentiated
entries already involve hidden-sheet derivatives; assuming their local
regularity is not an independent way to establish that regularity.
Degree estimates give bounds for the fixed finite family, not a uniform
bound for arbitrary sections. Thus this attempt supplies neither local
frame preservation nor the open trace-landing containment.

Two complementary mathematical diagnostics delimit this test:

- For the **polynomial but non-Keller** map
  $F(x,y)=(x,xy^3-y)$, over the generic point of $x=0$, one root
  $a$ of $xy^3-y=u$ is regular and two other roots have poles.
  With the regular sheet first, the mixed matrix is
  $\left(\begin{smallmatrix}1&0\\a^3&0\end{smallmatrix}\right)$.
  Its entries and their target-frame derivatives are regular, while the
  other sheets remain polar. Its Jacobian is $3xy^2-1$, not a constant.
  Here the frames are the rational inverse-Jacobian target derivations,
  not the constant-Jacobian Keller specialization: their values on $a$
  have denominator $3xa^2-1$, a unit at the visible center.
- For the **unit-Jacobian but rational** map on a proper open source,
  ```math
  (s,z)=\left(t^3-3t,\frac{u}{q(t)}\right),\qquad q(t)=3t^2-3,
  ```
  every complex target point has a preimage with $q(t)\ne0$.
  At $s=-2$, the factorization
  $t^3-3t+2=(t-1)^2(t+2)$ exhibits a deleted ramified root $1$
  and a surviving simple root $-2$. Yet
  $\partial_s t=1/q(t)$ has a pole at the deleted root.
  This source ring contains $q(t)^{-1}$: the root is deleted even though
  $t$ and $u$ themselves remain finite. That is a concrete difference
  from a missing center for the full polynomial source $\mathbb A^2$.

For the second diagnostic, let $r$ be the root approaching $-2$,
with $u=q(t)z$ and $v=q(r)z$. The **rational**, hidden--visible
ordered secant matrix is

```math
M=\begin{pmatrix}
0&0\\
-3z(t+r)/q(r)&1/q(r)
\end{pmatrix}.
```

Its entries are regular at this mixed pair, but $\partial_s M$ has
a pole at the generic point of $s=-2$, where $z\ne0$. The leading pole terms in
$(\partial_sM)(t-r,u-v)$ and
$M\partial_s(t-r,u-v)$ cancel. These rational divided differences
are **not** an instance of the polynomial `ExplicitSecant` construction.
This example therefore rules out an inference from visibility and local
unit-Jacobian identities alone, not an argument using the full polynomial
Keller hypothesis. Neither diagnostic is a Jacobian-conjecture
counterexample, and their complementary hypotheses cannot be combined
into one.

The cubic variant in
[LocalizedJacobianDiagnostic.lean](LocalizedJacobianDiagnostic.lean)
checks three precise claims: point-surjectivity on its stated domain,
source/target frame identities with determinant one, and nonmembership of
the target derivative in $\mathbb C[t,z]$. Its targeted build passed.
All three cubic declarations passed the same standard-axiom audit; the
two earlier quadratic diagnostic declarations were rechecked as well.
The mixed matrices, local pole interpretation, and normal-closure geometry
in this audit are mathematical calculations, not additional conclusions of
that Lean file.

The next substantive target must use a global polynomial constraint that
these tests do not share. Merely enlarging the finite secant family does
not supply one. Keep the existing denominator and generator criteria on
the bench until such a comparison is proved.

### Local collision and closure audit (2026-09-19)

The direct argument now uses the polynomial secant determinant:
if two collision maps into a local ring have equal coordinate residues,
their evaluated determinant is congruent to the nonzero Keller constant.
It is a unit and annihilates the coordinate differences, so the maps agree.
[LocalCollision.lean](LocalCollision.lean) proves both statements over an
arbitrary commutative local $\mathbb C$-algebra, not just a domain.
[InertiaCoordinates.lean](InertiaCoordinates.lean) applies this to actual
valuation inertia and the existing conjugate-source maps. A moved sheet
has a nonregular coordinate; no conjugate-index realization is assumed.
The compatible inclusion of $\mathbb C$ in the valuation ring is explicit.

This proves the local contradiction **if the source coordinates are regular**.
It does not prove that regularity. At a boundary divisor, extending just
the off-diagonal projector proves nothing: its field value is already
$1$. To specialize the pair to the diagonal requires a homomorphism
from the whole collision algebra into the local ring, hence regularity of
both source-coordinate tuples.

Normalization does not reverse this requirement. For a conjugate source
$A_g=gA$, let $S_g=\mathrm{IntCl}_B(gL)$ be the finite
normalization of the target ring in that source function field.
Normality of the polynomial source gives

```math
S_g\subseteq A_g,
```

not $A_g\subseteq S_g$. Enlarging the space by adding its boundary need
not extend affine coordinate functions. For example, the graph $tx=1$
is already closed in $\mathbb A^1_t\times\mathbb A^1_x$ and has no point
over $t=0$; its projective closure adds a point where $x$ has a pole.
This is an elementary closure diagnostic, not a Keller example.

Local monic equations for each source coordinate over $B_{\mathfrak p}$
would suffice, since $T_{\mathfrak q}$ is integrally closed. Finite generic
degree supplies algebraicity over $K$, not these monic local equations.
Clearing their coefficients after inverting a nonzero base element leaves
the same unresolved question: does that element avoid the chosen prime?

### Global polynomial pole-order test (2026-09-19; not formalized)

There is a genuine constraint beyond the proper-open diagnostics, but it
does not yet exclude poles in arbitrary degree. Let
$d=\max(\deg P,\deg Q)$ be **total polynomial degree**, not generic degree.
At a height-one prime $\mathfrak q$ over $\mathfrak p=(b)$, normalize
the additive valuation by $v(\pi)=1$ and write $e=v(b)$. Choose an
actual target partial $D=\partial_P$ with $Db\notin\mathfrak p$,
or interchange $P,Q$. On a conjugate source sheet put
$M=\max(0,-v(x),-v(y))$.

For $M>0$, a coordinate $z$ with $v(z)=-M$ satisfies

```math
v(Dz)=-M-e.
```

The completion argument matters. Transversality makes
$\kappa(\mathfrak p)$ finite separable over $\mathbb C(Q)$;
$\kappa(\mathfrak q)$ is also finite over that field
([Stacks, Tag 09E5](https://stacks.math.columbia.edu/tag/09E5)).
Lift a primitive residue generator by
[Hensel's lemma](https://stacks.math.columbia.edu/tag/04GE) to obtain a
coefficient field $E$ containing $\mathbb C(Q)$. The completed local
ring is $E[[\pi]]$
([Stacks, Lemma 10.160.10](https://stacks.math.columbia.edu/tag/0323)).
In its Laurent series field, write $b'=d b/d\pi$. The derivation
$(Db/b')\,d/d\pi$ agrees with $\partial_P$ on $P,Q$, hence with
its extension to $N$ by separability. Since characteristic is zero,
$v(b')=e-1$ and a pole of order $M$ differentiates to order $M+1$.
This proves the displayed valuation formula. It neither assumes regularity
of $D$ on the local ring nor silently drops the derivative of the unit
in $b=\pi^e u$.

The actual polynomial inverse-Jacobian frame has coefficients of degree
at most $d-1$. Constants have valuation zero, so

```math
-M-e=v(Dz)\ge -(d-1)M,
\qquad\text{hence}\qquad e\le(d-2)M.
```

Thus total polynomial degree at most two excludes such coordinate poles,
even when $e=1$. This is **not** the generic-degree-two result. For
$d\ge3$ the inequality is compatible with a pole. Repeating the same
derivative gives $v(D^r z)=-M-re$ and polynomial degree at most
$1+r(d-2)$, hence only the same bound. Iteration alone cannot close
the argument. The formal-series calculation and degree estimate are
mathematical audits, not conclusions of `InertiaCoordinates.lean` or of
the existing supplied `CompletedTameRamificationData`.

### Coherent stage from total polynomial degree

The low-total-degree construction is now formalized in
[TotalDegreeTwoStage.lean](TotalDegreeTwoStage.lean). Let
$d=\max(\deg P,\deg Q)$ be total polynomial degree, and filter the
existing all-conjugate algebra $E$ by the spans $E_{\le m}$ of monomials
of degree at most $m$ in its finitely many conjugate source-coordinate
generators. Each stage is finite-dimensional over $\mathbb C$; relations
among the generators do not affect that finiteness.

For $d\le2$, [LowTotalDegreeFrame.lean](LowTotalDegreeFrame.lean)
proves that the actual inverse-Jacobian frames send each generator to
an affine-linear polynomial on the same sheet. The generic bounded-degree
evaluation theorem then preserves every stage. Intersecting a stage
with $E^G$ and taking its image modulo $B$ gives a finite-dimensional
space preserved by both frames. Its $B$-span is finite over $B$ and
preserved by the target-coordinate Leibniz rules. The existing torsion
and annihilator argument kills that stage. Its inclusion of each chosen
representative is derived from the ground-polynomial presentation of
the original $E$, with no replacement algebra or independence assumption.

This supplies a concrete positive test for constructing coherent stages
from the global polynomial frame, in the low **total-degree** regime;
it is not the generic-degree-two theorem. On the affine Noetherian base,
the finite $B$-module stage has the standard coherent-sheaf interpretation;
the code uses the module directly.

The higher-degree estimate remains a mathematical audit: inverse-Jacobian
coefficients have degree at most $d-1$, giving degree shift at most
$d-2$ on nonconstant monomials. For $d\ge3$ this permits iterated degree
$m+r(d-2)$, rather than a fixed stage. The triangular Keller map
$(x,y-x^3/3)$ illustrates the limitation: its first frame sends $y$ to
$x^2$ and fails to preserve the ordinary degree-one source stage. This
does not rule out an adapted stage or stability after passage modulo $B$.
The signed valuation weights do not automatically define finite stages
either: a bounded-weight space may be infinite-dimensional when weights
are nonpositive. No general planar vanishing is inferred.

### Original-extension pole test (2026-09-19)

The smaller geometric target uses $S=\mathrm{IntCl}_B(L)\subseteq A$.
If $x,y$ are regular at every height-one prime of $S$, then
$S=\bigcap_{\mathrm{ht}\mathfrak p=1}S_{\mathfrak p}$ gives
$A=S$, hence finiteness of the original map
([Stacks, Tag 031T](https://stacks.math.columbia.edu/tag/031T)).
The existing source open immersion and polynomial frame do not prove this
regularity at the omitted primes. This height-one reduction is not yet a
packaged Lean theorem in the development.

There is a positive exclusion for **genuinely monomial valuations in
polynomial source coordinates**, in every dimension and degree. The
Jacobian matrix at the source origin is invertible, so each coordinate
$x_i$ occurs with nonzero linear coefficient in at least one target
polynomial $F_j$. For a monomial valuation, a regular polynomial has
nonnegative value on every supported monomial. Since $F_j$ is regular
at any prime above the affine target, it follows that $v(x_i)\ge0$.
Thus such a valuation cannot be a source-coordinate pole. This uses only
the nonsingular linear part, not a degree bound or a Galois hypothesis.

[General/Keller/MonomialWeights.lean](../../../General/Keller/MonomialWeights.lean)
formalizes the two algebraic statements as
`exists_linearCoeff_ne_zero_of_isKeller` and
`nonneg_weights_of_isKeller`. The latter uses Mathlib's existing
`Finsupp.weight` and explicitly assumes nonnegative weights on every
supported monomial of each component. It does not construct a valuation
or infer the support hypothesis from general valuation regularity.

The exact obstruction beyond this subcase is cancellation. In
$\mathbb C(t,u)=\mathbb C(x,z)$, set

```math
x=t^{-1},\qquad z=t+t^2u.
```

For the $t$-adic valuation, $v(x)=-1$, $v(z)=1$, but
$xz-1=tu$ has positive value and
$x^2z-x=u$ is regular although both displayed monomials have value
$-1$. Thus regularity of $F_j$ does not generally imply regularity
of each term in its polynomial support. Monomialization on a birational
chart is not a polynomial change of coordinates on the original source;
one cannot transfer the preceding argument without checking that distinction.

This gives a concrete **non-Keller** polynomial diagnostic:

```math
(P,Q)=(z,x^2z-x),\qquad
S=\mathbb C[P,Q,\alpha]/(\alpha^2-\alpha-PQ),\quad \alpha=Px.
```

The model $S$ is smooth, finite over $\mathbb C[P,Q]$, and has the
same fraction field as $A=\mathbb C[x,z]$. Its height-one prime
$(P,\alpha-1)$ is omitted by the source open immersion and $x$ has
a pole there; the companion prime $(P,\alpha)$ is visible. On the
hidden chart the Jacobian is $1-2xz=-1-2tu$, a local unit, but it is
**not a constant polynomial**. The hidden prime is unramified. Hence a
coordinate pole does not conversely imply nontrivial inertia, and local
Jacobian invertibility there does not rule out the pole.

The two-form shortcut also fails: here $dx\wedge dz=-dt\wedge du$
is regular despite the coordinate pole. More generally
$x=t^{-1}$, $y=t^{-1}+t^m u$, with $m\ge2$, give
$dx\wedge dy=-t^{m-2}dt\wedge du$; its order can be arbitrarily
positive. These are valuation diagnostics, not Keller counterexamples.

Finally, unit reflection does not make every missing divisor principal.
For a Noetherian normal domain $S$ with dense source open
$\mathrm{Spec}A\subseteq\mathrm{Spec}S$, the
divisor restriction sequence and $A^*=S^*=\mathbb C^*$,
$\mathrm{Cl}(A)=0$, identify $\mathrm{Cl}(S)$ with the
free group on the missing prime divisors. This follows from the
[Weil-divisor presentation](https://stacks.math.columbia.edu/tag/0BE0).
The diagnostic above has one missing divisor and class group $\mathbb Z$.
Finiteness over the polynomial target therefore does not imply the torsion
class-group premise that would remove that boundary.

The remaining substantive target is to exclude the nonmonomial
cancellations for an actual polynomial Keller pair, or to find another
global argument forcing regularity. Neither the class-group calculation
nor the local two-form equality supplies that exclusion. The geometric
diagnostics and valuation applications in this section are mathematical
audits, separate from the formal weighted-support calculation.

### Characteristic three control for the global polynomial input

The following calculation is independently checked algebra, not an
additional Lean theorem or a characteristic-zero example. Over an
algebraically closed field $k$ of characteristic three,

```math
F(x,y)=(x-yx^3,y),\qquad \det JF=1.
```

At the target divisor $y=0$, the equation
$yX^3-X+u=0$ has a regular root
$x_0\in k(u)[[y]]$ with $x_0\equiv u$ by Hensel's lemma.
The other roots are $x_0\pm t^{-1}$ with $t^2=y$:
subtracting the equation for $x_0$ gives
$\delta-y\delta^3=0$. The splitting completion is $k(u)((t))$;
its tame inertia has order two, fixes the regular root, and exchanges
the two pole roots.

Thus full polynomial-source structure, the Keller identity, a visible
fixed sheet, and tame inertia coexist with moved poles in positive
characteristic. A general pole exclusion needs an essential
characteristic-zero step; tameness or source-unit reflection alone
cannot supply it. The new finite cancellation certificate is consistent
with this control and does not by itself supply that step.

## Marked-field Galois descent (2026-09-19)

The explicit research target in [GaloisDescent.lean](GaloisDescent.lean) is
that every $g\in\mathrm{Gal}(N/K)$ sends both marked source
coordinates into $\iota(L)$. Equivalently, for each $g$ there should
be rational functions $r_g,s_g\in\mathbb C(x,y)$ such that
$g(\iota(x))=\iota(r_g)$ and $g(\iota(y))=\iota(s_g)$.
These rational functions are not constructed by the target definition.

The shared field-theoretic bridge proves that coordinate membership is
equivalent to preservation of the entire marked field. Since $N$ is the
actual normal closure, this preservation forces $\iota(L)=N$, hence
normality of $L/K$. It does **not** by itself force $L=K$.
The explicit `ComplexKellerGaloisRigidity 2` input supplies the subsequent
polynomial-invertibility conclusion; the existing collision API then
gives $\mathrm{Obs}(F)=0$.

The target is rational descent, not regularity on a source sheet or in a
valuation ring, and it does not ask that $g$ fix the coordinates
pointwise. Neither a single inertia-fixed sheet nor normality of the
closure implies it. The target is defined, and its conditional consequences
are proved; it is not assumed as an axiom or proved for all Keller maps.
With the accepted rigidity input it is as strong as full complex $JC(2)$.
Its promotion criterion is an actual Keller-specific proof of this
membership, not another equivalent formulation of normality.

## Descent witness and frame audit (2026-09-19)

The first concrete test of marked-field descent uses the existing fixed
field of $H$, not another normality predicate. The shared lemma
`NormalClosureData.exists_fixingSubgroup_move_of_not_mem` proves

```math
z\notin\iota(L)\quad\Longrightarrow\quad
\exists h\in H:\ h(z)\ne z.
```

It uses the existing perfect-base-field hypothesis of the fixed-field API.
The polynomial specialization
`polynomialSource_exists_moved_conjugate_coordinate_of_not_normal` supplies
such a witness on a conjugate source coordinate whenever $L/K$ is
nonnormal. It is dimension-independent; over the complex base the
perfectness hypothesis is automatic.

For the planar map, the existing `polynomialGaloisCollisionPair D g h`
then gives two distinct equal-image tuples. The existing secant theorem
evaluates their secant determinant to zero, and the Keller specialization
factors through `OffDiagonalRing F`. The element $h$ fixes the original
sheet, which is not either of these two moving tuples. It need not be an
inertia element at any supplied valuation. Consequently, this construction
does not provide the common local center or equal residue tuples required
by [LocalCollision.lean](LocalCollision.lean). If actual inertia is supplied,
the existing [InertiaCoordinates.lean](InertiaCoordinates.lean) instead
forces a coordinate pole; exclusion of that pole remains open.

The differential test also does not establish descent.
[KellerFrameExtension.lean](../KellerFrameExtension.lean) already proves
that both extended Keller derivations preserve every conjugate polynomial
sheet separately. Unique extension to a finite separable field is the
formally étale mechanism (see
[Stacks, Lemma 10.158.1](https://stacks.math.columbia.edu/tag/090W)). Uniqueness
also makes the extended target derivations commute with the Galois group;
it does not identify the conjugate fields.

The existing proper-open cubic diagnostic makes this distinction concrete.
Write

```math
K=\mathbb C(s,z),\qquad L=\mathbb C(t,z),\qquad s=t^3-3t.
```

The target derivatives extend with
$D_s(t)=(3t^2-3)^{-1}$ and $D_z(t)=0$. They commute, and their
extensions to the normal closure commute with its Galois group. But another
root $r$ satisfies

```math
r^2+tr+t^2-3=0,
```

whose discriminant $12-3t^2$ is nonsquare in $L$: it has simple
zeros at $t=2$ and $t=-2$. Thus $r\notin L$, and descent
fails. With $q(r)=3r^2-3$ and $v=q(r)z$, each localized conjugate
source ring $\mathbb C[r,v,q(r)^{-1}]$ remains stable under the two
target derivatives. The source is a proper open, not the full polynomial
plane; this is not a polynomial Keller counterexample.

The discriminant and normal-closure calculation here is a mathematical
audit, not an additional Lean theorem in
[LocalizedJacobianDiagnostic.lean](LocalizedJacobianDiagnostic.lean).
The diagnostic rules out an argument using only field-level frame
compatibility. A successful descent argument must supply additional global
polynomial information; no new universal target wrapper is introduced for
that missing information.

## Common-center and all-conjugate-ring test (2026-09-19)

Let $a,b:A\to R$ be distinct Keller collision maps into a domain,
and put $J=(a(x)-b(x),a(y)-b(y))$. If $s$ is the evaluated
secant determinant and $c\in\mathbb C^\times$ is the constant
Jacobian, the existing secant identities give

```math
s=0,\qquad s-c\in J,\qquad\text{hence}\quad J=R.
```

This applies to the actual subalgebra generated by both tuples, not only
to the ambient field (where a nonzero coordinate difference is already
invertible). Consequently no proper ideal in the simultaneous regularity
domain contains both differences. Prime selection or Krull height cannot
produce a common residue center. Even two nonunits can generate the unit
ideal: $(x,xy-1)=\mathbb C[x,y]$.

This is the image of the existing
`diagonal_sup_collisionOffDiagonalIdeal_eq_top` and the moved-pair
factorization in [ConjugateSecantEvaluation.lean](../../ConjugateSecantEvaluation.lean).
Two temporary Lean lemmas verified the secant-zero statement for arbitrary
commutative complex algebras and its distinct-pair domain specialization;
their axiom audits use only `propext`, `Classical.choice`, and `Quot.sound`.
No duplicate public API or new universal target was added.

For the global ring test, identify $A$ with its marked image and write
$E=B[g(A):g\in G]\subset N$. This is temporary notation for the
mathematical audit, not a new Lean object or a replacement for the finite
normalization $T$. The finite tensor product of the conjugate étale
source algebras maps to $N$; the corresponding regular connected
component has coordinate ring $E$. Thus $E/B$ is étale and
$\mathrm{Frac}(E)=N$.

The nonidentity elements of $G$ act without geometric fixed points
on $\mathrm{Spec}E$: the equalizer with the identity is open
by unramifiedness and closed by separatedness, hence empty on this connected
component. This uses the
[open diagonal of an unramified map](https://stacks.math.columbia.edu/tag/02GE).
The [finite free-action quotient](https://stacks.math.columbia.edu/tag/07S7)
is a finite étale torsor. Étale descent and birationality then make
$\mathrm{Spec}(E^G)$ an affine open of $\mathrm{Spec}B$.
Its complement has pure codimension one; factoriality of the polynomial
image algebra $B=\mathbb C[P,Q]$ makes it principal (see
[complements of affine opens](https://stacks.math.columbia.edu/tag/0BCQ)).
Therefore, for some $0\ne d\in B$,

```math
E^G=B[1/d],\qquad E^H=A[1/d].
```

For the second equality, $E^H$ contains $A[1/d]$, is integral
over it because $E$ is finite over $B[1/d]$, and lies in
$L$. Normality of $A[1/d]$ gives the reverse containment.
This does not prove $E^H=A$: it describes the possible deleted
divisor. The nonconstant units of $A[1/d]$ need not be units of
$A$; flatness of localization does not supply faithful flatness.

Frame preservation gives no further restriction here. Every derivation
of $A$ preserves $A[1/d]$, with
$D(d^{-1})=-D(d)d^{-2}$, by
[localization of derivations](https://stacks.math.columbia.edu/tag/07PE).
It does not follow that the boundary ideal is preserved. A single
nonzero multiplier clearing the *whole* overring would force equality by
`subalgebra_eq_bot_of_nonzero_mul_mem_base` in
[MonogenicLanding.lean](../MonogenicLanding.lean), but obtaining that bound
is precisely the earlier uniform-denominator gap, not a new consequence.

The proper-open cubic diagnostic illustrates the deletion explicitly:
$A_0=\mathbb C[t,z,(t^2-1)^{-1}]$, $s=t^3-3t$, and
$B=\mathbb C[s,z]$. Adjoining all conjugate source rings inverts
$s^2-4=(t^2-1)^2(t^2-4)$, giving
$E^H=A_0[(t^2-4)^{-1}]\supsetneq A_0$. The visible original
points $t=\pm2$ disappear because other sheets are missing there.
This is not a polynomial Keller map on the whole plane.

The quotient-ring calculation and this diagnostic are mathematical audits,
not Lean theorems added in this step. The tested common-center shortcut
does not close descent. A new global argument must exclude the deleted
divisor or otherwise prove descent; none is supplied by the construction.

## Reduced boundary and simple-pole test (2026-09-19)

For the preceding all-conjugate open $U=D(d)\subset\mathrm{Spec}B$,
use its reduced boundary ideal
$\mathfrak b=\sqrt{(d)}=(s)$, with $s\ne0$ squarefree.
This ideal depends only on $U$, not on its chosen equation. It is a
base ideal in $B$, not the intermediate boundary ideal in $S$,
the ramification ideal, or the finite secant denominator in $T$.
At this audit the all-conjugate-open construction was not yet instantiated.
The later checkpoints construct $U_F$, its radical boundary ideal, and
the intrinsic conormal criterion in Lean. The principal presentation here
remains unformalized, but is not needed for that intrinsic criterion.

[SimplePole.lean](../../../General/Normalization/SimplePole.lean) proves,
for a derivation $D$ on a domain and its extension to the fraction field,

```math
D(s^{-1}B)\subseteq s^{-1}B
\quad\Longleftrightarrow\quad D(1/s)\in s^{-1}B
\quad\Longleftrightarrow\quad D(s)\in(s).
```

Thus the two target partials preserve simple poles precisely when they
preserve $\mathfrak b$; base transversality then forces
$\mathfrak b=B$. The finite defect is
$(\partial_Ps\bmod s,\partial_Qs\bmod s)$. For $b\in B$,
the identity
$s^2D(b/s)\equiv-bD(s)\pmod{s}$ displays the possible new pole.
Preserving the entire localization is automatic by the
[derivation localization formula](https://stacks.math.columbia.edu/tag/07PE);
preserving this bounded-pole module is not.

The active comparison stops at first order: the original module has one
generator $1/s$, and adjoining $D_P(1/s),D_Q(1/s)$ gives a
module with at most three generators. Its quotient by $s^{-1}B$
has at most two generators and vanishes exactly when the two tests pass.
No higher jets or whole-overring transporter are needed to formulate this
finite target. This is finite generation over $B$, not over
$\mathbb C$; choosing the finite stage does not establish its equality
with the original module. Existing spans suffice, without a new universal
predicate or a duplicate boundary-object definition.

Geometrically, the same two classes are the value on the generator of the
standard conormal map
$\mathfrak b/\mathfrak b^2\to\Omega_{B/\mathbb C}\otimes_B B/\mathfrak b$,
$s\bmod s^2\mapsto ds\bmod s$; see the
[conormal exact sequence](https://stacks.math.columbia.edu/tag/00RU).
This attaches the finite test to the actual reduced boundary rather than
to an arbitrary truncation of the section ring. It is an interpretation
of the same test, not an additional Lean object or an established
Keller-specific vanishing statement.

The actual first-jet construction does not prove that preservation.
If $\Lambda_0=T+\sum_iTa_i$ is the matrix-coefficient lattice and
$\Lambda_1=\Lambda_0+\sum_iT D_Pa_i+\sum_iT D_Qa_i$, their
denominator ideals satisfy $I_1\subseteq I_0$. Including derivatives
allows a larger denominator; it supplies no pole-cancellation assertion.
Even the weaker implication $D_j(I_1)\subseteq I_0$ by Leibniz
requires $D_j(T)\subseteq T$, which is not established at the boundary.
[SecantReduction.lean](SecantReduction.lean) removes the adjugate
redundancy but does not remove these derivatives.

The existing proper-open diagnostic makes the distinction explicit. In
its notation,

```math
P=t^2,\quad Q=z,\quad u=2tz,\qquad
A_0=\mathbb C[t,u,t^{-1}],\quad T=\mathbb C[t,z].
```

The rational map $(t,u)\mapsto(t^2,u/(2t))$ has determinant one
on $t\ne0$. Its conjugate pair $(t,u),(-t,-u)$ has ordered
telescoping secant matrix and first target derivative

```math
M=\begin{pmatrix}0&0\\ z/t&-1/(2t)\end{pmatrix},\qquad
D_PM=\begin{pmatrix}0&0\\-z/(2t^3)&1/(4t^3)\end{pmatrix}.
```

Here $D_QM$ has sole nonzero entry $1/t$, so
$I_0=(t)$ and $I_1=(t^3)$. The reduced base boundary has equation
$s=P$, and $D_P(1/P)=-1/P^2$ is not a simple pole.
The first-jet denominator also fails the uniform trace test:
$t^{-5}\in A_0$, but
$\mathrm{Tr}_{L/K}(t^3t^{-5})=2/P\notin B$.
These matrix, denominator-ideal and trace calculations are mathematical
audits, using the rational extension of the telescoping formula, not a
specialization of the polynomial `ExplicitSecant` implementation.
[LocalizedJacobianDiagnostic.lean](LocalizedJacobianDiagnostic.lean)
verifies the target-frame inverse derivative and its failure to remain
in the simple-pole span.

This source is a proper open with nonconstant units, not the full
polynomial plane; it is not a Keller counterexample. The test excludes
an inference from only the local Jacobian, secant and conjugate-frame
identities. A successful proof must use additional global polynomial
information. In particular, the actual secant denominator has not been
identified with the reduced base-boundary ideal, and its first jets have
not been shown to kill the displayed defect.

## Finite conormal realization and Galois--secant comparison (2026-09-19)

[ConormalDerivation.lean](../../../General/Normalization/ConormalDerivation.lean)
now constructs a derivation's component
$I/I^2\to B/I$, $[f]\mapsto[D(f)]$, using Mathlib's
`Ideal.Cotangent`. Its evaluation and zero-map criteria are proved.
For $I=(s)$, vanishing is exactly $D(s)\in(s)$; for a nonzero
ideal in a characteristic-zero polynomial ring, all coordinate components
vanish exactly when $I=B$. Existing finite-generation instances over
both $B$ and $B/I$ were verified over a Noetherian base. This
does not instantiate the actual Keller boundary or prove its preservation.

The finite simple-pole quotient and the conormal map should not be
identified as modules. Multiplication by $s^2$ identifies the former
$M_1/M_0$ with the ideal generated by
$\partial_Ps,\partial_Qs$ in $B/(s)$; the conormal map instead
sends $1$ to that pair in $(B/(s))^2$. For reduced $s$,
both detect every boundary component: at each irreducible factor of
$s$, some coordinate partial is nonzero modulo that factor.
These quotient/support comparisons are mathematical audits, not new Lean
theorems. Their common vanishing criterion does not identify their images.

Galois symmetry supplies the secant relation before coordinate descent.
For $a=g(\iota(x))$, $b=h(\iota(x))$, both automorphisms fix
$K$, so $F(a)=F(b)$ and $M_F(a,b)(a-b)=0$.
For distinct tuples the secant determinant vanishes. The relevant APIs
are the existing `PolynomialCollisionPair` and
[ConjugateSecantEvaluation.lean](../../ConjugateSecantEvaluation.lean).
Coordinate descent places these rational identities inside the marked
$L$, but is not needed to obtain them. Once descent is proved,
Keller--Galois rigidity already gives invertibility. It must not be
assumed while claiming to prove the still-missing boundary comparison.

The useful direction remains failure of descent, then a finite moved
coordinate/secant witness, then a new boundary comparison. Fixing the
original field does not make the moving element inertia or furnish a
common residue center. No existing relation kills the two actual
conormal classes. The new manuscript section records this gap, and
pruning remains deferred until a comparison has identified its dependencies.

## Galois--secant boundary comparison audit (2026-09-19)

The proper-open diagnostic also tests the proposed Galois shortcut itself.
In source coordinates put
```math
A_0=\mathbb C[t,u,t^{-1}],\qquad
P=t^2,\quad Q=u/(2t),\qquad B=\mathbb C[P,Q].
```
Then $L=\mathbb C(t,Q)$ is Galois of degree two over
$K=\mathbb C(P,Q)$. Its nonidentity automorphism sends
$(t,u)$ to $(-t,-u)$, preserves $A_0$, and commutes with the
extended target derivatives. The all-conjugate algebra is $E=A_0$,
with $E^G=B[1/P]$. Nevertheless its reduced base boundary is
$(P)$, and $\partial_P P=1\notin(P)$.

Thus even regular Galois descent on this open source, the unit Jacobian,
and the collision/secant identities do not force boundary preservation.
This is **not** a full-plane polynomial Keller map and does not challenge
Keller--Galois rigidity. Any proposed comparison must use the full source
$A=\mathbb C[x_1,x_2]$ at an identifiable step.

A sharper proper-open control retains a **visible** source divisor. Put

```math
A^\circ=\mathbb C[t,t^{-1},(2-t)^{-1},z],\qquad
P=\frac{t-1}{t^2},\quad Q=\frac{zt^3}{2-t}.
```

The Jacobian in $(t,z)$ is $1$ everywhere on this source:
$\partial_tP=(2-t)/t^3$ and $\partial_zQ=t^3/(2-t)$.
Over $K=\mathbb C(P,Q)$, the marked coordinate satisfies
$PT^2-T+1=0$. Its conjugate is $t'=t/(t-1)$, with
$z'=-(t-1)^2z$, and hence the all-conjugate algebra is
$E=A^\circ[(t-1)^{-1}]$; in particular $tt'=P^{-1}\in E$.
Even the first coordinate trace has a pole:
$\operatorname{Tr}_{L/K}(t)=t+t'=P^{-1}$.
The height-one divisor $(t-1)$ is present in $A^\circ$ and maps
unramifiedly to $(P)$, with $Q|_{t=1}=z$, yet $t'$ has a pole there.
The involution moves this valuation, so its inertia is trivial.
Thus local Keller identities, a visible source divisor, and trivial
inertia on that branch do not control the foreign sheet. This remains
a proper-open source, not a counterexample on the full polynomial plane.

The first coordinate trace is therefore a useful *fixed-map diagnostic*,
but its universal regularity is not a smaller planar theorem. Suppose
one proved, for every full-plane Keller map and every height-one target
prime $\mathfrak p$, that the traces of the source coordinates belong to
$B_{\mathfrak p}$. Applying the claim to triangular source-coordinate
changes and subtracting the original traces would give
$\operatorname{Tr}_{L/K}(x^m),\operatorname{Tr}_{L/K}(y^m)
\in B_{\mathfrak p}$ for every $m\ge1$. Newton identities then put
the characteristic-polynomial coefficients of $x$ and $y$ in
$B_{\mathfrak p}$. Since the normal polynomial ring $B$ is the
[intersection of its height-one localizations](https://stacks.math.columbia.edu/tag/031T),
both coordinates are
integral over $B$. Hence $A$ is finite over $B$, and the program's
explicit affine-plane finite-étale rigidity input gives invertibility.
Thus installing a universal
first-trace regularity hypothesis would hide essentially the full
$JC(2)$ endpoint. For a fixed $F$ and a fixed divisor it remains a
strictly weaker test: the three roots of $PT^3-T+1=0$ have first
power sum $0$ but second power sum $2/P$. Thus one regular trace alone
cannot remove foreign poles.

There is nevertheless a finite **pole certificate**. Fix a height-one
target prime $\mathfrak p$ and put $d=[L:K]$. If some conjugate of a
source coordinate $a\in\{x,y\}$ has a pole at a full-normalization
valuation above $\mathfrak p$, then

```math
\operatorname{Tr}_{L/K}(a^m)\notin B_{\mathfrak p}
\quad\text{for some }1\le m\le d.
```

Indeed, if all $d$ power traces were regular, Newton identities in
characteristic zero would put every coefficient of the degree-$d$
characteristic polynomial of $a$ in $B_{\mathfrak p}$, even when $a$
does not generate $L/K$. Then $a$ and all its conjugates would be
integral over $B_{\mathfrak p}$ and hence regular in the
[normal valuation ring](https://stacks.math.columbia.edu/tag/00IC), a contradiction.
This reduces a foreign-sheet pole to
a bounded list of target-field witnesses; it does **not** show that any
listed trace is regular. Requiring all these traces for **both** source
coordinates to be regular is itself a local boundary-emptiness
criterion, not a permissible new hypothesis.

The finite secant test is sharper than merely checking that denominators
can be cleared. For the rational secant entry $m=-1/(2t)$,
```math
4m^2=1/P,\qquad D_Pm=1/(4t^3),\qquad
8mD_Pm=-1/P^2\notin P^{-1}B.
```
So even a finite invariant polynomial in secant entries representing the
boundary reciprocal does not supply its required first-derivative bound.
The normalized traces of $m,D_Pm,D_Qm$ vanish in this example;
their linear trace span does not capture $1/P$, while a product does.
These Galois/invariant-ring and rational-secant calculations are a
mathematical audit, not additional claims about what the existing
polynomial secant implementation formalizes.

Moreover, $G$ acts trivially on $(B/(s))^2$. Averaging fixes the
two conormal classes rather than annihilating them. A useful next lemma
must connect those classes to an actually vanishing expression and prove
the needed pole bound; neither a new finite denominator nor a Galois
average is enough. No such connection is assumed in the proof spine.

## Finite-generator endpoint audit (2026-09-20)

The actual boundary now has a finite test: choose any finite generating
set $f_1,\ldots,f_r$ for $\mathfrak b_F$, then prove
$\partial_P f_j,\partial_Q f_j\in\mathfrak b_F$ for every $j$.
The new conditional endpoint takes precisely those memberships through
source finiteness to $\mathrm{Obs}(F)=0$, with purity and
finite-etale rigidity explicit. It does not prove the memberships.

Preservation cannot be descended merely after extending the ideal to the
conjugate algebra. Already for $B=\mathbb C[P,Q]$,
$E=B[1/P]$, and $\mathfrak b=(P)$, both partials preserve $E$
and $\mathfrak bE=E$, but $\partial_P P=1\notin\mathfrak b$.
This proper-open diagnostic is not a polynomial Keller counterexample.
Adding faithful flatness would assume the missing surjectivity of the
open; ordinary localization flatness does not supply it.

The next substantive target is therefore a proof of these memberships
using the full polynomial source, not another finite-generation,
localization, or equivalent-vanishing wrapper.

## What the full polynomial source does supply (2026-09-20)

The existing visible-source-divisor theorem yields a useful positive
comparison. If $p\in B$ is prime, choose a source prime with
contraction $(p)$. Divisibility $p\mid a$ in $A$, for
$a\in B$, then implies $a\in(p)$ in $B$. Factorization and
cancellation extend this to arbitrary divisors. Applied to a fraction,
this proves $A\cap K=B$. This is the classical Wang intersection
property, restated with attribution in
[Moskowicz, Theorem 2.4](https://arxiv.org/pdf/1606.00426), not a new
mathematical result or an extra literature assumption in Lean.
The divisibility statement gives contraction of principal ideals
$bA\cap B=bB$, not contraction of every multi-generator ideal.
It cannot by itself descend membership in $\mathfrak b_FA$.

The application to the existing fixed algebra is pointwise:
$z\in E^G$ and $z\in\iota(A)$ imply $z\in\iota(B)$.
The first condition alone does not imply the second. Thus the result
controls fixed elements already regular on the marked source; it does
not remove poles of arbitrary fixed elements.

The earlier full-polynomial diagnostic, with variables renamed as
$F=(x,xy^2-y)$, makes the limitation explicit. Its second root is
$y'=x^{-1}-y$, so the all-conjugate algebra is
$E=\mathbb C[x,x^{-1},y]$, with fixed algebra
$B[x^{-1}]$. Each individual source sheet retains an unramified
center over $(x)$, but no center survives in their joint algebra,
since $x(y+y')=1$. Source unit reflection cannot be transferred
to that overring. This is the same non-Keller diagnostic already on
the bench, not a new counterexample: its Jacobian $2xy-1$ is
nonconstant, and its conjugate algebra has ramification away from
$x=0$. It does not refute the genuine global Keller target.
These diagnostic ring identifications are a mathematical audit, not
additional Lean declarations in this checkpoint.

## Finite derivative lattice proposal (2026-09-20)

This is a research option, not an additional established step of the
current characterization. Choose finite $B$-algebra generators
$z_1,\ldots,z_r$ of $E^G\subset K$, and start with
$M_0=A\cdot1+\sum_j Az_j\subset L$. A possible sufficient input
would be a finite $A$-module enlargement $M\subset L$ containing
$M_0$ and preserved by both polynomial Keller frames.

Such preservation would make the nonzero common denominator ideal
$J=\{a\in A:aM\subseteq A\}$ stable under those frames and hence
under the source coordinate partials. Characteristic-zero differential
simplicity would force $J=A$, giving $z_j\in A$. The established
intersection theorem would then put the generators in $B$.

The finite preserved enlargement is not constructed or proved to exist.
Preservation of a localization allows increasing pole orders, and
coefficients in $E^G$ do not supply an $A$-module derivative
closure. Repeatedly adjoining derivatives without a finite bound simply
returns to the regularity gap. No extra Lean object or hypothesis has
been added for this proposal; the current finding is the exact
source-regularity/boundary equivalence, independently of this attempt.

## Primitive residual eliminants and a selected boundary valuation (2026-11-15)

For a planar Keller map, use the **left-source** ring
$A=\mathbb C[x_1,x_2]$, the pair ring $S=A[y_1,y_2]$, and the
planar residual ideal
$J_{\mathrm{off}}=I_R:I_\Delta=I_R+(\delta_F)$. Put
$R_{\mathrm{off}}=S/J_{\mathrm{off}}$ and let $z_i$ be the class of $y_i$.
Keep the shared notation $B=\mathbb C[F_1,F_2]\subset A$,
$K=\operatorname{Frac}(B)$, and $L=\operatorname{Frac}(A)$.
The secant projector makes $R_{\mathrm{off}}$ an $A$-algebra retract of
the collision ring. For Keller $F$, its $A$-flatness is now checked in
[OffDiagonalFlat.lean](../../OffDiagonalFlat.lean); this is not a
finiteness assertion. Its left-generic fibre
$L\otimes_A R_{\mathrm{off}}$ is finite-dimensional over $L$.
The target-generic collision algebra $K\otimes_B C_F$ is checked
finite-dimensional under finite positive generic degree in
[GenericCollisionFinite.lean](../../GenericCollisionFinite.lean);
the target-generic comparison with the actual affine residual is now
proved in [OffDiagonalGeneric.lean](../../OffDiagonalGeneric.lean).
The scalar comparison with $L\otimes_A R_{\mathrm{off}}$ as an
$L$-algebra is not yet packaged in this file's eliminant route. That
comparison is **not needed merely to obtain a
nonzero eliminant**: algebraicity of each original source coordinate
over $K$ gives a cleared relation in $B[Z]$, and the left and right
$B$-actions agree in $C_F=A\otimes_B A$ and its residual quotient.

For each $i$, the elimination kernel
$I_i=\ker(A[Z]\longrightarrow R_{\mathrm{off}},\ Z\mapsto z_i)$
has a primitive generator $G_i=\sum_{j=0}^{d_i}a_{ij}Z^j$, unique up to
$\mathbb C^\times$. Mathematically, use the nonzero $B$-relation above,
then take the monic generator of $I_i\otimes_A L\subset L[Z]$,
clear denominators, and take its primitive part. Flatness injects
$R_{\mathrm{off}}$ into its left-generic fibre, so the primitive
polynomial is an actual relation modulo $J_{\mathrm{off}}$; Gauss
divisibility gives
$I_i=(G_i)$. The abstract Gauss-descent step is checked in
[PrimitiveEliminant.lean](../../../General/Normalization/PrimitiveEliminant.lean),
but constructing this $G_i$ from the actual evaluation kernel and
descending its vanishing are not yet packaged as a Lean theorem.
The minimal polynomial on one selected field factor divides
$G_i$ in $L[Z]$, but generally is **not** itself a relation in the whole
$J_{\mathrm{off}}$.

Write $\ell_i=\operatorname{lc}(G_i)$. The exact algebraic finite-locus
criterion is

```math
(R_{\mathrm{off}})_{\mathfrak p}\text{ is finite over }A_{\mathfrak p}
\quad\Longleftrightarrow\quad
\ell_1\ell_2\notin\mathfrak p.
```

When the leading coefficients are units, each $z_i$ is integral and
the two generators make the localized algebra finite. Conversely,
finiteness gives a monic relation for each $z_i$; principality of the
localized kernel makes it a multiple of $G_i$, forcing $\ell_i$ to be
a unit. The abstract two-generator implication is checked in
[PrincipalEliminantFinite.lean](../../../General/Normalization/PrincipalEliminantFinite.lean);
the actual primitive-generator and localized-kernel instances remain
to be connected. This is not a proof
that the Keller condition makes $\ell_1\ell_2$ a unit. In particular,
$V(\ell_1\ell_2)$ is the nonfinite locus of this residual projection,
not automatically an actual ramification locus.

Now select a generic field factor, a height-one prime $\mathfrak q$
of its finite normalization over $A$, and
$\mathfrak p=\mathfrak q\cap A=(\pi)$. Normalize $v_{\mathfrak q}$
and put $e=v_{\mathfrak q}(\pi)$. If $z_i$ has pole order
$m=-v_{\mathfrak q}(z_i)>0$, the $j$th term of $G_i(z_i)=0$ has value
$e\,v_{\mathfrak p}(a_{ij})-jm$. Its minimum is attained at least twice;
an active pair $j<k$ satisfies

```math
\frac{m}{e}=
\frac{v_{\mathfrak p}(a_{ik})-v_{\mathfrak p}(a_{ij})}{k-j}.
```

Comparing the leading term with the lower terms also gives the simpler
bound $m\le e\,v_{\mathfrak p}(\ell_i)$, hence
$\ell_i\in\mathfrak p$. The leading term need not be on the active
Newton face; a vanishing $\ell_i$ detects a possible pole over
$\mathfrak p$, not a pole on every selected branch. For example,
$xZ^2+Z+1$ has one regular and one polar branch over $(x)$.
The checked generic
[polynomial pole criterion](../../../General/Normalization/PolynomialPoleCriterion.lean)
formalizes the bound $v^\times(\ell_i z_i)\le1$ in Mathlib's
multiplicative valuation convention. The precise additive Newton slope
and the primitive-generator construction remain mathematical
calculations. The next Keller-specific task is to exclude
$V(\ell_1\ell_2)$ or show that the selected polar branch cannot occur,
using more than flatness and the secant identity alone.

## Alternative routes and presentations

The descendant
[`galois-obstruction-theory`](../../../../../galois-obstruction-theory/PROOF-SPINE.md)
has two relevant comparisons. Its idempotent square transports a generic
diagonal projector to the equal-sheet indicator. Its extension quotient
$C[e_\Delta]/C$ identifies with diagonal contact, under the stated
torsion-free model and compatible generic product hypotheses. These are
useful comparisons, not vanishing inputs: a nonempty residual is allowed
in both. For the actual planar Keller collision ring, $e_\Delta=1-p_F$
already belongs to $C_F$, so that extension quotient is zero. A
normalization model at an omitted center is a different ring and can
still have diagonal contact. The local
[finite separable comparison](FiniteSeparableComparison.lean) retains the
actual projector and proves its generic image is $(0,1)$; no copied
descendant hierarchy is needed. A localized characteristic-class
construction remains a possible outlook, requiring its own complex,
support, and comparison to the actual boundary.

A concrete control is the open source $\operatorname{Spec}\mathbb C[t,t^{-1},u]$
with $P=t^2$ and $Q=u/(2t)$. Its Jacobian in $(t,u)$ is one, but its
function-field degree is two: $t^2=P$ and $u=2Qt$, while the nontrivial
involution $(t,u)\mapsto(-t,-u)$ fixes $P,Q$. The evaluated derivative
of $T^2-P$ is $2t$, which that involution negates. Thus finite
separability, the Jacobian equation on an open source, and the projector
comparison do not supply derivative invariance. The finite normalization
is $\operatorname{Spec}\mathbb C[t,Q]\to\operatorname{Spec}\mathbb C[P,Q]$;
its ramification divisor $t=0$ has been omitted from the original source.
This is a direct algebraic control, not a Lean theorem or a polynomial-plane
Keller counterexample: its source has the nonconstant unit $t$.

At its omitted normalization center, take
$V=\mathbb C(Q)[t]_{(t)}$ and $H_0=T^2-P$. For the target derivative
$\delta_P$, the coefficient term is $\nu=-1$, while $j=2t$ and
$\delta_Pt=1/(2t)$. Thus $\nu\in V$ but $\nu\notin jV$.
The exact test in [CoordinateRelationDifferential.lean](CoordinateRelationDifferential.lean)
detects this failure. On the visible open, both conjugate presentations
are regular and the differentiated identities hold, while their
derivative values remain $2t$ and $-2t$.

In this control the two-term perfect complex
$[V\xrightarrow{2t}V]$ is exact off the omitted divisor and has cokernel
$V/(t)$. It gives a concrete boundary-supported class to examine.
The same control has the other coordinate relation
$H_1=U^2-4PQ^2$, with derivative $2u$, which vanishes at $u=0$ inside
the visible unramified open. Such apparent collisions mean that
identifying a coordinate-derivative class with the intrinsic different
needs the appropriate order and conductor comparison. No
characteristic-class vanishing is asserted.

| Object / source | Role | Promotion criterion |
| --- | --- | --- |
| [Degree-one source audit](../SOURCE-LEDGER.md#degree-one-arguments-source-audit-2026-11-25) and [DerivativeDegreeOne.lean](../../../General/GenericFiber/DerivativeDegreeOne.lean) | The field lemma turns descent of an evaluated minimal-polynomial derivative of a primitive element into degree one in characteristic zero. The audit compares the other classical sufficient inputs with the objects already constructed. | Prove derivative descent, or construct the boundary geometry needed for the dicritical route. A localized unit is not automatically a base-field element. |
| [Actual coordinate relations](CoordinateRelations.lean) and [affine secant comparison](CoordinateRelationSecant.lean) | Construct both primitive coordinate kernels and their generic derivative scales; identify the product of the actual divided differences with $\operatorname{left}(j_0j_1)(1-p_F)$. Descent of both $j_i$ yields vanishing without a primitive-coordinate premise. | Prove both derivative values lie in $B$. Cancelling $1-p_F$ already requires $p_F=0$; the product identity does not establish individual descent. |
| $\Omega_{T/B}$ and `PlanarRamificationRigidity` in [Rigidity/Statements.lean](../../Rigidity/Statements.lean) | Finite length is a sufficient divisorial criterion; the support bridge is an explicit input. | Prove the finite-length or height-one-vanishing assertion from the Keller condition, and supply the formal bridge. Finite generation is not enough. |
| `PlanarBoundaryCoherence` in the same file | Alternative global-boundary route using local cohomology. | Establish its Keller-specific premise and the explicit boundary-coherence bridge; do not infer either from normalization finiteness. |
| `MonogenicOrder`, `MonogenicTraceDual`, `TateReconstruction`, [MonogenicLanding.lean](../MonogenicLanding.lean), [ConductorComparison.lean](ConductorComparison.lean), [ConductorLocalization.lean](ConductorLocalization.lean), and [GeneratorDerivative.lean](GeneratorDerivative.lean) | Give the monogenic/conductor trace presentation, cancel a supplied local-unit conductor, and isolate the exact coefficientwise divisibility needed for generator derivatives. The bounded-overring lemma still supports the concrete trace-bound route. | Prove that the actual Keller frame satisfies this divisibility for a locally adapted generator. The local generator constructor is separate formalization work; do not treat its existence as the missing Keller theorem. Retain shared lemmas without promoting an unused presentation into the spine. |
| `FixedMovingBoundaryPrincipalParts`, `FinitePrincipalPartsControl`, `UnboundedPrincipalParts` | An alternative principal-parts formulation. The actual-section pole witness no longer requires a local-cohomology comparison. | Supply a new bound or contradiction not already assumed by the endpoint; otherwise keep separate from the primary argument. |
| [Keller--Galois rigidity](../../../General/Automorphism/GaloisRigidity.lean) and [GaloisDescent.lean](GaloisDescent.lean) | Settle the quadratic special case; the coordinate-descent target is equivalent to normality of $L/K$, with a conditional vanishing endpoint. | Prove descent for arbitrary planar Keller maps, not merely normality of the already-constructed closure. |

## Negative controls to retain

- [FiniteDenominatorCounterexample.lean](../FiniteDenominatorCounterexample.lean)
  proves that a nonzero finite coefficient denominator can coexist with a zero
  whole-overring transporter. Use it to reject finite-clearing arguments that
  claim uniform landing without an additional input.
- [LogarithmicInertia.lean](../LogarithmicInertia.lean) and
  [CompletedTameRamification.lean](../CompletedTameRamification.lean) retain
  inertia-invariant poles at multiples of the ramification index. An eigenvalue
  identity does not remove these poles. The completed local data still supplies
  its derivation; it is not automatically identified with the actual Keller
  frames.

These are tests of proposed implications, not counterexamples to planar
vanishing. They belong on the bench even if the final proof never imports them.

## Maintenance rule

For each new object or proposed lemma, record:

1. The exact missing implication it is meant to establish.
2. Its hypotheses, especially any equivalent form of the desired vanishing.
3. Its downstream consumer in the spine, or the negative test it provides.
4. Whether it is a definition, proved conditional lemma, open candidate, or
   verified specialization; record the relevant build when promoting it.

Promote an object when it removes a premise or gives a necessary comparison.
Keep alternative presentations and useful falsification tests on the bench.
Archive only after checking actual imports and theorem uses; do not delete
shared infrastructure merely because one research route stops using it.
