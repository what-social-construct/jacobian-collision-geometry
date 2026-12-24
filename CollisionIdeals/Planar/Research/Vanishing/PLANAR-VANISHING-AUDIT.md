# Planar vanishing and the characteristic-polynomial test

For a complex planar Keller map, conditions **1–5** below are equivalent. The calculations at `f2636ad` already proved the equivalence of 1–4 and the implication from 5. The new coefficient criterion proves the converse for 5. Condition **6 implies all five**. The implication back to 6 uses one external theorem in the Lean argument, `AffinePlaneFiniteEtaleRigidity`. The open mathematical assertion is that the characteristic-polynomial coefficients are regular for **every** such map.

Write $A=\mathbb C[x_0,x_1]$, $B=\mathbb C[F_0,F_1]$, $K=\operatorname{Frac}B\subset L=\operatorname{Frac}A$ and $d=[L:K]$. The Keller condition gives a finite separable extension. Fix a marked normal closure $L\hookrightarrow N$ and let $G=\operatorname{Gal}(N/K)$. Identify $A,L,K$ with their marked images where needed. Set
$$
E=B[\sigma(x_i):\sigma\in G,\ i=0,1],\quad I=E^G,\quad C=A\otimes_B A,\quad J=\ker(C\xrightarrow{\mu}A).
$$
The explicit planar secant projector $p_F$ gives $J=Cp_F$ and $C\simeq A\times O$ as **left** $A$-algebras. Here $O=C/\operatorname{Ann}_C J\simeq Cp_F$ has identity $p_F$. It is the affine first-colon algebra, called $Q$ in Galois §5.3. Write $\chi_i$ for the characteristic polynomial over the left field $L$ of multiplication by $1\otimes x_i$ in $L\otimes_K L$.

## Pole exclusion by restriction to a coordinate axis

Let a sheet evaluation send the two outputs and the complex constants into a discrete valuation ring. Write $w_i=-\operatorname{ord}(x_i)$ for the signed pole weight of its $i$-th source coordinate and $m,n$ for the maximal weights of monomials in $F_0,F_1$. If $W=\max(w_0,w_1)>0$, then

$$
m\ge 2W,\qquad n\ge 2W,\qquad \max(m,n)\ge 3W.
$$

To see this, restrict to the coordinate axis with weight $W$. A surviving pure power of degree $k$ has weight $kW$. If an output has weight less than $2W$, its restriction has degree at most one. A nonconstant linear restriction makes the map injective on the axis. For a constant restriction, the Jacobian identity on the axis makes the derivative of the other restriction a unit in $\mathbb C[t]$, so that restriction is nonconstant linear. The same argument works after an invertible linear change of target. If both weights are less than $3W$, both restrictions have degree at most two, and a nonzero linear combination eliminates the quadratic coefficient. In each case Gwoździewicz’s theorem gives a polynomial inverse. Evaluating it at the two regular outputs puts both source coordinates in the valuation ring, contradicting $W>0$. This applies to valuations over an arbitrary height-one source prime as well as to ramified divisors of the normal closure. [Gwoździewicz, Theorem 1.1](https://arxiv.org/pdf/alg-geom/9305008#page=1) · [Lean bounds](AxisPoleExclusion.lean)

For the ramification argument, both original output degrees are therefore positive and $m+n\ge 5W>w_0+w_1$. Every ramified divisor supplies a moved sheet satisfying `StrictPositiveBoundaryCancellationAt` in the original coordinates. The remaining input on this route is to exclude that strict state. Its exclusion implies JC(2) using the coordinate-axis case of Gwoździewicz’s theorem, branch purity and finite étale rigidity. Conversely JC(2) excludes the state by affine source finiteness. Lean takes the three literature results as explicit hypotheses in the forward direction. The separate characteristic-polynomial criterion below uses finite étale rigidity for passage to vanishing and has no branch-purity premise. [Strict state](StrictCancellationTarget.lean) · [Implications](AxisPoleExclusion.lean)

```mermaid
flowchart TD
  S["No strict state on any ramified sheet of any planar Keller map (open)"]
  S -->|"Coordinate-axis injectivity theorem"| R["Canonical covers unramified in codimension one"]
  R -->|"BranchPurityA2"| T["Canonical covers are finite étale"]
  T -->|"AffinePlaneFiniteEtaleRigidity"| J["Planar vanishing and JC(2)"]
  J -->|"Automorphisms have finite source"| S
```

The bounds still allow both leading forms to vanish on a polynomial automorphism. Set $H=x+y^2$, $J=y+H^2$, and $F=(H+J^2,J)$, a composition of three shears. At weights $(2,1)$ its output degrees are $(8,4)$ and its leading forms are $H^4,H^2$. They vanish at $(-1,1)$. Taking $y=t^{-1}$ and $x=u-t^{-2}$ gives $H=u$ and $J=t^{-1}+u^2$, so the second output still has a pole in the $t$-adic valuation on $\mathbb C(u,t)$. The strict problem also requires both **full outputs** to be regular at the same valuation. [First two shears and the substitution in Lean](LeadingFaceDiagnostic.lean)

## Dependencies

| No. | Pointwise condition for $F$ |
|---|---|
| 1 | $E\cap K=B$ inside $N$. |
| 2 | The canonical algebra map $B\to I$ is surjective. |
| 3 | Both $1\otimes x_i$ are integral over the left $A$ in the affine ring $C$. |
| 4 | $O$ is a finite module over the left $A$. |
| 5 | For both $i$ and every $0\le j<d$, $[T^j]\chi_i$ belongs to the marked $A\subset L$. |
| 6 | The affine collision obstruction $J=I_\Delta/I_R$ vanishes. |

```mermaid
flowchart TD
  C1["1 · E ∩ K = B"] <--> C2["2 · B surjects onto the fixed ring"]
  C1 <--> C3["3 · Both right coordinates integral over left A"]
  C3 <--> C4["4 · Affine off-diagonal algebra finite over left A"]
  C2 <--> F["A module-finite over B"]
  F <--> C5["5 · All nonleading coefficients regular on the source"]
  F <--> Empty["The positive-power coefficient-denominator curve is empty"]
  Empty --> NoI["All divisorial inertia groups in the normal closure are trivial"]
  NoI -->|"Plane minus finitely many points, Riemann existence (written)"| D
  Empty --> Lower["Coefficients with 1 ≤ j ≤ d − 2 are regular"]
  Lower -->|"Two polar sheets and the valuation formula"| NoI
  C5 <--> V["All these coefficients belong to every height-one source local ring"]
  C2 <--> U["Invariant target open is the whole target"]
  C6["6 · Affine collision obstruction zero"] --> C2
  U --> Et["Normalization in N is finite étale over the target"]
  Et -->|"AffinePlaneFiniteEtaleRigidity"| T["K → N is an isomorphism"]
  T --> C6
  C6 <--> D["Generic degree one"]
  D <--> A["F is a polynomial automorphism"]
```

**Why 1–4 agree.** Fixed-field descent identifies $I$ with $E\cap K$. The Lean expression `polynomialConjugateInvariantBaseAlgebra D = ⊥` means equality with the *image of $B$* in $K$. If $I=B$, then $E$ is finite over $B$ since it is finite over $I$. The marked $A$ is a $B$-submodule of $E$ and $B$ is Noetherian, so $A$ is finite over $B$. Conversely, if $A/B$ is finite, every conjugate source coordinate is integral over $B$. The normality of $B$ in $K$ puts every invariant back in $B$. Base change from $A/B$ finite gives $C/A$ finite. The right coordinates generate $C$ over $A$, so integrality of those two elements is equivalent to this finiteness, and the splitting removes the diagonal summand. To return directly from 3 to 1, evaluate the two affine monic relations on each pair of sheets $(1,g)$. Now every element of $E$ is integral over the marked $A$. For $z\in E\cap K\subset L$, normality gives $z\in A$, and the Keller source-intersection theorem gives $z\in A\cap K=B$. [Intersection and integral coordinates](CollisionIntegrality.lean) · [Secant splitting](FiniteCollisionProjection.lean) · [Source intersection](../../../General/Keller/SourceIntersection.lean)

**Where rigidity enters.** If $J=0$, evaluating each diagonal generator on $(1,g)$ makes the conjugate coordinate agree with the marked one. Every invariant is then regular on the marked source, which gives 2 by $A\cap K=B$. In the other direction, $E/I$ is already a finite étale cover, and it is the pullback of the normalization in $N$ over the open $\operatorname{Spec}I\hookrightarrow\operatorname{Spec}B$. Under 2 that open is the whole target. Étaleness of the normalization now follows by the pullback comparison, without purity. Finite étale rigidity is applied **once**, to this finite, integral normalization over $\mathbb A^2_\mathbb C$. It makes $K\to N$ an isomorphism. Consequently $K\to L$ is an isomorphism and $J=0$. This interface is a classical theorem supplied as a parameter in Lean. Analytically, $\mathbb C^2$ is contractible. [Direct proof](InvariantCoverVanishing.lean) · [Interface](../../External/Interfaces.lean) · [Milne, Riemann existence theorem 3.4](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=28)

The older ramification proof passes from no codimension-one ramification to global étaleness using `BranchPurityA2`. Its exported theorems still display that premise. The direct proof starts with an actual étale cover and needs no branch-purity hypothesis at any step. Separately, $J=0\iff d=1\iff F$ is a polynomial automorphism is a pointwise theorem using the generic residual and source intersection. Its universal version `PlanarVanishing ↔ PlanarJacobianConjecture` needs neither geometric interface. Quantifying the *equivalences* does not establish any of the six assertions for all maps. [Older branch](BoundaryCriterion.lean) · [Generic degree and automorphy](FiniteSeparableComparison.lean)

## What the coefficients see

**A finite list in the target field.** For $x=x_i$ let $m_x$ be multiplication on the $K$-vector space $L$. Base change gives
$$
\chi_i(T)=\operatorname{charpoly}_K(m_x)(T)\ \text{mapped to }L[T].
$$
It is monic of degree $d$. Thus all $2d$ nonleading coefficients come from $K$. If they are regular in $A$, then $A\cap K=B$ puts them in $B$. Cayley–Hamilton gives a monic relation for each generator of $A/B$, proving source finiteness. Conversely, if $A$ is finite over $B$, each $x_i$ is integral. Over $N$,
$$
\chi_i(T)=\prod_{\tau:L\hookrightarrow_K N}(T-\tau x_i).
$$
There are $d$ **embeddings**, even if there are fewer distinct values of $\tau x_i$. Each root is integral over $B$, so every coefficient is integral over $B$. It belongs to $K$ and $B$ is normal, hence it belongs to $B\subset A$. This converse uses no rigidity, freeness of the affine source module, or primitive-coordinate assumption. [Historical sufficient direction and base change](CollisionCoordinateCharpoly.lean) · [Characteristic-polynomial multiplicities](https://stacks.math.columbia.edu/tag/0BIG)

**A divisor test.** Since $A$ is a polynomial UFD, $c\in L$ lies in $A$ exactly when it belongs to $A_{\mathfrak q}$ for every height-one source prime $\mathfrak q$. A nonunit reduced denominator gives a specific failing $\mathfrak q$. Fix such a source valuation and an extension $w$ to $N$. For each coordinate, all coefficients lie in $A_{\mathfrak q}$ exactly when $w(\tau x_i)\ge0$ for every sheet $\tau$. Monic equations put the roots in the integrally closed valuation ring in one direction. The elementary symmetric functions give the reverse implication. If exactly $r>0$ of the $d$ roots have negative value, the coefficient of $T^{d-r}$ has valuation equal to the sum of those $r$ values. In that elementary symmetric function the product of the negative-value roots is the unique term of minimum valuation, counting embeddings with multiplicity. Thus some coefficient detects every pole even if the trace cancels. The marked root $x_i$ is regular on this source. The remaining roots come from the generic off-diagonal factor. Equivalently, dividing $\chi_i$ by the monic $T-x_i$ over $A_{\mathfrak q}$ preserves the coefficient-regularity test. The root-by-root and extremal-coefficient arguments here are deductions on paper. [Height-one pole lemma](../../../General/Normalization/TargetPoleWitness.lean) · [Stacks, normal domains in codimension one](https://stacks.math.columbia.edu/tag/0AVB)

At a target prime $(h)$, include the leading coefficient $c_{id}=1$ and put $M_i=\min_j\operatorname{ord}_h(c_{ij})$. Paper II, Proposition 7.5, recovers the count as $r_i=d-\max\{j:\operatorname{ord}_h(c_{ij})=M_i\}$. A visible source divisor gives a marked regular sheet, hence $r_i<d$. Thus every actual boundary factor occurs in at least one positive-power, nonleading coefficient. The global source-finiteness test on these coefficients is checked in [CollisionCoefficientCriterion.lean](CollisionCoefficientCriterion.lean). The [characteristic-three calculations](POSITIVE-CHARACTERISTIC-SHEETS.md) test the count on two examples where the lowest coefficient order is attained at several indices.

For a chosen coefficient $c_{ij}=a/v$ and an irreducible $h\mid v$ with $h\nmid a$, [CollisionCoefficientCurve.lean](CollisionCoefficientCurve.lean) constructs the target point $(h)$ and a pole of that coefficient in $B_{(h)}$. Existence of such a witness with $1\le j<d$ is equivalent to failure of source finiteness. [CoefficientCurveBoundary.lean](CoefficientCurveBoundary.lean) puts its entire curve $V(h)$ in the complement of the invariant open and identifies $(h)$ as a minimal prime over the reduced boundary ideal. Paper II, Theorem 7.6, identifies the union scheme-theoretically using the radical of the product of the denominator ideals.

For a complex planar Keller map, a witness gives $d>1$ directly from $1\le j<d$. The converse takes `AffinePlaneFiniteEtaleRigidity` as its only geometric premise. Any prime divisor of the degree of the marked normal closure forces a witness, since $d=1$ would give $N=L=K$. The dimension-independent argument following Theorem 7.6 is a written proof. Applied in dimension three to Paper I's cubic Keller example, it gives a nonempty target surface with $[L:K]=3$ and $[N:K]=6$. [Planar degree declarations](CollisionCoefficientDegree.lean)

The Lean proof uses the coefficient-curve boundary criterion from `09fcbc1319cb62817d32ad8fd5d4624988850b53`, the obstruction/degree equivalence from `aa81d78854886481af73d5a4fafe602b6d3da159`, and the marked normal-closure triviality lemma from `b11f8a7691550887360163cecfffec6e59b5afd0`.

**Projectors and actual fibers.** Table 1 of [Galois Obstruction Theory, revision 3f2cc89](https://github.com/what-social-construct/galois-obstruction-theory/blob/3f2cc89352b78e6843ae6d16a0036519621944ff/galois-obstruction-theory.pdf) keeps equal pairs under $e_\Delta$. In Paper II the complementary projector $p_F$ has generic coordinates $(0,1)$. The comparison square in [FiniteSeparableComparison.lean](FiniteSeparableComparison.lean) identifies its action on both summands. For $H=\operatorname{Gal}(N/L)$, the double coset $HgH$ selects the affine image $A[g(A)]$ with fraction field $N^{H\cap gHg^{-1}}$. The identity coset gives the diagonal. At a complex target point $t$ with $m_t$ preimages there are $m_t(m_t-1)$ ordered off-diagonal pairs. The denominator vanishes at $t$ exactly when $m_t<d$. The global equality $V(b)=\varnothing$ is equivalent to $d=1$.

**Divisorial inertia.** [Trivial inertia on $\operatorname{Spec}E$](../ConjugateFixedLocus.lean) applies over $D(b)$. The [normalization in $N$](ConjugateNormalizationOpen.lean) also has points over $V(b)$. At a valuation containing the complex constants, nontrivial inertia gives two distinct sheets with the same coordinate outside the valuation ring. Thus at most one polar sheet per coordinate suffices for trivial inertia at that valuation. [Lean declarations](InertiaPolarPair.lean)

Paper II, Theorem 7.7, combines this local result with the written valuation count and a topological argument. If every height-one inertia group is trivial, the normalized cover is étale off finitely many target points. The complement in $\mathbb C^2$ is simply connected. Riemann existence forces $N=K$. Thus $d>1$ forces a pole at some index $1\le j\le d-2$, since an inertia-moved pair gives $2\le r_i\le d-1$. The full component formula in Theorem 7.6 still uses $j=d-1$. Proving trivial inertia for all planar Keller maps remains equivalent to JC(2).

**Which target boundary.** Here is a pointwise geometric consequence on paper. Regard the coefficients $c_{ij}$ as elements of $K$. Write them in lowest terms in the UFD $B$ and let $b$ be the squarefree product of all irreducible denominator factors, with empty product $1$. Then
$$
 \operatorname{Spec}I = D(b)\ \subseteq\operatorname{Spec}B,\qquad
 I=B[1/b]=B[c_{ij}],\qquad \mathfrak b_F=\sqrt{(b)}.
$$
Indeed, the sheet product puts each $c_{ij}$ in $E\cap K=I$. If $\mathfrak p$ lies in the image of the proved open immersion $\operatorname{Spec}I\to\operatorname{Spec}B$, its local ring is $B_{\mathfrak p}$, so each coefficient is regular there. A reduced denominator therefore avoids $\mathfrak p$. Conversely, over $B[1/b]$ all the $\chi_i$ are monic with regular coefficients. All conjugate coordinates are integral there, so $I\subset B[1/b]$ by normality in $K$. This inclusion gives a section over $D(b)$ into $\operatorname{Spec}I$. The image is exactly $D(b)$, hence $I=B[1/b]$ as subrings of $K$. For $T=B[c_{ij}]$, all conjugate coordinates are also integral over $T$. Thus $1/b\in I$ is integral over $T$ and $b\in T$. Multiplying its monic relation by $b^{m-1}$ shows $1/b\in T$, proving $T=I$. This identifies the equation for the reduced boundary up to units. The remaining assertion is precisely **$b$ is a unit for every planar Keller map**. [Invariant target open](../../../General/Keller/ConjugateInvariantOpen.lean) · [Reduced boundary ideal](../../../General/Keller/ConjugateInvariantBoundary.lean)

Equivalently $D(b)$ is the largest target open over which the source is finite. On a principal neighborhood where the coefficients extend, the two monic relations make the source algebra finite. Conversely, on a principal neighborhood with finite source, all conjugate coordinates are integral over the localized normal base. Their symmetric coefficients lie there. On the left source, the finite locus of the residual projection is the inverse image of $D(b)$. For $\mathfrak q$ over $\mathfrak p$, the map $B_{\mathfrak p}\to A_{\mathfrak q}$ is faithfully flat (flat and local). Finiteness of $A_{\mathfrak q}\otimes_B A$ as a left module is therefore equivalent by descent to finiteness of $B_{\mathfrak p}\otimes_B A$ over $B_{\mathfrak p}$. The diagonal summand is already finite. These local arguments concern *all sheets over the target*. The existing Lean pole theorem starts with a nonzero class in the **module quotient** $I/B$. It gives a height-one target prime outside the open and a visible, unramified height-one prime of $A$ above it where a representative has a pole. That quotient is different from $J$. Its pole theorem alone does not identify the representative with a characteristic coefficient. The coefficient argument above supplies a pole from the finite list when the boundary is nonempty. [Target DVR witness](../../../General/Keller/ConjugateInvariantPole.lean) · [Visible source pole](VisibleSourcePole.lean)

Jelonek identifies this nonproperness locus for a dominant complex polynomial map by the leading coefficients of primitive irreducible coordinate equations. Here the field characteristic polynomial is a power of the corresponding monic minimal polynomial. On the Keller locus each point in a fiber has multiplicity one. At a complex target point, membership in $D(b)$ therefore means that all $d$ distinct sheets occur in the affine fiber. The identification with the particular algebra $I$ uses its open immersion above. [Jelonek, Propositions 6–7](https://doi.org/10.4064/ap-58-3-259-266)

**What the components add.** A marked primitive element labels every affine residual prime by a distinct monic irreducible factor of the marked residual polynomial. Each component dominates the target and the left source. The full ideal equality in Paper II, Theorem 4.4, is now a single Lean declaration, `planarCollisionIdeal_eq_diagonal_inf_iInf_factorPrimes`. It takes a planar Keller map and a marked power basis. Its transitive axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. [Full collision ideal](../../AffineResidualDecomposition.lean) · [Affine components](../../OffDiagonalComponents.lean)

The affine residual itself is étale over the regular left plane. Its local rings are regular local domains, so its finitely many minimal primes are pairwise comaximal. Reducedness and the Chinese remainder theorem give the product of their component rings. This is the geometric deduction following Theorem 4.4 in Paper II. Thus condition 4 holds exactly when every component ring is finite over the left $A$. In degree one there are no residual components and the residual is the zero ring. The Lean [component finiteness criterion](ResidualComponentFiniteness.lean) proves the equivalence directly by embedding the reduced residual algebra into the finite product of its component rings. The left source is Noetherian, so a submodule of that finite product is finite. With finite étale rigidity this gives a pointwise equivalence between vanishing and finiteness of every factor-labelled affine component. The full affine product isomorphism follows on paper from comaximality. [Étale collision projection](../../../General/Keller/CollisionEtale.lean) · [Reducedness](../../OffDiagonalGeneric.lean) · [Stacks, regularity under smooth maps](https://stacks.math.columbia.edu/tag/07NF)

The [positive-characteristic examples](POSITIVE-CHARACTERISTIC-SHEETS.md) show how a pole of a characteristic coefficient arises from polar sheets within a single generic off-diagonal factor. For example, the characteristic-three map of generic degree seven has a single residual field of degree six and three polar sheets for the right $x$-coordinate. Its norm $a/b^3$ has a source pole.

**Known cases and controls.** Total coordinate degree $\le2$ implies 2 and source finiteness by the finite-stage argument. The corresponding vanishing proof uses finite étale rigidity. This bound is on $\deg F_i$, whereas $d$ counts the sheets. Source finiteness also excludes strict positive boundary cancellation in the normalization diagram. The latter statement assumes source finiteness and cannot supply it in this chain. [Bounded degree](TotalDegreeTwoStage.lean) · [Bounded vanishing](TotalDegreeTwoVanishing.lean) · [Boundary cancellation](FiniteCancellation.lean)

At `d5e6fbe` the three-dimensional cubic example has normalized trace of $x^2$ equal to $-1/(6s)$ along its diagnostic line. The source germ at the origin admits no extension of the indicated averaging operation. On the split generic line, the three $x$ values are $0,\ \pm1/(2m)$ with $m^2=-s$. Multiplying the three factors gives $T^3+T/(4s)$, a written check exhibiting a pole in the linear coefficient even though $\operatorname{Tr}(x)=0$. This diagnoses why one trace is insufficient. Its ambient dimension and the averaging operator both differ from the planar vanishing assertion. [Split trace and fiber values](../../../ComplexThree/Examples/CubicKellerTrace.lean) · [Germ and nonextension theorems](../../../ComplexThree/Examples/CubicTraceBoundary.lean)

## Review of Galois §5.3

During this audit the companion advanced to `70f1621df8f5f4e40dd891aaa5901a232b53ca24`. Its new `planar-finiteness.tex` already states the five algebraic criteria and the rigidity implication, with proofs. In particular the product over embeddings puts every coefficient directly in $E^G$, giving 1 → 5. This agrees with the formal converse above. The following recommendations refer to that updated version.

1. **Simplify the generic-source hypothesis.** For domains $B\subset A$, $K=\operatorname{Frac}B$, $L=\operatorname{Frac}A$ with $L/K$ finite, $K\otimes_B A=(B\setminus0)^{-1}A$ embeds as a finite-dimensional domain over $K$ in $L$. It is a field containing $A$, so it equals $L$. The proof of the polynomial automorphism criterion already uses this argument. The following residual-square paragraph can cite it instead of assuming the comparison separately. For an independently specified generic model one still needs a comparison. [Generic-source map](../../../General/GenericFiber/FunctionField.lean)
2. **State the general algebra at the residual square.** If the diagonal kernel $J=Cp$ is generated by an idempotent and $C/J=A$, then $Q=C/\operatorname{Ann}J\simeq Cp$ and $C\simeq A\times Q$ over the left $A$. Consequently $Q$ is finite over $A$ iff $C$ is. If $C=A\otimes_B A$ and $A=B[a_1,\ldots,a_n]$, this is equivalent to integrality of every $1\otimes a_i$ over the left $A$. These statements require the displayed algebra hypotheses alone. Assume in addition that $A$ is a finite-type domain over a normal domain $B$, the fraction-field extension is finite separable, and $E$ is generated by the conjugates of those generators. Orbit polynomials give $E^G=B$ iff $A$ is finite over $B$. If $A$ is normal and $A\cap K=B$, evaluating affine monic relations at all conjugates also gives the reverse implication from $C$ finite over the left $A$ to $E^G=B$. This dimension-independent argument states its extra affine hypotheses explicitly. Collision Ideals supplies them in the polynomial setting. [Finite type plus integral](https://stacks.math.columbia.edu/tag/02JJ)
3. **Sharpen the final sentence of the planar insert.** Cite the height-one coefficient test. Identify $D(b)$ as the maximal finite locus and the invariant open by the written argument above. The open assertion is that $b$ is a unit for all planar Keller maps. The insert already gives the rigidity implication. The formal proof applies rigidity to the normalization after identifying it with the displayed finite étale cover, and the earlier branch-purity argument is unnecessary here. Keep the general polynomial automorphism criterion under its existing hypotheses. For example, in characteristic two, $F(x,y)=(x^2+x,y)$ has determinant one and induces a finite étale degree-two Galois cover. Here $E=A$, $I=B$ and $C\simeq A[t]/(t^2+t)\simeq A\times A$ with $t=x_{\rm right}-x_{\rm left}$. Conditions 1–5 hold, but the diagonal kernel $0\times A$ is nonzero. This written example rules out an unrestricted converse to the general boundary implication.
4. **Ownership.** Galois can maintain the marked finite-separable decomposition, its functoriality and the general rigidity framework. Cite Collision Ideals for the polynomial source-intersection theorem, the explicit planar secant splitting, the invariant open, the coefficient and divisor tests, and their planar consequence. The citation pinned to `d5e6fbe` supports the secant projector and the cover. Add a separate reference to the Collision Ideals research revision for the checked equivalences and the height-one criterion. The cubic trace control can remain a cross-reference to §4.

## Lean declarations and hypotheses

The [audit entry point](DependencyAudit.lean) prints fully qualified names, declaration types and the transitive axiom closure. The [saved Lean output](DEPENDENCY-AUDIT.txt) records these declarations, including the degree and coefficient-curve criteria, alongside the companion results. The names below are relative to `CollisionIdeals`. Here $D$ denotes `PolynomialNormalClosureData F N`, which supplies a marked embedding, a normal closure and finite-dimensionality of $L/K$ and $N/K$. The intersection comparisons carry `[Algebra.IsSeparable K N]`. This instance is available for the canonical closure of a complex Keller map. A displayed monic lift, polynomial integrality, source finiteness, rigidity or degree bound is an input only in the rows that specify it.

| Claim | Lean declaration | Hypotheses beyond the indicated field and polynomial types |
|---|---|---|
| Literal pullback reads membership in $E$ and its comparison with the fixed algebra | `polynomialConjugateInvariantBaseAlgebra_mem_iff`, `polynomialConjugateInvariantBaseEquiv` | $D$ for the pullback, separability of $N/K$ for the equivalence. |
| 1 ↔ 2 | `Planar.conjugateIntersection_eq_bot_iff_invariantBase_surjective` | $D$, separable $N/K$. |
| 1 ↔ 3 and 1 ↔ 4 | `Planar.conjugateIntersection_eq_bot_iff_collisionRight_isIntegral`, `Planar.conjugateIntersection_eq_bot_iff_offDiagonal_finite_left` | $D$, separable $N/K$, planar Keller. |
| 2 ↔ source finite | `polynomialSource_finite_of_invariantBase_surjective`, `Planar.invariantBase_surjective_of_source_finite` | The forward implication takes $D$ and surjectivity. The reverse takes $D$, separable $N/K$ and the finite-module instance. The new `Planar.conjugateIntersection_eq_bot_iff_source_finite` combines them. |
| Characteristic polynomial in $K$, viewed in $L$ | `planarGenericRightCollisionCharpoly_eq_map` | Planar Keller, arbitrary source polynomial $p$. |
| Lift → integrality, then two monic lifts or 5 → source finite | `isIntegral_of_planarGenericRightCollisionCharpoly_lift`, `planarSource_finite_of_genericRightCollisionCharpoly_lifts`, `planarSource_finite_of_genericRightCollisionCharpoly_coeff_source_regular` | Planar Keller and the specified lift(s) or coefficient membership. No $D$. |
| Integral $p$ → all its coefficients come from $B$. Source finite ↔ 5 | `planarGenericRightCollisionCharpoly_coeff_mem_target_of_isIntegral`, `planarSource_finite_iff_genericRightCollisionCharpoly_coeff_source_regular` | Planar Keller. Only the first assumes that $p$ is integral over $B$. [New coefficient proofs](CollisionCoefficientCriterion.lean) |
| 5 ↔ regular in every height-one source localization | `planarGenericRightCollisionCharpoly_coeff_source_regular_iff_heightOne` | Planar Keller, $i:\mathrm{Fin}\,2$, $j<\deg\chi_i$. Here $Q$ ranges over height-one primes of $A$. |
| 2 ↔ empty invariant boundary. Nonzero class → target DVR and visible source pole | `polynomialConjugateInvariantAlgebra_surjective_iff_boundary_eq_top`, `polynomialConjugateInvariantQuotient_exists_targetDVR_pole`, `polynomialConjugateInvariantQuotient_exists_visible_source_pole` | $D$, separable $N/K$, Keller. The witness theorems additionally take a nonzero class in $I/\operatorname{im}(B)$. |
| 6 → 1 and 6 ↔ 1 | `Planar.conjugateIntersection_eq_bot_of_obstructionIdeal_eq_bot`, `Planar.planarObstructionIdeal_eq_bot_iff_conjugateIntersection` | $D$, separable $N/K$, planar Keller. Only the iff adds `AffinePlaneFiniteEtaleRigidity`. [Consolidated proofs](AffineCollisionCriterion.lean) |
| 2 → étale normalization and 2 → 6 | `Planar.Research.normalization_etale_of_invariantBase_surjective`, `Planar.Research.planarVanishing_of_invariantBase_surjective` | $D$, planar Keller, surjectivity. Only the second adds `AffinePlaneFiniteEtaleRigidity`. |
| 6 ↔ $d=1$ and automorphism ↔ 6 | `planarObstructionIdeal_eq_bot_iff_genericDegree_eq_one`, `planarPolynomialAutomorphism_iff_obstructionIdeal_eq_bot_of_isKeller` | Planar Keller. |
| Canonical, universal statements | `planarVanishing_iff_planarJacobianConjecture`, `Planar.planarInvariantBase_iff_jacobianConjecture_of_finiteEtaleRigidity` | The first has no external hypothesis. The second requires only finite étale rigidity. `Planar.planarInvariantBase_iff_jacobianConjecture_of_geometry` is the earlier purity-plus-rigidity wrapper. |
| Label affine irreducible components by monic irreducible residual factors | `planarOffDiagonalComponentsEquivMonicFactors` | Planar Keller, marked power basis for $L/K$. The dominance and reducedness declarations in the audit do not need a supplied power basis. |
| Bounded degree gives 2, then 6 | `planarKellerInvariantBase_surjective_of_totalDegree_le_two`, `Planar.planarVanishing_of_totalDegree_le_two` | Both coordinate polynomials have total degree at most two. The first takes $D$ with its $K$-algebra structure. The second constructs the closure and takes finite étale rigidity. |
| Boundary cancellation excluded | `Planar.not_strictPositiveBoundaryCancellationAt_of_source_finite` | Module-finite source, actual normalization diagram, ramified codimension-one point and a Galois element. |
| Weighted degrees at a coordinate pole | `Planar.weightedDegrees_of_coordinate_pole`, `Planar.weightedDegrees_of_conjugate_coordinate_pole_at_source` | Planar Keller, coordinate-axis rigidity, a discrete valuation and a polar coordinate. The first takes an injective evaluation with regular constants and outputs. The second takes a conjugate sheet and a valuation ring containing the marked source local ring. |
| Actual ramification forces the strict state | `Planar.exists_strictPositiveBoundaryCancellationAt_of_ramified` | Planar Keller, coordinate-axis rigidity, a normalization diagram and a ramified height-one point. |
| Universal exclusion of the strict state ↔ JC(2) | `Planar.strictHigherOrderCancellationExclusion_iff_planarJacobianConjecture` | From exclusion to vanishing, `Planar.planarVanishing_of_strictHigherOrderCancellationExclusion` takes coordinate-axis rigidity, branch purity and finite étale rigidity. The reverse implication, `Planar.strictHigherOrderCancellationExclusion_of_planarJacobianConjecture`, takes only JC(2). |
| Cubic control | `CubicKellerTrace.normalizedTrace_x_sq_eq_boundaryAverage`, `CubicKellerTrace.no_averaging_projector_extension_split` | Split generic line over the stated field extension with $m^2=-s$. The second takes an arbitrary operator on the source germ. Full characteristic and field instances are printed by the audit. |

## Revisions and verification

| Collision Ideals revision | Contribution |
|---|---|
| `d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd` | Explicit cubic-line trace pole and nonextension of the averaging operation. |
| `b5207917c0170e9cdb76a56ba16464a4340ddb6a` | Planar components, finite-separable comparison and vanishing research checkpoint. |
| `f8d2fe70d29db8fc410cfd75a289f8203f8fd418` | Repair of planar coordinate-relation differential proofs. |
| `7f2e32649ca48ee58dfa56dc4ed8ca5d2b602e10` | Source finiteness and the normalization-to-source map, including finite-source boundary cancellation. |
| `aa81d78854886481af73d5a4fafe602b6d3da159` | Direct étale-cover vanishing argument, finite-stage degree bound and universal vanishing/JC comparison. |
| `593aefbaece5624df2d61005a608b1d4ea0a542a` | Algebraic descent from invariant surjectivity to finite source without a boundary detour. |
| `f2636adf7a9758a5aa7bafa10ffc14e3f0238dcd` | Intersection/coordinate/residual equivalences and the sufficient characteristic-coefficient test. |
| `7f1ef0f7e9625c5d4addd0916ca37e479385748d` and `283b8ea50e046cc00cad568df81260c725a44e4d` | Subsequent main-branch Paper II package and release pointer. Planar, general and cubic research sources at the audit start match `f2636ad`. |
| `aa77c7a04954c7b9ddd0665a1c07a2d537c1fe98` | Separate, preserved Lean 4.35 Palomar submission branch. |

The present consolidation adds named Lean converses and divisor tests in the two linked research modules. The characteristic-coefficient formula for the boundary equation, the local finite-locus proof and the two control calculations labelled as written above are mathematical deductions, separate from those audited declarations.

**Companion snapshot.** Galois Obstruction Theory HEAD `8a2dae41257795199a646e720c461fdcb3113807` had ongoing working-tree changes at inspection. The working `manuscript/05-rigidity-and-scope/section.tex` blob was `9f5ab8be13e8572d36bae495a9c87611cf48a6be`. At initial inspection its §5.3 (lines 100–187) matched that commit byte for byte. Before completion, the companion advanced independently to `70f1621df8f5f4e40dd891aaa5901a232b53ca24`, including the planar insert at §5.3 line 191. The committed section and insert blobs are `b29205bffb292c6e79ee77e6adb9443950744556` and `6194a0a973faa45de8f6a108d4d01da9ba3daf35`. No Lean sources or dependency pins changed between these companion snapshots. On Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, a read-only import and axiom check passed for the following companion declarations. Each reported precisely `propext`, `Classical.choice` and `Quot.sound`.

- `CollisionIdeals.obstructionIdeal_eq_bot_iff_isPolynomialAutomorphism_of_isKeller`
- `CollisionIdeals.polynomialConjugateInvariantBoundaryIdeal_eq_top_of_obstructionIdeal_eq_bot`
- `CollisionIdeals.polynomialGenericSourceTensorMap_injective` and `CollisionIdeals.polynomialGenericSourceTensorMap_surjective_of_finrank_pos`
- `CollisionIdeals.polynomialGenericOffDiagonalEquivOfProduct_apply`
- `GaloisObstructionTheory.CaseStudies.CubicTrace.projector_idempotent`

**Reproducing the Collision Ideals checks.** Use the repository root containing `lakefile.toml` and the pinned toolchain `leanprover/lean4:v4.28.0`. Mathlib is `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The following commands check the planar research exports and the additional cubic example, then print the full types and axiom sets.

```sh
lake build CollisionIdeals.Planar.Research CollisionIdeals.ComplexThree.Examples.CubicTraceBoundary
lake env lean CollisionIdeals/Planar/Research/Vanishing/DependencyAudit.lean
```

The historical characteristic-polynomial source is Git blob `8c41ac79f325ba487fdeff15efc7eb2e59674e8e` in both `f2636ad` and `283b8ea`. The audit checkout used the `f2636ad` research tree plus the new modules and research imports shown here. The Palomar package and both manuscripts were outside the write set.

**Verification result.** The characteristic-polynomial leaf, the combined coefficient and height-one criterion, the affine and universal equivalences, the visible-pole and component theorems, the bounded-degree endpoint and the cubic trace module all passed their targeted Lake builds. The audit source ran with exit status 0. The full `CollisionIdeals.Planar.Research` import also passed (3,929 Lake jobs including cached dependencies). Each of its 49 declarations and each of the six companion declarations printed exactly `[propext, Classical.choice, Quot.sound]`. No declaration used a placeholder or custom axiom. The finite étale rigidity interface occurs as an explicit premise in the relevant signatures. The [complete transcript](DEPENDENCY-AUDIT.txt) preserves both toolchains’ outputs.

**Coordinate-axis verification.** Starting from `555167fe0a8c17d13ce2bef8931866ca44ac7bd0`, the expanded `CollisionIdeals.Planar.Research` target passed on the same Lean 4.28.0 and Mathlib pins (3,934 Lake jobs including cached dependencies). The updated audit above printed all 56 Collision Ideals signatures. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The seven coordinate-axis entries in the [transcript](DEPENDENCY-AUDIT.txt) display the hypotheses for the pole bounds and both directions of the strict cancellation criterion.

## Component finiteness verification

On the same Lean and Mathlib pins, the three declarations in [ResidualComponentFiniteness.lean](ResidualComponentFiniteness.lean) passed the targeted build and the planar research umbrella build (3,935 Lake jobs including cached dependencies). Their exact types and axiom sets are in the [transcript](DEPENDENCY-AUDIT.txt). In the [positive-characteristic comparison](POSITIVE-CHARACTERISTIC-SHEETS.md), SymPy 1.14 checked the specialized Jacobian, the defining polynomial, its reduction and discriminant, and the evaluations used for the norm in characteristic three. It also checked the cubic reduction and the elimination identity in characteristic two. The local valuations and monodromy groups are proved in the written comparison.
