# Prime-to-characteristic degree and polar sheets

Let $K=k(a,b)$ be the target function field, $L=k(x,y)$ the source and $N$ the normal closure. Take $k$ algebraically closed. The generic sheet number is $d=[L:K]=[G:H]$, where $G=\operatorname{Gal}(N/K)$ and $H=\operatorname{Gal}(N/L)$. At a fixed extension of the $b$-adic valuation to $N$, let $r_x,r_y$ count the embeddings of $L$ on which the indicated coordinate has a pole. We normalize the valuation by $v(b)=1$.

| Plane map | $p$ | $d$ | $G$, $H$ | Degrees of the generic collision factors over $L$ | $(r_x,r_y)$ at $b=0$ |
|---|---:|---:|---|---|---|
| Mondello | 2 | 3 | $S_3,C_2$ | $1,2$ | $(2,0)$ |
| Borisov–Gabber–Vasiu specialization below | 3 | 7 | $A_7,A_6$ | $1,6$ | $(3,0)$ |
| $F=(x-yx^3,y)$, $b=y$ | 3 | 3 | $S_3,C_2$ | $1,2$ | $(2,0)$ |

The first two rows satisfy $p\nmid d$. In both, $p$ divides the order of the normal closure and the degree of the residual field over the marked source. The last row shows how poles can occur even when the local inertia order is prime to $p$. The plane maps and generic degrees in the first two rows are results of the respective papers. The sheet, valuation, and group calculations below are written deductions for these examples.

In the last row the right-coordinate difference $\delta=X-x$ satisfies $\delta(1-b\delta^2)=0$. This gives the diagonal factor and a quadratic residual factor, with $\delta=\pm1/\sqrt b$. Since $b=y$ is nonsquare in $L=k(x,y)$, the separable cubic has $S_3$ closure. One source sheet stays regular over $b=0$ while tame quadratic inertia exchanges the other two. [Characteristic-three calculation](OBJECT-BENCH.md#characteristic-three-control-for-the-global-polynomial-input)

## Mondello's cubic in characteristic two

Write $a=P,b=Q$. Mondello gives a primitive element $w$ with irreducible separable polynomial
$$
H(T)=T^3+T^2+(ab+a^3)T+a^3,\qquad x=(w+1)/b.
$$
Over $k(a)[[b]]$ its reduction is $(T+1)(T^2+a^3)$. The two factors are coprime, and $a^3$ has odd order at $a=0$, hence is nonsquare in $k(a)$. Hensel lifting gives a linear factor and a quadratic with irreducible reduction. The quadratic generates the local splitting field. Its residue extension is purely inseparable of degree two, so its ramification index is one and its entire order-two Galois group is inertia. The transposition fixes the linear root. The global irreducible cubic therefore has group $S_3$. Example 28.8 of Borisov–Gabber–Vasiu independently identifies the non-Galois cubic and the inseparable residue field at the missing branch. [Mondello, §§2–5](https://arxiv.org/html/2608.02634v1#S2) · [Borisov–Gabber–Vasiu, Example 28.8](https://arxiv.org/html/2609.05746v1#S28)

On the linear branch $x$ is integral. Reducing $b^2x^3+(a^3+ab+1)x+a=0$ gives $\bar x=a/(1+a^3)\ne0$. On both quadratic sheets $\bar w\ne1$ and $v(x)=-1$. With $r=a^2/(x^2w)$ and $y=(r+1)/x$, the linear branch has regular $y$, and the other two sheets have $v(y)=1$. The monic characteristic polynomial of $x$ has zero quadratic coefficient but its linear and constant coefficients both have order $-2$. Thus the trace misses both poles. The marked subgroup fixes one sheet and swaps the others, giving $L\otimes_K L\simeq L\times N$. [Mondello, §§3 and 9](https://arxiv.org/html/2608.02634v1#S9)

## A degree-seven specialization in characteristic three

Set $u=x+x^3y$, $a=u+x^3u^3$, $b=y+x^6u^7$. Theorem 28.6 with $p=3$, $l=m=r=j=1$, $q=s=2$, $\delta=-1$ gives a surjective étale plane map of degree seven. Its equations recover $x^3=(a-u)/u^3$, $y=b-(a-u)^2u$ and $x=u-x^3y$. The primitive element $u$ satisfies
$$
f(T)=T^7-aT^6+(a^9+b^3)T^3-a^3b^3
     =(T-a)T^6+\big((a^3+b)T-ab\big)^3 .
$$
This is the specialization of the polynomial in part (2.b). Reading the same formula for $(a,b)$ over $\mathbb C$ gives Jacobian determinants $1$ at $(0,0)$ and $4$ at $(1,0)$. These values coincide in characteristic three. [Borisov–Gabber–Vasiu, Theorem 28.6(2.b,e)](https://arxiv.org/pdf/2609.05746#page=132)

**Sheets above $b=0$.** The reduction is $T^3(T^4-aT^3+a^9)$. The quartic has four distinct nonzero geometric roots, since its derivative is $T^3$. Hensel lifting gives four unit roots after unramified base change and three roots of positive valuation. The four unit roots have integral $x,y$ by the recovery equations. For a root $t$ of positive valuation put $c=ab/(a^3+b)$. The displayed equation gives $v(t-c)=2v(t)>v(t)$. Thus $v(t)=1$ and $\overline{t/b}=a^{-2}$. On each of these three sheets $v(x)=-1$ and $v(y)=2$, the latter by $y=(t-x)/x^3$. In particular
$$
\overline{(bx)}^{\,3}=a^7 .
$$

On each polar sheet the signed coordinate weights are $(1,-2)$. Both terms of $u=x+x^3y$ have weight one. The original outputs have maximal monomial weights $6$ and $13$, yet their evaluated orders are $v(a)=0$ and $v(b)=1$. Thus even the strict simultaneous cancellation considered for the complex plane occurs for this prime-to-characteristic degree in characteristic three.

**Global Galois group.** Over the maximal unramified extension of $k(a)((b))$, the residue field is $k(a)^{\rm sep}$. It contains no cube root of $a^7$, since $7$ is prime to $3$ and such a root generates a purely inseparable extension of $k(a)$. A root of the cubic Hensel factor in the unramified field would recover $x$ in that field and give this impossible residue. The cubic therefore remains irreducible there. Its local splitting group embeds into the global group, fixes the four lifted unit roots, and acts transitively on the three others. It contains a single $3$-cycle. The global action is transitive of prime degree seven and thus primitive. Jordan's theorem gives $A_7\subseteq G$. On the other hand $f'=T^6$, so $\operatorname{disc}(f)=-(a^3b^3)^6$, a nonzero square in $K$. This gives $G=A_7$. The stabilizers of one point and of two distinct ordered points are $A_6$ and $A_5$. Hence
$$
L\otimes_K L\simeq L\times N^{A_5},\qquad [N^{A_5}:L]=6 .
$$
The single degree-six factor is the generic off-diagonal component. The partition into four regular and three polar sheets is local at $b=0$. [Jordan's theorem, Jones, Theorem 1.1](https://arxiv.org/pdf/1209.5169#page=1)

**Decomposition and inertia at this divisor.** The quartic residue polynomial has splitting group $S_4$ over $k(a)$. Indeed, setting $T=az$ identifies it with $s=z^3(1-z)$ after $s=a^5$. Over $k(s)$ this separable degree-four map of projective lines has tame total ramification at infinity, giving a $4$-cycle. Above $s=0$ there is a simple point at $z=1$ and a ramification index of three at $z=0$, giving a $3$-cycle. A subgroup of $S_4$ containing both is $S_4$: its order is divisible by twelve, and the index-two subgroup $A_4$ contains no $4$-cycle. The degree-five base change is linearly disjoint from this degree-24 splitting field. The four unit roots therefore generate an unramified $S_4$-extension of the completion.

Over that unramified extension, the cubic is still irreducible. Its splitting group fixes the four unit roots and is even, hence equals $C_3$. The residue of $bx$ generates a purely inseparable cubic extension, so this cubic step has ramification index one and acts trivially on the residue field. Consequently the decomposition group and inertia in the global $A_7$ are
$$
D=(S_3\times S_4)\cap A_7,\qquad |D|=72,\qquad I=C_3.
$$
Here the product acts on the two disjoint sets of roots. The inclusion follows from those sets and parity, and equality follows from the local tower degrees $3\cdot24$. The two primes of $L$ above $b=0$ correspond to $D$-orbits of sizes three and four. The inertia orbits have sizes $3,1,1,1,1$. This gives a positive-characteristic instance where the inseparable residue degree contributes to inertia even though the ramification index is one. [DVR degree and residue criteria](https://stacks.math.columbia.edu/tag/0EXQ)

**Characteristic-polynomial obstruction.** Since $f$ is the monic minimal polynomial of $u$, the relation $x^3=(a-u)/u^3$ gives
$$
N_{L/K}(x)^3=\frac{f(a)}{N_{L/K}(u)^3}
=\frac{a^{12}}{(a^3b^3)^3},\qquad N_{L/K}(x)=a/b^3.
$$
The constant coefficient of the generic right-$x$ characteristic polynomial is $-a/b^3$. It has a pole of order three on the left source as well. At any irreducible component of $b=0$ in the source, the unit Jacobian implies that $b$ vanishes simply and that $a$ is generically a unit. Indeed, a repeated factor of $b$ would divide both partials of $b$, and a common factor of $a,b$ would make their gradients proportional modulo that factor. Either would force the Jacobian determinant to vanish there.

The coefficients also recover the polar sheet count without choosing a root. For the degree-seven example put
$$
H(T)=b^3T^7-a(a^6-a^3b+b^2)T^4+a(a^3+b)T^2+T-a.
$$
Indeed, in characteristic three the resultant of $f(u)$ and $T^3u^3+u-a$ in $u$ is $a^9H(T)^3$. Taking the product over the seven embeddings gives the same resultant as $N_{L/K}(u)^3\chi_x(T)^3$. Since $N_{L/K}(u)=a^3b^3$, we obtain $\chi_x=H/b^3$. The lowest coefficient order at $b=0$ is $-3$, attained at indices $0,1,2,4$. The largest such index gives $7-4=3$ polar sheets. In the degree-three example $a=x-bx^3$, the characteristic polynomial $T^3-T/b+a/b$ has lowest order $-1$ at indices $0,1$, giving $3-1=2$ polar sheets. Both computations agree with the independent sheet counts above. [Paper II, counting polar sheets at a target divisor](../../../../paper/paper2.tex)

## Conditional exclusion in Paper II

Paper I treats $F:\mathbb A^3_{\mathbb C}\to\mathbb A^3_{\mathbb C}$ of generic degree $[L:K]=3$. In its Keller case the normal closure has group $S_3$, $[N:K]=6$ and $[N:L]=2$, and the collision algebra over $L$ is $L\times N$. Thus all group orders are units in the ground field of this three-dimensional example with nonzero obstruction. The complex planar argument needs an input specific to its affine components. [Paper I, cubic theorem](../../../../paper/paper1.tex)

For a complex planar Keller map, the marked group $H$ acts on $G/H$. Its orbits index the field factors of $L\otimes_K L$ by $H\backslash G/H$. The orbit of the marked sheet gives $L$. Each other orbit labels an affine residual component by the corresponding irreducible factor of the marked residual polynomial. Finiteness of each of these **affine component rings** over the left polynomial ring is the condition for vanishing, using finite étale rigidity. The characteristic-polynomial test asks for regularity at every height-one source prime. The factor degrees alone give neither input. [Paper II, affine residual decomposition](../../AffineResidualDecomposition.lean) · [Component finiteness criterion](ResidualComponentFiniteness.lean) · [Planar vanishing audit](PLANAR-VANISHING-AUDIT.md#dependencies)

In positive characteristic, an étale endomorphism with $L/K$ Galois and $p\nmid [L:K]$ is an automorphism by Corollary 27.3(2). If one starts with the normal closure instead, Proposition 27.2 applies to a **finite étale Galois cover of the whole affine space** of prime-to-$p$ degree. Extending the cover across the boundary is a separate hypothesis. In the algebraic trace test, invertibility of $[N:K]=|G|$ descends an element already in $K$ once its trace integrality has been proved. Over $\mathbb C$ every positive integer is a unit. The outstanding step is affine integrality on the residual components. [Borisov–Gabber–Vasiu, §27](https://arxiv.org/html/2609.05746v1#S27) · [Trace test](../TraceStageAudit.lean) · [Tame characteristic-three example](OBJECT-BENCH.md#characteristic-three-control-for-the-global-polynomial-input)
