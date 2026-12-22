# Paper II · Planar Secant Projectors and Galois Fixed Loci

For every complex planar Keller map, the monic irreducible factors of the marked residual polynomial label the minimal primes of the affine first-colon quotient. Every component dominates the target. Their prime ideals, pulled back to the polynomial pair ring, intersect with the diagonal prime to recover the full collision ideal. In generic degree one the residual family is empty.

[Paper II, Theorem 4.4 (PDF)](paper/paper2.pdf#page=8) · [Manuscript source](paper/paper2.tex) · [Object correspondence](SEMANTIC-PARITY.md)

## Paper II comparison

The independent [Challenge](CollisionIdeals/Palomar/PaperTwo/Residual/Challenge.lean) defines the polynomial rings, coordinate image, field extension, diagonal, collision ideal and first-colon quotient using Mathlib. The [Solution](CollisionIdeals/Palomar/PaperTwo/Residual/Solution.lean) proves `CollisionIdeals.Palomar.PaperTwo.planarAffineResidualDecomposition` and identifies the component labels by contraction from the generic marked-root quotient. The [Comparator configuration](CollisionIdeals/Palomar/PaperTwo/comparator.json) selects this declaration alone. The [formalization metadata](CollisionIdeals/Palomar/PaperTwo/formalization.yaml) pins the manuscript containing Theorem 4.4.

The manuscript further decomposes the affine residual into the product of its component rings using étaleness. Whether every complex planar Keller map has empty residual remains open.

## Verification

This release pins Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, run

```sh
lake build
lake build CollisionIdeals.Palomar.PaperTwo.Residual.Challenge
lake env lean MigrationAudit.lean
```

On a Linux host with bubblewrap, the local Comparator command is

```sh
lake comparator --config CollisionIdeals/Palomar/PaperTwo/comparator.json
```

The [Paper II workflow](.github/workflows/papers-palomar-preflight.yml) runs the protected full preflight on pushes to `submission/paper-two-affine-residual`. Match its report to the release commit and the selected declaration.

## Companion manuscript

[Paper I](paper/paper1.pdf) studies the generic cubic collision factor and its $S_3$ symmetry in dimension three. Its previously selected theorem and metadata remain available in [its package](CollisionIdeals/Palomar/PaperOne) and [its registry metadata file](formalization.yaml).

## License

The repository software uses the [MIT License](LICENSE), except the credited
[normal-closure finiteness adaptation](CollisionIdeals/General/Galois/FiniteNormalClosure.lean),
which retains [Apache-2.0 terms](CollisionIdeals/General/Galois/AXIOM-STACKS-LICENSE).
The manuscripts use [CC BY 4.0](paper/LICENSE).
