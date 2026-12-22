# Palomar submission entries

Paper I studies the generic-degree-three collision algebra in dimension three and its Galois group $S_3$. Its original package is available in the [November release](https://github.com/what-social-construct/jacobian-collision-geometry/tree/67872a1b3e6c6a85e6c93ac0079b023282bc1510). [Challenge](PaperOne/Challenge.lean) · [Solution](PaperOne/Solution.lean)

## Paper II

The current comparator selects Theorem 4.4 of *Planar Secant Projectors and Galois Fixed Loci*. Given a complex planar Keller map and a marked power basis for its function-field extension, it identifies every affine residual prime by a monic irreducible factor of the marked residual polynomial. Each component dominates the target. Intersecting their prime ideals recovers the first-colon residual ideal, and intersecting again with the diagonal prime recovers the full collision ideal. The empty residual family covers generic degree one.

The independent [Challenge](PaperTwo/Residual/Challenge.lean) defines these objects using Mathlib. The [Solution](PaperTwo/Residual/Solution.lean) constructs the isomorphism of the generic residual and the factor labelling, and proves compatibility with contraction. Its theorem name is `CollisionIdeals.Palomar.PaperTwo.planarAffineResidualDecomposition`.

The affine product of the individual component rings is a written consequence of étaleness. Universal vanishing remains open. On the characteristic-polynomial route, the missing input is regularity on the source of every nonleading coefficient for both right coordinates. The implication from regularity to vanishing uses `AffinePlaneFiniteEtaleRigidity` and requires no branch-purity hypothesis. [Paper II, Theorem 4.4](../../paper/paper2.pdf#page=8) · [Research theorem](../Planar/AffineResidualDecomposition.lean) · [Vanishing dependency diagram and proof audit](../Planar/Research/Vanishing/PLANAR-VANISHING-AUDIT.md)

## Submission inputs

| Field | Paper II |
|---|---|
| Repository | `what-social-construct/jacobian-collision-geometry` |
| Release branch | `submission/paper-two-affine-residual` |
| Release commit | [`22e8e532391382be579d113e878a3fcb87515ff9`](https://github.com/what-social-construct/jacobian-collision-geometry/commit/22e8e532391382be579d113e878a3fcb87515ff9) |
| Protected preflight | [GitHub Actions run 51149412425](https://github.com/what-social-construct/jacobian-collision-geometry/actions/runs/51149412425) |
| Project directory | repository root |
| Comparator configuration | `CollisionIdeals/Palomar/PaperTwo/comparator.json` |
| Formalization metadata | `CollisionIdeals/Palomar/PaperTwo/formalization.yaml` |
| Existing Palomar ID | Leave blank for Paper II as a new submission. |

The full protected preflight passed on December 22, 2026. The Lean 4.35.0 default kernel, con-ron, and NanoDa accepted the selected solution. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. The report found no untrusted sources in the challenge import closure. Its only warning concerned the 315-line challenge exceeding the preferred 300 lines. The downloaded report has SHA-256 `72ce7825ad143d7868b3ff7e3a089f6f9637397107fd17b471dcce9a4f8baba6`. [Protected mechanical report](https://github.com/what-social-construct/jacobian-collision-geometry/actions/runs/51149412425/artifacts/17587525081)

The earlier local release `aa77c7a04954c7b9ddd0665a1c07a2d537c1fe98` selected the evaluated secant and fixed-locus certificates. The [November 5 report](https://github.com/what-social-construct/jacobian-collision-geometry/actions/runs/42132640389) covered the earlier degree-two selection.
