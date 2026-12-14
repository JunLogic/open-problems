# B02 research log

## 2026-12-02 · First rigorous milestone

Take two forward lanes, with types X_n and Y_n at level n. For n≥1 put b_n=1−2^(−n−1). A positive-level particle produces one same-lane child at level n+1 with probability b_n/b_(n+1), or one Y_0 child otherwise. For a fixed point let y be its Y_0 coordinate. In either lane the recurrence gives (s_n−y)/b_n=(s_(n+1)−y)/b_(n+1). Hence s_n=(1−b_n)y+b_n u, where u is the limiting lane coordinate. Conversely this formula solves every positive-level equation for any u∈[0,1]. The probability of advancing forever from level n is exactly b_n by telescoping finite path probabilities. On this event the original tree consists of a single path and visits A arbitrarily late exactly when A has unbounded intersection with the lane. Thus |q_(n,i)(A)−1{A is bounded in lane i}|≤1−b_n, and every extinction vector has two binary limiting coordinates. This argument covers arbitrary subsets and only uses the single-particle tail law.

The simpler law retains the returning forward lanes of B01. Its affine tail equations avoid the rare large broods in B01 and allow exact inversion. A sum of tail values can be read off one base coordinate. The second base coordinate can be chosen as a strictly concave polynomial on the corresponding constant-sum segment. This suggests a corner where the minimizing endpoint switches.

## 2026-12-02 · Scope and literature

The journal landing page identifies the DOI and pagination. Cambridge's full text was inaccessible. The formal wording was checked in the University of Melbourne's [accepted manuscript, §5](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/32fc7842-1467-5b5e-94b3-63354b015dd1/content#page=25) and independently against the [arXiv preprint, §5](https://arxiv.org/pdf/1805.07634#page=22). The introduction informally describes a correspondence. The formal clause makes the necessary condition for a corner explicit and leaves the converse unstated. The examples plot the level-zero coordinate projection defined in §4.3. The manuscript gives no convention for differentiability at isolated points or for empty-interior projections. The present corner is on the lower boundary of a planar region with an open vertical band above it.

The [later general framework, §7](https://alea.math.cnrs.fr/articles/v19/19-12.pdf#page=18) ([arXiv version](https://arxiv.org/pdf/2011.10071#page=21)) restates the corner implication as a conjecture. Its Corollary 3.2 addresses the order of fixed points relative to partial extinction. [Bertacchi and Zucca, Example 3.6](https://arxiv.org/pdf/1511.07734#page=10) shows that many fixed points may lie outside the extinction vectors, with one free fixed-point coordinate determining the rest in their example.

An [OpenAlex forward-citation query](https://api.openalex.org/works?filter=cites:W2804600508&per-page=50) returned five records, including the general framework. The [single-phase LHBP paper](https://arxiv.org/pdf/1706.02919#page=14) gives one-coordinate intervals. [Tan and Zhang](https://arxiv.org/pdf/2307.02981#page=3) cite Conjecture 5.1 in their discussion of the number of fixed points and study that number and coordinate asymptotics. [Bertacchi and Zucca's germ-order paper](https://arxiv.org/pdf/2403.01565) studies comparisons of generating functions and extinction probabilities. The [two-type lattice paper](https://arxiv.org/pdf/2202.02742) concerns moment and population asymptotics. The sources and targeted title/phrase searches yielded no earlier full-dimensional corner that is outside the projected extinction vectors. This search leaves publication priority unverified.

## 2026-12-02 · Finite projections and the limiting corner

For the finite system imposing equations at levels 0 through N, leave both coordinates at level N+1 free. The telescoping weight on either free coordinate at level 1 is b_1/b_(N+1). This tends to b_1=3/4. The printed corner heights for N=0, 1, 3 and 8 are 0.265625000, 0.267833373, 0.268959743 and 0.269256716. All four exhibit the same switch in the minimizing endpoint at z+w=1/2. The corresponding infinite height is 0.269265841, with approximate left and right slopes 1.103946321 and 0.734359401 in the original coordinates. The proof uses the exact interval of feasible z in the infinite system and an exact derivative difference.

For the four extinction markers in the plot, fix the limiting coordinates u,v. Substitution of z=y/4+3u/4, w=y/4+3v/4 and x=1/2+(z+w)/4 into the Y_0 equation gives a self-map of [0,1] with derivative bounded above by 1/64+1/32+1/8+3/16=23/64 and below by zero. Hence it has exactly one fixed point for each pair (u,v). The four choices in {0,1}² are all attained by A equal to both lanes, only X, only Y, or the empty set. Their projections are distinct. The sum z+w separates pairs with 0, 1 or 2 unit entries. The two mixed pairs cannot project to the same (x,y) because the two endpoint expressions differ at t=z+w≥3/4 and t−y/2=3/4. A finite A therefore gives the all-ones vector, by the (1,1) case. Countable intersection over single types gives almost sure partial extinction. A forward escape from level 1 has probability 3/4, so global survival has positive probability.

## Reproduction and verification

From the aggregate repository:

```sh
python3 B02/explore.py
python3 verify.py B02
```

The plot script uses NumPy and Matplotlib. The proof and Lean check are independent of the numerical experiment and its dependencies.

Lean checks the equivalence between the infinite equations and the affine tails (`affine_lane_iff`), the exact projection and vertical sections (`projection_iff`, `local_projection_section`), the endpoint difference and corner height (`endpoint_difference`, `crossing_height`), membership of the corner (`corner_is_projected`), and exclusion of binary lane limits there (`corner_excludes_binary`). The branching-process construction, the probabilistic proof that every extinction vector has binary lane limits, and the implicit differentiation giving distinct tangents are established in the written proof.

## 2026-12-15 · From finite avoidance probabilities to an excluded strip

The original corner was already in this repository at 70024fa. The
extension replaces the earlier binary-limit hypothesis with the two
monotone limits in §2 of the [source](https://arxiv.org/pdf/1805.07634#page=5).
For arbitrary A let H₀=1, Hₖ₊₁=1_{Aᶜ} G(Hₖ). The finite-window
probability of avoiding A in generations n through n+k−1 is Gⁿ(Hₖ).
Take k to infinity first, then n. The Lean theorems `law_valid`,
`irreducible`, `pgf`, `fixed_projection`, `window_limits` and
`extinction_fixed` check the law, both limits, and the fixed-point
identification. `extinction_tail` proves the exact affine formula with
binary flags, separately for every A, without any regularity assumption
on the sets of levels visited. Consequently `extinction_lines` and
`forbidden_strip` exclude the entire open strip 1/2 < x−y/8 < 11/16.
The probabilistic meaning of the finite products via independent broods
is the standard PGF interpretation. No Ulam–Harris sample space is built.

## 2026-12-15 · Geometric completion and four classes

The new `band`, `on_boundary`, `in_band`, `tangents`, `slopes_differ`
and `kink` theorems use the actual planar projection. The open interval
39/64 < x < 41/64 contains the corner. Both implicit endpoints were
independently solved as square roots of quadratics. Differentiating
them in the original x coordinate gives the unequal slopes, and
`counterexample` combines the frontier, open interior band, failure of
differentiability and exclusion for every A. `same_flags`, `four_classes`
and `colours_realized` check that the boundedness flags classify the
vectors and their projections, with all four pairs attained. No path
coupling, finite truncation or numerical tangent is a hypothesis of the
formal conclusion. The earlier scope notes describe the 2 December version.

The source check again used §2 and §5 of arXiv:1805.07634. Further
searches by authors, projection, corner, non-differentiability and
extinction vectors found no earlier resolution beyond this repository's
existing example. Priority is unconfirmed. This work strengthens and
formalises that existing result. The plotted finite curves are numerical
illustrations. The PDF also gives the separate pathwise argument.

Rebuild with `python3 verify.py B02`. The derivative argument uses
`Mathlib.Analysis.SpecialFunctions.Sqrt` in mathlib v4.19.0.
