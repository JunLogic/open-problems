# F05 research log

## 2026-12-01 · Registration and first milestone

Used the statement pasted in chat and checked the authors' Example 2.3 and §6. Registered the all-quoted finite-product problem and the unresolved uniformity choices in Problem.md before the derivation. For the first transition exact and binary terminal prices, Proof.tex gives the unique prefix-preserving repair, TV = D₁/(b−a), path W₁ ≤ D₁, sharp price excess ≤ D₁/6, and the exact equality example. The centering improvement from 1/3 to 1/6 uses equal marginal means. Checked null rows, endpoint rows, coincident endpoints, zero drift and affine payoffs. Milestone saved before the three-terminal search.

## Three-terminal LP search

Implemented search.py. Exact LP enforces both martingale equations; a homogeneous second LP maximises positive price excess divided by D₀+D₁ over all path laws with the same quotes. Both drift blocks are free to be nonzero. Checked marginal sums and both absolute defect sums on reconstructed tensors. For equal/spread first pairs on grids with 2, 4, 8, 16 subintervals, strikes 1/3, 1/2, 2/3 and terminal grid {0,1/2,1}, the largest numerical ratios per resolution were 0, 1/12, 1/8 and 7/48. The spread model at n=4, K=1/2 has a first-step-only extremiser; most positive examples in this sweep have a last-step-only extremiser. A zero objective can produce the zero vector in the homogeneous LP; it is reported as zero positive excess, with the exact LP solution as reference. These are worst cases for the listed quotes, not a uniform upper bound.

## Backward repair and sharp geometric constant

For a transition whose next support is y₀<⋯<y_m, a shortest chain of moment exchanges has strictly increasing donor highs; exchanging ε of moment costs at most 2ε Σ 1/(y_j−y_{j−1}) in TV, and reduces the absolute defect by 2ε. A reachable cut without a deficit contradicts feasibility, because its original outgoing targets already occupy the bottom slice of the next marginal. Compact minimisation of remaining defect subject to the proven cost budget avoids an unproved termination assumption. Repair backwards, swapping whole conditional suffixes. Later martingale equations survive by mixing continuation laws, all quoted marginals survive, and unrepaired prefixes have the original residuals. This gives an additive TV estimate with no strict interior slack. Stationary nearest-neighbour exchanges of mass proportional to reciprocal edge length attain the whole one-step constant on every grid. Wiesel Example 2.10 is a closely related uniform-grid obstruction; do not claim the walk or exchange-chain idea as new.

## Ternary price proof route

The LP suggests that path-TV growth misses cancellation for the call. Price the middle terminal atom with one static multiplier λ. The convex-order constraint on its total mass gives λ between zero and the maximum terminal chord gap. At each (x,y) the effective payoff is an interpolation using the outer chord or one adjacent chord. Its y derivative, after adding a common step at the middle terminal price, is coordinatewise increasing in (x+y,y), with total range 2/3. On a shortest repair chain, descending pairs of first prices have disjoint, ordered price intervals, since non-neighbouring rows have ordered supports. Thus their positive costs telescope across the whole chain. This yields first-step loss ≤D₀/3, and the two-edge terminal repair gives ≤D₁/3. Next: write the derivative and compactness arguments explicitly, formalise the chain inequality and check witnesses.

## User-supplied companion note and a counterexample

The newly attached LaTeX note independently uses suffix rewiring, a sharp LP hedge-norm certificate and the uniform reflecting walk. Its appendix reports a Lean check of a specific T=3 simple-random-walk instance, not the general grid-independent conjecture; the referenced Lean sources are absent from the attachment. Its conjectured universal c(3)=1/8 is false with its stated random initial laws: repeat X twice and Z twice, X uniform on {1/8,7/8}, Z an endpoint, K=1/2. The input sends each X deterministically to its nearer endpoint. Every feasible martingale must preserve both repeated coordinates, and the middle binary transition is unique. The excess divided by R is 3/16, with supremum at least 1/4 by sending 1/8 to zero. This preserves the companion note's fixed-marginal example. The reciprocal-gap bound answers its explicit-constant question even without its reach slack.

## More terminal prices, a failed lemma and verification

Extended the price theorem to k terminal atoms: D₀/3 + (k−1)D₁/6. The first-step coefficient is independent of k. For arbitrary vector terminal bonuses, subtract the slope of the unshifted concave hull; the corrected chord derivative is increasing in both variables with range 2/3. Equal preterminal quotes give a grid-free estimate for any horizon, and equal last two quotes at three dates give D₀/3+D₁/6. A deterministic initial price gives D₁/6 at three dates regardless of terminal support.

Tested the conjectured grid-free last-step repair with fixed prefix. It is false: arrange exact first-step rows with x+2y=3K along a descending set, run a reflecting walk on these rows, and absorb the remainder at 0 and 1. The excess against the unique prefix-preserving repair divided by D₁ is n/6 exactly. The true robust bound on these same marginals is grid-independent because the last two quotes agree. The next test should allow the comparator to change the first coupling. The smallest unresolved unrestricted test is the true price inequality with D₀=0 and arbitrarily many terminal atoms; there is no proof here that solving only that test suffices when both steps have drift. Within the solved ternary class the optimal universal coefficient is between 1/6 and 1/3.

The attached note's informal diagonal dual identity in its zero-slack example needs the dynamic term −2x(y−x) in y²−x²−2x(y−x)=(y−x)². The written argument here instead uses the second moment identity. The note's separate Lean files were not part of the upload.

### Reproduce from the aggregate repository

```sh
python3 verify.py F05
python3 F05/check_exact.py
../.tools/python/bin/python F05/search.py --certify
../.tools/python/bin/python F05/search.py --grids 4 --witness
```

The default certified sweep checks 24 fixed quote/strike instances. Both stages' optimal values have rational certificates. The homogeneous primal proves the price-ratio lower bound, and a separately computed superhedge of the exact martingale cost with bounded positions proves its upper bound. The denominator cap is used only to propose fractions; assertions check feasibility and objective equality exactly. At zero excess the script reports zero and uses an exact-law reference. Boundary and divergence examples in check_exact.py use Python fractions throughout.

Lean 4.19.0 / mathlib v4.19.0. F05.binary_repair verifies the finite-row price estimate, column conservation, feasible repaired masses, row moments and the TV numerator identity. F05.ordered_chain_loss verifies the cancellation lemma from structural ordering and monotonicity. F05.four_date_gap verifies the conditional-kernel payoff and residual identities for the whole repeated-block family. The interpretation as optimal prices, the sharpness witnesses' probabilistic reduction, the concave-hull derivative, chain existence and the backwards probability construction are paper arguments. No native evaluation or admitted theorem is used.

Independently ran the companion note's four-date symmetric-random-walk model through the certified LP. Removing its deterministic initial zero and multiplying the strike-zero payoff by 3/4 gives exactly its model. Rational witnesses verify V*=3/8 and best coefficient 1/8 for those quotes. This is independent of the unavailable companion Lean sources and compatible with the 3/16 counterexample on other quotes. All 24 default three-terminal LP pairs and the additional binomial instance passed rational checks.

## Continuation · unrestricted terminal grids

1. Obtained a terminal repair estimate for arbitrary row rewards with derivative range w and one-sided Lipschitz constant A. On a shortest exchange chain the secant samples uⱼ are ordered. The signed sum expands into one endpoint difference and interior increments within individual rows, giving w + A·diam(G₂) independent of chain length. Lean checked this algebra in F05.smooth_chain_loss. The chain existence and passage from secants to a feasible table remain paper arguments.
2. Box-smoothing the positive part gives price excess ≤ D₀/3 + (D₁ + √(diam(G₂)D₁))/6 for arbitrary three finite supports. In the descending-prefix family the fixed-prefix excess divided by √D₁ tends to 1/24. Thus the exponent is best possible for that repair class. A separate count of kink crossings, by the first price and the parity of interior rows, gives D₀/3 + (2|G₀|+1)D₁/6. This controls arbitrarily fine later grids with a fixed number of first-price atoms.
3. Pursued a change of first coupling by comparison to the one-step value for ((x+2s)/3−K)₊. Coupling the terminal quote back to the middle quote in ordinary W₁ gives D₀/3 + D₁/6 + W₁(μ₁,μ₂)/3. This supplies a linear estimate when quote distance is controlled by the observed drift. It does not settle fixed, distinct quotes with vanishing drift.
4. Tested the descending-prefix counterexample after allowing *all* exact first couplings and spreading a fraction p of the middle quote to endpoints by a martingale kernel. Run `../.tools/python/bin/python F05/prefix_probe.py` from the aggregate repository. All eight distinct LP cases at n=2,4,8 passed exact rational primal/dual checks. At p=1/4 the worst ratios were 1/12, 5/48, 7/96. At p=0 the worst positive excess vanished at every tested resolution. The n=8 exact LP can produce a floating-point basis whose masses do not recover as small fractions; deterministic column permutations supplied an exactly verified alternative. No counterexample to the unrestricted linear bound emerged.
5. Applied the smoothed exchange estimate to all rowwise 1-Lipschitz rewards and finite LP minimax, obtaining minimum labelled within-row W₁ cost ≤ D + √(2LD) at one step. Coupling the original and repaired paths forward gives the explicit grid-independent modulus at every fixed horizon in the new section of Proof.tex. The exponent from iteration has no sharpness claim. Lean compiled and its saved transcript lists the new lemma. The desktop editor compiled the updated source in place.

Remaining target: for three dates and D₀=0, bound the excess/D₁ uniformly when all three support sizes and W₁(μ₁,μ₂)/D₁ can grow. The square-root lower example is invalid as a lower bound for this target because it fixes the comparator's prefix law. A next adversarial search should vary the *shape* of the terminal spread across middle prices, retaining the exact optimal comparator, rather than only varying its total size.

Follow-up on the proposed shape test: the same script now verifies six more cases, concentrating endpoint spread on alternating middle prices or on the left half. For n=2,4,8 the alternating-case ratios are 1/12, 1/12, 7/96 and the left-half ratios are 1/12, 1/12, 13/192. All fourteen cases certify exactly. These families also leave the unrestricted conjecture open.

## 2026-12-01 · Sharp two-date call bound in Lean

The two-date theorem in the v3 manuscript is now checked in
[TwoDateBound.lean](gpt_v3/lean/TwoDateBound.lean), together with the binary
sharpness family in [TwoDateBinary.lean](gpt_v3/lean/TwoDateBinary.lean).
The shortest-chain API gives the absence of two-step shortcuts. Trimming to a
minimal positive-to-negative segment exposes the interior zero defects needed
to order the row prices two steps apart. These row inequalities and the ordered
exchange intervals give the signed loss estimate directly on call secants.

Each exchange step transfers the same positive moment along all its edges,
keeps both marginals, and removes twice that moment from the absolute residual.
The signed price-loss budget is closed and stable under such a step. Minimizing
the remaining defect in that compact budget set yields an exact martingale
probability table with price loss at most one quarter of the original defect.
The binary tables force uniqueness by the row mean and give loss divided by
defect equal to (1 − 2ε)/4. The witness formulation covers the price estimate
in the manuscript's two-date theorem.

The [verification guide](gpt_v3/lean/README.md) describes the labelled-table
interpretation and scratch build. The [compiler transcript](gpt_v3/lean/Compiler_Transcript.txt)
records the exact theorem types and their axioms under Lean 4.36.0 and Mathlib
v4.36.0.
