# What to reuse from F05

## Start with the comparator

When the target is a gap to an optimum, write down which choices the optimiser can change. In F05 a natural algorithm kept the joint law of the first two dates and repaired the last transition. An exact family gave a price-error ratio of n/6 against that repair. On the very same inputs the gap to the true optimum was at most D₁/6. The optimiser was free to change the first coupling. Before calling a diverging ratio a counterexample, either prove that your comparator is optimal or certify an upper bound on the optimum below the proposed witness price. The construction is at the end of [the proof](Proof.tex).

## Look for a quantity that cancels before taking absolute values

The binary repair changes the expected payoff by Σ hᵢdᵢ, where dᵢ are signed row defects. Exact marginal means give Σ dᵢ = 0. Thus any common constant can be subtracted from all hᵢ. The slopes lie in [0,1/3], so subtracting 1/6 immediately gives the sharp binary estimate. In another constrained optimisation problem, identify the linear equalities satisfied by the error vector and try subtracting their linear combinations from the coefficients of that error.

The three-terminal argument uses the same idea with a function. Two rows exchange mass over the same price interval. A slope correction depending only on that common price cancels in the difference of their secants. The corrected slope is monotone and has bounded range. On a shortest exchange chain, the positive losses occupy ordered, disjoint intervals in that range. This bounds their sum independently of the number of rows. To reuse this argument, prove both the monotonicity and the ordering. Bounded slopes alone can incur the same cost at every exchange.

## Turn a local improvement into an existence proof

Suppose each local repair costs at most C times the decrease in a nonnegative defect D. The move size might shrink, so strict improvement alone gives no finite termination guarantee. On a compact feasible polytope, minimise D(q) among candidates satisfying cost(p,q) ≤ C[D(p)−D(q)]. The initial point is eligible. If a minimiser still has positive defect, an improving move stays within budget by the triangle inequality, a contradiction. To apply this elsewhere, check compactness, closure of the budget and existence of a move at *every* positive-defect candidate. This argument proves existence without providing a runtime bound.

For sequential constraints, also choose the repair order by identifying what one move preserves. In F05 a backward swap at a common next price carries the old conditional continuation with it. Earlier prefixes retain their original residuals, and the later martingale equations survive mixing. Extra path restrictions can invalidate that splice.

## Use optimisation to discover and certify

For a ratio with a small residual denominator, solving at an arbitrarily tiny positive budget can magnify solver tolerances. [The LP script](search.py) instead scales the law so the residual budget is one and introduces a variable for its total mass. It then checks a primal witness and a matching upper certificate using rational arithmetic. When adapting it, verify that scaling preserves every constraint, recompute the residual directly from the unscaled witness, and handle a zero optimum separately. These checks certify the individual instances. Extending a pattern across grids requires a symbolic argument or a parameterised family.

## Audit the interface between the paper and Lean

Read a theorem's hypotheses as carefully as its conclusion. In [the Lean file](Proof.lean), ordered_chain_loss proves cancellation for a bounded monotone function on an ordered chain. The paper proves that a suitable chain exists and that the Asian-call chord derivative has the required monotonicity. A successful compilation of the chain lemma cannot check an error in either bridge. For a future end-to-end formalisation, a concrete next theorem is the ternary chord-derivative monotonicity and range bound, including the switches between chords. The [research log](Research_Log.md) records the other paper-only steps and reproduction commands.
