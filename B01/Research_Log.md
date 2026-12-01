# B01 research log

## 2026-12-02 · Exact baseline

Use types X_n and Y_n at level n, with hub h=X_0. At h choose two h children with probability 3/4, the pair X_1,Y_0 with probability 1/8, or zero with probability 1/8. At Y_0 choose a single Y_1 with probability 1/2, one h with probability 1/4, or zero with probability 1/4. At each n≥1 in either lane use the independent combination of a forward brood (two same-lane children at level n+1 with probability 3/4 and zero otherwise) and an extra h child with probability 2^{−n−8}/2^{n−1}. All laws are rational. The hub reaches every type via the forward edges and every type reaches the hub. All increments are at most one.

From either level-1 type the forward tree is a binary Galton–Watson tree with survival probability 2/3, by iteration of (1+3s²)/4 from zero. At level n it has at most 2^{n−1} parents. Conditional on any surviving forward tree, the union bound on all hub emissions is Σ_{n≥1} 2^{−n−8}=1/256. With positive probability the process therefore survives wholly in the starting lane and becomes partially extinct. From h, the subtree formed by following only two-h broods survives with probability 2/3.

For any two reachable types a,b, infinitely many generations with a give infinitely many opportunities, spaced by the length of a fixed positive-probability reproduction path, to produce b. The conditional failure probability in m consecutive opportunities is bounded by (1−c)^m for a fixed c>0. Thus in an irreducible process survival in any given type agrees almost surely with failure of partial extinction. Any nonempty target A is visited infinitely often on that event. On partial extinction the process eventually emits no hub children. After the last hub and Y_0, either lane that is visited infinitely often is visited at every sufficiently large level, because its only other entrances and its steps move forward by one. A target A then survives exactly when one of its unbounded lane intersections has a surviving lane. Every nonempty bounded set gives q̃. An unbounded set in just one lane gives that phase's vector, and an unbounded set in both gives q. In particular, even and odd subsequences of a lane collapse to its full phase vector.

The two one-lane survival events above distinguish q, q(X), q(Y), and q̃ by Corollary 4 (or by conditional-probability martingales). The hub survival event distinguishes all four from q(∅)=1. Hence this benchmark has exactly four vectors by the manuscript convention and five by the preprint convention. A second mechanism is needed to exceed four under the manuscript convention.

## 2026-12-02 · Source and priority check

Read the [accepted manuscript §§2, 3, and 5](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/32fc7842-1467-5b5e-94b3-63354b015dd1/content#page=25) and checked the [arXiv version §§2 and 5(i)](https://arxiv.org/pdf/1805.07634). The preprint counts all phase unions in stating the preliminary maximum. The manuscript instead omits the empty union and explicitly includes partial extinction in the question. The offspring law is type-specific. The level-dependent phase-switch probability in Example 1 confirms that level homogeneity is unnecessary.

Reviewed title/DOI searches and the [OpenAlex forward-citation query](https://api.openalex.org/works?filter=cites:W2804600508&per-page=50) for the strip paper. The query returned five records. The papers reviewed included the authors' [one-phase LHBP study](https://doi.org/10.1214/19-AAP1464), the [general framework](https://alea.math.cnrs.fr/articles/v19/19-12.pdf), [Tan and Zhang's fixed-point paper](https://arxiv.org/pdf/2307.02981), [two-type BRWs on multidimensional lattices](https://www.mdpi.com/2227-7390/10/6/867), and [Bertacchi and Zucca's germ-order paper](https://doi.org/10.1017/jpr.2025.10070). Also checked [Bertacchi and Zucca's tree/comb examples](https://arxiv.org/abs/1806.04101) and [their 2025 critical-parameter paper](https://www.mdpi.com/2227-7390/13/18/2962). The search located neither a prior construction with more than four in the two-phase model nor a bound of four.

The framework's Example 1 has an irreducible grid with quadratically many vertices reachable in at most m steps from (0,0). In fact, it can reach (i,j) for i≥1 and j≥1 by i successive horizontal moves at j=0, followed by j upward moves. The bounded-width lower Hessenberg condition permits at most d(k+m+1) vertices within m directed steps from a level-k vertex, so this graph cannot be relabelled as a strip of any finite width. The same growth obstruction applies to the framework's oriented grid and modified binary-tree graphs, and to the tree/comb constructions. The general framework gives the survival-event separation criterion and discusses the strip paper's separate fixed-point question. Its arXiv Theorem 2 and Corollary 4 correspond to published Theorem 4.1 and Corollary 5.1.

## 2026-12-02 · Construction and scope

A bare two-spine mechanism yields only the four vectors of the baseline. Merely adding emissions from one persistent phase to an ordinary second phase also creates a problem if each immigrant has a fixed positive chance of establishing that second phase. Instead, the construction uses rare large broods to permit both ordinary and bursting first-phase survival. Bursting first-phase parents emit second-phase particles at even levels. The second phase has sufficiently small individual burst probabilities that these immigrants can all have empty forward broods with positive probability. Its own large broods sustain a separate survival event. The budget for returning to the hub is conditional on the entire forward tree, so rare initial bursts do not consume that budget. All nonzero jump and birth probabilities are explicit and rational.

The witness table in the proof distinguishes the five nonempty-set vectors and the empty-set vector. The upper count for this single law uses the first Borel–Cantelli lemma on adjacent missing-burst events and covers arbitrary irregular subsets. The laws have at most six outcomes per type and finite broods at every type. The brood-size bound grows with the level. The construction does not address a uniform brood-size restriction or cardinalities attainable by other two-phase laws.

## Reproduce and audit

From the aggregate repository run:

```sh
python3 B01/reproduce.py
python3 verify.py B01
```

The Python script spot-checks 32 levels with exact rational arithmetic, gives exact lower bounds for the four witness events, and checks the finite event classification and separation table. The upper count and infinite-tail control follow from the analytic proof rather than from this spot-check.

Lean checks the stated edges and reachability, the universal parameter identities and probability bounds, the geometric series, the countable-union exclusion and Borel–Cantelli steps, the five event forms, and the six pairwise distinct witness signatures. The probability-space realization of the branching law, conditional independence and cap arguments for the specific process, the identification of extinction-vector equality with event equality, and the connection of the abstract Lean event results to the concrete process are established in the written proof.
