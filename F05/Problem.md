# F05 · Propagation of martingale residuals for an Asian call

Source of the question: the user's supplied F05 research statement. Engström, Källblad and Karlsson, [published article](https://doi.org/10.1137/24M1670573), [author version](https://arxiv.org/pdf/2406.09959), §2.1, Example 2.3 and §6. Section 6 asks how numerical martingale residuals accumulate. The inequalities below are a research formulation. The paper allows a subset of quoted dates and its §5.5 numerical example is a straddle.

## Quantifiers and choices

Fix dates 0 through T, finite nonempty scalar price supports G_t, quoted price laws μ_t at **every** date, K>0, and the full Cartesian set of price paths. The state also records the exact running sum B_t = Σ_{i=0}^t S_i, equivalently the running arithmetic average. Every next price is allowed with the deterministic sum update. No rounding, bid–ask tolerance, entropy penalty or additional path restriction. The initial law can be random or a point mass. Three dates means T=2.

Let Π be all probability laws on these paths with marginals μ_t and M its natural-filtration martingale subset. Require M nonempty (a feasible reference suffices). No positive atom-mass floor, interior martingale or strictly positive convex-order gap is assumed. A separate slack assumption, if used, must be stated. The computed law P belongs to Π. For an augmented Markov P, conditioning on (S_t,B_t) computes its full-history drift. For other laws the full price history is used.

The payoff is Φ=(B_T/(T+1)−K)_+. Put V*=max_{Q∈M} E_Q Φ, r_t=E_P[S_{t+1}−S_t | S_0,…,S_t], D_t=E_P|r_t| and R=Σ_{t<T}D_t. On a grid, sum the absolute **unnormalised** signed row moments over positive-mass histories. This weights each conditional residual by its occupancy; zero rows contribute zero.

Seek inf_{Q∈M} d(P,Q) ≤ C_d R and/or E_P Φ−V* ≤ C_Φ R for all P∈Π. The supplied statement leaves d and the quantitative slack open. We use ordinary path total variation (one half of the ℓ¹ distance) and, where specified, ordinary path Wasserstein-1 for the sum of coordinate distances. The price gap is one-sided. The finite-grid constants may depend on T, the list of supports and marginal laws, and the price constant may depend on Φ, never on P. We separately test uniformity as the mesh changes.

In refinement comparisons fix the number of dates, physical price interval, strike, arithmetic weights, metric, and the rule generating the marginals. Within each LP the exact and relaxed laws have identical marginals. A varying discretised marginal is reported explicitly; adding unused nodes to fixed atomic laws leaves the mathematical problem unchanged. A grid-uniform claim must specify which geometric or feasibility parameters are kept bounded. In horizon comparisons the geometry of each transition is controlled separately from the number of transitions.

## First milestone

At T=2 set D_0=0 and suppose μ_2 has at most two atoms a≤b. Seek a repair preserving the (S_0,S_1) law and the terminal marginal; track b−a in both law distance and price. Then allow three terminal atoms and D_0,D_1≥0.
