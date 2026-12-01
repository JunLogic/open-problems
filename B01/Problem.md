# B01 · Extinction vectors on a two-phase strip

Construct an irreducible two-phase block lower Hessenberg branching process with more than four distinct extinction probability vectors in the convention of Braunsteins and Hautphenne, §5(i).

## Source statement and conventions

Peter Braunsteins and Sophie Hautphenne, *The probabilities of extinction in a branching random walk on a strip*, J. Appl. Probab. 57 (2020), 811–831, [doi:10.1017/jpr.2020.35](https://doi.org/10.1017/jpr.2020.35). The [accepted manuscript, §5(i), p. 24 (PDF p. 25)](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/32fc7842-1467-5b5e-94b3-63354b015dd1/content#page=25) first counts at most 2^d−1 vectors from nonempty unions of complete phases and asks whether:

> more than 2^d (including q̃) distinct extinction probability vectors can exist in an irreducible block LHBP when we consider any A ⊆ 𝒳_d.

The manuscript excludes q(∅)=1 and includes partial extinction q̃. In the [arXiv preprint, §5(i)](https://arxiv.org/pdf/1805.07634), the preliminary count is 2^d (all phase unions, including the empty union) and the question uses the same threshold without the manuscript's separate instruction to include q̃. Report the cardinality of {q(A): A≠∅} ∪ {q̃} for the manuscript and that of {q(A): A⊆𝒳_d} for the preprint. In both examples here q̃ is realized by a singleton and differs from 1, so the counts differ by one.

## Model and extinction events

The type set is 𝒳_d=ℕ₀×{1,…,d}, with levels L_k={k}×{1,…,d} and phases A_i=ℕ₀×{i}. Individuals live one generation and independently reproduce according to the law of their type. For a parent at level k the offspring vector is supported on types of levels 0 through k+1. Equivalently the (k,j) mean block is zero for j>k+1. Irreducibility means that the directed graph of positive mean entries is strongly connected. The source allows a separate offspring law for every (k,i); Example 1 explicitly uses level-dependent phase switching. Assumptions (A1)–(A3) are additional hypotheses for the global extinction criterion in Theorem 3.1, rather than hypotheses of §5(i).

Write Z_{t,y} for the number of individuals of type y in generation t. The event E(A) is the increasing union over n of the events {Σ_{t≥n} Σ_{y∈A} Z_{t,y}=0}; q_x(A)=P_x(E(A)) starts with a single particle of type x. Equivalently E(A) says that only finitely many generations contain an A individual. Its complement is S(A). Global extinction is E(𝒳_d) and partial extinction is ⋂_y E({y}), with vectors q and q̃ respectively. Partial extinction allows indefinitely many births at types that change over time.

Daniela Bertacchi, Peter Braunsteins, Sophie Hautphenne and Fabio Zucca, [*Extinction probabilities in branching processes with countably many types: a general framework*](https://alea.math.cnrs.fr/articles/v19/19-12.pdf), ALEA 19 (2022), 311–338, [preprint](https://arxiv.org/pdf/2011.10071), Theorem 2 and Corollary 4, give the event criterion used to compare vectors. A positive P_x(S(A)∩E(B)) for one starting type implies q_y(A)<q_y(B) for some starting type y. Mutual witnesses give incomparability.

## Result

The construction in [Proof.tex](Proof.tex) gives exactly five vectors for nonempty subsets, with partial extinction among them, and exactly six with the empty-set vector. Representatives are the full strip, the entire first phase, the odd levels of the second phase, the entire second phase, a singleton, and the empty set. The [research log](Research_Log.md) gives the separate baseline and literature check.
