# B02 · Corners of projected branching-process fixed-point sets

Test the geometric clause of Braunsteins and Hautphenne, *The probabilities of extinction in a branching random walk on a strip*, J. Appl. Probab. 57 (2020), 811–831, [DOI](https://doi.org/10.1017/jpr.2020.35).

The [accepted manuscript, §5, Conjecture 5.1](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/32fc7842-1467-5b5e-94b3-63354b015dd1/content#page=25) and [arXiv version, §5, Conjecture 1](https://arxiv.org/pdf/1805.07634#page=22) put the geometric implication in the direction “nondifferentiable boundary point implies projected extinction vector.” The wording leaves the reverse implication unstated. The introduction refers to finite-dimensional projections. Section 4.3 defines the coordinate projection onto a level, and §5 plots the two coordinates of level zero. The construction targets that specific projection.

The conjecture is proposed for irreducible countable-type multitype Galton–Watson processes. The model is also a two-phase block lower Hessenberg process. The regularity assumptions (A1)–(A3) are used for the separate global-extinction criterion in Theorem 3.1. The target is a corner on the boundary of a planar region with interior.

## Result

The [proof](Proof.tex) gives a corner at (5/8, √4003−63) on the true level-zero projection. Its two boundary branches have different tangents. Every extinction vector has binary limiting coordinates along the two phases, while every lift of the corner has a sum of phase limits strictly between zero and one.

The strengthened exclusion is an open strip around the corner. Exactly
four extinction vectors occur, with distinct projected points. The
formalisation now includes the one-sided derivatives and both monotone
limits of finite-window avoidance probabilities.
