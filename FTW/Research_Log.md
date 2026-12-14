# FTW research log

## 15 December 2026 · Exact reversal at the first open index

The first-step equations in arXiv:2102.07644v2, p. 7, have arrival rate
λ below level m, λp at m, zero above m after removing self-loops. The
mixed-equilibrium indifference in Theorem 3.1 turns the target into the
adjacent gap w(m+1,m+1)−w(m,m). A floating-point search differentiating
the linear system first suggested a reversal at m=3, λ=μ=1, q=0.99 near
p=0. Small positive λ/μ gives a larger effect. No floating-point sign is
used in the conclusion.

Run `python3 FTW/reproduce.py` at the repository root. Fraction elimination
on the original uniformised equations, with every row substituted back,
checks the two endpoint rewards, the two interior rewards in increasing
order and the strict ordering of joining costs including the deviation at
position 5. For (λ,μ,q)=(1/5,1,24/25), p=1/200 then 1/100, the payoff
increases by 788389933644549243520/1416922097012398855910951362093.
At p=0 the extra level m+2 is immaterial and may be discarded. The first
checkpoint relies on the published equilibrium characterization.

## Independent check and source audit

Run `python3 FTW/audit.py`. This second calculation works by service
completions. Descending in population within each iteration sums out
arrivals before the next service. The tag is served within five completions
whenever still present, so the omitted expected service count is at most
5(1−q)^11/q after 55 completions. Since μ=1 and the server is busy until
departure, service count and time agree in expectation. The errors are
one-sided, so the payoff difference needs twice this error. The independent
interval is (5.56405,5.56415) × 10^−10. Both reward comparisons to the
boundary and all diagonal orderings also survive this error.

The [journal article](https://doi.org/10.1007/s11134-021-09693-z) appeared
in *Queueing Systems* 97 (2021), 223–259. The theorem numbering here is from
the explicitly requested preprint. [Wang's thesis, §5.5](https://rest.mars-prod.its.unimelb.edu.au/server/api/core/bitstreams/5d863916-5934-537b-82f3-51f814da0c10/content#page=133)
also records the open extension. [Taylor and Wang on general payoffs](https://arxiv.org/abs/2507.11263)
consider other payoff criteria. A search by paper title, author names,
feedback queues, Paradox 5.1 and payoff monotonicity, including forward
citations indexed by [OpenAlex](https://api.openalex.org/works?filter=cites:W3138710550),
Semantic Scholar, OpenCitations and RePEc, found no resolution. Coverage
is incomplete. This is a novelty check, not a claim of priority.

## Lean statement audit

Run `python3 verify.py FTW` in the aggregate repository. Time uses
a=λ/μ, q is success, p is a probability (not the full threshold), and
`reward` and `payoff` divide the time by the physical μ. Every a,μ>0
represents some λ=aμ. The state (i,j) includes the tag in j. The level
m+2 tests joining above the mixing position. It cannot feed lower levels.

* `cost_limit`, `W_rows` and `rows_unique` give convergence of costs up
  to a finite number of uniformised events, the exact equations and the
  unique values on valid states. No inverse positivity is presumed.
* `W_continuous`, `marginal_strict`, `mixed_of_p`, `unique_mixed` and
  `paradox_iff` prove the two-way reduction on the entire open mixed
  interval. `Mixed` requires all joining signs through m, indifference
  at m+1, and a strict balk sign for m+2. This proves the mixed branch
  within the selected threshold range. No global assertion about
  arbitrary strategies is needed.
* `gap_one_eq`, `gap_two_eq` and `paradox_one_two` recover the two
  published cases directly. `Three.reversal` proves the two exact interior
  rewards, all best responses, reward order, and the exact payoff gain.
  `Three.counterexample` negates the universal assertion at these rates.
  The rational endpoint values in the table are independently checked by
  Python. Lean uses strict reward monotonicity for both endpoint inequalities.
* Lean starts at FTW's discrete uniformisation. The construction from
  independent exponential clocks, the identification of the limit with
  continuous-time expectation, and robustness under joint parameter changes
  are paper arguments. The independent truncation audit is not needed by
  Lean. The proof uses only the standard axioms listed in the transcript.

## Parameter classification for m=3

Eliminating the six differences, rather than the original ten variables,
gives a quadratic over a cubic. After clearing the two denominators and
the secant length, the only sign-indefinite coefficient is the constant.
The quantity C₀ + a C₁ is also positive, which forces the peak to be
interior whenever C₀ is negative. Thus a fixed pair (λ/μ, q) either gives
the claimed strict fall or a strict rise followed by a strict fall.
There is no lower traffic bound or restriction to near-deterministic
service success in this test.

Run `python3 FTW/classify.py` with SymPy (workspace interpreter
`../.tools/python/bin/python`). It constructs both determinants,
reproduces the certificate on page 3 and brackets the peak for the
rational example. In Lean, `Three.gap_formula` derives the rational
expression by combining six equations, `Three.signed_gap` checks the
sign test for any pair, `Three.turning_point` proves both monotonicity
intervals, and `Three.classification` proves the iff. The repeated
coefficient symbols nᵢ and dᵢ are explicit polynomials in Lean, so
the proof does not import an evaluated symbolic determinant. The
determinant notation, numerical peak bracket and printed coefficient
counts are separately checked in Python.
