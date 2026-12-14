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

## General result for every integer m ≥ 3

The first failed monotonicity argument compared the sensitivity of the
tag throughout level m with that at the last diagonal state. Within a
single level the sensitivity need not be monotone in position. The
successful alternative subtracts neighbouring population rows, putting
the admission boundary at distance d=0. As r=1−q tends to zero the
resulting array becomes triangular. Its first variation in b=ap at the
last diagonal vanishes. The shifted second variation K isolates one
positive source and errors two powers of a smaller at the target.
Scaling out the power of a at each state replaces path enumeration with
induction. This argument gives existence for every m. Its smallness
thresholds can depend on m, and the choice of r depends on a too.

The supplied Lean and written arguments both choose b₁=r² and b₂=2r².
Thus the gain is of order r⁵ for a fixed sufficiently small positive a,
with leading coefficient of order a^(m−2) as a tends down to zero.
These are ordered limits. There is no claim of uniform error in m.
The gain can be much smaller than the difference in either individual
sojourn time, explaining why ordinary numerical plots miss the effect.

### General statement audit

* The array operators in `Feedback.General` evaluate row i+1 at argument
  i. The arrays themselves use the paper's indices, with d=m−j.
  `vertical`, `raw_equation`, `V_eq`, `change_eq` and `gap_V` derive
  every perturbed equation and the payoff identity from the queue.
* `stable` obtains the limits without assuming an invertible perturbation.
  Given decay after scaling by r^(n+1), forward substitution in L proves
  decay with one fewer power. For V, multiplying by r² suffices by the
  barrier on W. For the divided difference of V, r² suffices since both
  V values have the same limit. `lim_P` and `lim_Q` then pass to the
  first-order quotient. The PDF uses analyticity for this step instead.
* `Yedge`, `Ydiff`, `Qedge`, `Kone` and `Kmore` perform the cancellation.
  `loss_limit` and `scaled_limit` show that the scaled losses have finite
  limits and the scaled K has a strictly positive limit respectively.
  `positive_coefficient` gives the sign and `asymptotic_gain` identifies
  the actual gap limit.
* `all_reversals` has nested right-neighbourhood quantifiers over a and
  then r. Its conclusion includes all smaller positive choices, every
  μ>0, two rewards inside the correct interval, strict reward order, both
  full mixed best-response predicates and a strict gain in physical units.
  `exactly_one_two` proves that the property holds at every admissible
  parameter triple if and only if the positive integer m is 1 or 2.
  Neither theorem takes a monotonicity, convergence or equilibrium
  hypothesis. The standard interpretation of the uniformised queue
  remains the external modelling step described above.
