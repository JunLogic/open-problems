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
