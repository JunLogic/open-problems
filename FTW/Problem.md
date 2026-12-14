# FTW — Reward sensitivity in an observable feedback queue

Mark Fackrell, Peter Taylor and Jiesen Wang, [*Strategic Customer Behavior in
an M/M/1 Feedback Queue*](https://arxiv.org/abs/2102.07644v2),
[§3, (3.1) and Theorem 3.1](https://arxiv.org/pdf/2102.07644#page=7),
[Paradox 5.1 and the conjecture on the following page](https://arxiv.org/pdf/2102.07644#page=18).
Use the numbering of arXiv v2.

Consider the N-case with Poisson rate λ, exponential service rate μ, success
probability q and unit sojourn cost. A failure sends the customer to the back
of the FCFS queue. Nobody reneges. At threshold x=m+p arrivals join surely in
positions 1 through m, with probability p in position m+1 and never higher.
Write w(i,j;p) for the expected remaining sojourn time in position i of j,
with m and all three queue parameters fixed. In particular w(m+1,m+1;0)
includes a tagged deviation.

For m ≥ 1 write β_m=w(m+1,m+1;0) and α_{m+1}=w(m+1,m+1;1).
For β_m < R < α_{m+1}, Theorem 3.1 gives the mixed threshold m+p(R)
where w(m+1,m+1;p(R))=R. Is the payoff R−w(m,m;p(R)) strictly decreasing
throughout that interval? Reproduce m=1,2, decide m=3 and seek a general
resolution. This is a position-specific question. The stationary average
and the model with reneging are separate problems.

Use λ,μ>0 and 0<q<1. No traffic condition is needed for finite thresholds.
At q=1 or λ=0 the mixed interval is empty. At q=0 the required successful
departure never occurs.
