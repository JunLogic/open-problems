# E01 research log

## Initial proof

Take (L=(N+1)B). With no arrivals over a block of length (L), finish
any current trip and use at most (N) more trips, since each of them clears
one nonempty floor without replenishment. At the end the car is empty and
idle at ground. Independent Poisson increments give a geometric bound on
the first empty-ground hit. Regenerate at returns to empty ground after a
busy period, using the strong Markov property of the floor arrival processes.
A cycle includes the first-arrival idle time, whose mean is (1/sum_ilambda_i)
when the total rate is positive.

For a tag at floor (f), its current-trip eligibility depends on the
boarding gate. If it misses that trip, count at most (N-1) later trips
to other floors before the first one to (f). Each such trip must see an
older passenger on its target floor at dispatch and clears every older
passenger there at its gate. It cannot return to that floor before serving
the tag, since all later arrivals are younger. The tag’s own trip must be
counted through delivery, and the current-trip residual must be counted
separately.

## Source and model audit

- Larsen's poster (2023), “The model” and “Service policies”, gives
  floor-specific Poisson rates, fixed door and travel times, first-come
  selection, and a whole-floor batch for the unlimited policy. The
  finite-floor conjecture is in “Conclusions and conjecture”. Boarding,
  arrival and door events are not ordered there at the level of a
  simulation specification. Assume independent floor streams, immediate
  dispatch when free at ground, a nonpreemptive one-stop trip, and a
  full-floor gate at or after dispatch. A fixed tie rule handles exact
  coincidences. The assumption for the clock bound is one uniformly
  bounded cycle through ground readiness, with no passenger-count term.
  With one fixed door cycle at each end, this gives (2(Nc+a+b)).
- The poster's one-floor paragraph identifies a floor-queue reset but does
  not establish a periodic return to the empty-ground state: arrivals
  after the gate can refill the floor before ground delivery, and the car
  can simply remain idle between trips. The delivery and stability proofs
  use separate events. A queue-length vector alone omits server phase
  and the cross-floor arrival order needed at dispatch.
- Taylor's 2022 DOI resolves to the Springer subscription preview. Its
  bibliographic and contact details are available there. The text-mining
  fulltext/PDF endpoints returned the preview or an error, and OpenAlex,
  Unpaywall and a title/DOI search yielded no publicly accessible text.
  The note audits Larsen's poster and the supplied policy. Comparison to
  Taylor's full model remains open.

## Boundary cases and stability

For one floor, an arrival on the outward leg before the gate can ride the
current trip. An arrival just after that same gate misses it and, even
when no one else arrives, completes delivery after the residual plus an
entire fresh round trip. With (B) equal to that round-trip duration
(and delivery at trip completion), any strictly positive residual up to
ground delivery makes a (B) bound fail. An idle arrival has no residual.
For two floors, suppose the car is already returning from the tag's floor
and the other floor has an older waiter. The tag pays the current
residual, a trip to the other floor, and its own trip. Subsequent arrivals
can refill the other floor and yet cannot cause another trip there ahead
of the tag. For a quiet block, a residual trip may already have gated
its floor and left new work waiting there at the start of the block.
Hence the quiet-block count keeps all (N) floors after the residual.

Set (p=exp(-Lambda L)). On a grid of length-(L) blocks, if the first
hit exceeds (kL), each of the first (k) blocks failed to be quiet.
Integrating the geometric tail yields (L/p) for the mean hitting time.
Regeneration times are entries into empty ground after leaving it, to
avoid counting the holding interval as multiple cycles. At a first
arrival, the post-arrival marked Poisson stream is fresh, so the busy
part has the same bound. Actual cycles begin with an idle
(mathrm{Exp}(Lambda)) segment. For positive total rate these cycles
give an invariant occupation law and positive Harris recurrence, using
the point mass at empty ground as an irreducibility measure. Repeated
idle segments have infinite total occupation almost surely. The shared
quiet block couples two versions exactly and yields the stated
total-variation rate and uniqueness. For zero total rate every finite
initial state drains and stays empty. If all times are zero and service is
interpreted as instantaneous, each finite set of current customers is
cleared at the same time; one can also choose any positive upper bound
(B). Aggregate stationary counts have Poisson domination by the
pathwise delivery bound and convergence from empty.

## Literature comparison

- [Boxma, van der Wal and Yechiali (2008), §5](https://pure.uva.nl/ws/files/4345164/62889_295139.pdf)
  is the closest precedent. It dispatches to the queue with the oldest
  customer, with equal Poisson rates and i.i.d. exponential service in
  the main analysis. §5.1 derives a finite mixture of Erlang waits with
  at most (N-1) batches ahead of a first arrival, and obtains a
  stationary finite-source repairman model for every finite load.
  §5.3 treats a beginning gate and explicitly accounts for a class
  having a batch in service and another waiting. This is the same
  underlying batch-count mechanism; exponential durations do not give
  a deterministic elapsed-time bound. An elevator can gate after
  switch-in and then continue carrying passengers on its switch-out.
- [Van der Wal and Yechiali (2003)](https://doi.org/10.1017/S0269964803173044)
  explicitly model switch-in/out and local gating for unlimited batches.
  Their Hamiltonian tours choose a schedule per round. Larsen's rule
  picks anew after each trip according to the oldest passenger.
- [De Haan, Al Hanbali, Boucherie and van Ommeren (2009), App. D.3.1,
  equation (222) and following](https://fileserver-az.core.ac.uk/download/572088660.pdf#page=38)
  explicitly use an arrival-free interval to empty a time-limited
  polling system from a bounded set of queue lengths. The elevator has
  a uniform bound on clearing time over all finite initial queue sizes.
- [Aldous, Miyazawa and Rolski (2001), §3](https://www.stat.berkeley.edu/~aldous/Papers/me96.pdf)
  use empty-system regeneration for Poisson batch clearing. Their batch
  contains all jobs present at the start of service, with potentially
  size-dependent subadditive service time. Applying the result directly
  would require identifying a regenerative batch of work with the
  elevator's individual floor trips.
- [Perel and Yechiali, *On the Batch Size and the Busy Period in the
  Finite ‘Israeli Queue’*](https://www.math.tau.ac.il/~uriy/Papers/Batch-Size.pdf)
  obtain mean busy periods and transforms in a finite-group version
  with probabilistic group joining and exponential service.

The sources establish precedents for both ideas. The targeted search
(found via combinations of “oldest”, “unlimited batch”, “finite Israeli
queue”, “elevator”, and “no arrivals”) did not locate either of the two
explicit ((N+1)B) bounds for Larsen's own timing. This is a scoped
search result.

## Reproduction and scope

Run `python3 verify.py E01` from the aggregate repository. Lean checks
`LarsenElevator.tripCount`, `quietBlockTime`, `taggedTime` and
`geometricTail`. The first three take the abstract floor transitions
as hypotheses. The note derives those transitions from the dispatch
and gate rules, and establishes eventual pickup. The last theorem
checks the geometric induction given a one-block contraction.
The Poisson law, the application of its strong Markov property, and the
stationary-law claims are proved in the write-up using standard
probability results. The compiler transcript records the axioms.
