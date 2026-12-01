# Research log

## 2026-12-02 — First rigorous milestone

Let a countable set of independent transmitters each contribute at most one
point to the window. Write p_x for their detection probabilities,
λ = Σ p_x in (0,∞), m = sup p_x, and Q = Σ p_x². Compare the observed
point process N with a Poisson process Π of the exact intensity of N.

Couple each Bernoulli(p_x) count to a Poisson(p_x) count maximally.
Their count TV distance is p_x(1-exp(-p_x)) ≤ p_x²: the only positive
difference of Bernoulli minus Poisson masses is at count one. Give the
Poisson count independent marks with the conditional observed mark law of
transmitter x and share the mark when both counts are one. Independent
couplings, the union bound, and Poisson superposition give TV ≤ Q.
Both total counts are finite almost surely since their expectations are λ.

For finite initial sets the probability of no detections is the product
of the factors (1-p_x). Continuity of probability from above gives the
infinite product. If m < 1, set D = Σ[-log(1-p_x)-p_x]. The log series
gives Q/2 ≤ D ≤ Q/2 + mQ/[3(1-m)], so the log of the infinite product
is -λ-D and TV ≥ exp(-λ)(1-exp(-D)). If some p_x=1, the product is zero.
When λ is fixed and m tends to zero, Q ≤ λm and the void-event discrepancy
is exp(-λ) Q/2 (1+O_λ(m)). This uses
0 ≤ D-(1-exp(-D)) ≤ D²/2. Thus Q gives the order of actual process TV.

Keeler, Ross and Xia's Theorem 2.2 already gives two-sided bounds in Q
using the count approximation of Barbour and Hall for its lower bound.
The void calculation provides a direct proof for the calibrated regime.

## Candidate comparison

Try positive continuous Weibull and lognormal power gains with the same
standard deviation of log gain and an exact scalar calibration of λ.
Write K(r) for the lattice ball count. Tonelli turns Q into the expected
ball count at the smaller of two independent detection radii. This
recasts the infinite geometric tail as a moment of the minimum.

## Proved comparison

Use the translated square lattice with nearest radius sqrt(2)/2, receiver
at the origin, exponent β > 2, window (0,1] in inverse received power,
and target mean λ > 0. Let δ = 2/β. At common log-gain standard deviation
σ, set b = sqrt(6) σ/π and n = δb. The unit δ-moment gains are
E^b/Γ(1+n)^(1/δ) for E exponential of rate one and
exp(σZ - δσ²/2) for Z standard normal. Calibrate by scalar c separately.
The exact calibrated scalars tend to (λ/π)^(1/δ).

Under radius-squared weighting, the minimum of two independent Weibull
draws is represented by a Gamma(n+1, rate 2) exponential variable before
the power transform. Its ratio to n converges in probability to 1/2,
which exceeds the threshold 1/e from Stirling's formula. The tilted
radius escapes, so Q_W ~ λ 2^(-n). The corresponding tilted one-draw
radii escape for both families, justifying exact mean calibration by a
squeeze around the continuum scale.

In the Gaussian pair calculation, the average and difference coordinates
separate. Under the tilt, the centered average is standard normal and the
absolute difference tends to zero. The log-radius divided by σ has a
centered normal limit. If the limiting log-radius is negative, the
receiver's positive distance to the nearest site makes the ball count
zero. The weighted geometry factor consequently tends to 1/2. The
continuum pair moment is 2Φ(-δσ/sqrt(2)), so
Q_L ~ λ Φ(-δσ/sqrt(2)) ~ λ exp(-δ²σ²/4)/(δ sqrt(π) σ).

The nearest-transmitter probabilities vanish since each unweighted gain
tends to zero in probability and the calibration scales converge.
The bound K(r) ≤ 4πr² controls all radii and gives summability.
Finite annuli have vanishing contribution to the tilted expectations.
No finite lattice cutoff or simulation enters the proof.

## Source check

- Keeler, Ross and Xia, arXiv:1411.3757 §5 poses this question.
  Theorem 2.2 already gives two-sided TV bounds in Q, Proposition 2.6
  gives the first-moment ball-count formula, and Theorem 1.1 with
  Remark 1.2 gives a lognormal Poisson limit under asymptotic homogeneity.
- Keeler, Ross, Xia and Błaszczyszyn, arXiv:1604.02986 Theorem 1
  restates the two-sided bound. Sections III-D and IV-A discuss
  lognormal and Rayleigh examples and changing the window or network
  while controlling detections. The Rayleigh scale-to-zero example
  has vanishing mean. Theorem 3 bounds errors for strongest signals.
- Błaszczyszyn, Karray and Keeler, arXiv:1409.4739 Theorems 7 and 10
  give weak convergence and marked distance asymptotics with large
  lognormal variance. Ross and Schuhmacher, arXiv:1606.05825 Theorem 2.3
  and §5 give convergence and quantitative approximation with
  correlated lognormal shadowing.
- Targeted searches combining the paper titles with Weibull, lognormal,
  lattice and total variation found no statement of this equal-spread,
  exact-mean two-law comparison or of the lognormal half-factor.
  Priority remains open to author feedback.

## Verification scope

Run `python3 verify.py W01` from the aggregate repo. It compiles
`Proof.lean` with Lean 4.19.0/mathlib, checks for unproved declarations
in the Lean transcript, and rebuilds the illustrated eight-page proof. The principal
Lean theorems are:

- `WirelessFading.void_product` proves the countable product formula
  and the two-sided log remainder for a summable detection profile,
  given a uniform upper bound below one.
- `WirelessFading.exp_void_remainder` proves the exact quadratic
  estimate for converting the log deficit into a void probability.
- `WirelessFading.exact_calibration_limit` proves the monotone squeeze
  for calibrated scales once the pointwise limits of the mean curves
  are established.
- `WirelessFading.calibrated_error_ratio` proves the Gaussian versus
  exponential error separation from explicit eventual rate bounds
  on real functions.

Lean checks these lemmas with only the standard axioms listed in
`Verification_Rerun.txt`. The written proof also supplies the
point-process construction and coupling, the lattice estimates, and
the calculations and limits that establish the two families' rate
bounds for use in the formal lemmas. These steps remain to be
formalized before an end-to-end Lean proof.

## Paragraph for Keeler

In §5 of *When do wireless network signals appear Poisson?*, you,
Nathan Ross and Aihua Xia asked whether some fading laws make the
propagation process substantially closer to Poisson on a fixed
transmitter configuration. I worked out a comparison on one square
lattice at a fixed receiver, path-loss exponent and detection window.
I matched lognormal and Weibull gains by the standard deviation
of log gain and calibrated both to the same exact expected count.
Against the Poisson process with its own exact intensity, the
lognormal process has a total-variation error that is little-o of
the Weibull error as the common log-gain spread grows. The squared
detection sums have Gaussian and exponential decay, respectively,
and the empty-window event gives a matching-order lower bound in
each case.
