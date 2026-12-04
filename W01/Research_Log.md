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

## 2026-12-04 — Lean formalisation progress

The principal audit target is the theorem in `Proof.tex` for every
`β > 2` and `λ > 0` on the translated square lattice. The families
are indexed by real `σ > 0`, the observation window is `(0,1]`, and
the two errors use their own exact intensity measures. The written
statement retains the leading constants, both equivalents for the
lognormal squared detection sum, existence and uniqueness of both
calibrations, and the total variation ratio.

The lattice proof uses the integer floor in each coordinate to tile
Euclidean space by unit cells. It applies the two-dimensional ball
volume formula with the exact cell radius `√(1/2)`. Tonelli then
counts every site for one draw and for the minimum of two independent
draws. No truncation of the lattice enters those identities.

For the Weibull limit, the Lean proof uses a real-shape Gamma
bound instead of interpolating integer Stirling asymptotics. It
maximises `t^n exp(-0.9t)` using `log x ≤ x - 1`, leaves
`exp(-0.1t)` to integrate, and bounds the tilted probability below
`9n/20` by the variance. Above that threshold the log radius grows at
least linearly in `n`. These bounds suffice for the expectation of
the lattice factor to tend to one for both rates. The lognormal
pair proof uses the fixed reference measure of a standard normal
and a rate-one exponential after the substitution `J = u/a`. Its
bounded residual weight tends to one. The limiting sign of the
normal coordinate gives the factor one-half. Dominated convergence
also gives the Gaussian tail equivalent after the same substitution
in the upper tail integral.

The stochastic development uses mathlib's countable product measure
and the evaluation sigma algebra on measures. The count coupling
places each positive Poisson count with a Bernoulli detection and
splits the count-zero atom. The mark sequences are shared when the
counts agree. This gives the total variation upper bound between
the two explicit marked superposition laws.

### Lean statement audit

| Written claim | Checked in Lean | Remaining connection |
| --- | --- | --- |
| Square lattice geometry, first and squared detection sums | `ballCount_bounds`, `geometryFactor_bounds`, `geometryFactor_limit`, `lattice_detection_sum`, `lattice_squared_detection_sum` | Substitute and normalize the two concrete gain laws in the lattice integrals. |
| Independent finite observation process and exact intensity | `fading_process_finite_and_intensity` constructs the process and verifies the intensity on measurable subsets of `(0,1]` for a positive gain law with the stated finite radius moment. | Discharge positivity and finiteness for the concrete input measures when applying the process theorem. |
| Two-sided total variation comparison | `countCoupling_mismatch` and `marked_superposition_tv_upper` prove the explicit marked coupling bound. `fading_process_void` instantiates the independent void product for the observed process, and `totalVariation_void_lower` gives the lower constant `exp(-λ)/4` when `q ≤ 1`. | Identify the Bernoulli marked marginal with the fading law and prove that the Poissonized marginal has independent Poisson counts on disjoint sets with the exact intensity. The first-order expansion of the void discrepancy is recorded in the write-up. |
| Weibull single and pair moments and escape | `exponential_power_moment`, `weibullTilt_moments`, `weibullTilt_variance`, and `weibull_tilted_geometry_limit` verify the real-shape calculations and the lattice factor limit. | Identify the exponential minimum law in the detection integral and combine the normalization and calibrated scale to obtain the stated equivalent for `q_W`. |
| Lognormal single and pair asymptotics | `normal_density_tilt`, `normal_folded_half_tilt`, `lognormal_single_geometry_limit`, `lognormal_pair_geometry_limit`, and `normalTail_mills_limit` verify the density calculations, lattice factors, and Gaussian tail constant. | Prove the rotated Gaussian pair law and the weighted change of variables for the original lattice integral, then obtain the two stated equivalents for `q_L`. |
| Equal log-gain spread and exact calibration | `lognormalGain` and `weibullGain` encode the written formulas. `exact_calibration_exists_unique` and `exact_calibration_limit` verify general calibration steps. | Prove the log-gain variances, including the Weibull log-exponential variance, and instantiate calibration with the actual site probabilities and their pointwise mean limits. |
| Final ratio | `calibrated_error_ratio` verifies the comparison once the two process error bounds have been derived. | Assemble the preceding law identifications and calibrated detection rate equivalents to prove the ratio for the actual process laws. |

The audit found no mathematical error that changes the written theorem.
The end-to-end theorem remains unformalised. Run `python3 verify.py W01`
from the aggregate repository. `Verification_Rerun.txt` records
the Lean 4.19.0/mathlib build and the principal declarations'
dependencies on `propext`, `Classical.choice`, and `Quot.sound`.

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
