# Open Problems

Research notes, formal proofs, and exact-arithmetic certificates in
probability and statistics.

| Problem | Write-up | Formalisation and checks |
| --- | --- | --- |
| **B01** · Extinction vectors on a two-phase strip | [PDF](B01/Proof.pdf) · [Statement](B01/Problem.md) | [Lean](B01/Proof.lean) · [Exact checks](B01/reproduce.py) · [Research log](B01/Research_Log.md) |
| **B02** · A corner of a projected branching-process fixed-point set | [PDF](B02/Proof.pdf) · [Statement](B02/Problem.md) | [Lean](B02/Proof.lean) · [Plot](B02/Projection.png) · [Research log](B02/Research_Log.md) |
| **E01** · Unlimited-capacity elevator stability | [PDF](E01/Proof.pdf) · [Statement](E01/Problem.md) | [Lean](E01/Proof.lean) · [Research log](E01/Research_Log.md) |
| **FTW** · Feedback queue reward reversals for every m ≥ 3 | [PDF](FTW/Proof.pdf) · [Statement](FTW/Problem.md) | [Lean](FTW/Proof.lean) · [Exact check](FTW/reproduce.py) · [Independent audit](FTW/audit.py) · [Research log](FTW/Research_Log.md) |
| **P27** · Joint mixability and convex worst-pair costs | [PDF](P27/Proof.pdf) · [LaTeX](P27/Proof.tex) | [Lean](P27/JointMix.lean) · [Exact check](P27/reproduce.py) · [Lean output](P27/Verification_Rerun.txt) |
| **T01** · Grid-harmonic p-merging at five and seven inputs | [PDF](T01/Proof.pdf) · [LaTeX](T01/Proof.tex) | [Lean](T01/Hommel.lean) · [Exact check](T01/reproduce.py) · [Lean output](T01/Verification_Rerun.txt) |
| **S10** · Minimax last-success stopping at two, three, and four trials | [PDF](S10/Proof.pdf) · [LaTeX](S10/Proof.tex) | [Lean for two and three trials](S10/LastSuccess.lean) · [Four-trial certificate](S10/four_trials.py) · [Lean output](S10/Verification_Rerun.txt) |
| **W01** · Poisson approximation under matched lognormal and Weibull fading | [PDF](W01/Proof.pdf) · [Statement](W01/Problem.md) | [Partial Lean formalisation](W01/Proof.lean) · [Lean output](W01/Verification_Rerun.txt) · [Statement audit](W01/Research_Log.md#lean-statement-audit) |

## Start a research chat

Open this local project and ask “Solve S10 and produce Lean and PDF outputs.”
Use a problem code with a registered statement, or supply a new code and
its statement or source. The [research workflow](AGENTS.md) covers problem
lookup, exploration, proof checking and delivery. Each problem folder holds
its statement and research log. Run `python3 verify.py CODE` to rebuild its
Lean transcript and PDF. On a different machine, set `MATHLIB_DIR` to the
prepared mathlib checkout described below and install latexmk and pdfLaTeX.

## Reproduce the checks

From the repository root, run the exact checks with Python 3.

```sh
python3 FTW/reproduce.py
python3 FTW/audit.py
python3 P27/reproduce.py
python3 T01/reproduce.py
python3 S10/four_trials.py
```

With SciPy installed, `python3 S10/four_trials.py --optimise` also runs
the numerical grid search and refinement.

For Lean, install elan and use mathlib v4.19.0, which pins Lean 4.19.0.
The first cache fetch requires network access.

```sh
proofs="$PWD"
git clone --depth 1 --branch v4.19.0 \
  https://github.com/leanprover-community/mathlib4.git ../mathlib-open-problems
cd ../mathlib-open-problems
lake env lean --run Cache/Main.lean get Mathlib/Tactic.lean \
  Mathlib/Analysis/SpecialFunctions/Sqrt.lean \
  Mathlib/Analysis/SpecialFunctions/Pow/Real.lean \
  Mathlib/Topology/Order/Compact.lean \
  Mathlib/MeasureTheory/Integral/Bochner/Basic.lean \
  Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean \
  Mathlib/MeasureTheory/Measure/GiryMonad.lean \
  Mathlib/MeasureTheory/Integral/DominatedConvergence.lean \
  Mathlib/Analysis/NormedSpace/FunctionSeries.lean \
  Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean \
  Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean \
  Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean \
  Mathlib/Probability/ProductMeasure.lean \
  Mathlib/Probability/Distributions/Exponential.lean \
  Mathlib/Probability/Distributions/Gaussian.lean \
  Mathlib/Probability/Distributions/Poisson.lean \
  Mathlib/Probability/ProbabilityMassFunction/Constructions.lean
lake env lean "$proofs/FTW/Proof.lean"
lake env lean "$proofs/P27/JointMix.lean"
lake env lean "$proofs/T01/Hommel.lean"
lake env lean "$proofs/S10/LastSuccess.lean"
lake env lean "$proofs/W01/Proof.lean"
```

To build a PDF from its LaTeX source, run
`latexmk -pdf -interaction=nonstopmode Proof.tex` in the problem folder.

## Verification scope

- **B01** checks supporting lemmas and exact finite calculations. The written proof connects these to the infinite branching process.
- **B02** checks the offspring law, irreducibility, infinite projection, distinct tangents, and exclusion of every target set by two monotone limits of finite avoidance probabilities. [Lean output](B02/Verification_Rerun.txt)
- **E01** checks abstract trip-count and timing lemmas. The written proof supplies the probabilistic and model-specific arguments.

- **FTW** checks the uniformised queue, mixed equilibrium, the two published cases, a complete position-three [sign test](FTW/classify.py) and counterexamples for every m ≥ 3. [Lean output](FTW/Verification_Rerun.txt)
- **P27** checks the sharp optimum and both witnesses for the
  fixed-cardinality worst-pair problem on the specified finite support.
- **T01** checks the finite rejection comparisons, calibration and
  probability bounds. The two inclusion checks use Lean's compiled
  evaluation. The write-up connects the finite scores to strict
  improvement of the real-input merger.
- **S10** checks the two- and three-trial minimax results in Lean. The
  four-trial theorem uses a mathematical argument and an exact Python
  certificate for the finite enumeration and full-interval inequalities.

- **W01** checks the observation process and its intensity for a positive
  gain law with a finite radius second moment, the countable void calculation,
  the marked coupling bound, the square-lattice estimates, and the limits of
  the tilted lognormal and Weibull lattice integrals. Lean also checks the
  Gaussian tail equivalent and generic calibration lemmas. The connections
  from the gain laws to the tilted integrals, calibration of those laws, and
  the exact-intensity Poisson characterization remain open in Lean. The
  [statement audit](W01/Research_Log.md#lean-statement-audit) records the scope.

Arjun ([JunLogic](https://github.com/JunLogic)) initiated and directed the
research and worked through the original arguments. OpenAI's Codex
assisted in developing the proofs, formalising them in Lean, and
running the checks. Publication priority and external review remain open.
