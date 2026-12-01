# Sharp two-date arithmetic Asian-call bound

The finite-grid coefficient is **1/4**. For every nonnegative probability
coupling `p` with a feasible martingale reference `f` for the same quotes,
`F05.Repair.two_date_asian_call_bound` gives a martingale probability coupling
`q` with those quotes and
`twoDatePrice y s K p - twoDatePrice y s K q ≤ totDefect y s p / 4`.

## From the table to the pricing statement

Choose one row label `i` per first-date price `s i` and one column `j : Fin N`
per terminal price `y j`. The terminal map has type `ℕ → ℝ` for compatibility
with the repair API. Its values on indices at least `N` are arbitrary. Cell
`p i j` is the joint mass of those two prices. `Admissible w ν p` gives
nonnegativity and the quoted row and column masses. The explicit mass
assumption is `∑ i, rowTot p i = 1`.

The payoff is `max ((s i + y j) / 2 - K) 0`, and `twoDatePrice` sums it
against the joint masses. The signed moment in row `i` is
`∑ j, p i j * (y j - s i)`. On a positive-mass row this is the conditional
mean increment times the row mass. A zero-mass row contributes zero.
`totDefect` sums the absolute row moments, giving the pricing residual
D₀. `Feasible y s w ν q` also sets those row moments to zero. The exact
martingale upper value dominates the expectation under the witnessed `q`,
so the same bound holds against that value.

The result accepts all real strikes and arbitrary finite price grids. Feasibility
is supplied by the reference table. There is no uniform lower bound on a
grid gap or a positive mass, and no convex-order slack hypothesis.

## Binary sharpness

`F05.Repair.two_date_binary_certificate` verifies the uniform quotes on
`{ε, 1−ε}` and `{0, 1}` for every `0 < ε < 1/2`, at strike `1/2`.
The feasible table is unique. The matching table has residual `ε` and
signed price excess divided by residual equal to `(1−2ε)/4`.
`F05.Repair.two_date_no_smaller_coefficient` turns the ratio into a strict
counterexample for every smaller real coefficient, against every feasible
martingale table for its quotes.

The [proof note](Proof.pdf) gives the mathematical argument. The
[compiler transcript](Compiler_Transcript.txt) contains the exact Lean
types and axiom reports. The scope is the two-date arithmetic-call witness
and its optimal universal coefficient.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and put its `lake` and
`lean` launchers on your PATH. From the repository root, run

```sh
F05/gpt_v3/lean/verify-two-date.sh
```

The script copies the new modules and the original repair dependencies into
an external temporary project and uses the pinned Lean 4.36.0 and Mathlib
v4.36.0. Lake can reuse its build files if you pass a scratch directory
outside synced Documents, for example `"$HOME/lean/f05-two-date"`.
