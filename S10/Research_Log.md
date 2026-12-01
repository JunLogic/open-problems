# S10 research log

## Existing result

The four-trial minimax regret lies in [0.100139914728630, 0.100139914728631]. The exact certificate bounds all parameters and all admissible policies.

The four-trial proof is available in LaTeX and Python. A Lean formalisation of that case remains open in this package.

From the repository root run

```sh
python3 S10/four_trials.py
python3 verify.py S10
```
