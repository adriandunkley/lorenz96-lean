# lorenz96-lean

Lean 4 proofs and numerical validation for the paper

> Adrian Dunkley, *Bounds on the time-averaged Lorenz-96 state and their formalization in Lean 4* (2026).
> [Paper PDF](paper/main.pdf) · [LaTeX source](paper/main.tex)

The Lorenz-96 model on a ring of `N` sites is

    x_k' = (x_{k+1} - x_{k-2}) x_{k-1} - x_k + F.

Write `m_T` for the average of `x_k(t)` over all sites and over `0 <= t <= T`.

## What is proved

| Result | Statement | Lean name |
|---|---|---|
| Spectral bound | `-2 C0 <= C1 - C2 <= (9/8) C0`, as sum-of-squares identities | `upper_identity`, `lower_identity`, `corr_le`, `neg_le_corr` |
| Global stability | `‖x(t) - F‖² <= exp(-2 μ t) ‖x(0) - F‖²`, `μ = 1 - 9F/8` for `F >= 0`, `μ = 1 + 2F` for `F <= 0` | `stable_of_nonneg`, `stable_of_nonpos`, `tendsto_uniform`, `equilibrium_unique` |
| Energy bound | `C0(t) - N F² <= exp(-t) (C0(0) - N F²)` | `absorbing`, `C0_le_max` |
| Exact budgets | mean and energy budgets over `[0, T]` | `mean_budget`, `energy_budget` |
| Finite-time bound | three inequalities for `m_T` with `O(1/T)` boundary terms and explicit constants | `energy_finite`, `upper_finite`, `lower_finite`, `*_explicit` |
| Mean-state bound | every limit point `M` of `m_T`: `min(F, 8/9) <= M <= F` for `F >= 0`; `F <= M <= max(F, -1/2)` for `F <= 0` | `mean_limit`, `mean_bounds_of_nonneg`, `mean_bounds_of_nonpos` |
| Sharpness | for `F <= -1/2` and an even ring there is a steady state with mean exactly `-1/2` | `exists_mean_neg_half_ring` |
| Strict bound on ring modes | `cos(rπ) - cos(2rπ) < 9/8` for rational `r` (Niven) | `symbol_lt_of_rat` |
| Textbook form | on `ZMod N` the abstract model is the system above | `isSolution_ring_iff` |
| Well-posedness | every initial state has exactly one solution on `[0, ∞)`; the solutions form a semiflow | `exists_solution`, `IsSolution.eqOn`, `wellposed`, `flow`, `flow_add` |
| Limit points exist | `|m_T| <= (N + R) / (2N)`; every sequence of positive times tending to infinity has a subsequence on which `m_T` converges | `abs_meanT_le`, `exists_limit_point` |
| Main theorems without hypotheses | the mean-state bound and global convergence for the trajectory through any initial state | `flow_mean_bounds_of_nonneg`, `flow_mean_bounds_of_nonpos`, `flow_tendsto_uniform` |

108 theorems, 14 definitions, 1,496 lines. No `sorry`, no added axioms, no `native_decide`.
`Audit.lean` and `AuditExistence.lean` fail the build unless each of the 106 public theorems
depends only on `propext`, `Classical.choice` and `Quot.sound`. Each of the seven modules also
passes `leanchecker` (run them one at a time; together they need more than 6 GB of memory).

## What is not formalized

* The exact thresholds for a fixed ring and convergence at a finite threshold. The paper
  obtains the constants by diagonalizing a circulant matrix. `validation/numerical_check.py`
  checks the constants and related mean bounds numerically.
* The rotating-wave heuristic for sharpness when `F > 0`.

## Build

    lake exe cache get      # prebuilt Mathlib
    lake build Lorenz96 Audit AuditExistence

Toolchain: Lean 4.37.0-rc2, Mathlib `v4.37.0-rc2` (see `lean-toolchain`, `lake-manifest.json`).

## Validation

    pip install numpy scipy sympy matplotlib
    python validation/symbolic_check.py     # 48 identities (SymPy)
    python validation/numerical_check.py    # registered claims N1-N8, controls K1-K3 (about 12 min)
    python validation/recount.py            # independent recount (own RK4, no shared code)
    python validation/make_figures.py       # figures of the paper
    python paper/make_numbers.py --check    # the paper's numbers match results.json
    python bootloops/verify_freeze.py       # frozen files unchanged

The paper is at version 6. `bootloops/AMENDMENTS.md` records what changed after the runs.

The claims, tolerances and controls were written and hashed before the confirmatory runs:
`bootloops/REGISTER.md`, `bootloops/FREEZE.json`. Outcome: `bootloops/RESULTS.md`.

## Tests for emulators

`validation/emulator_checks.py` takes a sampled trajectory and returns two budget residuals
and three finite-time margins. For an exact continuous trajectory, the residuals are zero
and the margins are non-negative. The sampled estimates include quadrature error. The
helper also returns the long-time interval for comparison with the sampled mean.

    from emulator_checks import climate_checks
    report = climate_checks(X, dt, F)    # X[i, k] = x_k(i * dt)

## Layout

    Lorenz96/Basic.lean       model, correlation sums, energy conservation by advection
    Lorenz96/Spectral.lean    the two sum-of-squares identities, the symbol, Niven
    Lorenz96/Stability.lean   global stability, uniqueness, absorbing ball
    Lorenz96/Climate.lean     budgets, finite-time inequalities, limit points of the mean
    Lorenz96/Sharp.lean       explicit solutions, sharpness for F <= -1/2, the ring ZMod N
    Lorenz96/Existence.lean   global existence and uniqueness, the semiflow
    Lorenz96/Main.lean        limit points exist; the main theorems for any initial state
    Audit.lean                axiom audit (files frozen with the register)
    AuditExistence.lean       axiom audit of Existence and Main
    validation/               symbolic and numerical checks, recount, figures, emulator tests
    bootloops/                register, freeze hashes, outcome, exploratory script
    paper/                    LaTeX source, generated numbers, figures

## Licence and citation

Apache 2.0 (`LICENSE`). Citation data: `CITATION.cff`.
