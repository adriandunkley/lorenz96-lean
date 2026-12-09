# BootLoops register: Lorenz-96 mean-state bound

Written 2026-12-09, before any confirmatory run. The hash of this file and of the validation
code is recorded in `FREEZE.json`. Changes after the freeze go in `AMENDMENTS.md`.

## What was done before the freeze (development, not evidence)

* Candidate search and literature review (`CANDIDATES.md`).
* One exploratory script, `exploratory_quick.py`: rings N = 4, 5, 8, 12, 36, 40, fourteen values of
  F, one start each, seed 0. It suggested the bound and the value -1/2 on even rings.
* The Lean development was written and compiled (76 theorems). Two pipeline checks were run on
  it: a false constant (1 in place of 9/8) fails to compile, and the audit rejects a `sorry`.

## Formal claims (Lean 4, Mathlib; checked by the kernel, not by the runs below)

F1. `-2 C0 <= C1 - C2 <= (9/8) C0` on every ring, as sum-of-squares identities.
F2. Every solution: `|x(t) - F|^2 <= exp(-2 mu t) |x(0) - F|^2`, mu = 1 - 9F/8 (F >= 0),
    mu = 1 + 2F (F <= 0). Convergence and uniqueness of the equilibrium for -1/2 < F < 8/9.
F3. Absorbing ball: `C0(t) - N F^2 <= exp(-t) (C0(0) - N F^2)`.
F4. Exact mean and energy budgets over [0, T].
F5. Finite-time inequalities for the space-time mean m_T (energy, upper, lower), with explicit
    O(1/T) constants.
F6. Every limit point M of m_T: min(F, 8/9) <= M <= F (F >= 0); F <= M <= max(F, -1/2) (F <= 0).
F7. For F <= -1/2 and an even ring there is a steady solution with mean exactly -1/2.
F8. cos(theta) - cos(2 theta) < 9/8 at every rational multiple of pi (Niven).

## Paper-only claim (not formal)

P1. N-exact refinement: with lam+(N) = max over m = 1..N-1 of cos(2 pi m/N) - cos(4 pi m/N) and
    lam-(N) the minimum, F1, F2, F5, F6 hold with 9/8 -> lam+(N) and -2 -> lam-(N). Hence
    Fc+(N) = 1/lam+(N) and Fc-(N) = 1/lam-(N) replace 8/9 and -1/2. Proof: discrete Fourier
    transform (the matrix is circulant).

## Confirmatory numerical claims (run once after the freeze; seed 1996)

Integrator: SciPy DOP853, rtol 1e-10, atol 1e-12; time integrals carried as extra state
variables. Rings N in {4, 5, 6, 7, 8, 12, 20, 36, 40}.

N1. Sum-of-squares identities, exact rational arithmetic: 0 failures in 2,000 random rational
    vectors (rings 1..12 and three permutations that are not single cycles).
N2. Top and bottom eigenvalues of the symmetric circulant equal lam+(N), lam-(N) to 1e-12 for
    N = 1..64; lam+(N) < 9/8 for all of them; lam-(N) >= -2 with equality iff N even.
N3. Decay: F in {-0.45, -0.3, -0.1, 0.2, 0.5, 0.8, 0.88}, 3 starts each, t in [0, 30]:
    `|x(t) - F|^2 <= exp(-2 mu t) |x(0) - F|^2 (1 + 1e-6) + 1e-18` at all 301 sampled times.
N4. Absorbing bound F3 holds at all sampled times in every run of N6 (tolerance 1e-6 relative).
N5. Budget residuals (both identities), divided by N T, below 1e-7 in every run of N6.
N6. Finite-time inequalities F5 (three of them) hold in every run: F in
    {-8, -4, -2, -1, -0.75, 0.9, 1, 1.2, 1.5, 2, 3, 4, 6, 8, 12, 16}, 2 starts, T = 400.
    Tolerance 1e-7 N T. 288 runs.
N7. N-exact mean bound P1 on the same runs: m_T >= min(F, Fc+(N)) - 5/T for F > 0 and
    m_T <= max(F, Fc-(N)) + 5/T for F < 0 (5/T covers the boundary terms; the explicit constant
    is checked run by run).
N8. Two-valued equilibria: residual <= 1e-12 and mean = -1/2 to 1e-12 for N in {4, 6, ..., 40},
    F in {-0.5, -1, -3, -10}.

## Descriptive measurements (reported, no pass or fail)

D1. Long-time mean on even rings for F in {-0.8, -1.5, -3}.
D2. m_T - Fc+(N) just above onset, N = 36 and 40, F in {0.95, 1.0, 1.2, 1.5, 2}.
D3. Mean against F for N = 40, F from 0 to 16 (figure).

## Controls with broken twins (each twin must fail)

K1. Constant 1 in place of 9/8: the claim "m_T >= min(F, 1) - 5/T" must be violated in at
    least one run of N6.
K2. Wrong model (advection `(x_{k+1} - x_{k-2}) x_{k+1}`): energy-budget residual above 1e-3.
K3. Coefficient 1/3 in place of 1/2 in the upper identity: fails in exact arithmetic.
K4. A planted wrong number in the paper's generated macros is caught by the text checker.
K5. Lean: false constant does not compile; audit rejects `sorry` (run before the freeze).

## Independent recount (run once, after N1-N8)

`recount.py`: own fixed-step RK4 (h = 0.002), trapezoid quadrature from stored samples, no code
shared with `numerical_check.py`. Subset: N in {5, 8, 40}, F in {-2, 1.2, 4, 8}, T = 200.
Agreement of m_T with the main run of the same start: 1e-4 for non-chaotic cases; for chaotic
cases only the inequalities are compared. All three inequalities must hold (tolerance 1e-4 N T).
