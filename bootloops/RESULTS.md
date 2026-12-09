# Outcome of the registered runs (2026-12-09)

Order of events: register written; code and Lean sources hashed (`FREEZE.json`);
`symbolic_check.py` (48/48); `numerical_check.py` run once (all pass, 682 s);
`recount.py` run once (pass); figures; paper numbers generated from `results.json`.

| Id | Verdict | Measured |
|---|---|---|
| N1 | pass | 0 failures in 2,000 exact-arithmetic cases |
| N2 | pass | largest eigenvalue difference 1.8e-15; no ring up to 64 sites attains 9/8 |
| N3 | pass | 189 runs, no excess over the decay bound |
| N4 | pass | absorbing bound, no excess in 288 runs |
| N5 | pass | budget residuals 1.5e-13 (mean), 1.5e-8 (energy) |
| N6 | pass | largest excess / NT: energy -3.4e-3, upper -1.0e-3, lower -1.0e-4 (all negative) |
| N7 | pass | 0 violations; smallest margin -0.0071 at F = Fc+(N) = 1 (allowance 0.0125) |
| N8 | pass | residual 1.8e-15; mean exactly -1/2 |
| K1 | twin fails | "M >= min(F, 1)" violated in 21 runs |
| K2 | twin fails | energy-budget residual 2.1e28 |
| K3 | twin fails | 1,996 of 2,000 |
| K4 | twin fails | planted number caught by `paper/make_numbers.py --plant` |
| K5 | twin fails | false constant does not compile; audit rejects `sorry` |
| Recount | pass | 12 cases; non-chaotic means agree to 1.4e-9 |

Descriptive: see `validation/results.json` (D1, D2) and `validation/figure_data.json` (D3).
