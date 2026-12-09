"""Confirmatory numerical checks N1-N8 and controls K1-K3 of bootloops/REGISTER.md.

Run once after the freeze:  python validation/numerical_check.py
Writes validation/results.json. Exit code 1 if any registered claim fails or any broken twin
passes.
"""
import json
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

import numpy as np

from l96 import lam, rhs, run, sums, thresholds

SEED = 1996
RINGS = [4, 5, 6, 7, 8, 12, 20, 36, 40]
FS = [-8, -4, -2, -1, -0.75, 0.9, 1, 1.2, 1.5, 2, 3, 4, 6, 8, 12, 16]
T_MAIN = 400.0
TOL = 1e-7
out = {"seed": SEED, "claims": {}, "controls": {}, "descriptive": {}}


def report(key, ok, **info):
    out["claims" if key[0] in "N" else "controls"][key] = {"pass": bool(ok), **info}
    print(f"{key}: {'PASS' if ok else 'FAIL'}  {info}")


# ---------------------------------------------------------------- N1 and K3 (exact arithmetic)
def shift(y, perm, n=1):
    for _ in range(n):
        y = [y[perm[k]] for k in range(len(y))]
    return y


def identities(y, perm, half=Fraction(1, 2)):
    y1, y2 = shift(y, perm), shift(y, perm, 2)
    C0 = sum(a * a for a in y)
    C1 = sum(a * b for a, b in zip(y, y1))
    C2 = sum(a * b for a, b in zip(y, y2))
    up = Fraction(9, 8) * C0 - (C1 - C2) - half * sum(
        (a - Fraction(1, 2) * b + c) ** 2 for a, b, c in zip(y, y1, y2))
    lo = 2 * C0 + (C1 - C2) - sum(
        Fraction(3, 4) * (a + Fraction(1, 3) * b - Fraction(2, 3) * c) ** 2
        + Fraction(5, 12) * (b + c) ** 2 for a, b, c in zip(y, y1, y2))
    return up, lo


rng = np.random.default_rng(SEED)
perms = [[(k + 1) % n for k in range(n)] for n in range(1, 13)]
perms += [[1, 0, 3, 4, 2], [2, 0, 1, 4, 5, 3, 6], [1, 2, 0, 4, 3, 6, 7, 8, 5]]
fails = twin = 0
for i in range(2000):
    perm = perms[i % len(perms)]
    y = [Fraction(int(rng.integers(-50, 51)), int(rng.integers(1, 30))) for _ in perm]
    up, lo = identities(y, perm)
    fails += (up != 0) or (lo != 0)
    twin += identities(y, perm, half=Fraction(1, 3))[0] != 0
report("N1", fails == 0, failures=int(fails), cases=2000)
report("K3", twin > 0, twin_failures=int(twin), cases=2000)

# ---------------------------------------------------------------- N2 (circulant eigenvalues)
worst, attained, even_ok = 0.0, 0, True
for N in range(1, 65):
    A = np.zeros((N, N))
    for k in range(N):
        A[k, (k + 1) % N] += 0.5
        A[(k + 1) % N, k] += 0.5
        A[k, (k + 2) % N] -= 0.5
        A[(k + 2) % N, k] -= 0.5
    ev = np.linalg.eigvalsh(A)
    lp, lm = lam(N)
    worst = max(worst, abs(ev.max() - lp), abs(ev.min() - lm))
    attained += lp >= 9 / 8 - 1e-13
    even_ok &= (abs(lm + 2) < 1e-12) == (N % 2 == 0)
report("N2", worst < 1e-12 and attained == 0 and even_ok, max_abs_diff=worst,
       rings_attaining_9_8=int(attained))

# ---------------------------------------------------------------- N3 (decay)
worst = 0.0
for N in RINGS:
    for F in [-0.45, -0.3, -0.1, 0.2, 0.5, 0.8, 0.88]:
        mu = 1 - 9 * F / 8 if F >= 0 else 1 + 2 * F
        for _ in range(3):
            x0 = F + 2.0 * rng.normal(size=N)
            t, x, *_ = run(N, F, x0, 30.0, nsamp=301)
            d = ((x - F) ** 2).sum(1)
            worst = max(worst, float(np.max(d - np.exp(-2 * mu * t) * d[0] * (1 + 1e-6) - 1e-18)))
report("N3", worst <= 0.0, worst_excess=worst, runs=len(RINGS) * 7 * 3)


# ---------------------------------------------------------------- N4-N7, K1, K2 (main grid)
def one(job):
    N, F, x0 = job
    t, x, IS, IQ, ID = run(N, F, x0, T_MAIN)
    S, C0, _, _ = sums(x)
    lp, lm = lam(N)
    T = t[1:]
    NT = N * T
    m = IS[1:] / NT
    dS, dQ = S[1:] - S[0], C0[1:] - C0[0]
    r = {"N": N, "F": F, "mT": float(m[-1])}
    r["absorb"] = float(np.max((C0 - N * F * F) - np.exp(-t) * (C0[0] - N * F * F)
                               - 1e-6 * (1 + C0[0])))
    r["bud_mean"] = float(np.max(np.abs(ID[1:] - (N * F * T - IS[1:] - dS)) / NT))
    r["bud_en"] = float(np.max(np.abs(IQ[1:] - (F * IS[1:] - dQ / 2)) / NT))
    r["energy"] = float(np.max((dQ - 2 * NT * m * (F - m)) / NT))
    r["upper"] = float(np.max((NT * (F - m) * (1 - 9 / 8 * m) - (dS - 9 / 16 * dQ)) / NT))
    r["lower"] = float(np.max(((dS + dQ) - NT * (F - m) * (1 + 2 * m)) / NT))
    r["upperN"] = float(np.max((NT * (F - m) * (1 - lp * m) - (dS - lp / 2 * dQ)) / NT))
    r["lowerN"] = float(np.max(((dS - lm / 2 * dQ) - NT * (F - m) * (1 - lm * m)) / NT))
    return r


def one_wrong(job):
    """Broken twin K2: advection (x_{k+1} - x_{k-2}) x_{k+1}."""
    from scipy.integrate import solve_ivp
    N, F, x0 = job

    def f(t, z):
        x = z[:N]
        dx = (np.roll(x, -1) - np.roll(x, 2)) * np.roll(x, -1) - x + F
        return np.concatenate([dx, [x.sum(), x @ x]])
    sol = solve_ivp(f, [0, 2.0], np.concatenate([x0, [0, 0]]), method="DOP853", rtol=1e-10,
                    atol=1e-12)
    x1, IS, IQ = sol.y[:N, -1], sol.y[N, -1], sol.y[N + 1, -1]
    T = sol.t[-1]
    return abs(IQ - (F * IS - (x1 @ x1 - x0 @ x0) / 2)) / (N * T)


if __name__ == "__main__":
    t0 = time.time()
    jobs = [(N, F, F + rng.normal(size=N)) for N in RINGS for F in FS for _ in range(2)]
    with Pool(2) as pool:
        res = pool.map(one, jobs, chunksize=4)
    mx = {k: max(r[k] for r in res) for k in ["absorb", "bud_mean", "bud_en", "energy", "upper",
                                                  "lower", "upperN", "lowerN"]}
    report("N4", mx["absorb"] <= 0.0, worst_excess=mx["absorb"], runs=len(res))
    report("N5", max(mx["bud_mean"], mx["bud_en"]) < 1e-7, mean_budget=mx["bud_mean"],
           energy_budget=mx["bud_en"])
    report("N6", max(mx["energy"], mx["upper"], mx["lower"]) <= TOL, energy=mx["energy"],
           upper=mx["upper"], lower=mx["lower"], runs=len(res), tolerance=TOL)
    bad7 = bad1 = 0
    margin = np.inf
    for r in res:
        fp, fm = thresholds(r["N"])
        if r["F"] > 0:
            gap = r["mT"] - min(r["F"], fp)
            bad1 += r["mT"] < min(r["F"], 1.0) - 5 / T_MAIN
        else:
            gap = max(r["F"], fm) - r["mT"]
        margin = min(margin, gap)
        bad7 += gap < -5 / T_MAIN
    ok7 = bad7 == 0 and max(mx["upperN"], mx["lowerN"]) <= TOL
    report("N7", ok7, violations=int(bad7), smallest_margin=float(margin),
           upperN=mx["upperN"], lowerN=mx["lowerN"])
    report("K1", bad1 > 0, twin_violations=int(bad1))
    k2 = max(one_wrong(j) for j in jobs[::24])
    report("K2", k2 > 1e-3, twin_energy_budget_residual=float(k2))
    out["runs"] = res

    # ------------------------------------------------------------ N8 (two-valued equilibria)
    worst_res = worst_mean = 0.0
    for N in range(4, 41, 2):
        for F in [-0.5, -1, -3, -10]:
            a = (-1 + np.sqrt(-1 - 2 * F)) / 2
            x = np.where(np.arange(N) % 2 == 0, a, -1 - a)
            worst_res = max(worst_res, float(np.abs(rhs(x, F)).max()))
            worst_mean = max(worst_mean, abs(x.mean() + 0.5))
    report("N8", worst_res <= 1e-12 and worst_mean <= 1e-12, residual=worst_res,
           mean_error=worst_mean)

    # ------------------------------------------------------------ descriptive D1, D2
    d1 = {}
    for N in [4, 6, 8, 12, 20, 36, 40]:
        for F in [-0.8, -1.5, -3]:
            t, x, IS, *_ = run(N, F, F + rng.normal(size=N), 600.0, nsamp=7)
            d1[f"N={N},F={F}"] = float((IS[-1] - IS[2]) / (N * (t[-1] - t[2])))
    out["descriptive"]["D1_mean_even_rings"] = d1
    d2 = {}
    for N in [36, 40]:
        fp, _ = thresholds(N)
        for F in [0.95, 1.0, 1.2, 1.5, 2]:
            t, x, IS, *_ = run(N, F, F + rng.normal(size=N), 3000.0, nsamp=7)
            d2[f"N={N},F={F}"] = float((IS[-1] - IS[3]) / (N * (t[-1] - t[3])) - fp)
    out["descriptive"]["D2_mean_minus_Fc"] = d2
    out["thresholds"] = {str(N): thresholds(N) for N in RINGS}
    out["seconds"] = time.time() - t0
    allok = all(v["pass"] for v in out["claims"].values()) and \
        all(v["pass"] for v in out["controls"].values())
    out["all_pass"] = bool(allok)
    json.dump(out, open(__file__.replace("numerical_check.py", "results.json"), "w"), indent=1)
    print("ALL PASS" if allok else "SOME FAILED", f"({out['seconds']:.0f} s)")
    sys.exit(0 if allok else 1)
