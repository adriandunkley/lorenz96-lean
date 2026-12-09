"""Independent recount: own fixed-step RK4 and trapezoid quadrature, no code shared with
numerical_check.py or l96.py. Run once after numerical_check.py.

Starts are regenerated from their own seed; chaotic cases are compared through the three
inequalities only, non-chaotic ones also through the value of the mean.
"""
import json
import math
import sys

import numpy as np


def f(x, F):
    N = len(x)
    out = np.empty(N)
    for k in range(N):
        out[k] = (x[(k + 1) % N] - x[(k - 2) % N]) * x[(k - 1) % N] - x[k] + F
    return out


def rk4(x, F, h):
    k1 = f(x, F)
    k2 = f(x + h / 2 * k1, F)
    k3 = f(x + h / 2 * k2, F)
    k4 = f(x + h * k3, F)
    return x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)


def trajectory(N, F, x0, T, h=0.002):
    n = int(round(T / h))
    S = np.empty(n + 1)
    x = x0.copy()
    S[0] = x.sum()
    for i in range(n):
        x = rk4(x, F, h)
        S[i + 1] = x.sum()
    return x, h * (S.sum() - 0.5 * (S[0] + S[-1]))


def main():
    rng = np.random.default_rng(20261209)
    T, tol = 200.0, 1e-4
    rows, ok = [], True
    for N in [5, 8, 40]:
        th = [2 * math.pi * m / N for m in range(1, N)]
        lp = max(math.cos(t) - math.cos(2 * t) for t in th)
        lm = min(math.cos(t) - math.cos(2 * t) for t in th)
        for F in [-2, 1.2, 4, 8]:
            x0 = F + rng.normal(size=N)
            xT, IS = trajectory(N, F, x0, T)
            m = IS / (N * T)
            dS = (xT.sum() - x0.sum()) / (N * T)
            dQ = (xT @ xT - x0 @ x0) / (N * T)
            e = dQ - 2 * m * (F - m)
            u = (F - m) * (1 - 9 / 8 * m) - (dS - 9 / 16 * dQ)
            lo = (dS + dQ) - (F - m) * (1 + 2 * m)
            uN = (F - m) * (1 - lp * m) - (dS - lp / 2 * dQ)
            lN = (dS - lm / 2 * dQ) - (F - m) * (1 - lm * m)
            good = max(e, u, lo, uN, lN) <= tol
            ok &= good
            # second integrator for the same start: scipy, to compare the mean when not chaotic
            from scipy.integrate import solve_ivp
            sol = solve_ivp(lambda t, z: np.append(f(z[:N], F), z[:N].sum()), [0, T],
                            np.append(x0, 0.0), method="DOP853", rtol=1e-11, atol=1e-13)
            m2 = sol.y[N, -1] / (N * T)
            rows.append(dict(N=N, F=F, mean_rk4=m, mean_dop853=m2, energy=e, upper=u, lower=lo,
                             upperN=uN, lowerN=lN, ok=bool(good)))
            print(f"N={N:2d} F={F:5.1f} m={m:.6f} (DOP853 {m2:.6f}) "
                  f"max ineq excess={max(e, u, lo, uN, lN):+.2e} {'ok' if good else 'FAIL'}")
    agree = [abs(r["mean_rk4"] - r["mean_dop853"]) for r in rows if abs(r["F"]) <= 2]
    ok &= max(agree) < 1e-4
    print(f"non-chaotic agreement of the mean: {max(agree):.2e}")
    json.dump(dict(rows=rows, max_nonchaotic_diff=max(agree), all_pass=bool(ok)),
              open(__file__.replace("recount.py", "recount.json"), "w"), indent=1)
    print("RECOUNT", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
