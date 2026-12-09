"""Tests for an emulator of the Lorenz-96 model that need no reference run.

    from emulator_checks import climate_checks
    report = climate_checks(X, dt, F)      # X[i, k] = x_k(i * dt)

Exact trajectories have zero budget residuals and non-negative finite-time margins
(Lean: energy_finite, upper_finite, lower_finite). Simpson's rule approximates the
integrals from samples. The asymptotic interval gives context for the observed mean.
"""
import numpy as np
from scipy.integrate import simpson


def climate_checks(X, dt, F):
    X = np.asarray(X, float)
    if X.ndim != 2 or X.shape[0] < 2 or X.shape[1] < 1:
        raise ValueError("X must contain at least two samples of a nonempty ring")
    if not np.isfinite(dt) or dt <= 0:
        raise ValueError("dt must be finite and positive")
    nt, N = X.shape
    T = (nt - 1) * dt
    S = X.sum(1)
    C0 = (X * X).sum(1)
    D = (X * np.roll(X, -1, 1)).sum(1) - (X * np.roll(X, -2, 1)).sum(1)
    IS, IQ, ID = (simpson(v, dx=dt) for v in (S, C0, D))
    NT = N * T
    m = IS / NT
    dS, dQ = S[-1] - S[0], C0[-1] - C0[0]
    # These small rings have exactly zero eigenvalues where floating cosine can
    # leave roundoff, including the zero-mode-only case N = 1.
    if N <= 3:
        positive_threshold = np.inf
        negative_threshold = -0.5 if N == 2 else -np.inf
    else:
        th = 2 * np.pi * np.arange(1, N) / N
        sym = np.cos(th) - np.cos(2 * th)
        positive_threshold = 1 / sym.max()
        negative_threshold = 1 / sym.min()
    lo = min(F, positive_threshold) if F >= 0 else F
    hi = F if F >= 0 else max(F, negative_threshold)
    return {
        "mean": m,
        "energy_budget_residual": abs(IQ - F * IS + dQ / 2) / NT,
        "mean_budget_residual": abs(ID - N * F * T + IS + dS) / NT,
        "margin_energy": (2 * NT * m * (F - m) - dQ) / NT,
        "margin_upper": ((dS - 9 / 16 * dQ) - NT * (F - m) * (1 - 9 / 8 * m)) / NT,
        "margin_lower": (NT * (F - m) * (1 + 2 * m) - (dS + dQ)) / NT,
        "allowed_interval_for_long_time_mean": (lo, hi),
    }


if __name__ == "__main__":
    def step(x, F, h, damp=1.0):
        f = lambda z: (np.roll(z, -1) - np.roll(z, 2)) * np.roll(z, 1) - damp * z + F
        k1 = f(x); k2 = f(x + h / 2 * k1); k3 = f(x + h / 2 * k2); k4 = f(x + h * k3)
        return x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)

    rng = np.random.default_rng(7)
    N, F, h, n = 40, 8.0, 0.005, 40000
    for name, damp in [("true model", 1.0), ("emulator with 5% too little damping", 0.95)]:
        x = F + rng.normal(size=N)
        X = np.empty((n + 1, N)); X[0] = x
        for i in range(n):
            x = step(x, F, h, damp); X[i + 1] = x
        print(name)
        for k, v in climate_checks(X, h, F).items():
            print(f"   {k:38s} {v}")
