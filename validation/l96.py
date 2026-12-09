"""Shared helpers for the Lorenz-96 validation scripts (model, symbols, exact thresholds)."""
import numpy as np
from scipy.integrate import solve_ivp


def rhs(x, F):
    """x_k' = (x_{k+1} - x_{k-2}) x_{k-1} - x_k + F on a ring."""
    return (np.roll(x, -1) - np.roll(x, 2)) * np.roll(x, 1) - x + F


def sums(x):
    """S, C0, C1, C2 of a state (last axis = sites)."""
    return (x.sum(-1), (x * x).sum(-1), (x * np.roll(x, -1, -1)).sum(-1),
            (x * np.roll(x, -2, -1)).sum(-1))


def lam(N):
    """Extreme values of cos(t) - cos(2t) over the wavenumbers t = 2 pi m / N, m = 1..N-1."""
    if N == 1:
        return 0.0, 0.0
    th = 2 * np.pi * np.arange(1, N) / N
    s = np.cos(th) - np.cos(2 * th)
    return float(max(s.max(), 0.0)), float(min(s.min(), 0.0))


def thresholds(N):
    """Fc+(N) = 1/lam+(N) (inf if lam+ = 0) and Fc-(N) = 1/lam-(N)."""
    lp, lm = lam(N)
    return (1 / lp if lp > 0 else np.inf), (1 / lm if lm < 0 else -np.inf)


def _aug(t, z, F, N):
    x = z[:N]
    S, C0, C1, C2 = sums(x)
    return np.concatenate([rhs(x, F), [S, C0, C1 - C2]])


def run(N, F, x0, T, nsamp=401, rtol=1e-10, atol=1e-12):
    """Integrate the model with the three time integrals carried as extra state variables.

    Returns t, x(t) [nsamp, N], and the running integrals of S, C0 and C1 - C2.
    """
    z0 = np.concatenate([x0, [0.0, 0.0, 0.0]])
    t = np.linspace(0.0, T, nsamp)
    sol = solve_ivp(_aug, [0.0, T], z0, args=(F, N), method="DOP853", rtol=rtol, atol=atol,
                    t_eval=t)
    assert sol.success
    z = sol.y.T
    return t, z[:, :N], z[:, N], z[:, N + 1], z[:, N + 2]
