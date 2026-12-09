"""Descriptive figures (D3 of the register). Not part of the confirmatory claims."""
import json
from multiprocessing import Pool

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from l96 import run, sums, thresholds

SEED = 404


def long_mean(job):
    N, F, spin, avg, seed = job
    rng = np.random.default_rng(seed)
    t, x, IS, *_ = run(N, F, F + rng.normal(size=N), spin + avg, nsamp=3, rtol=1e-8, atol=1e-10)
    # nsamp = 3 gives t = 0, spin, spin + avg (spin = avg): average over the second half
    return float((IS[2] - IS[1]) / (N * (t[2] - t[1])))


def compute():
    jobs, keys = [], []
    for F in np.linspace(0, 16, 65):
        jobs.append((40, float(F), 500.0, 500.0, SEED)); keys.append(("a", 40, float(F)))
    for N in [40, 36, 8]:
        for F in np.arange(0.70, 2.001, 0.05):
            jobs.append((N, float(F), 3000.0, 3000.0, SEED + N)); keys.append(("b", N, float(F)))
    for N in [8, 7]:
        for F in np.arange(-6, 0.001, 0.25):
            jobs.append((N, float(F), 600.0, 600.0, SEED + N)); keys.append(("c", N, float(F)))
    with Pool(2) as pool:
        vals = pool.map(long_mean, jobs, chunksize=2)
    data = {}
    for (p, N, F), v in zip(keys, vals):
        data.setdefault(f"{p}:{N}", []).append((F, v))
    json.dump(data, open("validation/figure_data.json", "w"), indent=1)
    return data


def plot_mean(data):
    plt.rcParams.update({"font.size": 10})
    fig, ax = plt.subplots(1, 3, figsize=(9.4, 3.9))
    F, M = np.array(data["a:40"]).T
    ax[0].plot(F, M, "o-", ms=3, lw=1, color="#1f4e79", label="long-time mean, N = 40")
    ax[0].plot(F, F, "--", color="0.45", label="upper bound F")
    ax[0].plot(F, np.minimum(F, 8 / 9), "-", color="#b03a2e", label="lower bound min(F, 8/9)")
    ax[0].set_xlabel("forcing F"); ax[0].set_ylabel("mean M"); ax[0].set_ylim(0, 6)
    cols = {40: "#1f4e79", 36: "#2e8b57", 8: "#b9770e"}
    for N in [40, 36, 8]:
        F, M = np.array(data[f"b:{N}"]).T
        ax[1].plot(F, M, "o-", ms=3, lw=1, color=cols[N], label=f"mean, N = {N}")
        ax[1].axhline(thresholds(N)[0], color=cols[N], lw=0.8, ls=":")
    ax[1].plot(F, F, "--", color="0.45", label="F")
    ax[1].axhline(8 / 9, color="#b03a2e", lw=1, label="8/9")
    ax[1].set_xlabel("forcing F"); ax[1].set_ylim(0.65, 1.35)
    for N, c in [(8, "#b9770e"), (7, "#6c3483")]:
        F, M = np.array(data[f"c:{N}"]).T
        ax[2].plot(F, M, "o-", ms=3, lw=1, color=c, label=f"mean, N = {N}")
    ax[2].plot(F, F, "--", color="0.45", label="F")
    ax[2].axhline(-0.5, color="#b03a2e", lw=1, label="-1/2")
    ax[2].axhline(thresholds(7)[1], color="#6c3483", lw=0.8, ls=":", label="Fc-(7) = -0.656")
    ax[2].set_xlabel("forcing F"); ax[2].set_ylim(-2.2, 0.1)
    for a in ax:
        a.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=1, frameon=False,
                 fontsize=8.5)
        a.grid(alpha=0.25)
    fig.tight_layout()
    fig.savefig("paper/figures/fig_mean.pdf"); fig.savefig("paper/figures/fig_mean.png", dpi=160)


def plot_finite():
    N, Fv = 40, 0.5
    rng = np.random.default_rng(SEED)
    x0 = Fv - 1.0 + rng.normal(size=N)
    t, x, IS, IQ, ID = run(N, Fv, x0, 400.0, nsamp=4001)
    S, C0, _, _ = sums(x)
    T = t[1:]; NT = N * T; m = IS[1:] / NT
    lhs = (Fv - m) * (1 - 9 / 8 * m)
    bnd = ((S[1:] - S[0]) - 9 / 16 * (C0[1:] - C0[0])) / NT
    R = max(C0[0], N * Fv ** 2)
    fig, a = plt.subplots(figsize=(5.6, 4.2))
    a.loglog(T, lhs, color="#1f4e79", label="(F - m)(1 - 9m/8)")
    a.loglog(T, bnd, color="#2e8b57", ls="--", label="measured boundary term / NT")
    a.loglog(T, (N + 25 / 16 * R) / NT, color="#b03a2e", label="explicit bound (N + 25R/16) / NT")
    a.set_xlabel("averaging time T"); a.grid(alpha=0.25, which="both")
    a.legend(loc="upper center", bbox_to_anchor=(0.5, -0.16), ncol=1, frameon=False, fontsize=8)
    fig.tight_layout()
    fig.savefig("paper/figures/fig_finite.pdf"); fig.savefig("paper/figures/fig_finite.png", dpi=160)
    json.dump({"fig2_min_gap": float(np.min(bnd - lhs)), "fig2_lhs_positive": bool(np.all(lhs > 0))},
              open("validation/figure2_check.json", "w"))
    print("figures written", float(np.min(bnd - lhs)), bool(np.all(lhs > 0)))


if __name__ == "__main__":
    import sys
    if "--replot" in sys.argv:
        data = json.load(open("validation/figure_data.json"))
    else:
        data = compute()
    plot_mean(data)
    plot_finite()
