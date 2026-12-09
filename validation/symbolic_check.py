"""Symbolic checks (SymPy) of every algebraic identity used in the paper."""
import sys

import sympy as sp

checks = []


def check(name, expr):
    ok = sp.simplify(expr) == 0
    checks.append(ok)
    print(("ok   " if ok else "FAIL ") + name)


for N in range(1, 9):
    y = sp.symbols(f"y0:{N}")
    g = lambda k: y[k % N]
    C0 = sum(g(k) ** 2 for k in range(N))
    C1 = sum(g(k) * g(k + 1) for k in range(N))
    C2 = sum(g(k) * g(k + 2) for k in range(N))
    up = sp.Rational(1, 2) * sum((g(k) - g(k + 1) / 2 + g(k + 2)) ** 2 for k in range(N))
    lo = sum(sp.Rational(3, 4) * (g(k) + g(k + 1) / 3 - 2 * g(k + 2) / 3) ** 2
             + sp.Rational(5, 12) * (g(k + 1) + g(k + 2)) ** 2 for k in range(N))
    check(f"upper identity, N={N}", sp.expand(sp.Rational(9, 8) * C0 - (C1 - C2) - up))
    check(f"lower identity, N={N}", sp.expand(2 * C0 + (C1 - C2) - lo))
    if N >= 4:
        F, c = sp.symbols("F c")
        adv = [(g(k + 1) - g(k - 2)) * g(k - 1) for k in range(N)]
        fld = [adv[k] - g(k) + F for k in range(N)]
        check(f"sum adv = C2 - C1, N={N}", sp.expand(sum(adv) - (C2 - C1)))
        check(f"energy conservation, N={N}", sp.expand(sum(g(k) * adv[k] for k in range(N))))
        z = [g(k) - F for k in range(N)]
        zz = lambda k: z[k % N]
        dev = F * (sum(zz(k) * zz(k + 1) for k in range(N))
                   - sum(zz(k) * zz(k + 2) for k in range(N))) - sum(zz(k) ** 2 for k in range(N))
        check(f"deviation budget, N={N}", sp.expand(sum(z[k] * fld[k] for k in range(N)) - dev))
        w = [g(k) - c for k in range(N)]
        ww = lambda k: w[k % N]
        check(f"C1 - C2 ignores a constant, N={N}",
              sp.expand(sum(ww(k) * ww(k + 1) - ww(k) * ww(k + 2) for k in range(N)) - (C1 - C2)))

t, c, F, m, N, T, a = sp.symbols("theta c F m N T a")
check("symbol = 9/8 - 2 (cos - 1/4)^2",
      sp.expand_trig(sp.cos(t) - sp.cos(2 * t)) - (sp.Rational(9, 8) - 2 * (sp.cos(t) - sp.Rational(1, 4)) ** 2))
check("symbol + 2 = (1 + cos)(3 - 2 cos)",
      sp.expand_trig(sp.cos(t) - sp.cos(2 * t)) + 2 - (1 + sp.cos(t)) * (3 - 2 * sp.cos(t)))
check("upper: a T + b N T m",
      (N * F - sp.Rational(9, 8) * N * m ** 2) * T + (sp.Rational(9, 4) * m - 1 - sp.Rational(9, 8) * F) * N * T * m
      - N * T * (F - m) * (1 - sp.Rational(9, 8) * m))
check("lower: a T + b N T m",
      (N * F + 2 * N * m ** 2) * T + (2 * F - 4 * m - 1) * N * T * m - N * T * (F - m) * (1 + 2 * m))
check("energy: a T + b N T m",
      2 * N * m ** 2 * T + (2 * F - 4 * m) * N * T * m - 2 * N * T * m * (F - m))
check("variance identity",
      m * (F - m) - sp.Rational(8, 9) * (F - sp.Rational(8, 9))
      + (m - sp.Rational(8, 9)) * (m + sp.Rational(8, 9) - F))
b = -1 - a
check("two-valued state, a-site", sp.expand((b - a) * b - a + F - (2 * a ** 2 + 2 * a + 1 + F)))
check("two-valued state, b-site", sp.expand((a - b) * a - b + F - (2 * a ** 2 + 2 * a + 1 + F)))
r = sp.sqrt(-1 - 2 * F)
check("root of 2a^2 + 2a + 1 + F", sp.expand(2 * ((-1 + r) / 2) ** 2 + 2 * ((-1 + r) / 2) + 1 + F))
check("Fc+(5) = Fc+(40) = 2/sqrt(5)",
      sp.nsimplify(sp.cos(2 * sp.pi / 5) - sp.cos(4 * sp.pi / 5)) - sp.sqrt(5) / 2)
check("Fc+(4) = 1", sp.cos(sp.pi / 2) - sp.cos(sp.pi) - 1)
check("Fc+(6) = 1", sp.cos(sp.pi / 3) - sp.cos(2 * sp.pi / 3) - 1)
print(f"{sum(checks)}/{len(checks)} symbolic checks pass")
sys.exit(0 if all(checks) else 1)
