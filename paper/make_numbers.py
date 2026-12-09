"""Generate paper/numbers.tex from the validation outputs and the Lean sources.

    python paper/make_numbers.py            # write numbers.tex
    python paper/make_numbers.py --check    # fail if numbers.tex differs from a fresh build
    python paper/make_numbers.py --plant    # control K4: a planted wrong number must be caught
"""
import glob
import json
import math
import re
import sys


def sci(x, digits=1):
    if x == 0:
        return "$0$"
    e = math.floor(math.log10(abs(x)))
    m = x / 10 ** e
    return f"${m:.{digits}f}\\times10^{{{e}}}$"


def build():
    r = json.load(open("validation/results.json"))
    rc = json.load(open("validation/recount.json"))
    c, k, d = r["claims"], r["controls"], r["descriptive"]
    lean = sorted(glob.glob("Lorenz96/*.lean"))
    src = "".join(open(f).read() for f in lean)
    nthm = len(re.findall(r"^(?:private )?theorem ", src, flags=re.M))
    ndef = len(re.findall(r"^(?:noncomputable )?def ", src, flags=re.M))
    nlines = sum(len(open(f).read().splitlines()) for f in lean + ["Lorenz96.lean", "Audit.lean", "AuditExistence.lean"])
    naudit = sum(len(open(f).read().rsplit("#assert_standard_axioms", 1)[1].split())
                 for f in ["Audit.lean", "AuditExistence.lean"])
    th = r["thresholds"]
    rings = ["4", "5", "6", "7", "8", "12", "20", "36", "40"]
    rowp = " & ".join(f"{th[n][0]:.4f}" for n in rings)
    rowm = " & ".join(f"${th[n][1]:.4f}$" for n in rings)
    m = {
        "Nruns": str(c["N6"]["runs"]),
        "ThresholdRows": f"$\\Fp(N)$ & {rowp}\\\\\n$\\Fm(N)$ & {rowm}\\\\",
        "LeanTheorems": str(nthm), "LeanDefs": str(ndef), "LeanLines": f"{nlines:,}".replace(",", "{,}"),
        "AuditCount": str(naudit),
        "NtwoDiff": sci(c["N2"]["max_abs_diff"]),
        "NthreeRuns": str(c["N3"]["runs"]),
        "BudMean": sci(c["N5"]["mean_budget"]), "BudEn": sci(c["N5"]["energy_budget"]),
        "ExE": sci(c["N6"]["energy"]), "ExU": sci(c["N6"]["upper"]), "ExL": sci(c["N6"]["lower"]),
        "NsevenViol": str(c["N7"]["violations"]),
        "NsevenMargin": f"${c['N7']['smallest_margin']:.4f}$",
        "NeightRes": sci(c["N8"]["residual"]), "NeightMean": sci(c["N8"]["mean_error"]),
        "KoneViol": str(k["K1"]["twin_violations"]),
        "KtwoRes": sci(k["K2"]["twin_energy_budget_residual"]),
        "KthreeFail": f"{k['K3']['twin_failures']:,}".replace(",", "{,}"),
        "RecountDiff": sci(rc["max_nonchaotic_diff"]),
        "PlateauForty": f"${d['D2_mean_minus_Fc']['N=40,F=2']:.2f}$",
    }
    return "".join(f"\\newcommand{{\\{a}}}{{{b}}}\n" for a, b in m.items())


if __name__ == "__main__":
    text = build()
    if "--check" in sys.argv:
        ok = open("paper/numbers.tex").read() == text
        print("numbers.tex", "matches the validation outputs" if ok else "DIFFERS")
        sys.exit(0 if ok else 1)
    if "--plant" in sys.argv:
        planted = open("paper/numbers.tex").read().replace("288", "289", 1)
        caught = planted != text
        print("planted number", "caught" if caught else "NOT caught")
        sys.exit(0 if caught else 1)
    open("paper/numbers.tex", "w").write(text)
    print(text)
