"""Check that the frozen files still have the hashes recorded in FREEZE.json."""
import hashlib, json, sys
fr = json.load(open("bootloops/FREEZE.json"))
bad = [f for f, h in fr["sha256"].items() if hashlib.sha256(open(f, "rb").read()).hexdigest() != h]
print("frozen", fr["frozen_utc"], "- all", len(fr["sha256"]), "files unchanged" if not bad else f"- CHANGED: {bad}")
sys.exit(1 if bad else 0)
