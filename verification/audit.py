"""Check the paper map, proof sources, and transitive Lean axiom dependencies."""
import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
RECORD = ROOT / "verification" / "axioms.txt"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def parse(report, names):
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    require([name for name, _ in entries] == names, "Unexpected or missing declaration in audit")
    out = {}
    for name, raw in entries:
        deps = {item.strip() for item in raw.split(",") if item.strip()}
        require(deps <= ALLOWED, f"{name} uses unexpected axioms {deps - ALLOWED}")
        out[name] = deps
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recorded", action="store_true",
                        help="only check the saved report and source index, without running Lean")
    args = parser.parse_args()
    with (ROOT / "paper-lean-map.tsv").open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    names = [row["Lean declaration"] for row in rows]
    require(names and len(set(names)) == len(names), "Empty index or duplicate proof name")
    audit = (LEAN / "Audit.lean").read_text(encoding="utf8")
    require(audit.splitlines() == ["import UniversalCompressible", ""] +
            ["#print axioms " + n for n in names], "Audit.lean and the paper map differ")
    files = sorted((LEAN / "UniversalCompressible").glob("*.lean"))
    require(set(files) == {ROOT / row["File"] for row in rows}, "Unmapped or missing module")
    source = (LEAN / "UniversalCompressible.lean").read_text(encoding="utf8")
    require(set(source.splitlines()) == {f"import UniversalCompressible.{p.stem}" for p in files},
            "The umbrella imports differ from the source modules")
    for p in files:
        forbidden = re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", p.read_text(encoding="utf8"))
        require(not forbidden, f"Check the proof source in {p.name}")
    report = parse(RECORD.read_text(encoding="utf8"), names)
    if not args.recorded:
        run = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=LEAN,
                             stdout=subprocess.PIPE, text=True, encoding="utf8")
        sys.stdout.write(run.stdout)
        run.check_returncode()
        require(parse(run.stdout, names) == report, "Dependencies differ from the saved report")
    mode = "Recorded audit" if args.recorded else "Lean audit"
    print(f"{mode} passed for {len(names)} declarations in {len(files)} modules.")


if __name__ == "__main__":
    main()
