"""Select changed Lean modules and transitive importers. Unknown inputs select Full."""
import argparse
import json
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--mode", choices=["fast", "full"], default="fast")
parser.add_argument("--base", default="")
parser.add_argument("--target", default="")
args = parser.parse_args()
files = [Path("GoldStrongD.lean"), *sorted(Path("GoldStrongD").rglob("*.lean"))]
names = {p.as_posix(): ".".join(p.with_suffix("").parts) for p in files}
imports = {}
full = args.mode == "full"
for path, name in names.items():
    lines = Path(path).read_text(encoding="utf8").splitlines()
    deps = set()
    body = False
    for line in lines:
        if not line.strip():
            continue
        match = re.fullmatch(r"import ([A-Za-z0-9_.]+)", line)
        if match and not body:
            dep = match[1]
            deps.add(dep)
            if dep != "Mathlib" and not dep.startswith("Mathlib.") and dep not in names.values():
                full = True
        else:
            body = True
            if re.search(r"\bimport\b", line):
                full = True
    if not deps:
        full = True
    imports[name] = deps

selected = set()
if args.target:
    if args.target not in imports:
        parser.error("unknown target module")
    selected.add(args.target)
elif args.base:
    diff = subprocess.run(["git", "diff", "--no-renames", "--name-only", "-z",
                           args.base, "HEAD", "--"], capture_output=True)
    full |= bool(diff.returncode)
    for path in diff.stdout.decode().split("\0"):
        if path in names:
            selected.add(names[path])
        elif path and path != "SHA256SUMS.txt" and not path.endswith(".md"):
            full = True
else:
    full = True
while True:
    downstream = {m for m, deps in imports.items() if deps & selected}
    if downstream <= selected:
        break
    selected |= downstream
out = Path("evidence")
out.mkdir(exist_ok=True)
(out / "imports.json").write_text(json.dumps({m: sorted(d) for m,d in imports.items()}, indent=2))
(out / "mode").write_text("full" if full else "fast")
targets = sorted(imports if full else selected)
(out / "targets").write_text("".join(m + "\n" for m in targets))
print("full" if full else "fast", *targets)
