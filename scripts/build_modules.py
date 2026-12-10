"""Build local prerequisites once, recording each Lake invocation and its result."""
import json
from pathlib import Path
import subprocess

evidence = Path("evidence")
imports = json.loads((evidence / "imports.json").read_text())
targets = (evidence / "targets").read_text().splitlines()
priority = ["GoldStrongD." + name for name in (
    "Certificates.PowerCodes", "Certificates.Roots", "FieldBridge", "Integration",
    "MainHigh", "Multiplicity", "Quantitative")]
states = {}

def schedule(name):
    if name in states:
        return
    for dep in imports[name]:
        if dep in imports:
            schedule(dep)
    states[name] = "NOT RUN"

for name in priority + targets:
    if name in targets:
        schedule(name)

def record():
    (evidence / "module-status.tsv").write_text("module\tresult\n" + "".join(
        f"{name}\t{result}\n" for name, result in states.items()))

record()
for module in states:
    if any(states[dep] != "PASS" for dep in imports[module] if dep in states):
        print(f"NOT RUN {module} (failed prerequisite)", flush=True)
        continue
    print(f"Building {module}", flush=True)
    log = evidence / (module + ".log")
    with log.open("wb") as stream:
        run = subprocess.run(["lake", "build", module], stdout=stream, stderr=subprocess.STDOUT)
    states[module] = "FAIL" if run.returncode else "PASS"
    record()
    print(f"{states[module]} {module}", flush=True)
    if run.returncode:
        print(log.read_text(encoding="utf8", errors="replace"), flush=True)
raise SystemExit(int(any(status != "PASS" for status in states.values())))
