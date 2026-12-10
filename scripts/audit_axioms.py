"""Fail closed unless each requested #print axioms report is present and allowed."""
from pathlib import Path
import re,sys
allowed={'propext','Classical.choice','Quot.sound'}
requested=re.findall(r'^#print axioms (\S+)',Path('GoldStrongD/AxiomAudit.lean').read_text(encoding='utf-8'),re.M)
if not requested: raise SystemExit('Empty axiom audit')
log=Path(sys.argv[1]).read_text(encoding='utf-8')
for name in requested:
    pat=r"'"+re.escape(name)+r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    m=re.search(pat,log,re.S)
    if not m: raise SystemExit(f'Missing axiom report: {name}')
    found={x.strip() for x in (m.group(1) or '').split(',') if x.strip()}
    if found-allowed: raise SystemExit(f'Unexpected axioms in {name}: {found-allowed}')
print(f'Axiom audit PASS: {len(requested)} declarations')
