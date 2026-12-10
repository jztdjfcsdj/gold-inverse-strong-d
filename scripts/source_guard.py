"""Conservative lexical guard. The actual axiom audit is a separate check."""
import re
from pathlib import Path
files=[Path('GoldStrongD.lean'),*Path('GoldStrongD').rglob('*.lean')]
for p in files:
    t=p.read_text(encoding='utf-8')
    t=re.sub(r'/\-.*?\-/', '', t, flags=re.S)
    t=re.sub(r'--[^\n]*', '', t)
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',t):
        raise SystemExit(f'Forbidden source token in {p}')
print(f'Source guard PASS: {len(files)} Lean files; not a compiler check')
