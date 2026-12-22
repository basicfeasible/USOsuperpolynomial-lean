#!/usr/bin/env python3
"""Fill line anchors, line counts and the manuscript hash into the docs.
Run from the repository root: python3 scripts/docs/render.py"""
import re, hashlib, os
def line_of(module, name):
    path = f'USOsuperpolynomial/{module}.lean'
    for k, l in enumerate(open(path), 1):
        if re.match(rf'theorem {re.escape(name)}\b', l):
            return k
    raise SystemExit(f'{name} not found in {path}')
def wc(path): return sum(1 for _ in open(path))
sha = '80387707ace456b907967505fddbbbf9a072be5359065fe57974b9855f5ebe0d'  # of the audited manuscript; update when re-auditing
align = open('scripts/docs/ALIGN.md').read().rstrip() if os.path.exists('scripts/docs/ALIGN.md') else ''
for src, dst, pre in [('README.md','README.md',''), ('REVIEW.md','docs/REVIEW.md','../'),
                      ('COVERAGE.md','docs/COVERAGE.md','../')]:
    s = open('scripts/docs/'+src).read()
    s = s.replace('{{ALIGN}}', align)
    s = re.sub(r'\{\{L:(\w+):(\w+)\}\}',
               lambda m: f'{pre}USOsuperpolynomial/{m.group(1)}.lean#L{line_of(m.group(1), m.group(2))}', s)
    s = re.sub(r'\{\{WC:(\w+)\}\}', lambda m: str(wc(f'USOsuperpolynomial/Defs/{m.group(1)}.lean')), s)
    s = s.replace('{{DEFS3}}', str(sum(wc(f'USOsuperpolynomial/Defs/{f}.lean') for f in ['Cube','Query','Probability'])))
    if sha: s = s.replace('{{SHA}}', sha)
    assert '{{' not in s, (src, re.findall(r'\{\{.*?\}\}', s))
    open(dst,'w').write(s)
print('docs rendered')
