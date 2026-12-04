import os, re, sys
root = sys.argv[1]
os.chdir(root)
def path(mod): return mod.replace('.', '/') + '.lean'
seen = set(); stack = ['PaperIII']
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    p = path(m)
    if not os.path.exists(p): continue
    for line in open(p):
        mm = re.match(r'\s*import\s+(\S+)', line)
        if mm and mm.group(1).startswith('PaperIII'):
            stack.append(mm.group(1))
allmods = set()
for dp, dn, fn in os.walk('PaperIII'):
    for f in fn:
        if f.endswith('.lean'):
            allmods.add(os.path.join(dp, f)[:-5].replace('/', '.'))
print("NOT reachable from PaperIII.lean:")
for m in sorted(allmods - seen): print("  ", m)
