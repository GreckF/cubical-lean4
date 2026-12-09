"""Prints the cubical library modules that need rebuilding, in import order.

Arguments: path of the `lean` binary, output directory, optional target modules."""
import os, re, sys

lean, out, targets = sys.argv[1], sys.argv[2], sys.argv[3:]
mods = {}
for d, _, fs in os.walk("Cubical"):
    for f in fs:
        if f.endswith(".lean"):
            mods[os.path.join(d, f)[:-5]] = None
mods["Cubical"] = None
imp = re.compile(r"^\s*(?:public\s+)?import\s+(.+)$")
deps = {}
for m in mods:
    ds = []
    for line in open(m + ".lean", encoding="utf-8"):
        k = imp.match(line)
        if k:
            for n in k.group(1).split():
                p = n.replace(".", "/")
                if p in mods:
                    ds.append(p)
    deps[m] = ds
order, state = [], {}
def visit(m, stack):
    if state.get(m) == 2:
        return
    if state.get(m) == 1:
        sys.exit("import cycle: " + " -> ".join(stack + [m]))
    state[m] = 1
    for d in deps[m]:
        visit(d, stack + [m])
    state[m] = 2
    order.append(m)
for m in sorted(targets or mods):
    visit(m.removesuffix(".lean"), [])
stale = set()
lean_mtime = os.path.getmtime(lean)
for m in order:
    o = os.path.join(out, m + ".olean")
    if (not os.path.exists(o) or os.path.getmtime(o) < max(os.path.getmtime(m + ".lean"), lean_mtime)
            or any(d in stale for d in deps[m])):
        stale.add(m)
print(" ".join(m for m in order if m in stale))
