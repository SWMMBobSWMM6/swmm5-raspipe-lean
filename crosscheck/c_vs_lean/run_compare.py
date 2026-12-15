"""Differential test: the C functions extracted from raspipe.c against the Lean models.

Usage (from this folder):  python3 run_compare.py [cases]   (default 400 tables)
Needs ./harness (see harness.c) and the Lean project built one folder up.
Every input is a binary fraction, so C reads it exactly; Lean computes in exact
rationals; the outputs are compared with a relative tolerance of 1e-9.
"""
import json, os, random, subprocess, sys
from fractions import Fraction as F

random.seed(20261215)
NT = int(sys.argv[1]) if len(sys.argv) > 1 else 400
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))

def bf(maxnum, den):       # a random binary fraction
    return F(random.randint(0, maxnum), den)

tabs, steps, mats = [], [], []
for _ in range(NT):
    n = random.randint(1, 10)
    e = [F(random.randint(-64, 64), 16)]
    for _ in range(n - 1): e.append(e[-1] + F(random.randint(1, 48), 16))
    v = [F(0) if random.random() < 0.5 else bf(32, 8)]
    for _ in range(n - 1): v.append(v[-1] + F(random.randint(-8, 40), 8))   # some falls, to test the repair
    tail = F(0) if random.random() < 0.4 else bf(64, 8)
    qs = []
    for _ in range(14):
        c = random.random()
        if c < 0.15: x = e[0] - bf(32, 16) - F(1, 64)
        elif c < 0.35: x = random.choice(e)
        elif c < 0.55 and n > 1:
            k = random.randrange(n - 1); x = (e[k] + e[k + 1]) / 2
        elif c < 0.7: x = e[-1] + bf(64, 16)
        else: x = e[0] + F(random.randint(-16, int((e[-1] - e[0]) * 16) + 32), 16)
        qs.append((x, random.randint(0, n + 1)))
    tabs.append((n, tail, e, v, qs))
for _ in range(NT):
    C = random.choice([F(0), F(9, 10), F(1, 2), F(3, 4)])
    r = F(0) if random.random() < 0.2 else F(random.randint(1, 4000), 1024)
    rem = F(random.randint(1, 4000), 16)
    dtMin = random.choice([F(1, 10), F(1), F(20), F(1, 2)])
    cf = random.randint(0, 1); quiet = random.randint(0, 1)
    steps.append((C, r, rem, dtMin, cf, quiet))
for _ in range(NT // 2):
    n = random.randint(2, 7)
    pairs = [(a, b) for a in range(n) for b in range(a + 1, n) if random.random() < 0.5]
    if not pairs: pairs = [(0, 1)]
    P = [F(0) if random.random() < 0.3 else F(random.randint(1, 16), 4) for _ in range(n)]
    dg = P[:]
    K = {}
    for (a, b) in pairs:
        L, R = (a, b) if random.random() < 0.5 else (b, a)
        af, bfv = F(random.randint(0, 16), 4), F(random.randint(0, 16), 4)
        K[(L, R)] = -bfv; K[(R, L)] = -af          # fluxes(): K(L,R) = -w b, K(R,L) = -w a
        dg[L] += af; dg[R] += bfv
    for i in range(n):                              # faces to stage cells: diagonal only
        if random.random() < 0.3: dg[i] += F(random.randint(1, 16), 4)
    mats.append((n, pairs, dg, K))

def fx(x): return repr(float(x))
lines = []
for (n, tail, e, v, qs) in tabs:
    lines.append('TAB %d %s %s' % (n, fx(tail), ' '.join('%s %s' % (fx(a), fx(b)) for a, b in zip(e, v))))
    lines.append('%d %s' % (len(qs), ' '.join('%s %d' % (fx(x), h) for x, h in qs)))
for s in steps:
    C, r, rem, dtMin, cf, quiet = s
    lines.append('STEP %s %s %s %s %d %d' % (fx(C), fx(r), fx(rem), fx(dtMin), cf, quiet))
for (n, pairs, dg, K) in mats:
    lines.append('MAT %d %d %s %s' % (n, len(pairs), ' '.join(fx(d) for d in dg),
        ' '.join('%d %d %s %s' % (a, b, fx(K[(a, b)]), fx(K[(b, a)])) for a, b in pairs)))
open(os.path.join(HERE, 'cases.txt'), 'w').write('\n'.join(lines) + '\n')
cout = subprocess.run([os.path.join(HERE, 'harness')], input='\n'.join(lines) + '\n',
                      capture_output=True, text=True, check=True).stdout.split('\n')

# --- parse C output
ci = iter(cout)
C_tab, C_step, C_mat = [], [], []
for (n, tail, e, v, qs) in tabs:
    assert next(ci) == 'TAB'
    ks = [tuple(map(float, next(ci).split()[2:])) for _ in range(n)]
    qq = []
    for _ in qs:
        p = next(ci).split(); qq.append((int(p[1]), float(p[2])))
    C_tab.append((ks, qq))
for _ in steps:
    C_step.append(float(next(ci).split()[1]))
for (n, pairs, dg, K) in mats:
    assert next(ci) == 'MAT'
    C_mat.append([(int(p[1]), float(p[2])) for p in (next(ci).split() for _ in range(n))])

# --- the same cases for Lean, as exact rationals
def rs(x):
    x = F(x); return '%d/%d' % (x.numerator, x.denominator)
LL = []
for (n, tail, e, v, qs) in tabs:
    LL.append('TAB %d %s %s | %s' % (n, rs(tail), ' '.join('%s %s' % (rs(a), rs(b)) for a, b in zip(e, v)),
                                     ' '.join('%s %d' % (rs(x), h) for x, h in qs)))
for (C, r, rem, dtMin, cf, quiet) in steps:
    LL.append('STEP %s %s %s %s %d %d' % (rs(C), rs(r), rs(rem), rs(dtMin), cf, quiet))
for (n, pairs, dg, K), cm in zip(mats, C_mat):
    order = [p for p, _ in cm]
    LL.append('MAT %d %s | %s | %s' % (n, ' '.join(map(str, order)), ' '.join(rs(d) for d in dg),
        ' '.join('%d %d %s %s' % (a, b, rs(K[(a, b)]), rs(K[(b, a)])) for a, b in pairs)))
open(os.path.join(HERE, 'cases_lean.txt'), 'w').write('\n'.join(LL) + '\n')
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
lout = subprocess.run(['lake', 'env', 'lean', '--run', os.path.join(HERE, 'Compare.lean'), os.path.join(HERE, 'cases_lean.txt')], cwd=ROOT,
                      capture_output=True, text=True, env=env)
if lout.returncode != 0:
    print(lout.stdout[-3000:], lout.stderr[-3000:]); sys.exit(1)
lo = lout.stdout.strip().split('\n')

def q(s):
    a, b = s.split('/'); return int(a) / int(b)
def close(c, l, scale=1.0):
    return abs(c - l) <= 1e-9 * max(1.0, abs(l), scale)

res = dict(tables=len(tabs), table_values=0, table_bad=0, queries=0, find_bad=0, cellv_bad=0,
           steps=len(steps), step_bad=0, matrices=len(mats), pivots=0, pivot_bad=0)
for (n, tail, e, v, qs), (ks, qq), line in zip(tabs, C_tab, lo[:len(tabs)]):
    a, b = line.split(' | ')
    lv = list(map(q, a.split()))
    for k in range(n):
        for j in range(4):
            res['table_values'] += 1
            if not close(ks[k][j], lv[4 * k + j], 1.0): res['table_bad'] += 1
    lq = b.split()
    for i, (kk, cv) in enumerate(qq):
        res['queries'] += 1
        if kk != int(lq[2 * i]): res['find_bad'] += 1
        if not close(cv, q(lq[2 * i + 1])): res['cellv_bad'] += 1
i0 = lo.index('STEPS')
for k, c in enumerate(C_step):
    if not close(c, q(lo[i0 + 1 + k])): res['step_bad'] += 1
m0 = lo.index('MATS')
for k, cm in enumerate(C_mat):
    lp = list(map(q, lo[m0 + 1 + k].split()))
    dgmax = max(float(x) for x in mats[k][2])
    for (perm, d), l in zip(cm, lp):
        res['pivots'] += 1
        if not close(d, l, dgmax): res['pivot_bad'] += 1
pts = []
for (n, pairs, dg, K), cm in zip(mats, C_mat):
    cs = [float(dg[j]) + sum(float(K.get((i, j), 0)) for i in range(n) if i != j) for j in range(n)]
    pts += [[min(cs), d] for (_, d) in cm]
res_out = dict(res, pivot_points=pts)
json.dump(res_out, open(os.path.join(HERE, 'compare_result.json'), 'w'))
print(res)
