"""Finding F2: a ponding manhole loses its RASPIPE_PRESSURE_AREA storage above its last table point.

Usage: python3 tail_check.py <path to swmm5-raspipe repo> [work dir]

Builds the engine with one print after buildNodeTable's call to tabSplit, then
runs HEC's EXTRAN 1 deck (hecras/decks/p06_pa.inp, RASPIPE_PRESSURE_AREA 12.566)
with ALLOW_PONDING YES and a ponded area of 1000 ft2 at every junction. For each
manhole cell it prints the plan area just below the last table point (the rim)
and the slope the table uses above it.

It works on the code before the fix (build 239a0d3a930f, tail_output.txt) and
after it (swmm5-raspipe #3, tail_output_fixed.txt), and says which one it found.
"""
import os, shutil, subprocess, sys
REPO = sys.argv[1]
WORK = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'work')
shutil.rmtree(os.path.join(WORK, 'src'), ignore_errors=True)
os.makedirs(WORK, exist_ok=True)
shutil.copytree(os.path.join(REPO, 'src'), os.path.join(WORK, 'src'))
sd = os.path.join(WORK, 'src', 'solver')
p = os.path.join(sd, 'raspipe.c'); s = open(p).read()
call = None
for c in ("    tabSplit(t, c->canPond ? Node[i].pondedArea : TFLOOD);\n", "    tabSplit(t, tail);\n"):
    if c + "    free(e);" in s:
        call = c
assert call, 'buildNodeTable has neither form of the tail'
print('code:', 'before the fix' if 'canPond' in call else 'with the fix (swmm5-raspipe #3)')
old = call + "    free(e);"
s = s.replace(old, call + """    if (c->canPond && RasPipePressArea > 0.0 && t->n > 2)
        fprintf(stderr, "NODETAB %s %.3f %.3f %.4f %.4f %.3f %.3f\\n", Node[i].ID, Node[i].pondedArea,
            RasPipePressArea * bar, crown, t->e[t->n-1],
            (t->v[t->n-1] - t->v[t->n-2]) / (t->e[t->n-1] - t->e[t->n-2]), t->t1[t->n-1] - t->t2[t->n-1]);
    free(e);""", 1)
open(p, 'w').write(s)
exe = os.path.join(WORK, 'swmm5_tail')
subprocess.run(['gcc', '-O2', '-DRASPIPE_BUILD="tail"', '-U_FORTIFY_SOURCE', '-D_FORTIFY_SOURCE=0',
                '-ffp-contract=off', '-w', '-I' + sd, '-I' + os.path.join(sd, 'include'),
                '-I' + os.path.join(WORK, 'src', 'outfile', 'include'), '-o', exe,
                os.path.join(WORK, 'src', 'run', 'main.c')] + [os.path.join(sd, f) for f in sorted(os.listdir(sd)) if f.endswith('.c')] + ['-lm'],
               check=True)
s = open(os.path.join(REPO, 'hecras', 'decks', 'p06_pa.inp')).read().replace('ALLOW_PONDING NO', 'ALLOW_PONDING YES')
a = s.index('[JUNCTIONS]'); b = s.index('[', a + 5)
rows = []
for l in s[a:b].split('\n'):
    f = l.split()
    if len(f) >= 6 and not l.startswith(';'): f[5] = '1000'; l = '\t'.join(f)
    rows.append(l)
deck = os.path.join(WORK, 'p06_ponding.inp')
open(deck, 'w').write(s[:a] + '\n'.join(rows) + s[b:])
r = subprocess.run([exe, deck, deck[:-4] + '.rpt', deck[:-4] + '.out'], capture_output=True, text=True)
print('%-8s %8s %8s %10s %10s %14s %14s %14s' % ('node', 'ponded', 'P*bar', 'crown ft', 'last pt ft', 'area below', 'area above', 'intended above'))
for l in r.stderr.splitlines():
    if not l.startswith('NODETAB'): continue
    _, nid, pond, pbar, crown, elast, below, above = l.split()
    print('%-8s %8s %8s %10s %10s %14s %14s %14.3f' % (nid, pond, pbar, crown, elast, below, above, float(pond) + float(pbar)))
