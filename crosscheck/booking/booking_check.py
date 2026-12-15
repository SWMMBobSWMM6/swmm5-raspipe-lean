"""Finding F1: SWMM's continuity report vs the RASPIPE solver's own ledger.

Usage: python3 booking_check.py <path to swmm5-raspipe repo> [work dir]

Copies the engine source, adds two prints (SWMM's booked totals in
massbal_getFlowError; the first-step lateral inflow and each routing step's
boundary outflow and flood rates in raspipe_execute), builds it, runs the
RASPIPE decks in tests/v and hecras/decks, and checks Lean's swmm_report_gap identity:

  SWMM (inflow - outflow)  =  solver ledger residual
                              + dt_N/2 (Q_N + F_N) - dt_1/2 q_0
                              + sum_k (Q_k + F_k)(dt_k - dt_k+1)/2

The prints change nothing else; the instrumented build's .rpt files match the
stock build's.
"""
import os, re, shutil, subprocess, sys
REPO = sys.argv[1]
WORK = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'work')
shutil.rmtree(os.path.join(WORK, 'src'), ignore_errors=True)
os.makedirs(WORK, exist_ok=True)
shutil.copytree(os.path.join(REPO, 'src'), os.path.join(WORK, 'src'))
sd = os.path.join(WORK, 'src', 'solver')
p = os.path.join(sd, 'massbal.c'); s = open(p).read()
s = s.replace("    // --- find percent difference between total inflow and outflow\n    FlowTotals.pctError = 0.0;",
 "    fprintf(stderr, \"SWMMBOOK in %.6f out %.6f\\n\", totalInflow, totalOutflow);\n"
 "    // --- find percent difference between total inflow and outflow\n    FlowTotals.pctError = 0.0;", 1)
open(p, 'w').write(s)
p = os.path.join(sd, 'raspipe.c'); s = open(p).read()
old = "    if (RasPipeWarmup > 0 && !WarmDone) warmUp(dt);\n    clearSums();\n    trials = advanceAll(dt, isConverged);"
assert old in s
s = s.replace(old, """    if (RasPipeWarmup > 0 && !WarmDone) warmUp(dt);
    clearSums();
    {
        static int first = 1;
        if (first) { double q0 = 0.0; for (i = 0; i < Npc; i++) if (Node[i].type != OUTFALL) q0 += Node[i].oldLatFlow; fprintf(stderr, "RPQ0 %.9f\\n", q0); first = 0; }
    }
    {
        double vo = VolOut, vf = VolFlood;
        trials = advanceAll(dt, isConverged);
        fprintf(stderr, "RPSTEP %.9f %.9f %.9f\\n", dt, (VolOut - vo) / dt, (VolFlood - vf) / dt);
    }""", 1)
open(p, 'w').write(s)
exe = os.path.join(WORK, 'swmm5_book')
subprocess.run(['gcc', '-O2', '-DRASPIPE_BUILD="booking"', '-U_FORTIFY_SOURCE', '-D_FORTIFY_SOURCE=0',
                '-ffp-contract=off', '-w', '-I' + sd, '-I' + os.path.join(sd, 'include'),
                '-I' + os.path.join(WORK, 'src', 'outfile', 'include'), '-o', exe,
                os.path.join(WORK, 'src', 'run', 'main.c')] + [os.path.join(sd, f) for f in sorted(os.listdir(sd)) if f.endswith('.c')] + ['-lm'],
               check=True)
print('%-12s %6s %10s %8s %8s %10s %14s %14s %10s %9s' % ('model', 'dt_N s', 'q0 cfs', 'Q_N cfs', 'F_N cfs', 'drift ft3', 'SWMM in-out', 'predicted', 'diff ft3', 'SWMM %'))
decks = [os.path.join(REPO, 'tests', 'v', m) for m in sorted(os.listdir(os.path.join(REPO, 'tests', 'v')))]
decks += [os.path.join(REPO, 'hecras', 'decks', m) for m in sorted(os.listdir(os.path.join(REPO, 'hecras', 'decks')))]
for inp in decks:
    m = os.path.basename(inp)
    if not m.endswith('.inp'): continue
    if not re.search(r'(?m)^\s*FLOW_ROUTING\s+RASPIPE', open(inp, errors='replace').read()): continue
    b = os.path.join(WORK, m[:-4])
    r = subprocess.run([exe, inp, b + '.rpt', b + '.out'], capture_output=True, text=True, errors='replace')
    e = r.stderr; rpt = open(b + '.rpt', errors='replace').read()
    st = [tuple(map(float, l.split()[1:])) for l in e.splitlines() if l.startswith('RPSTEP')]
    if not st:
        print('%-12s  no routing steps (SWMM skipped steady state)' % m[:-4]); continue
    q0 = float(re.search(r'RPQ0 (\S+)', e).group(1))
    dt, QN, FN = st[-1]
    drift = sum((st[k][1] + st[k][2]) * (st[k][0] - st[k + 1][0]) / 2 for k in range(len(st) - 1))
    bi, bo = map(float, re.findall(r'SWMMBOOK in (\S+) out (\S+)', e)[-1])
    led = float(re.search(r'Volume ledger.*?= ?(\S+)', rpt).group(1))
    pct = re.search(r'Flow Routing Continuity.*?Continuity Error \(%\) \.+\s+(\S+)', rpt, re.S).group(1)
    pred = led + dt / 2 * (QN + FN) - st[0][0] / 2 * q0 + drift
    print('%-12s %6.0f %10.4f %8.3f %8.3f %10.4f %14.4f %14.4f %10.1e %9s' % (m[:-4], dt, q0, QN, FN, drift, bi - bo, pred, (bi - bo) - pred, pct))
