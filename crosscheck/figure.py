"""Draws docs/figure.png from the two cross-checks.
Left: Finding F1, SWMM's booked continuity residual against the Lean identity's
prediction, for every RASPIPE deck in swmm5-raspipe (booking/booking_output.txt).
Right: the pivots RASPIPE's own ldlNumeric computes on 500 random matrices of the
code's form, against the smallest column sum of each matrix
(c_vs_lean/compare_result.json); Stage 5 proves no pivot falls below it.
Usage: python3 figure.py
"""
import json, os
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
rows = [l.split() for l in open(os.path.join(HERE, 'booking', 'booking_output.txt')).read().splitlines()[1:]]
rows = [r for r in rows if 'routing' not in ' '.join(r)]
sw = np.array([float(r[-4]) for r in rows]); pr = np.array([float(r[-3]) for r in rows])
d = json.load(open(os.path.join(HERE, 'c_vs_lean', 'compare_result.json')))
pts = np.array(d['pivot_points'])

plt.rcParams.update({'font.size': 10, 'font.family': 'DejaVu Sans'})
fig, (a1, a2) = plt.subplots(1, 2, figsize=(11, 4.6))
lim = 3000
a1.plot([-lim, lim], [-lim, lim], color='#94a3b8', lw=1, label='equal')
a1.scatter(pr, sw, s=28, color='#1d4ed8', zorder=3, label='%d RASPIPE runs' % len(sw))
a1.set_xscale('symlog', linthresh=1e-3); a1.set_yscale('symlog', linthresh=1e-3)
a1.set_xlim(-2, lim); a1.set_ylim(-2, lim)
ticks = [-1, 0, 1e-3, 1, 1e3]
a1.set_xticks(ticks); a1.set_yticks(ticks)
a1.set_xticklabels(['-1', '0', '0.001', '1', '1000']); a1.set_yticklabels(['-1', '0', '0.001', '1', '1000'])
a1.set_xlabel('Lean: ledger + dt/2 (Q_N + F_N) - dt/2 q_0 + drift, ft³')
a1.set_ylabel('SWMM booked inflow - outflow, ft³')
a1.set_title('F1: what SWMM reports is the booking, to 1e-6 ft³', fontsize=10)
a1.legend(loc='upper left', fontsize=8, frameon=False)
a2.plot([0, pts[:, 0].max()], [0, pts[:, 0].max()], color='#94a3b8', lw=1, label='pivot = smallest column sum')
a2.scatter(pts[:, 0], pts[:, 1], s=8, alpha=0.5, color='#16a34a', label='%d pivots from ldlNumeric' % len(pts))
a2.set_xlabel('smallest column sum of the matrix')
a2.set_ylabel('pivot D[k] from the C code')
a2.set_title('Stage 5: no pivot falls below the column bound', fontsize=10)
a2.legend(loc='upper left', fontsize=8, frameon=False)
for ax in (a1, a2):
    ax.spines[['top', 'right']].set_visible(False)
fig.tight_layout()
out = os.path.join(HERE, '..', 'docs', 'figure.png')
fig.savefig(out, dpi=200)
print('wrote', os.path.normpath(out), '; booking runs', len(sw), '; max |diff|', max(abs(float(r[-2])) for r in rows))
