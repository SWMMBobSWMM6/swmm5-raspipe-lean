#!/bin/bash
# Null-effect control for the differential test: each deliberate change to the
# extracted C must be caught. Restores extracted.c and the harness at the end.
set -e
cp extracted.c extracted.c.orig
run() { gcc -O0 -ffp-contract=off -w -o harness harness.c -lm && python3 run_compare.py 300 | tail -1; }
for m in \
  's/if (d > 0.0) up += d; else dn -= d;/if (d >= 0.0) up += d; else dn -= 0.5*d;/' \
  's/if (x >= t->e\[m\]) lo = m; else hi = m - 1;/if (x > t->e[m]) lo = m; else hi = m - 1;/' \
  's/else if (2.0 \* dtS > rem) dtS = 0.5 \* rem;/else if (2.0 * dtS > rem) dtS = 0.6 * rem;/' \
  's/D\[k\] -= Lx\[q\] \* yi;/D[k] -= Ux[q] * yi;/'
do
  cp extracted.c.orig extracted.c; sed -i "$m" extracted.c
  echo "mutation: $m"; run
done
mv extracted.c.orig extracted.c
gcc -O0 -ffp-contract=off -w -o harness harness.c -lm
