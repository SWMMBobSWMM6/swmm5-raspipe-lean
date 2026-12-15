/* Runs the functions extracted from raspipe.c on the cases in cases.txt.
   Build: gcc -O0 -ffp-contract=off -o harness harness.c -lm  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MIN(x,y) (((x)<=(y)) ? (x) : (y))
#define MAX(x,y) (((x)>=(y)) ? (x) : (y))
#define FREE(x) { if (x) { free(x); x = NULL; } }
#define TRUE 1
#define FALSE 0
#include "extracted.c"

int main(void)
{
    char kind[16];
    while (scanf("%15s", kind) == 1)
    {
        if (!strcmp(kind, "TAB"))
        {
            int n, nq, k, i;
            double tail;
            TTab t; TCell c;
            scanf("%d %lf", &n, &tail);
            tabAlloc(&t, n);
            for (k = 0; k < n; k++) scanf("%lf %lf", &t.e[k], &t.v[k]);
            tabSplit(&t, tail);
            printf("TAB\n");
            for (k = 0; k < n; k++)
                printf("K %d %.17g %.17g %.17g %.17g\n", k, t.t1[k], t.t2[k], t.v1[k], t.v2[k]);
            memset(&c, 0, sizeof(c));
            c.tab = &t; c.shift = 0.0;
            scanf("%d", &nq);
            for (i = 0; i < nq; i++)
            {
                double x; int hint, kk;
                scanf("%lf %d", &x, &hint);
                c.hint = hint;
                kk = tabFind(&t, x, &c.hint);
                c.hint = hint;
                printf("Q %d %.17g\n", kk, cellV(&c, x));
            }
            tabFree(&t);
        }
        else if (!strcmp(kind, "STEP"))
        {
            double C, r, rem, dtMin, cf; int quiet;
            scanf("%lf %lf %lf %lf %lf %d", &C, &r, &rem, &dtMin, &cf, &quiet);
            printf("STEP %.17g\n", pickStep(C, r, rem, dtMin, cf, quiet));
        }
        else if (!strcmp(kind, "MAT"))
        {
            int n, ne, i, k, a, b;
            double *dg, *kab, *kba;
            TEdge *e;
            scanf("%d %d", &n, &ne);
            dg = (double *)calloc(n, sizeof(double));
            for (i = 0; i < n; i++) scanf("%lf", &dg[i]);
            e = (TEdge *)malloc((ne + 1) * sizeof(TEdge));
            kab = (double *)malloc((ne + 1) * sizeof(double));
            kba = (double *)malloc((ne + 1) * sizeof(double));
            for (i = 0; i < ne; i++) scanf("%d %d %lf %lf", &e[i].a, &e[i].b, &kab[i], &kba[i]);
            ldlSymbolic(n, ne, e);
            {   /* place values the way fluxes() does: Axu = K(lower perm row, higher col) */
                double *pdg = (double *)calloc(n, sizeof(double));
                for (i = 0; i < ne; i++)
                {
                    int p = EdgePos[i], pa = Pinv[e[i].a], pb = Pinv[e[i].b];
                    if (pa < pb) { Axu[p] = kab[i]; Axl[p] = kba[i]; }
                    else         { Axu[p] = kba[i]; Axl[p] = kab[i]; }
                }
                for (i = 0; i < n; i++) pdg[Pinv[i]] = dg[i];
                ldlNumeric(n, pdg);
                printf("MAT\n");
                for (k = 0; k < n; k++) printf("P %d %.17g\n", Perm[k], D[k]);
                free(pdg);
            }
            FREE(Perm); FREE(Pinv); FREE(Ap); FREE(Ai); FREE(Axu); FREE(Axl); FREE(EdgePos);
            FREE(Par); FREE(Flag); FREE(Lnz); FREE(Pat); FREE(Lp); FREE(D); FREE(Y); FREE(Z);
            FREE(Li); FREE(Lx); FREE(Ux);
            free(dg); free(e); free(kab); free(kba);
            (void)a; (void)b;
        }
    }
    return 0;
}
