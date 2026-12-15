/* Extracted verbatim from raspipe.c (SWMM5 RASPIPE 1.3, build 239a0d3a930f). */
/* lines 109-115: TTab */
typedef struct                         // volume table with Jordan split
{
    int     n;                         // number of break points
    double *e, *v, *v1, *v2;           // values at break points
    double *t1, *t2;                   // slopes on [k,k+1); [n-1] is the tail
    double  ePk;                       // where dV/d(eta) first turns down
} TTab;
/* lines 123-133: TCell */
typedef struct                         // computational cell
{
    TTab  *tab;
    double shift;                      // table elevation = eta - shift
    int    node;                       // SWMM node, or -1 for interior cell
    int    pipe;                       // owning pipe for interior cell
    int    unk;                        // position in matrix, or -1 if head fixed
    int    hint;                       // last table interval
    int    canPond;
    double eta, etaLin, etaOld, vOld, zMin, etaTop, src;
} TCell;
/* lines 172-174: LDU globals */
static int     Ne;                     // sparse LDL^T of the cell system
static int    *Perm, *Pinv, *Ap, *Ai, *Lp, *Li, *Lnz, *Par, *Flag, *Pat, *EdgePos;
static double *Axu, *Axl, *Lx, *Ux, *D, *Y, *Z;
/* lines 305-372: tabAlloc .. cellV */
static void tabAlloc(TTab *t, int n)
{
    t->n  = n;
    t->e  = (double *)calloc(n, sizeof(double));
    t->v  = (double *)calloc(n, sizeof(double));
    t->v1 = (double *)calloc(n, sizeof(double));
    t->v2 = (double *)calloc(n, sizeof(double));
    t->t1 = (double *)calloc(n, sizeof(double));
    t->t2 = (double *)calloc(n, sizeof(double));
}

static void tabFree(TTab *t)
{
    FREE(t->e); FREE(t->v); FREE(t->v1); FREE(t->v2); FREE(t->t1); FREE(t->t2);
}

static void tabSplit(TTab *t, double tail)     // Jordan split of dV/d(eta)
{
    int    k, n = t->n;
    double slope, d, prev = 0.0, up = 0.0, dn = 0.0;
    for (k = 1; k < n; k++) if (t->v[k] < t->v[k-1]) t->v[k] = t->v[k-1];
    for (k = 0; k < n; k++)
    {
        slope = (k < n - 1) ? (t->v[k+1] - t->v[k]) / (t->e[k+1] - t->e[k]) : tail;
        d = slope - prev;
        if (d > 0.0) up += d; else dn -= d;
        t->t1[k] = up;
        t->t2[k] = dn;
        prev = slope;
    }
    t->ePk = 1.0e30;
    for (k = 0; k < n; k++) if (t->t2[k] > 0.0) { t->ePk = t->e[k]; break; }
    t->v1[0] = t->v[0];
    t->v2[0] = 0.0;
    for (k = 0; k < n - 1; k++)
    {
        d = t->e[k+1] - t->e[k];
        t->v1[k+1] = t->v1[k] + t->t1[k] * d;
        t->v2[k+1] = t->v2[k] + t->t2[k] * d;
    }
}

static int tabFind(TTab *t, double x, int *hint)
{
    int k = *hint, lo, hi, m, n = t->n;
    if (x < t->e[0]) return -1;
    if (k >= 0 && k < n && x >= t->e[k] && (k == n - 1 || x < t->e[k+1])) return k;
    if (k >= 0 && k + 1 < n && x >= t->e[k+1] && (k + 1 == n - 1 || x < t->e[k+2]))
        return *hint = k + 1;
    if (k > 0 && k < n && x < t->e[k] && x >= t->e[k-1]) return *hint = k - 1;
    lo = 0; hi = n - 1;
    while (lo < hi)
    {
        m = (lo + hi + 1) / 2;
        if (x >= t->e[m]) lo = m; else hi = m - 1;
    }
    return *hint = lo;
}

static double cellV(TCell *c, double eta)
{
    double x = eta - c->shift;
    int    k = tabFind(c->tab, x, &c->hint);
    TTab  *t = c->tab;
    if (k < 0) return 0.0;
    x -= t->e[k];
    return t->v1[k] - t->v2[k] + (t->t1[k] - t->t2[k]) * x;
}
/* lines 378-596: sparse L D U */
typedef struct { int a, b; } TEdge;

static int edgeCmp(const void *x, const void *y)
{
    const TEdge *p = (const TEdge *)x, *q = (const TEdge *)y;
    if (p->a != q->a) return p->a < q->a ? -1 : 1;
    if (p->b != q->b) return p->b < q->b ? -1 : 1;
    return 0;
}

static void mdOrder(int n, int ne, TEdge *e, int *order)
{
    int  **adj, *deg, *cap, *head, *nxt, *prv, *mark, *gone;
    int    i, j, k, v, u, w, d, dmin, pos;

    adj  = (int **)calloc(n + 1, sizeof(int *));
    deg  = (int *)calloc(n + 1, sizeof(int));
    cap  = (int *)calloc(n + 1, sizeof(int));
    head = (int *)malloc((n + 2) * sizeof(int));
    nxt  = (int *)malloc((n + 1) * sizeof(int));
    prv  = (int *)malloc((n + 1) * sizeof(int));
    mark = (int *)malloc((n + 1) * sizeof(int));
    gone = (int *)calloc(n + 1, sizeof(int));

    for (i = 0; i < ne; i++) { deg[e[i].a]++; deg[e[i].b]++; }
    for (i = 0; i < n; i++)
    {
        cap[i] = deg[i] + 4;
        adj[i] = (int *)malloc(cap[i] * sizeof(int));
        deg[i] = 0;
        mark[i] = -1;
    }
    for (i = 0; i < ne; i++)
    {
        adj[e[i].a][deg[e[i].a]++] = e[i].b;
        adj[e[i].b][deg[e[i].b]++] = e[i].a;
    }
    for (i = 0; i <= n; i++) head[i] = -1;
    for (i = 0; i < n; i++)
    {
        nxt[i] = head[deg[i]];
        prv[i] = -1;
        if (nxt[i] >= 0) prv[nxt[i]] = i;
        head[deg[i]] = i;
    }

    dmin = 0;
    for (pos = 0; pos < n; pos++)
    {
        while (dmin < n && head[dmin] < 0) dmin++;
        v = head[dmin];
        head[dmin] = nxt[v];
        if (nxt[v] >= 0) prv[nxt[v]] = -1;
        order[pos] = v;
        gone[v] = 1;

        for (i = 0; i < deg[v]; i++)
        {
            u = adj[v][i];
            if (prv[u] >= 0) nxt[prv[u]] = nxt[u]; else head[deg[u]] = nxt[u];
            if (nxt[u] >= 0) prv[nxt[u]] = prv[u];
        }
        for (i = 0; i < deg[v]; i++)
        {
            u = adj[v][i];
            for (j = k = 0; j < deg[u]; j++)
                if (adj[u][j] != v) { adj[u][k++] = adj[u][j]; mark[adj[u][k-1]] = u; }
            mark[u] = u;
            deg[u] = k;
            for (j = 0; j < deg[v]; j++)
            {
                w = adj[v][j];
                if (mark[w] == u) continue;
                if (deg[u] == cap[u])
                {
                    cap[u] = 2 * cap[u] + 4;
                    adj[u] = (int *)realloc(adj[u], cap[u] * sizeof(int));
                }
                adj[u][deg[u]++] = w;
                mark[w] = u;
            }
        }
        for (i = 0; i < deg[v]; i++)
        {
            u = adj[v][i];
            d = deg[u];
            nxt[u] = head[d];
            prv[u] = -1;
            if (nxt[u] >= 0) prv[nxt[u]] = u;
            head[d] = u;
            if (d < dmin) dmin = d;
        }
    }
    for (i = 0; i < n; i++) free(adj[i]);
    free(adj); free(deg); free(cap); free(head); free(nxt); free(prv); free(mark);
    free(gone);
}

static void ldlSymbolic(int n, int ne, TEdge *e)
{
    int  i, k, p, lnzTotal;
    int *order = (int *)malloc((n + 1) * sizeof(int));
    int *cnt;

    mdOrder(n, ne, e, order);
    Perm = (int *)malloc((n + 1) * sizeof(int));
    Pinv = (int *)malloc((n + 1) * sizeof(int));
    for (i = 0; i < n; i++) { Perm[i] = order[i]; Pinv[order[i]] = i; }
    free(order);

    Ap = (int *)calloc(n + 2, sizeof(int));
    Ai = (int *)malloc((ne + 1) * sizeof(int));
    Axu = (double *)calloc(ne + 1, sizeof(double));
    Axl = (double *)calloc(ne + 1, sizeof(double));
    EdgePos = (int *)malloc((ne + 1) * sizeof(int));
    for (i = 0; i < ne; i++) Ap[MAX(Pinv[e[i].a], Pinv[e[i].b]) + 1]++;
    for (k = 0; k < n; k++) Ap[k+1] += Ap[k];
    cnt = (int *)calloc(n + 1, sizeof(int));
    for (i = 0; i < ne; i++)
    {
        int a = Pinv[e[i].a], b = Pinv[e[i].b];
        k = MAX(a, b);
        p = Ap[k] + cnt[k]++;
        Ai[p] = MIN(a, b);
        EdgePos[i] = p;
    }
    free(cnt);

    Par  = (int *)malloc((n + 1) * sizeof(int));
    Flag = (int *)malloc((n + 1) * sizeof(int));
    Lnz  = (int *)calloc(n + 1, sizeof(int));
    Pat  = (int *)malloc((n + 1) * sizeof(int));
    Lp   = (int *)calloc(n + 2, sizeof(int));
    D    = (double *)calloc(n + 1, sizeof(double));
    Y    = (double *)calloc(n + 1, sizeof(double));
    Z    = (double *)calloc(n + 1, sizeof(double));
    for (k = 0; k < n; k++)
    {
        Par[k] = -1;
        Flag[k] = k;
        Lnz[k] = 0;
        for (p = Ap[k]; p < Ap[k+1]; p++)
        {
            for (i = Ai[p]; Flag[i] != k; i = Par[i])
            {
                if (Par[i] == -1) Par[i] = k;
                Lnz[i]++;
                Flag[i] = k;
            }
        }
    }
    lnzTotal = 0;
    for (k = 0; k < n; k++) { Lp[k] = lnzTotal; lnzTotal += Lnz[k]; }
    Lp[n] = lnzTotal;
    Li = (int *)malloc((lnzTotal + 1) * sizeof(int));
    Lx = (double *)malloc((lnzTotal + 1) * sizeof(double));
    Ux = (double *)malloc((lnzTotal + 1) * sizeof(double));
}

static void ldlNumeric(int n, double *dg)
{
    int    k, p, i, top, len, q;
    double yi, zi;
    for (k = 0; k < n; k++)
    {
        Y[k] = 0.0;
        Z[k] = 0.0;
        top = n;
        Flag[k] = k;
        Lnz[k] = 0;
        for (p = Ap[k]; p < Ap[k+1]; p++)
        {
            i = Ai[p];
            Y[i] += Axu[p];            // K(i,k)
            Z[i] += Axl[p];            // K(k,i)
            for (len = 0; Flag[i] != k; i = Par[i])
            {
                Pat[len++] = i;
                Flag[i] = k;
            }
            while (len > 0) Pat[--top] = Pat[--len];
        }
        D[k] = dg[k];
        for (; top < n; top++)
        {
            i = Pat[top];
            yi = Y[i];
            zi = Z[i];
            Y[i] = 0.0;
            Z[i] = 0.0;
            for (q = Lp[i]; q < Lp[i] + Lnz[i]; q++)
            {
                Y[Li[q]] -= Lx[q] * yi;
                Z[Li[q]] -= Ux[q] * zi;
            }
            q = Lp[i] + Lnz[i];
            Li[q] = k;
            if (D[i] > 0.0)
            {
                Lx[q] = zi / D[i];
                Ux[q] = yi / D[i];
                D[k] -= Lx[q] * yi;
            }
            else Lx[q] = Ux[q] = 0.0;
            Lnz[i]++;
        }
        if (D[k] <= 1.0e-13 * dg[k] || D[k] < 1.0e-14) D[k] = 0.0;  // isolated dry cell
    }
}

static void ldlSolve(int n, double *b)
{
    int k, p;
    for (k = 0; k < n; k++)
        for (p = Lp[k]; p < Lp[k] + Lnz[k]; p++) b[Li[p]] -= Lx[p] * b[k];
    for (k = 0; k < n; k++) b[k] = (D[k] > 0.0) ? b[k] / D[k] : 0.0;
    for (k = n - 1; k >= 0; k--)
        for (p = Lp[k]; p < Lp[k] + Lnz[k]; p++) b[k] -= Ux[p] * b[Li[p]];
}
/* lines 2223-2230 of advanceAll, as a function */
static double pickStep(double RasPipeCourant, double r, double rem, double dtMin,
                       double CourantFactor, int quiet)
{
    const double MAXMOVINGSTEP = 15.0;
    double dtS = rem;
        if (RasPipeCourant > 0.0)
        {
            if (r > 0.0) dtS = MAX(RasPipeCourant / r, dtMin);
            if (CourantFactor > 0.0 && dtS > MAXMOVINGSTEP && !quiet)
                dtS = MAXMOVINGSTEP;
            if (dtS >= rem) dtS = rem;
            else if (2.0 * dtS > rem) dtS = 0.5 * rem;
        }
    return dtS;
}
