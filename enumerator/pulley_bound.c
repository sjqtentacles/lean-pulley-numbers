/* Exhaustive enumeration of ideal one-dimensional pulley systems.
 *
 * MODEL
 *  - All forces are vertical. Pulleys and ropes are massless and frictionless.
 *  - A pulley is one of: fixed (on the anchor), on the load, or floating.
 *  - Each pulley has exactly one rope over its sheave; the two strands leave in
 *    the same direction, so the sheave pulls its pulley with 2T in that direction.
 *  - A rope has uniform tension T > 0. Each rope end is tied to the anchor, the
 *    load, the block of a floating pulley, or is the hand (exactly one hand end).
 *  - Anchor points are available at any height; the load is a rigid body that
 *    can be attached at any height. Floating pulleys are points.
 *  - Along a rope, the force directions on successive contacts alternate, unless
 *    a fixed pulley sits between them (a redirect), which costs one pulley.
 *    Two redirects in a row (general variant only) restore the alternation but
 *    remove the height relation between the two contacts.
 *  - With F floating pulleys there must be exactly F+1 ropes, the equilibrium
 *    equations of the floating pulleys must determine all tensions uniquely up
 *    to scale, and all tensions must be strictly positive.
 *  - Heights must be consistent: a rope segment joining two floating pulleys
 *    directly (no redirect) puts one above the other; these relations must be
 *    acyclic.
 *  Mechanical advantage = |net rope force on the load| / hand tension.
 *
 * Usage: pulley N [g|p] [v] [F] [branch]
 *   N pulleys at most; g general or p practical; v prints an example per ratio;
 *   F and branch restrict the search to one slice, for running slices in parallel
 *   (see scripts/run_parallel.sh).
 *
 * This copy also tests the strand-product bound on every rig and reports the
 * result on stderr. Two environment variables relax the definition of a rig,
 * for testing the bound beyond valid rigs:
 *   RS=1  tensions need only be nonzero, not positive;
 *   RH=1  heights need not be consistent.
 * `RS=1 RH=1 pulley_bound 3 g` reports the 341,498 arrangements quoted in the paper.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXF 5
#define MAXR 6
#define MAXT 16

static int N, F, R, B, PRACT = 0;
static int FONLY = -1, BRANCH = -1; /* optional: restrict the search for parallel runs */
static long long C[MAXF + 1][MAXR];   /* C[node][rope]; node 0 = load */
static int usedSheave;
static int edgeCnt[MAXF + 1][MAXF + 1]; /* edgeCnt[a][b] > 0 : a below b */
static int tok[MAXR][MAXT];
static int ntok[MAXR];
static unsigned long long code[MAXR];
static int touch[MAXR];                /* contacts of rope on floating nodes */
static int endsOn[MAXF + 1];           /* rope ends tied to floating node */
static unsigned long long leaves = 0, valid = 0, viol = 0, tight = 0, tri = 0;
static int RS = 0, RH = 0, shown = 0; /* relax: tension signs, heights */
static unsigned long long coupled = 0, coupledExact = 0, coupledBestNum = 0, coupledBestDen = 1;
static unsigned long long violRecip = 0, violMoving = 0, tightMoving = 0, violHull = 0, vwMismatch = 0, violLower = 0;
/* product over ropes of max(1, strands with an end on the load or a floating pulley) */
static long long movingProduct(void) {
    long long p = 1;
    for (int r = 0; r < R; r++) {
        int mu = 0;
        for (int i = 0; i + 1 < ntok[r]; i++)
            if (tok[r][i] <= 24 || tok[r][i + 1] <= 24) mu++;
        p *= (mu > 1 ? mu : 1);
    }
    return p;
}
static long long nonHandProduct(void) {
    long long p = 1;
    for (int r = 1; r < R; r++) {
        int k = 0;
        for (int i = 0; i < ntok[r]; i++) {
            int t = tok[r][i];
            if (t == 30) k++;
            else if (t <= 24 && (((t - 1) / 2) & 1)) k++;
        }
        p *= (k + 1);
    }
    return p;
}
static long long segProduct(void) {
    long long p = 1;
    for (int r = 0; r < R; r++) {
        int k = 0;
        for (int i = 0; i < ntok[r]; i++) {
            int t = tok[r][i];
            if (t == 30) k++;
            else if (t <= 24 && (((t - 1) / 2) & 1)) k++;
        }
        p *= (k + 1);
    }
    return p;
}
/* is the rig 'triangular': can ropes be ordered so each determines one new point from earlier ones? */
static int triangular(void) {
    int known = 0, usedRope = 0; /* bit j-1: floating j known */
    for (int round = 0; round < R; round++) {
        int progress = 0;
        for (int r = 1; r < R; r++) {
            if (usedRope >> r & 1) continue;
            int unknownMask = 0, tieCount[MAXF + 2] = {0}, sheaveOn[MAXF + 2] = {0};
            for (int i = 0; i < ntok[r]; i++) {
                int t = tok[r][i];
                if (t > 24) continue;
                int v = t - 1, node = v / 4, kind = (v / 2) & 1;
                if (node == 0) continue;
                if (!(known >> (node - 1) & 1)) { unknownMask |= 1 << (node - 1); if (kind) sheaveOn[node]++; else tieCount[node]++; }
            }
            if (unknownMask == 0) continue;
            if (unknownMask & (unknownMask - 1)) continue;      /* more than one unknown node */
            int node = 0; while (!(unknownMask >> node & 1)) node++; node++;
            if (sheaveOn[node] || tieCount[node] != 1) continue; /* must be a single tie */
            known |= unknownMask; usedRope |= 1 << r; progress = 1;
        }
        if (!progress) break;
    }
    return known == (1 << F) - 1;
}

typedef struct { long long num, den; char desc[256]; } Rec;
static Rec *recs = NULL;
static int nrecs = 0, caprecs = 0;

static long long gcdll(long long a, long long b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { long long t = a % b; a = b; b = t; }
    return a;
}

static long long det(int n, long long m[MAXF][MAXF]) {
    if (n == 0) return 1;
    if (n == 1) return m[0][0];
    if (n == 2) return m[0][0] * m[1][1] - m[0][1] * m[1][0];
    long long s = 0, sub[MAXF][MAXF];
    for (int c = 0; c < n; c++) {
        if (m[0][c] == 0) continue;
        for (int i = 1; i < n; i++) {
            int cc = 0;
            for (int j = 0; j < n; j++) if (j != c) sub[i - 1][cc++] = m[i][j];
        }
        long long d = det(n - 1, sub);
        s += ((c & 1) ? -1 : 1) * m[0][c] * d;
    }
    return s;
}

static void describe(char *out) {
    out[0] = 0;
    for (int r = 0; r < R; r++) {
        char buf[8];
        if (r) strcat(out, " | ");
        for (int i = 0; i < ntok[r]; i++) {
            int t = tok[r][i];
            if (t == 25) strcat(out, "A");
            else if (t == 31) strcat(out, "H");
            else if (t == 30) strcat(out, "^");
            else {
                int v = t - 1, node = v / 4, kind = (v / 2) & 1, sg = v & 1;
                if (kind) strcat(out, "(");
                if (node == 0) strcat(out, "L"); else { sprintf(buf, "P%d", node); strcat(out, buf); }
                strcat(out, sg ? "+" : "-");
                if (kind) strcat(out, ")");
            }
            if (i + 1 < ntok[r]) strcat(out, " ");
        }
    }
}

static void record(long long num, long long den) {
    for (int i = 0; i < nrecs; i++) if (recs[i].num == num && recs[i].den == den) return;
    if (nrecs == caprecs) { caprecs = caprecs ? caprecs * 2 : 256; recs = realloc(recs, caprecs * sizeof(Rec)); }
    recs[nrecs].num = num; recs[nrecs].den = den;
    describe(recs[nrecs].desc);
    nrecs++;
}

static void leaf(void) {
    leaves++;
    if (F == 0) {
        long long W = C[0][0];
        if (W == 0) return;
        if (PRACT && W < 0) return;
        valid++; tri++;
        { long long p = segProduct(), a = W < 0 ? -W : W; if (a > p) viol++; if (a == p) tight++;
          long long q = movingProduct(); if (a > q) violMoving++; if (a == q) tightMoving++; if (a * p < 1) violRecip++; }
        record(W < 0 ? -W : W, 1);
        return;
    }
    if (!RS) for (int j = 1; j <= F; j++) if (endsOn[j] == 0) return;
    /* every floating row needs entries of both signs */
    for (int j = 1; j <= F; j++) {
        int pos = 0, neg = 0;
        for (int r = 0; r < R; r++) { if (C[j][r] > 0) pos = 1; else if (C[j][r] < 0) neg = 1; }
        if (!RS && (!pos || !neg)) return;
    }
    /* height consistency */
    int lt[MAXF + 1][MAXF + 1];
    for (int a = 1; a <= F; a++) for (int b = 1; b <= F; b++) lt[a][b] = edgeCnt[a][b] > 0;
    for (int k = 1; k <= F; k++) for (int a = 1; a <= F; a++) if (lt[a][k]) for (int b = 1; b <= F; b++) if (lt[k][b]) lt[a][b] = 1;
    if (!RH) for (int a = 1; a <= F; a++) if (lt[a][a]) return;
    /* null vector by cofactors */
    long long t[MAXR], m[MAXF][MAXF];
    int sign = 0;
    for (int r = 0; r < R; r++) {
        for (int i = 0; i < F; i++) { int cc = 0; for (int c = 0; c < R; c++) if (c != r) m[i][cc++] = C[i + 1][c]; }
        long long d = det(F, m);
        if (r & 1) d = -d;
        if (d == 0) return;
        int s = d > 0 ? 1 : -1;
        if (sign == 0) sign = s; else if (s != sign && !RS) return;
        t[r] = d;
    }
    long long W = 0;
    for (int r = 0; r < R; r++) W += C[0][r] * t[r];
    if (W == 0) return;
    if (PRACT && ((W > 0) != (t[0] > 0))) return;
    long long num = W < 0 ? -W : W, den = t[0] < 0 ? -t[0] : t[0];
    long long g = gcdll(num, den);
    valid++;
    { long long p = segProduct(); if (num > p * den) { viol++; if (shown < 6) { char b[256]; describe(b); fprintf(stderr, "   VIOLATION ratio %lld/%lld > product %lld : %s   tensions", num, den, p, b); for (int r = 0; r < R; r++) fprintf(stderr, " %lld", t[r]); fprintf(stderr, "\n"); shown++; } } if (num == p * den) tight++;
      long long q = movingProduct(); if (num > q * den) violMoving++; if (num == q * den) tightMoving++;
      if (num * p < den) violRecip++;
      /* velocities: load moves at 1, anchor at 0; each non-hand rope keeps its length */
      long long mt[MAXF][MAXF], rhs[MAXF], Dn, Nj[MAXF];
      for (int rr = 1; rr <= F; rr++) { for (int j = 1; j <= F; j++) mt[rr - 1][j - 1] = C[j][rr]; rhs[rr - 1] = -C[0][rr]; }
      Dn = det(F, mt);
      for (int j = 0; j < F; j++) {
          long long m2[MAXF][MAXF];
          for (int a = 0; a < F; a++) for (int b = 0; b < F; b++) m2[a][b] = (b == j) ? rhs[a] : mt[a][b];
          Nj[j] = det(F, m2);
      }
      if (Dn < 0) { Dn = -Dn; for (int j = 0; j < F; j++) Nj[j] = -Nj[j]; }
      long long vh = C[0][0] * Dn; for (int j = 0; j < F; j++) vh += C[j + 1][0] * Nj[j];
      if (vh < 0) vh = -vh;
      if (vh * den != num * Dn) vwMismatch++;           /* virtual work: hand speed = ratio */
      long long hi = Dn, lo = 0;
      for (int j = 0; j < F; j++) { if (Nj[j] > hi) hi = Nj[j]; if (Nj[j] < lo) lo = Nj[j]; }
      if (hi - lo > nonHandProduct() * Dn) violHull++;
    }
    if (triangular()) tri++;
    else {
        long long q = movingProduct();
        coupled++;
        if (num == q * den) coupledExact++;
        /* track the largest ratio / bound among rigs the triangular test does not recognise */
        if ((unsigned long long)num * coupledBestDen > coupledBestNum * (unsigned long long)(q * den)) { coupledBestNum = num; coupledBestDen = q * den; }
    }
    record(num / g, den / g);
}

static void startRope(int r, int budget);

static void finishRope(int r, int budget) {
    if (F > 0 && touch[r] == 0) return;
    unsigned long long c = 0, cr = 0;
    for (int i = 0; i < ntok[r]; i++) c = c * 32 + tok[r][i];
    if (r >= 1) {
        for (int i = ntok[r] - 1; i >= 0; i--) cr = cr * 32 + tok[r][i];
        if (c > cr) return;               /* canonical orientation */
        if (r >= 2 && c < code[r - 1]) return; /* canonical rope order */
    }
    code[r] = c;
    if (r == R - 1) {
        if (usedSheave == (1 << F) - 1) leaf();
        return;
    }
    startRope(r + 1, budget);
}

/* returns 0 if the step is geometrically impossible */
static int step(int hasPrev, int prevNode, int prevSign, int node, int sign, int *flip, int *ea, int *eb) {
    *flip = 0; *ea = -1; *eb = -1;
    if (!hasPrev) return 1;
    if (prevSign == sign) { *flip = 1; return 1; }
    if (prevNode >= 1 && node >= 1) {
        if (prevNode == node) { if (RH) return 1; return 0; }
        if (prevSign > 0) { *ea = prevNode; *eb = node; } else { *ea = node; *eb = prevNode; }
    }
    return 1;
}

static void extend(int r, int budget, int hasPrev, int prevNode, int prevSign) {
    int flip, ea, eb;
    /* add a sheave */
    for (int node = 0; node <= F; node++) {
        if (node >= 1 && (usedSheave >> (node - 1) & 1)) continue;
        for (int sign = -1; sign <= 1; sign += 2)
        for (int dbl = 0; dbl <= 1; dbl++) {
            if (dbl) {
                /* two redirects in a row: directions opposite, no height relation */
                if (PRACT || !hasPrev || prevSign == sign) continue;
                flip = 2; ea = -1; eb = -1;
            } else if (!step(hasPrev, prevNode, prevSign, node, sign, &flip, &ea, &eb)) continue;
            if (PRACT && ((node == 0 && sign < 0) || (flip && sign < 0) || (!hasPrev && sign < 0))) continue;
            int cost = flip + (node == 0 ? 1 : 0);
            if (cost > budget) continue;
            int n0 = ntok[r];
            for (int k = 0; k < flip; k++) tok[r][ntok[r]++] = 30;
            tok[r][ntok[r]++] = 1 + node * 4 + 2 + (sign > 0);
            C[node][r] += 2 * sign;
            if (node >= 1) { usedSheave |= 1 << (node - 1); touch[r]++; }
            if (ea >= 0) edgeCnt[ea][eb]++;
            extend(r, budget - cost, 1, node, sign);
            if (ea >= 0) edgeCnt[ea][eb]--;
            if (node >= 1) { usedSheave &= ~(1 << (node - 1)); touch[r]--; }
            C[node][r] -= 2 * sign;
            ntok[r] = n0;
        }
    }
    /* finish the rope */
    if (r == 0) {
        tok[r][ntok[r]++] = 31;
        finishRope(r, budget);
        ntok[r]--;
        return;
    }
    if (!(PRACT && hasPrev && prevSign < 0)) {
        tok[r][ntok[r]++] = 25;
        finishRope(r, budget);
        ntok[r]--;
    }
    for (int node = 0; node <= F; node++) {
        for (int sign = -1; sign <= 1; sign += 2)
        for (int dbl = 0; dbl <= 1; dbl++) {
            if (dbl) {
                if (PRACT || !hasPrev || prevSign == sign) continue;
                flip = 2; ea = -1; eb = -1;
            } else if (!step(hasPrev, prevNode, prevSign, node, sign, &flip, &ea, &eb)) continue;
            if (PRACT && ((node == 0 && sign < 0) || (flip && sign < 0))) continue;
            if (flip > budget) continue;
            int n0 = ntok[r];
            for (int k = 0; k < flip; k++) tok[r][ntok[r]++] = 30;
            tok[r][ntok[r]++] = 1 + node * 4 + (sign > 0);
            C[node][r] += sign;
            if (node >= 1) { touch[r]++; endsOn[node]++; }
            if (ea >= 0) edgeCnt[ea][eb]++;
            finishRope(r, budget - flip);
            if (ea >= 0) edgeCnt[ea][eb]--;
            if (node >= 1) { touch[r]--; endsOn[node]--; }
            C[node][r] -= sign;
            ntok[r] = n0;
        }
    }
}

static void startRope(int r, int budget) {
    ntok[r] = 0; touch[r] = 0;
    for (int j = 0; j <= F; j++) C[j][r] = 0;
    int branch = 0;
    /* anchored start */
    if (!(r == 0 && BRANCH >= 0 && BRANCH != branch)) {
        tok[r][ntok[r]++] = 25;
        extend(r, budget, 0, 0, 0);
        ntok[r]--;
    }
    for (int node = 0; node <= F; node++) {
        for (int sign = -1; sign <= 1; sign += 2) {
            branch++;
            if (r == 0 && BRANCH >= 0 && BRANCH != branch) continue;
            if (PRACT && node == 0 && sign < 0) continue;
            tok[r][ntok[r]++] = 1 + node * 4 + (sign > 0);
            C[node][r] += sign;
            if (node >= 1) { touch[r]++; endsOn[node]++; }
            extend(r, budget, 1, node, sign);
            if (node >= 1) { touch[r]--; endsOn[node]--; }
            C[node][r] -= sign;
            ntok[r]--;
        }
    }
}

static int cmpRec(const void *a, const void *b) {
    const Rec *x = a, *y = b;
    long long l = x->num * y->den, r = y->num * x->den;
    return l < r ? -1 : l > r;
}

int main(int argc, char **argv) {
    N = argc > 1 ? atoi(argv[1]) : 2;
    PRACT = argc > 2 && argv[2][0] == 'p';
    int verbose = argc > 3;
    if (argc > 4) FONLY = atoi(argv[4]);
    if (argc > 5) BRANCH = atoi(argv[5]);
    if (getenv("RS")) RS = 1;
    if (getenv("RH")) RH = 1;
    for (F = 0; F <= N; F++) {
        if (FONLY >= 0 && F != FONLY) continue;
        R = F + 1; B = N - F;
        usedSheave = 0;
        memset(edgeCnt, 0, sizeof edgeCnt);
        memset(endsOn, 0, sizeof endsOn);
        startRope(0, B);
    }
    fprintf(stderr, "%s N=%d rigs=%llu | strand-product: viol %llu, exact %llu | moving-strand product: viol %llu, exact %llu | reciprocal: viol %llu | velocity hull: viol %llu | virtual-work mismatches %llu\n",
            PRACT ? "practical" : "general", N, valid, viol, tight, violMoving, tightMoving, violRecip, violHull, vwMismatch);
    fprintf(stderr, "   rigs not recognised as triangular: %llu, of which meeting the moving-strand bound exactly: %llu, closest ratio/bound = %llu/%llu\n", coupled, coupledExact, coupledBestNum, coupledBestDen);
    qsort(recs, nrecs, sizeof(Rec), cmpRec);
    printf("%s N=%d pulleys: %d distinct ratios, %llu valid systems of %llu candidates\n", PRACT ? "practical" : "general", N, nrecs, valid, leaves);
    for (int i = 0; i < nrecs; i++) {
        if (recs[i].den == 1) printf("%lld", recs[i].num); else printf("%lld/%lld", recs[i].num, recs[i].den);
        if (verbose) printf("\t%s\n", recs[i].desc); else printf(i + 1 < nrecs ? " " : "\n");
    }
    return 0;
}
