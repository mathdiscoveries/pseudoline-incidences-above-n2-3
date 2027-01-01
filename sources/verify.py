#!/usr/bin/env python3
"""Standalone checks for the pseudoline incidence bound I >= c(1-S)n^2-o(n^2).

EXACT  = rational / symbolic arithmetic; these are the finite computations
         marked [exact] in proof.md, each with the numerical comparison
         printed there.
TEST   = bounded finite or floating-point tests; they prove nothing in general.
Exits 0 only if every check passes.
"""
# Standard Library
import random
import sys
from fractions import Fraction as Q

# Third Party
import numpy as np
import sympy as sp

FAILED = []


def check(name, ok, info=''):
    print(('PASS ' if ok else 'FAIL ') + name + (' | ' + str(info) if info
                                                 else ''), flush=True)
    if not ok:
        FAILED.append(name)


a, h = Q(63, 1000), Q(43, 125)
C = [1 - a / 25, (Q(7, 8) - h) * a, Q(0), a / 8, a / 25, h * a]
c = Q(89828723, 268125000)
CF = np.array([float(x) for x in C])
AF, BF = float(a), float(c)
KS = np.arange(1, 7)


def F(u):
    u = np.asarray(u, dtype=float)
    return sum(CF[k - 1] * np.cos(2 * k * u) for k in range(1, 7))


# ---------------------------------------------------------------- constants
def constants():
    check('EXACT c_k >= 0 and sum c_k = 1+a',
          min(C) >= 0 and sum(C) == 1 + a)
    beta = sum(x / (4 * k * k - 1) for k, x in enumerate(C, 1))
    check('EXACT beta = c = 89828723/268125000', beta == c, float(beta))
    check('EXACT 0 < c < 1 and c*199/200 > 1/3 + 1.7/100000',
          0 < c < 1 and c * Q(199, 200) > Q(1, 3) + Q(17, 1000000),
          float(c * Q(199, 200) - Q(1, 3)))

    def s(m):
        return Q(1, 1 - 4 * m * m)

    def g(m):  # (pi/2) * coefficient of e^{2imu} in |sin u|(beta+F(u))
        return beta * s(m) + sum(
            x * (s(m - k) + s(m + k)) / 2 for k, x in enumerate(C, 1))

    check('EXACT Fourier: g_0 = 0', g(0) == 0)
    check('EXACT Fourier: g_m < 0 for m = 2..6',
          all(g(m) < 0 for m in range(2, 7)),
          [round(float(g(m)), 6) for m in range(1, 7)])
    shown = ((2, '-0.18692', 5), (3, '-0.05825', 5), (4, '-0.02309', 5),
             (5, '-0.01905', 5), (6, '-0.000147', 6))
    check('EXACT Fourier: g_2..g_6 round to the printed values',
          all(abs(g(m) - Q(x)) <= Q(1, 2 * 10**d) for m, x, d in shown))
    check('EXACT Fourier: g_m < 0 for m = 7..200 (all terms <= 0)',
          all(g(m) < 0 for m in range(7, 201)))
    # quadrature cross-check of the coefficient formula
    N = 200000
    u = (np.arange(N) + .5) * np.pi / N
    G = np.abs(np.sin(u)) * (BF + F(u))
    err = max(abs((G * np.cos(2 * m * u)).mean() - 2 / np.pi * float(g(m)))
              for m in range(0, 12))
    check('TEST  Fourier formula against quadrature', err < 1e-8, err)


# --------------------------------------------- local inequality, exact part
def bernstein_positive(co, lo, hi, depth=0):
    """Certify sum co[i] x^i > 0 on [lo,hi] by exact Bernstein coefficients."""
    n = len(co) - 1
    w = hi - lo
    # coefficients in y, x = lo + w*y
    q = [Q(0)] * (n + 1)
    for i, x in enumerate(co):
        for j in range(i + 1):
            q[j] += x * sp.binomial(i, j).p * lo**(i - j) * w**j
    b = [sum(Q(int(sp.binomial(i, j)), int(sp.binomial(n, j))) * q[j]
             for j in range(i + 1)) for i in range(n + 1)]
    if min(b) > 0:
        return True, 1
    if b[0] <= 0 or b[-1] <= 0 or depth > 14:
        return False, 1
    mid = (lo + hi) / 2
    l, nl = bernstein_positive(co, lo, mid, depth + 1)
    if not l:
        return False, nl
    r, nr = bernstein_positive(co, mid, hi, depth + 1)
    return r, nl + nr


def frac(x):
    x = sp.Rational(x)
    return Q(int(x.p), int(x.q))


def coeffs(e, x):
    return [frac(v) for v in reversed(sp.Poly(e, x).all_coeffs())]


def local_exact():
    A = sp.Rational(63, 1000)
    c_ = [sp.Rational(x.numerator, x.denominator) for x in C]
    y, x, s, t = sp.symbols('y x s t')
    # r = 2 : z = 1, e^{i phi}, y = cos phi
    E2 = sp.expand(sum(ck * (2 + 2 * sp.chebyshevt(k, y))
                       for k, ck in enumerate(c_, 1)) - 4 * A)
    q, rem = sp.div(E2, 1 + y, y)
    printed = [sp.Rational(3559, 2000), sp.Rational(12033, 50000),
               sp.Rational(34209, 62500), -sp.Rational(40509, 62500),
               -sp.Rational(20412, 15625), sp.Rational(21672, 15625)]
    ok, m = bernstein_positive(coeffs(q, y), Q(-1), Q(1))
    check('EXACT r=2: E = (1+cos phi) Q(cos phi), Q as printed, Q>0',
          rem == 0 and ok and m == 2 and coeffs(q, y) == [frac(v) for v in printed]
          and sp.Poly(q, y).count_roots(-1, 1) == 0, 'boxes=%d' % m)

    # r = 3 : e1 = p, e2 = conj p = b, e3 = 1; s = |p|^2, t = Re p^3
    p, b = sp.symbols('p b')
    P = [sp.Integer(3), p, sp.expand(p * p - 2 * b)]
    for k in range(3, 7):
        P.append(sp.expand(p * P[-1] - b * P[-2] + P[-3]))
    ch = {0: sp.Integer(1), 3: t, 6: 2 * t**2 - s**3,
          9: 4 * t**3 - 3 * t * s**3}

    def in_st(e):
        out = 0
        for (i, j), co in sp.Poly(sp.expand(e), p, b).terms():
            out += co * s**min(i, j) * ch[abs(i - j)]
        return sp.expand(out)

    E3, sq = -3 * A, {}
    for k in range(1, 7):
        cj = P[k].subs({p: b, b: p}, simultaneous=True)
        sq[k] = in_st(P[k] * cj)
        E3 += c_[k - 1] * sq[k]
    E3 = sp.expand(E3)
    shown = {
        1: s,
        2: s**2 + 4 * s - 4 * t,
        4: (s**4 + 12 * s**3 - 28 * s**2 + 16 * s + 8 * t**2
            + t * (16 - 8 * s - 8 * s**2)),
        5: (s**5 + 15 * s**4 - 15 * s**3 - 25 * s**2 + 25 * s
            + t**2 * (20 * s - 20)
            + t * (-10 * s**3 - 40 * s**2 + 100 * s - 50)),
        6: (s**6 + 18 * s**5 + 9 * s**4 - 158 * s**3 + 198 * s**2 - 72 * s
            + 9 - 16 * t**3 + t**2 * (36 * s**2 - 36)
            + t * (-12 * s**4 - 84 * s**3 + 216 * s**2 - 132 * s + 24)),
    }
    check('EXACT r=3: |P_k|^2 for k=1,2,4,5,6 as printed, and c_3 = 0',
          C[2] == 0 and all(sp.expand(sq[k] - e) == 0
                            for k, e in shown.items()))
    top = sp.Rational(11, 25)
    check('EXACT r=3: |P1| >= 11/25 suffices',
          c_[0] * top**2 >= 3 * A)
    c2, c3 = E3.coeff(t, 2), E3.coeff(t, 3)
    c2p = sp.Poly(c2, s)
    d2 = 2 * c2.subs(s, top**2) + 6 * abs(c3) * top**3
    check('EXACT r=3: E(s,t) concave in t for |t|<=s^{3/2}, s<=(11/25)^2',
          sp.degree(E3, t) == 3 and c3 == -16 * c_[5] and d2 < 0
          and c2p.degree() == 2
          and all(v > 0 for v in c2p.all_coeffs()[:-1]), float(d2))
    check('EXACT r=3: curvature bound = -1.27995809550336 < -1.27',
          frac(d2) == Q('-1.27995809550336') and frac(d2) < Q(-127, 100))
    H = sp.expand(E3.subs({s: x**2, t: x**3}))
    y0 = (x - 1) / 2
    H2 = sum(ck * (1 + 2 * sp.chebyshevt(k, y0))**2
             for k, ck in enumerate(c_, 1)) - 3 * A
    check('EXACT r=3: H(x) = sum c_k (1+2T_k((x-1)/2))^2 - 3a',
          sp.expand(H - H2) == 0)
    ok, m = bernstein_positive(coeffs(H, x), Q(-11, 25), Q(11, 25))
    lo = min(float(H.subs(x, sp.Rational(i, 1000)))
             for i in range(-440, 441))
    check('EXACT r=3: H > 0 on [-11/25, 11/25] (Bernstein and Sturm)',
          ok and m == 3 and sp.Poly(H, x).count_roots(-top, top) == 0,
          'boxes=%d, grid minimum %.6g' % (m, lo))

    # Newton identities used for r = 4, 5
    def newton(e, r, kmax):
        pw = [None]
        for k in range(1, kmax + 1):
            v = 0
            for i in range(1, min(k, r + 1)):
                v += (-1)**(i - 1) * e[i] * pw[k - i]
            if k <= r:
                v += (-1)**(k - 1) * k * e[k]
            pw.append(sp.expand(v))
        return pw

    q_, qb = sp.symbols('q qb')
    n4 = newton([1, p, q_, b, 1], 4, 4)
    check('EXACT r=4 power sums',
          sp.expand(n4[2] - (p**2 - 2 * q_)) == 0 and sp.expand(
              n4[4] - (p**4 - 4 * p**2 * q_ + 2 * q_**2 + 4 * p * b - 4))
          == 0)
    n5 = newton([1, p, q_, qb, b, 1], 5, 5)
    check('EXACT r=5 power sums',
          sp.expand(n5[2] - (p**2 - 2 * q_)) == 0 and sp.expand(
              n5[5] - (p**5 - 5 * p**3 * q_ + 5 * p * q_**2 + 5 * p**2 * qb
                       - 5 * q_ * qb - 5 * p * b + 5)) == 0)
    k2 = C[1] / a
    check('EXACT c_2 = 0.531 a', k2 == Q(531, 1000))
    check('EXACT r=4: |P1|^2 >= 13/100 suffices', C[0] * Q(13, 100) >= 2 * a)
    br = C[0] - 4 * a - (4 - 4 * k2) * a * 6 - (1 - k2) * a * Q(13, 100)
    check('EXACT r=4: bracket > 0', br > 0 and 4 * k2 - 2 == Q(124, 1000),
          float(br))
    check('EXACT r=4: bracket = 0.03251089 > 0.0325',
          br == Q('0.03251089') and br > Q(325, 10000))
    R, W = Q(13, 50), Q(3, 4)
    check('EXACT r=5: |P1| >= 13/50 or |P2| >= 7/5 suffices',
          C[0] * R**2 >= a and C[1] * Q(49, 25) >= a)
    check('EXACT r=5: |e2| <= 3/4 otherwise', (Q(7, 5) + R**2) / 2 <= W)
    br = (C[0] - 2 * a - Q(124, 1000) * a * W - 2 * a * R * W
          - Q(2, 5) * a * R**3)
    check('EXACT r=5: bracket >= 4/5', br >= Q(4, 5), float(br))
    check('EXACT r=5: discriminant <= 0',
          a * W**2 <= Q(4, 5) * Q(124, 1000))


# ----------------------------------------------- local inequality, tests
def excess(th):  # th: (..., r)
    r = th.shape[-1]
    z = np.exp(1j * th)
    w, tot = np.ones_like(z), 0.
    for k in range(1, 7):
        w = w * z
        if CF[k - 1]:
            tot = tot + CF[k - 1] * np.abs(w.sum(-1))**2
    return tot - AF * (6 - r)


def excess_grid(r, N):
    """excess at (0, 2 pi i_2/N, ..., 2 pi i_r/N) for all i_2, ..., i_r."""
    root = np.exp(2j * np.pi * np.arange(N) / N)
    zk = {k: root[k * np.arange(N) % N] for k in range(1, 7) if CF[k - 1]}
    out = np.empty((N,) * (r - 1))
    for i in range(N):  # slice by slice, to keep the arrays small
        tot = 0.
        for k, z in zk.items():
            P = 1 + z[i]
            for _ in range(r - 2):
                P = np.add.outer(P, z)
            tot = tot + CF[k - 1] * (P.real**2 + P.imag**2)
        out[i] = tot - AF * (6 - r)
    return out


def local_tests():
    rng, err = np.random.default_rng(4), 0
    for r, N in ((2, 7200), (3, 720), (4, 96), (5, 40)):
        val = excess_grid(r, N)
        m = val.min()
        check('TEST  (4) on angles 2 pi i/%d, r=%d' % (N, r), m > -1e-12,
              '%d points, min %.3g' % (val.size, m))
        i = rng.integers(0, N, (2000, r))
        i[:, 0] = 0
        err = max(err, abs(val[tuple(i[:, 1:].T)]
                           - excess(2 * np.pi * i / N)).max())
    check('TEST  grid values agree with direct evaluation', err < 1e-10, err)
    # local descent from random and near-regular starts
    rng = np.random.default_rng(1)
    for r in range(2, 6):
        th = rng.uniform(0, 2 * np.pi, (1000, r))
        reg = 2 * np.pi * np.arange(r) / r
        th[:500] = reg + rng.normal(0, .3, (500, r))
        val, step = excess(th), np.full(1000, .3)
        for _ in range(1500):
            new = th + rng.normal(0, 1, th.shape) * step[:, None]
            nv = excess(new)
            good = nv < val
            th[good], val[good] = new[good], nv[good]
            step = np.clip(np.where(good, step * 1.5, step * .93), 1e-9, 1)
        check('TEST  (4) random descent, r=%d' % r, val.min() > -1e-12,
              'min %.6g' % val.min())
    # equivalence with the angle form
    err = 0
    for _ in range(300):
        r = int(rng.integers(2, 9))
        t = rng.uniform(0, 7, r)
        M = F(t[:, None] - t[None])
        lhs = r + M.sum() - r * float(sum(C)) - 2 * AF * (3 - r)
        err = max(err, abs(lhs - excess(2 * t)))
    check('TEST  (4) equals its form with F', err < 1e-10, err)


# ------------------------------------------------- determinant inequality
def normalise(v):
    """Approximately balance vectors spanning the plane by descent on SL₂.

    For a symmetric traceless direction A with A² = I, the Hessian of
    total length along exp(tA), divided by the current total length, lies
    in [1, 2]. Use a half step and stop when the normalized moment
    |sum |v| exp(2i theta)| / sum |v| falls below 1e-13 or after 300 iterations.
    """
    for _ in range(300):
        n = np.hypot(v[:, 0], v[:, 1])
        ok = n > 0
        th = np.arctan2(v[:, 1], v[:, 0])
        z = (n[ok] * np.exp(2j * th[ok])).sum() / n.sum()
        if abs(z) < 1e-13:
            break
        # exp(-(L/2) A), where L = abs(z) and A is the symmetric traceless unit direction.
        L = abs(z)
        A = np.array([[z.real, z.imag], [z.imag, -z.real]]) / L
        E = np.cosh(L / 2) * np.eye(2) - np.sinh(L / 2) * A
        v = v @ E.T
    return v


def det_tests():
    rng = np.random.default_rng(2)
    worst, resid, cnt = -1e9, 0, 0
    for trial in range(1500):
        k = int(rng.integers(2, 13))
        v = rng.normal(size=(k, 2)) * rng.exponential(1, (k, 1))
        kind = trial % 4
        if kind == 1:  # nearly one direction
            v[:, 1] *= 10.**(-rng.uniform(1, 3))
        if kind == 2 and k > 3:  # vanishing vectors
            v[:2] = 0
        if kind == 3:  # few directions
            v = v[rng.integers(0, min(3, k), k)] * rng.uniform(.1, 2, (k, 1))
        D0 = np.abs(v[:, :1] * v[:, 1:].T - v[:, 1:] * v[:, :1].T)
        if D0.sum() < 1e-9:
            continue
        w = normalise(v)
        D = np.abs(w[:, :1] * w[:, 1:].T - w[:, 1:] * w[:, :1].T)
        th = np.arctan2(w[:, 1], w[:, 0])
        n = np.hypot(w[:, 0], w[:, 1])
        resid = max(resid, abs((n * np.exp(2j * th)).sum()) / n.sum(),
                    abs(D - D0).max() / D0.max())
        worst = max(worst, ((D * F(th[:, None] - th[None])).sum()
                            + BF * D.sum()) / D.sum())
        cnt += 1
    check('TEST  (5) random / degenerate vectors', worst < 1e-9
          and resid < 1e-6, '%d sets, max lhs %.4g, residual %.2g' %
          (cnt, worst, resid))


# ------------------------------------------------------- wiring diagrams
def random_sequence(n, rnd, first=0, greedy=.5):
    """Random allowable sequence: list of (position, block labels)."""
    pi, out = list(range(1, n + 1)), []
    if first:
        s = rnd.randrange(0, n - first + 1)
        out.append((s, pi[s:s + first]))
        pi[s:s + first] = pi[s:s + first][::-1]
    while True:
        asc = [i for i in range(n - 1) if pi[i] < pi[i + 1]]
        if not asc:
            return out
        s = rnd.choice(asc)
        e = s + 2
        while e < n and pi[e - 1] < pi[e] and rnd.random() < greedy:
            e += 1
        while s > 0 and pi[s - 1] < pi[s] and rnd.random() < greedy:
            s -= 1
        out.append((s, pi[s:e]))
        pi[s:e] = pi[s:e][::-1]


def heights(pi, n):
    out = [Q(0)]
    for j in pi:
        out.append(out[-1] + Q(2 * j - 1, 2 * n * n))
    return out


def tiling_ok(n, seq, k):
    t = [None] + [Q(2 * j - 1, 2 * n) for j in range(1, n + 1)]
    cls = [None] + [min(k - 1, int(t[j] * k)) for j in range(1, n + 1)]
    pi = list(range(1, n + 1))
    f = heights(pi, n)
    if any(f[m] != Q(m * m, 2 * n * n) for m in range(n + 1)):
        return False
    crossed, total = set(), Q(0)
    for s, blk in seq:
        r = len(blk)
        if pi[s:s + r] != list(blk) or list(blk) != sorted(blk):
            return False
        new = pi[:s] + blk[::-1] + pi[s + r:]
        g = heights(new, n)
        if any(g[m] < f[m] for m in range(n + 1)):
            return False
        if any(g[m] <= f[m] for m in range(s + 1, s + r)):
            return False
        area = sum(g[m] - f[m] for m in range(n + 1)) / n
        pairs = [(blk[i], blk[j]) for i in range(r) for j in range(i + 1, r)]
        if area != sum(t[l] - t[j] for j, l in pairs) / (n * n):
            return False
        if crossed & set(pairs):
            return False
        crossed |= set(pairs)
        total += area
        # Jacobian mass of (u_a,u_b) on the polygon by Green's formula
        for A in range(k):
            for B in range(A + 1, k):
                def line(perm):
                    ua, acc = Q(0), Q(0)
                    for j in perm:
                        if cls[j] == B:
                            acc += ua  # u_a is constant along this step
                        if cls[j] == A:
                            ua += Q(1, n)
                    return acc / n
                got = line(pi) - line(new)
                want = Q(sum(cls[j] == A and cls[l] == B for j, l in pairs),
                         n * n)
                if got != want:
                    return False
        pi, f = new, g
    fin = all(f[m] == Q(m, n) - Q(m * m, 2 * n * n) for m in range(n + 1))
    return (fin and len(crossed) == n * (n - 1) // 2
            and total == Q(n * n - 1, 6 * n * n))


def wiring_tests():
    rnd = random.Random(3)
    ok = mel = pen = agg = True
    cnt = 0
    for trial in range(400):
        n = rnd.randrange(3, 13)
        first = n // 2 if trial % 3 == 0 and n >= 4 else 0
        seq = random_sequence(n, rnd, first, rnd.choice([0, .5, .9]))
        ok &= tiling_ok(n, seq, rnd.randrange(2, 5))
        r = sorted((len(b) for _, b in seq), reverse=True)
        if r[0] < n:
            mel &= sum(3 - x for x in r) >= 3
        pen &= all(sum(r[:q]) <= n + q * (q - 1) // 2
                   for q in range(1, len(r) + 1))
        th = np.array([rnd.uniform(0, 7) for _ in range(n + 1)])
        for _, b in seq:
            v = th[b]
            M = F(v[:, None] - v[None])
            agg &= (len(b) + M.sum() - len(b) * float(F(0))
                    >= 2 * AF * (3 - len(b)) - 1e-10)
        cnt += 1
    check('TEST  tiling, areas, disjointness, Jacobian masses (exact)', ok,
          '%d diagrams, 3..12 pseudolines' % cnt)
    check('TEST  sum(3-r_v) >= 3 off pencils', mel)
    check('TEST  r_1+...+r_q <= n+q(q-1)/2', pen)
    check('TEST  (4) at every vertex, random label angles', agg)


def polygon_example():
    for m in (5, 6, 9, 12, 20):
        an = 2 * np.pi * np.arange(m) / m
        ax = np.pi * np.arange(m) / m
        L = np.vstack([np.c_[np.cos(an), np.sin(an), -np.ones(m)],
                       np.c_[-np.sin(ax), np.cos(ax), np.zeros(m)]])
        n, pts = 2 * m, {}
        i, j = np.triu_indices(n, 1)
        X = np.cross(L[i], L[j])
        X /= np.linalg.norm(X, axis=1)[:, None]
        inc = np.abs(X @ L.T) < 1e-9
        for row in inc:
            pts[tuple(np.flatnonzero(row))] = 1
        r = sorted(map(len, pts), reverse=True)
        want = sorted([m] + [2] * m + [3] * (m * (m - 1) // 2), reverse=True)
        I = sum(r)
        if m == 20 or r != want:
            check('TEST  m-gon sides + axes: t_m=1,t_2=m,t_3=m(m-1)/2',
                  r == want and sum(x * (x - 1) for x in r) == n * (n - 1),
                  'm=%d I/n^2=%.4f, limit 3/8 > 3c/4=%.4f' %
                  (m, I / n**2, .75 * BF))
    check('EXACT 3/8 > c*3/4', Q(3, 8) > c * Q(3, 4))


if __name__ == '__main__':
    constants()
    local_exact()
    local_tests()
    det_tests()
    wiring_tests()
    polygon_example()
    print('%d failures' % len(FAILED), FAILED)
    sys.exit(1 if FAILED else 0)
