"""Test connected extraction including the singleton term, on small finite lattices."""

import numpy as np, itertools, sys


# Each set of sites is a bit mask. The hull includes all sites touching that set.
def setup(cells):
    n = len(cells)
    touch = [
        [max(abs(a[i] - b[i]) for i in range(len(a))) <= 1 for b in cells]
        for a in cells
    ]
    nb = [sum(1 << j for j in range(n) if touch[i][j]) for i in range(n)]

    def hull(m):
        r = 0
        for i in range(n):
            if m >> i & 1:
                r |= nb[i]
        return r

    H = [hull(m) for m in range(1 << n)]

    def conn(m):
        if m == 0:
            return False
        c = m & -m
        while True:
            d = H[c] & m
            if d == c:
                return c == m
            c = d

    return n, H, [conn(m) for m in range(1 << n)]


# Evaluate the gas recursively by resolving the first unassigned site.
def expo(n, H, conn, cell, K):
    full = (1 << n) - 1
    from functools import lru_cache

    subs = [m for m in range(1, 1 << n) if conn[m]]

    @lru_cache(None)
    # An uncovered site still carries its block weight even if it touches a polymer.
    def f(free, avail):
        if free == 0:
            return 1.0
        i = free & -free
        tot = 0.0

        tot += cell[i.bit_length() - 1] * f(free ^ i, avail & ~i)
        if avail & i:
            for X in subs:
                if X & i and (X & ~avail) == 0 and (X & ~free) == 0 and K[X] != 0.0:
                    tot += K[X] * f(free & ~X, avail & ~H[X])
        return tot

    return f(full, full)


# Nmin = 1 includes singletons. Nmin = 2 is the deliberately incorrect control.
def run(cells, smax, seed, Nmin):
    n, H, conn = setup(cells)
    rng = np.random.default_rng(seed)
    size = lambda m: bin(m).count("1")
    V = rng.normal(size=n) * 0.5
    eV = np.exp(-V)
    K = [rng.normal() * 0.3 if conn[m] else 0.0 for m in range(1 << n)]
    F = {
        m: {i: rng.normal() * 0.4 for i in range(n) if m >> i & 1}
        for m in range(1, 1 << n)
        if conn[m] and size(m) <= smax
    }
    lhs = expo(n, H, conn, eV, K)

    dp = {(0, 0): 1.0}
    for m, f in F.items():
        J = np.exp(sum(f.values())) - 1
        new = dict(dp)
        for (u, c), v in dp.items():
            k = (u | m, min(c + 1, 2))
            new[k] = new.get(k, 0) + v * J
        dp = new
    Jp = [0.0] * (1 << n)
    for (u, c), v in dp.items():
        if u and conn[u] and c >= Nmin:
            Jp[u] += v
    prod = lambda m, a: np.prod([a[i] for i in range(n) if m >> i & 1]) if m else 1.0
    Kt = [K[m] - prod(m, eV) * Jp[m] if conn[m] else 0.0 for m in range(1 << n)]
    VF = np.array([sum(f[i] for m, f in F.items() if m >> i & 1) for i in range(n)])
    eVp = np.exp(-(V - VF))

    Ys = [(0, 1.0)]
    res = [(0, 1.0)]
    polys = [m for m in range(1, 1 << n) if conn[m]]

    # Enumerate mutually separated retained polymers, then attach crossing sets.
    def rec(start, Y, w):
        for idx in range(start, len(polys)):
            m = polys[idx]
            if H[Y] & m == 0:
                yield Y | m, w * Kt[m]
                yield from rec(idx + 1, Y | m, w * Kt[m])

    E = [0.0] * (1 << n)
    for Y, w in rec(0, 0, 1.0):
        dp = {Y: 1.0}
        for m, f in F.items():
            if H[Y] & m and (m & ~Y):
                t = np.exp(-sum(v for i, v in f.items() if not Y >> i & 1)) - 1
                new = dict(dp)
                for u, v in dp.items():
                    new[u | m] = new.get(u | m, 0) + v * t
                dp = new
        for W, v in dp.items():
            if conn[W]:
                E[W] += w * v * prod(W & ~Y, eVp)
    rhs = expo(n, H, conn, eVp, E)
    return lhs, rhs


for name, cells, smax in (
    ("1D 6 sites", [(i, 0) for i in range(6)], 3),
    ("2D 2x4", [(i, j) for i in range(4) for j in range(2)], 2),
    ("2D 3x3", [(i, j) for i in range(3) for j in range(3)], 2),
):
    for N in (1, 2):
        r = [run(cells, smax, s, N) for s in range(3)]
        print(
            f"{name}  J^+ with N>={N}: maximum relative error {max(abs(a - b) / abs(a) for a, b in r):.2e}",
            flush=True,
        )
