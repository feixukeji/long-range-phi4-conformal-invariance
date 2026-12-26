"""Test the revelation rule on a chain and evaluate the bound for conversion to finer noise."""

import random, math

L, J, n = 3, 3, 10


# Use integer sites so every block of odd side length has a unique lattice center.
def half(j):
    return (L**j - 1) // 2


def cen(x, j):
    h = half(j)
    return (x + h) // L**j * L**j if L**j > 1 else x


def run(seed, W):
    rnd = random.Random(seed)
    lo, hi = -W, W
    A = {j: [(-(10**9), lo - 1), (hi + 1, 10**9)] for j in range(1, J + 1)}
    causes = []

    # Recompute the maximal active regions from the forbidden intervals and the buffer.
    def family():
        Om = {0: None}
        prevX = None
        for j in range(1, J + 1):
            S = set()
            h = half(j)
            for c in range(cen(lo, j) - L**j, cen(hi, j) + 2 * L**j, L**j):
                a, b = c - h, c + h
                ok = all(b < u or a > v for u, v in A[j])
                if ok and prevX is not None:
                    d = n * L**j
                    ok = all(
                        x in prevS
                        for x in range(
                            cen(a - d, j - 1), cen(b + d, j - 1) + 1, L ** (j - 1)
                        )
                    )
                if ok:
                    S.add(c)
            Om[j] = S
            prevS = S
            prevX = True
        Om[J + 1] = set()
        return Om

    inside = lambda Om, j, a, b: (
        j == 0
        or (j <= J and all(c in Om[j] for c in range(cen(a, j), cen(b, j) + 1, L**j)))
    )
    revealed = {}
    order = []
    Om = family()

    # Influence interval of one cell, in units of the finest lattice.
    def bset(i, c):
        r = L ** (i + 1) // 3
        h = half(i)
        return c - h - r, c + h + r

    # Neighborhood excluded by an irregular cell.
    def Nset(i, c):
        r = 2 * L ** (i + 1)
        h = half(i)
        return c - h - r, c + h + r

    amp = {}
    while True:
        new = None
        for i in range(J, -1, -1):
            for c in range(cen(lo, i), cen(hi, i) + 1, L**i):
                if (i, c) in revealed:
                    continue
                a, b = bset(i, c)
                if i == J or not inside(Om, i + 1, a, b):
                    new = (i, c)
                    break
            if new:
                break
        if new:
            i, c = new
            for i2, c2 in order:
                if i2 < i:
                    a, b = bset(i, c)
                    a2, b2 = bset(i2, c2)
                    assert max(a2 - b, a - b2) >= (n - 1) * L ** (i + 1), (
                        "a",
                        new,
                        (i2, c2),
                    )
            p = 0
            if rnd.random() < 0.01:
                p = 1 + int(rnd.random() < 0.3) + int(rnd.random() < 0.1)
            revealed[new] = p
            order.append(new)
            if p:
                m = max(1, i + 1 - p)
                N = Nset(i, c)
                causes.append((i, m, N))
                for j in range(m, J + 1):
                    A[j].append(N)
                Om = family()
            continue
        bad = None
        for j in range(J, 0, -1):
            for c in sorted(Om[j]):
                if j < J and cen(c, j + 1) in Om[j + 1]:
                    continue
                if (j, c) not in amp:
                    amp[(j, c)] = rnd.random() < 0.003
                    if amp[(j, c)]:
                        bad = (j, c)
                        break
            if bad:
                break
        if bad:
            j, c = bad
            N = (c - half(j), c + half(j))
            causes.append((j, j, N))
            for jj in range(j, J + 1):
                A[jj].append(N)
            Om = family()
            continue
        break

    for k in range(1, J + 1):
        for c in Om[k]:
            if k < J and cen(c, k + 1) in Om[k + 1]:
                continue
            a, b = c - half(k), c + half(k)
            for (i, c2), p in revealed.items():
                u, v = bset(i, c2)
                if v < a or u > b:
                    continue
                assert i >= k - 1, ("b1", k, c, i, c2)
                assert p <= max(0, i - k), ("b2", k, c, i, c2, p)

    worst = 9e9
    cnt = 0
    for j in range(1, J + 1):
        for c in range(cen(lo, j), cen(hi, j) + 1, L**j):
            if c in Om[j]:
                continue
            a, b = c - half(j), c + half(j)
            if min(a - lo, hi - b) <= 12 * n * L**j:
                continue
            s = 0
            for i, m, (u, v) in causes:
                if max(u - b, a - v, 0) <= 12 * n * L**j:
                    if m <= j <= i + 1:
                        s += 1
                    elif j > i + 1:
                        s += L ** (-(j - i - 1))
            cnt += 1
            worst = min(worst, s)
    return cnt, worst, len(causes), len(revealed)


tot = 0
w = 9e9
caus = 0
# Test the weighted count only on blocks sufficiently far from the outer boundary.
for seed in range(12):
    c, s, k, r = run(seed, 3600)
    tot += c
    w = min(w, s) if c else w
    caus += k
print(
    "(A) 12 runs: causes %d, excluded interior blocks %d , chain bound minimum right hand side %.3f (expected >=1)"
    % (caus, tot, w)
)


# Fourier multiplier of a normalized ball. Its quadratic behavior gives the gain.
def ah(k):
    if k < 1e-3:
        return 1 - k * k / 10
    return 3 * (math.sin(k) - k * math.cos(k)) / k**3


N1 = 4
for LL in (5, 9):
    out = []
    for m in range(1, 6):
        best = 0
        for t in range(0, 1200):
            k = 10 ** (-1 + t * (math.log10(LL) * (m + 1) + 1) / 1200)
            pr = 1.0
            for q in range(1, m + 1):
                pr *= abs(1 - ah(k / LL**q))
            best = max(best, pr * (1 + k) ** (-2 * N1))
        out.append(best * LL ** (N1 * m))
    print(
        "(B) L=%d, N1=%d: L^(N1 m)*sup, m=1..5:" % (LL, N1),
        " ".join("%.2e" % x for x in out),
    )
