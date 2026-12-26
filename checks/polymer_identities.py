"""Test regrouping with one hole, several marks and a tangent perturbation on a periodic chain."""

import itertools, random, math

random.seed(3)
n = 8
blocks = range(n)


# Indices are cyclic. Closed blocks touching at an endpoint are incompatible.
def touch(A, B):
    return any((a - b) % n in (0, 1, n - 1) for a in A for b in B)


def connected(A):
    A = set(A)
    if not A:
        return False
    s = [next(iter(A))]
    seen = {s[0]}
    while s:
        a = s.pop()
        for d in (1, -1):
            b = (a + d) % n
            if b in A and b not in seen:
                seen.add(b)
                s.append(b)
    return seen == A


polys = [
    frozenset(c)
    for r in range(1, n + 1)
    for c in itertools.combinations(blocks, r)
    if connected(c)
]
small = [p for p in polys if len(p) <= 2]


# Enumerate all compatible subsets without counting permutations.
def configs(avail):
    out = [()]

    def rec(i, cur):
        for j in range(i, len(avail)):
            if all(not touch(avail[j], c) for c in cur):
                c2 = cur + (avail[j],)
                out.append(c2)
                rec(j + 1, c2)

    rec(0, ())
    return out


V = {b: random.uniform(-0.3, 0.3) for b in blocks}
S = {p: random.uniform(-0.5, 0.5) for p in polys}
F = {w: {b: random.uniform(-0.3, 0.3) for b in w} for w in small}


def Fsum(w, sub):
    return sum(F[w][b] for b in w if b in sub)


# A hole removes incident polymers but does not remove weights on neighboring blocks.
def Exp(V, K, hole):
    tot = 0
    av = [p for p in polys if not touch(p, hole)] if hole else polys
    for c in configs(av):
        U = set().union(*c) if c else set()
        t = math.exp(-sum(V[b] for b in blocks if b not in U and b not in hole))
        for p in c:
            t *= K[p]
        tot += t
    return tot


J = {w: math.exp(Fsum(w, w)) - 1 for w in small}
# Include each nonempty connected family of distinct extraction sets once.
Jp = {p: 0.0 for p in polys}
for r in range(1, len(small) + 1):
    for c in itertools.combinations(small, r):
        U = frozenset().union(*c)
        if U in Jp:
            t = 1.0
            for w in c:
                t *= J[w]
            Jp[U] += t
Kt = {p: S[p] - math.exp(-sum(V[b] for b in p)) * Jp[p] for p in polys}
VF = {b: sum(F[w][b] for w in small if b in w) for b in blocks}
Vpp = {b: V[b] - VF[b] for b in blocks}


def comps(items):
    items = list(items)
    res = []
    while items:
        cur = [items.pop()]
        ch = True
        while ch:
            ch = False
            for it in items[:]:
                if any(touch(it, c) for c in cur):
                    cur.append(it)
                    items.remove(it)
                    ch = True
        res.append(cur)
    return res


# Retain the component attached to a given hole, as in equation (3.1).
def T(Z):
    out = {}
    av = [p for p in polys if not touch(p, Z)]
    for c in configs(av):
        Y = set().union(*c) if c else set()
        Uc = set(blocks) - Z - Y
        Ws = [
            w
            for w in small
            if (w & Uc) and (touch(w, Z) or any(touch(w, y) for y in c))
        ]
        for r in range(len(Ws) + 1):
            for ww in itertools.combinations(Ws, r):
                items = [Z] + list(c) + list(ww)
                if len(comps(items)) != 1:
                    continue
                Zp = frozenset(Z | Y | set().union(*ww)) if ww else frozenset(Z | Y)
                t = 1.0
                for w in ww:
                    t *= math.exp(-Fsum(w, Uc)) - 1
                for y in c:
                    t *= Kt[y]
                t *= math.exp(-sum(Vpp[b] for b in Zp if b not in Z and b not in Y))
                out[Zp] = out.get(Zp, 0) + t
    return out


E = {p: 0.0 for p in polys}
for c in configs(polys):
    if not c:
        continue
    Y = set().union(*c)
    Uc = set(blocks) - Y
    Ws = [w for w in small if (w & Uc) and any(touch(w, y) for y in c)]
    for r in range(len(Ws) + 1):
        for ww in itertools.combinations(Ws, r):
            if len(comps(list(c) + list(ww))) != 1:
                continue
            W = frozenset(Y | (set().union(*ww) if ww else set()))
            t = 1.0
            for w in ww:
                t *= math.exp(-Fsum(w, Uc)) - 1
            for y in c:
                t *= Kt[y]
            t *= math.exp(-sum(Vpp[b] for b in W if b not in Y))
            E[W] += t

print("no hole", Exp(V, S, frozenset()), Exp(Vpp, E, frozenset()))
for Z in [frozenset({0}), frozenset({0, 1})]:
    lhs = Exp(V, S, Z)
    rhs = sum(t * Exp(Vpp, E, Zp) for Zp, t in T(Z).items())
    print("hole", set(Z), lhs, rhs)

dV = {b: random.uniform(-1, 1) for b in blocks}
dK = {p: random.uniform(-1, 1) for p in polys}
eps = 1e-6


# Use a centered finite difference as an independent check on the bulk derivative.
def Zs(s):
    return Exp(
        {b: V[b] + s * dV[b] for b in blocks},
        {p: S[p] + s * dK[p] for p in polys},
        frozenset(),
    )


num = (Zs(eps) - Zs(-eps)) / (2 * eps)
ms = 0
for D in blocks:
    d = frozenset({D})
    ms += -dV[D] * math.exp(-V[D]) * Exp(V, S, d) + sum(
        dK[p] / len(p) * Exp(V, S, p) for p in polys if D in p
    )

cor = 0
# Collect the polymers touching a differentiated block even if they do not contain it.
for D in blocks:
    d = frozenset({D})
    cor += sum(dK[p] / len(p) * Exp(V, S, p) for p in polys if D in p)
    for c in configs([p for p in polys if D not in p and touch(p, d)]):
        X = frozenset(d.union(*c)) if c else d
        t = -dV[D] * math.exp(-V[D])
        for y in c:
            t *= S[y]
        cor += t * Exp(V, S, X)
print("dZ", num, "k^Delta formula", cor)


# Separate the contributions where the two distinguished regions merge.
def T2(Z1, Z2):
    out = {}
    H = Z1 | Z2
    av = [p for p in polys if not touch(p, H)]
    for c in configs(av):
        Y = set().union(*c) if c else set()
        Uc = set(blocks) - H - Y
        Ws = [
            w
            for w in small
            if (w & Uc) and (touch(w, H) or any(touch(w, y) for y in c))
        ]
        for r in range(len(Ws) + 1):
            for ww in itertools.combinations(Ws, r):
                items = [Z1, Z2] + list(c) + list(ww)
                if len(comps(items)) != 1:
                    continue
                Zp = frozenset(H | Y | (set().union(*ww) if ww else set()))
                t = 1.0
                for w in ww:
                    t *= math.exp(-Fsum(w, Uc)) - 1
                for y in c:
                    t *= Kt[y]
                t *= math.exp(-sum(Vpp[b] for b in Zp if b not in H and b not in Y))
                out[Zp] = out.get(Zp, 0) + t
    return out


Z1 = frozenset({0})
Z2 = frozenset({4})


def Exph(V, K, hole):
    return Exp(V, K, frozenset(hole))


lhs = Exph(V, S, Z1 | Z2)
t1 = T(Z1)
t2 = T(Z2)
sep = sum(
    a * b * Exph(Vpp, E, A | B)
    for A, a in t1.items()
    for B, b in t2.items()
    if not touch(A, B)
)
mer = sum(t * Exph(Vpp, E, A) for A, t in T2(Z1, Z2).items())
print("two holes", lhs, sep + mer, "sep", sep, "merged", mer)


# The marked unit collects every ordinary polymer touching B.
def unit(B, V, K, avoid=None):
    out = {}
    for c in configs([p for p in polys if touch(p, B)]):
        X = frozenset(B.union(*c)) if c else B
        t = math.exp(-sum(V[b] for b in B if not any(b in y for y in c)))
        for y in c:
            t *= K[y]
        out[X] = out.get(X, 0) + t
    return out


B = frozenset({0, 1})
print(
    "unit",
    sum(t * Exph(V, S, X) for X, t in unit(B, V, S).items()),
    Exph(V, S, frozenset()),
)
D1 = frozenset({0})
X = frozenset({0, 1, 2})
l = math.exp(-sum(V[b] for b in X)) * Exph(V, S, X)
r = math.exp(-V[0]) * Exph(V, S, D1)
for c in configs([p for p in polys if touch(p, X) and not touch(p, D1)]):
    if not c:
        continue
    U = set().union(*c)
    t = math.exp(-sum(V[b] for b in X if b not in U))
    for y in c:
        t *= S[y]
    r -= t * Exph(V, S, frozenset(X | U))
print("local regrouping", l, r)
