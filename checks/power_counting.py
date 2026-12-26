"""Verify the rational inequalities for the contour radii and Taylor gains."""

from fractions import Fraction as F
from itertools import product

# Equation and lemma numbers in this diagnostic refer to hep-th/0206040v2.

ok = lambda b: "holds" if b else "**fails**"


# d and e denote the losses delta and eta. Entries are powers of the small coupling.
def run(d, e, verbose=False):
    q = F(1, 4)
    res = {}

    # The cubic coefficient uses the contour without the remainder.
    lam = -q
    res["P_h(lam)"] = [
        lam + q,
        2 * lam + F(7, 4) - d,
        2 * lam + 2 * q,
        3 * lam + F(3, 4),
    ]
    res["Q_h(lam)"] = [2 * lam + F(1, 2), 3 * lam + F(3, 4)]
    res["stab_h(lam)"] = [2 * lam + 1]
    main_h = -3 * lam
    lam2 = -1 + d / 2
    res["P_*(lam)"] = [lam2 + 1, 2 * lam2 + 2 - d, 2 * lam2 + 2, 3 * lam2 + 3 - d]
    res["Q_*(lam)"] = [2 * lam2 + 2, 3 * lam2 + 3]
    res["stab_*(lam)"] = [2 * lam2 + 2]
    main_s = -3 * lam2
    # The contour for the fourth and higher orders must also accommodate the remainder.
    l3 = -(q - e / 3)
    res["K_h(R3)"] = [
        2 * l3 + F(1, 2),
        3 * l3 + F(3, 4),
        3 * l3 + F(3, 4) - e,
        l3 + q,
        2 * l3 + F(7, 4) - d,
    ]
    res["stab_h(R3)"] = [2 * l3 + 1, 3 * l3 + F(7, 4) - e]
    l4 = -(F(11, 12) - e / 3)
    res["K_*(R3)"] = [
        2 * l4 + 2,
        3 * l4 + 3,
        3 * l4 + F(11, 4) - e,
        3 * l4 + F(9, 4) + F(3, 4) - e,
        l4 + 1,
        2 * l4 + 2 - d,
        3 * l4 + 3 - d,
    ]
    res["stab_*(R3)"] = [2 * l4 + 2, 3 * l4 + F(11, 4) - e]
    r3_h = -4 * l3
    r3_s = -4 * l4
    good = all(x >= 0 for v in res.values() for x in v)
    out = [main_h, r3_h, F(3, 2)]
    outs = [main_s, r3_s, F(3)]
    return good, min(out) >= F(3, 4), min(outs) >= F(11, 4), main_s, r3_h, r3_s, res


g, a, b, ms, rh, rs, res = run(F(1, 64), F(1, 64))
print(
    "delta=eta=1/64: bounded on the contour",
    ok(g),
    "; ||xi_R||_h<=gbar^{3/4}",
    ok(a),
    "; |xi_R|_*<=gbar^{11/4}",
    ok(b),
)
print(
    "   (5.86) exponent",
    ms,
    "= 3-3d/2; (5.89)",
    rh,
    "= 1-4e/3; (5.90)",
    rs,
    "= 11/3-4e/3",
)
bad = [
    (d, e)
    for d in [F(i, 96) for i in range(0, 25)]
    for e in [F(j, 96) for j in range(0, 25)]
    if not all(run(d, e)[:3])
]
good = [
    (d, e)
    for d in [F(i, 96) for i in range(0, 25)]
    for e in [F(j, 96) for j in range(0, 25)]
    if all(run(d, e)[:3])
]
print(
    "grid 1/96 maximum admissible delta =",
    max(d for d, e in good),
    ", maximum eta =",
    max(e for d, e in good),
    ", Abdesselam range 1/6 and 3/16, violations in the rectangle:",
    [p for p in bad if p[0] <= F(1, 6) and p[1] <= F(3, 16)],
)
print(
    "n0 minimum requires n0/4+3/4>11/4 ->",
    next(n for n in range(1, 20) if F(n, 4) + F(3, 4) > F(11, 4)),
)
print(
    "Section 6 ,xi~ : ",
    "eta<1/4 when gbar^{11/4-eta}<<eps*eps^{3/2}:",
    ok(F(11, 4) - F(1, 64) > F(5, 2)),
    "; rho~ Lipschitz 5/2>2-delta:",
    ok(F(5, 2) > 2 - F(1, 64)),
)

D = lambda n, k: (F(3, 4) * n + k, -F(1, 4) * n)
le = lambda p, q: all(
    p[0] + p[1] * x >= q[0] + q[1] * x for x in (F(0), F(1, 100), F(1, 2))
)
target = (F(7, 2), -F(1, 2))
print(
    "Lemma 5.24:n=2 remove (1,1),(1,x) minimum dimension",
    D(2, 2),
    ",n=4 remove 1111",
    D(4, 1),
    ",n=6",
    D(6, 0),
    ",n0=9",
    D(9, 0),
    ", all >= (7-eps)/2:",
    all(le(x, target) for x in (D(2, 2), D(4, 1), D(6, 0), D(9, 0))),
)
print("Cor 5.27:L^{3-(7-eps)/2} = L^{-(1-eps)/2}, large polymers L^{3-4}=L^{-1}")
print(
    "Lemma 5.17:L power xi_R: eps-(3+eps)-5 =",
    -8,
    " (i.e. L^{-8}),rho_R: (3+eps)/2-(3+eps)/2-5 = -5, so (5.5)(5.6) have slack",
)
