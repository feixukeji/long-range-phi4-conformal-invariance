"""Count Gaussian contractions in the bilocal Wick polynomials and the local subtraction."""

import sympy as sp
from itertools import product

s, t = sp.symbols("s t")

print(
    "1. Second-order coefficients (:phi^m(x) phi^m(y): including 1/2):",
    {
        m: sp.Rational(1, 2) * sp.factorial(4 - m) * sp.binomial(4, 4 - m) ** 2
        for m in (3, 2, 1, 0)
    },
    " BMS (4.4),(4.21)  n_j = {3:8,2:36,1:48,0:12}, another factor from (4.6)(4.22)  1/2 would halve these",
)

c0, c, x, y, a, b = sp.symbols("c0 c x y a b")


# On a polynomial the Wick exponential of the negative covariance Laplacian terminates.
def wick(poly):
    P = sp.expand(poly)
    out = P
    term = P
    k = 1
    while True:
        term = sp.expand(
            -sp.Rational(1, 2)
            * (
                c0 * sp.diff(term, x, 2)
                + c0 * sp.diff(term, y, 2)
                + 2 * c * sp.diff(term, x, y)
            )
            / k
        )
        if term == 0:
            break
        out += term
        k += 1
    return sp.expand(out)


e67 = (x - y) ** 2 - 2 * c0 + 2 * c
e68 = (
    (x**2 - y**2) ** 2
    - 4 * c0 * x**2
    - 4 * c0 * y**2
    + 8 * c * x * y
    + 4 * c0**2
    - 4 * c**2
)
e69 = (
    x**3 * y**3
    - 3 * c0 * x * y**3
    - 3 * c0 * x**3 * y
    - 9 * c * x**2 * y**2
    + 9 * c0**2 * x * y
    + 18 * c**2 * x * y
    + 9 * c0 * c * x**2
    + 9 * c0 * c * y**2
    - 9 * c0**2 * c
    - 6 * c**3
)
print(
    "2. Abdesselam (67),(68),(69) holds:",
    [
        sp.expand(wick(p) - e) == 0
        for p, e in (((x - y) ** 2, e67), ((x**2 - y**2) ** 2, e68), (x**3 * y**3, e69))
    ],
)
d = sp.symbols("d")
c2 = sp.symbols("c2")
for e, n in ((e67, "m=1"), (e68, "m=2")):
    q = sp.expand(e.subs({x: y + d, c: c0 - c2 * d**2}))
    print("   ", n, "at x->y lowest degree:", min(m[0] for m in sp.Poly(q, d).monoms()))

# Subtract the candidate bilocal term from the product before localization.
Qt = 8 * x**3 * y**3 + 36 * x**2 * y**2 + 48 * x * y + 12
QB = 8 * x**3 * y**3 - 18 * (x**2 - y**2) ** 2 - 24 * (x - y) ** 2
QA = (
    8 * x**3 * y**3
    + 36 * sp.Rational(1, 2) * (x**2 - y**2) ** 2
    + 48 * sp.Rational(1, 2) * (x - y) ** 2
)
print(
    "3. Qtilde-Q(direct calculation/Abdesselam (66)):",
    sp.factor(sp.expand(Qt - QB)),
    ", with BMS (4.6) positive sign:",
    sp.expand(Qt - QA),
)

n, r0, r2, r4, r11, v0, v2, v4, m1 = sp.symbols("n r0 r2 r4 r11 v0 v2 v4 m1")
E = sp.exp(v0)


# Test the projected remainder on constant and affine directions at zero field.
def test(a0, a2, a4, a21, name):

    R = r0 + r2 * s**2 / 2 + r4 * s**4 / 24 + r11 * s * t
    V = v0 + v2 * s**2 / 2 + v4 * s**4 / 24 + v2 * m1 / n * s * t
    F = n * a0 + a2 * (n * s**2 + 2 * m1 * s * t) + a4 * n * s**4 + a21 * n * s * t
    J = R - F * sp.exp(-V)
    g = lambda f, **k: sp.simplify(f.subs({s: 0, t: 0}))
    print(
        "4.",
        name,
        "  J(0)=",
        g(J),
        "  D2J(1,1)=",
        g(sp.diff(J, s, 2)),
        "  D4J=",
        g(sp.diff(J, s, 4)),
        "  D2J(1,x)=",
        g(sp.diff(J, s, t)),
    )


B0 = E * r0 / n
B2 = E / (2 * n) * (r2 + r0 * v2)
B4 = E / (24 * n) * (r4 + 6 * r2 * v2 + r0 * v4 + 3 * r0 * v2**2)
B21 = E / n * (r11 + r0 * v2 * m1 / n) - 2 * B2 * m1 / n
test(B0, B2, B4, B21, "direct calculation")
test(B0, B2, B4, B21, "Abdesselam (74)-(77)(Delta_X x centering gives B21)")
A0 = sp.exp(-v0) * r0 / n
A2 = sp.Rational(1, 4) / n * sp.exp(-v0) * (r2 + r0 * v2)
A4 = sp.exp(-v0) / (24 * n) * (r4 + v2 * (r2 + r0 * v2) + r0 * (v4 - 3 * v2**2))
A21 = sp.exp(-v0) / n * (r11 + r0 * v2 * m1 / n)
# Use the printed coefficients as a negative control for the normalization conditions.
test(A0, A2, A4, A21, "BMS (4.55) as printed")

C21 = E / n * (r11 - r2 * m1 / n)
print("   Abdesselam (76) and B21 agree:", sp.simplify(C21 - B21) == 0)

L, g, G, al = sp.symbols("Le g gbar a", positive=True)
flow = L * g - L**2 * al * g**2
print(
    "5. fixed points:",
    sp.solve(sp.Eq(flow, g), g),
    " (Abdesselam (20) = (Le-1)/(Le^2 a)),BMS (5.4) printed as (Le-1)/(Le a)",
)
gb = (L - 1) / (L**2 * al)
gt = sp.symbols("gt")
print(
    "   (6.4) linear and quadratic coefficients:",
    sp.factor(sp.expand(sp.simplify(flow.subs(g, gb + gt) - gb)).coeff(gt, 1)),
    sp.expand(sp.simplify(flow.subs(g, gb + gt) - gb)).coeff(gt, 2),
)
gp = (L - 1) / (L * al)
D = sp.expand(sp.simplify(flow.subs(g, gp + gt) - gp))
print(
    "   using BMS (5.4) printed constant",
    sp.factor(D.coeff(gt, 0)),
    ", linear coefficient",
    sp.factor(D.coeff(gt, 1)),
)
