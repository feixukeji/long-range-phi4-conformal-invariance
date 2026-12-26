"""Check the finite Ward identity by zero-dimensional quadrature and first-order expansion in one dimension."""

import numpy as np

D = 0.7
u0 = 1.3


# The actual Gaussian variance P and the Wick variance C differ at finite depth.
def run(s, g, mu, j):
    P = u0 * (1 - s ** (2 * D)) / (2 * D)
    C = u0 / (2 * D)
    x = np.linspace(-14, 14, 400001)
    w = np.exp(-x * x / (2 * P))
    V = lambda x: g * (x**4 - 6 * C * x**2 + 3 * C * C) + mu * (x * x - C)
    Vp = lambda x: 4 * g * (x**3 - 3 * C * x) + 2 * mu * x
    O = (
        4 * D * g * (x**4 - 6 * C * x**2 + 3 * C * C)
        + 2 * D * mu * (x * x - C)
        + 0.5 * u0 * Vp(x) ** 2
    )

    def E(F, j):
        return np.sum(w * np.exp(j * x - V(x)) * F)

    lhs = D * j * E(x, j) / E(1, j)
    bulk = E(O, j) / E(1, j) - E(O, 0) / E(1, 0)
    cont = 0.5 * j * j * u0 - j * u0 * E(Vp(x), j) / E(1, j)
    lam = s**D

    # The remaining infrared endpoint is a second derivative of the whole weight.
    def lap(j):
        h = 1e-3
        f = lambda p: np.sum(w * np.exp(j * (x + lam * p) - V(x + lam * p)))
        return u0 * (f(h) - 2 * f(0) + f(-h)) / h**2 / f(0)

    I = -0.5 * (lap(j) - lap(0))
    return lhs, bulk + cont + I, bulk, cont, I


print("A: (s,g,mu,j)  lhs  rhs")
for a in [(0.5, 0.0, 0.0, 0.8), (0.5, 0.3, 0.1, 0.8), (0.3, 1.0, -0.4, 1.7)]:
    r = run(*a)
    print(a, f"{r[0]:.8f} {r[1]:.8f}")

print("B:")
eps = 0.3
D = (1 - eps) / 4
n = 6001
X = np.linspace(-15, 15, n)
dx = X[1] - X[0]


def bump(x):
    y = np.zeros_like(x)
    m = np.abs(x) < 0.5
    y[m] = np.exp(-1 / (1 - 4 * x[m] ** 2))
    return y


t = np.linspace(-1.2, 1.2, 2401)
gg = bump(t)
u = np.convolve(gg, gg, "same") * (t[1] - t[0])
U = lambda r: np.interp(np.abs(r), t[1200:], u[1200:], right=0.0)
s = 1 / 8.0
taus, wt = np.polynomial.legendre.leggauss(200)


def P(r, a, b):
    la, lb = np.log(a), np.log(b)
    T = np.exp(0.5 * (lb - la) * taus + 0.5 * (la + lb))
    W = 0.5 * (lb - la) * wt
    return sum(w * tt ** (2 * D) * U(tt * r) for tt, w in zip(T, W))


R = X[:, None] - X[None, :]
r = np.arange(-(n - 1), n) * dx
conv = lambda k, f: (
    np.array(
        np.fft.irfft(np.fft.rfft(k, 4 * n) * np.fft.rfft(f, 4 * n), 4 * n)[
            n - 1 : 2 * n - 1
        ]
    )
    * dx
)
Pk = P(r, s, 1.0)
uk = U(r)
us = s ** (2 * D) * U(s * r)
j = np.exp(-((X - 0.7) ** 2)) * (1 + 0.5 * X)
C0 = U(0) / (2 * D)
delta = s ** (2 * D) * C0
F = conv(Pk, j)
# Compare the two vector fields separately, keeping the three terms on the right distinct.
for name, xi, sig in [("x", X, np.ones(n)), ("x^2", X**2, 2 * X)]:
    dj = -np.gradient(xi * j, dx) + D * sig * j
    Fh = conv(Pk, dj)
    lhs0 = np.sum(j * Fh) * dx
    lhs1 = -np.sum((4 * F**3 - 12 * delta * F) * Fh) * dx
    bar = lambda k, f: 0.5 * (sig * conv(k, f) + conv(k, sig * f))
    Wp = 4 * F**3 - 12 * delta * F
    rhs0 = 0.5 * np.sum(j * bar(uk, j)) * dx - 0.5 * np.sum(j * bar(us, j)) * dx
    bulk = -eps * np.sum(sig * (F**4 - 6 * delta * F**2)) * dx
    cont = -np.sum(j * bar(uk, Wp)) * dx
    I1 = (
        np.sum(j * bar(us, Wp)) * dx + 6 * s ** (2 * D) * U(0) * np.sum(sig * F**2) * dx
    )
    print(
        name, "order0", lhs0, rhs0, "order1", lhs1, bulk + cont + I1, (bulk, cont, I1)
    )
