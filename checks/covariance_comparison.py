"""Compare radial kernels at fixed covariance amplitude and test a signed smoothing kernel."""

import numpy as np


def bump(r, a, p):
    x = np.minimum((r / a) ** 2, 1 - 1e-12)
    return np.where(r < a, np.exp(-p / (1 - x)), 0.0)


gl, gw = np.polynomial.legendre.leggauss(300)


# Reduce three-dimensional radial convolution to the radius and one polar angle.
def conv(f, af, g, ag, r):
    n = 4001
    v = np.linspace(0, ag, n)
    h = v[1] - v[0]
    y = v * g(v)
    G = np.concatenate([[0], np.cumsum((y[1:] + y[:-1]) / 2) * h])
    Gf = lambda t: np.interp(t, v, G)
    s = 0.5 * af * (gl + 1)
    w = 0.5 * af * gw
    fs = s * f(s) * w
    r = np.atleast_1d(r)
    rr = np.maximum(r, 1e-4)
    return (
        2
        * np.pi
        / rr
        * np.array([np.sum(fs * (Gf(x + s) - Gf(abs(x - s)))) for x in rr])
    )


def make_u(a, p):
    R = np.linspace(0, 2 * a, 801)
    g = lambda r: bump(r, a, p)
    U = conv(g, a, g, a, R)
    U[-1] = 0
    return (lambda r: np.interp(r, R, U, right=0.0)), 2 * a


# Integrate a band of inverse length scales after the radial change of variables.
def Cfun(u, supp, D2, r, lo=0.0, hi=1.0):
    r = np.atleast_1d(r)
    top = np.minimum(hi, supp / np.maximum(r, 1e-12))
    out = np.zeros_like(r)
    ok = top > lo
    v0 = lo**D2
    v1 = top**D2
    for x, w in zip(gl, gw):
        v = 0.5 * (v1 - v0) * x + 0.5 * (v1 + v0)
        out += (
            np.where(
                ok, 0.5 * (v1 - v0) * w * u(np.maximum(v, 1e-300) ** (1 / D2) * r), 0
            )
            / D2
        )
    return out


print("A: ε, u, ∫uC/c², 2π-2πε∫r²C²/c²")
# The boundary term in radial integration by parts fixes the normalization.
for eps in (0.3, 0.1, 0.02):
    D2 = (3 - eps) / 2
    for a, p in ((0.5, 1.0), (0.5, 4.0), (0.25, 1.0)):
        u, S = make_u(a, p)
        r = 0.5 * (gl + 1)
        w = 0.5 * gw
        c = Cfun(u, S, D2, np.array([1.0]))[0]
        C = Cfun(u, S, D2, r)

        print(
            eps,
            (a, p),
            f"{4 * np.pi * np.sum(w * r * r * u(r) * C) / c**2:.6f}",
            f"{2 * np.pi - 2 * np.pi * eps * np.sum(w * r * r * C * C) / c**2:.6f}",
        )
print("B:")
eps = 0.1
D2 = (3 - eps) / 2
L = 3
u, S = make_u(0.25, 1.0)
rho = lambda r: bump(r, 1 / 16, 1.0) * (1 - 4.0 * (16 * r) ** 2 * 1.0)
s = 0.5 / 16 * (gl + 1)
I = 4 * np.pi * np.sum(0.5 / 16 * gw * s * s * rho(s))
rh = lambda r: rho(r) / I
print(
    "  ρ changes sign:",
    bool(rh(np.array([0.0]))[0] * rh(np.array([0.045]))[0] < 0),
    "  ∫ρ=1 (before normalization",
    f"{I:.3e})",
)
RR = np.linspace(0, 1 / 8, 801)
W = conv(rh, 1 / 16, rh, 1 / 16, RR)
W[-1] = 0


# Use the sine transform with angular frequency for the radial Fourier integral.
def ft3(f, a, p):
    x = 0.5 * a * (gl + 1)
    w = 0.5 * a * gw
    p = np.atleast_1d(p)
    y = x * f(x) * w
    return 4 * np.pi * np.array([np.sum(y * np.sin(q * x)) / q for q in p])


G = lambda q: Cfun(u, S, D2, q, 1 / L, 1.0)
p = 0.5 * 400 * (gl + 1)
pw = 0.5 * 400 * gw
hG = ft3(G, L / 2, p)
hr = lambda q: ft3(rh, 1 / 16, q)
r = np.linspace(0.02, 2.0, 100)
prev = None
inv = lambda h: np.array(
    [np.sum(pw * p * np.sin(p * x) * h) / (2 * np.pi**2 * x) for x in r]
)
base = inv(hG)
print(f"  inversion error {np.max(abs(base - G(r))):.1e}")
# Evenness of the mollifier predicts an error ratio approaching L squared.
for k in range(1, 5):
    hk = hG * hr(p * L ** (-k)) ** 2
    gk = inv(hk)
    e = np.max(abs(gk - base))
    out = np.max(abs(gk[r > L / 2 + 1 / 8 + 0.01]))
    print(
        f"  k={k} sup|Γ_k-Γ|={e:.3e} ratio={'' if prev is None else f'{prev / e:.2f} (L²={L * L})'} maximum outside support={out:.1e} Fourier min={hk.min():.1e}"
    )
    prev = e
# The first layer also includes short lengths. Here 60 truncates the inverse length.
Ginf = lambda q: Cfun(u, S, D2, q, 1 / L, 60.0)
q = np.linspace(0, 2.0, 41)
g0 = conv(lambda t: np.interp(t, RR, W, right=0.0), 1 / 8, Ginf, 2.6, q)
print(f"  k=0 maximum outside support={np.max(abs(g0[q > L / 2 + 1 / 8 + 0.01])):.1e}")
rf = np.linspace(0, 1.7, 1201)
gf = conv(lambda t: np.interp(t, RR, W, right=0.0), 1 / 8, Ginf, 2.6, rf)
h = rf[1] - rf[0]
ks = np.linspace(0.05, 60, 400)
ft = np.array([4 * np.pi * np.sum(rf * gf * np.sin(k * rf)) * h / k for k in ks])
print(f"  k=0 Fourier transform min={ft.min():.2e} max={ft.max():.2e}")
