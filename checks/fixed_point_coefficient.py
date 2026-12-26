"""Compare the integrated square of the covariance with the exact shell formula."""

import numpy as np
from scipy.integrate import quad

n = 4001
t = np.linspace(-0.5, 0.5, 81)[:-1] + 0.5 / 80
g = lambda r2: np.where(
    r2 < 0.25, np.exp(-1 / (1 - 4 * np.minimum(r2, 0.2499999))), 0.0
)

# Compute the convolution square on a radial line using Cartesian midpoints.
X, Y, Z = np.meshgrid(t, t, t, indexing="ij")
R2 = X**2 + Y**2 + Z**2
G = g(R2)
dv = (t[1] - t[0]) ** 3
rr = np.linspace(0, 1, 201)
ur = np.array([np.sum(G * g((r - X) ** 2 + Y**2 + Z**2)) * dv for r in rr])
ur[-1] = 0
from scipy.interpolate import CubicSpline

us = CubicSpline(rr, ur)
u = lambda r: np.where(r < 1, us(np.minimum(r, 1)), 0.0)
gl, gw = np.polynomial.legendre.leggauss(400)


# Use v = scale**(2 Delta) to remove the integrable singularity at zero.
def C(r, eps):
    D2 = (3 - eps) / 2
    v = 0.5 * (gl + 1)
    w = 0.5 * gw
    out = np.zeros_like(r)
    vmax = np.minimum(1.0, np.where(r > 0, r, 1e-300) ** (-D2))
    for vi, wi in zip(v, w):
        out += wi * vmax * u((vi * vmax) ** (1 / D2) * r)
    return out / D2


# Geometric panels resolve the boundary layer near radius 1/L.
def radial(f, a, b, m=6000):
    x, w = np.polynomial.legendre.leggauss(400)
    s = 0
    edges = np.geomspace(max(a, 1e-6), b, 31)
    edges[0] = a
    for p, q in zip(edges[:-1], edges[1:]):
        r = 0.5 * (q - p) * x + 0.5 * (p + q)
        s += np.sum(0.5 * (q - p) * w * 4 * np.pi * r * r * f(r))
    return s


# Compare both sides of equation (2.3) at several independent choices of L and epsilon.
for eps in (0.05, 0.2, 0.5):
    uC = radial(lambda r: u(r) * C(r, eps), 0, 1)
    for L in (3, 5, 9):
        D2 = (3 - eps) / 2
        a = 36 * radial(lambda r: (L**D2 * C(L * r, eps)) ** 2 - C(r, eps) ** 2, 0, 1)

        pred = 72 * uC * (1 - L ** (-eps)) / eps
        print(
            f"eps={eps} L={L} a={a:.8e} 72∫uC(1-L^-eps)/eps={pred:.8e} ratio={a / pred:.8f}  (1-L^-eps)/a={(1 - L ** (-eps)) / a:.8e}"
        )
