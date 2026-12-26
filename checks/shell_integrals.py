"""Integrate the one-loop coefficients and compare Fourier and radial normalizations."""

import numpy as np
from scipy.integrate import quad

r = np.linspace(0, 0.5, 2001)
# The radial Fourier transform of the convolution square is the square of gh.
g = np.zeros_like(r)
g[:-1] = np.exp(-1 / (0.25 - r[:-1] ** 2))
g /= g.max()
k = np.linspace(1e-6, 400, 20001)
trap = np.trapezoid
gh = np.array([4 * np.pi * trap(g * r**2 * np.sinc(q * r / np.pi), r) for q in k])
R = np.linspace(0, 1, 1001)
U = np.array(
    [trap(gh**2 * k**2 * np.sinc(k * x / np.pi), k) / (2 * np.pi**2) for x in R]
)
U /= U[0]
U[-1] = 0
u = lambda x: np.interp(x, R, U, right=0.0)
# Compare the two expressions for the quartic coefficient and the two proposed centers.
for eps in (0.1, 0.02):
    al = (3 - eps) / 2

    S = np.linspace(0, 1, 20001)
    w = u(S) * S ** (al - 1)
    I = np.concatenate([[0], np.cumsum((w[1:] + w[:-1]) / 2 * np.diff(S))])
    cu = I[-1]
    C = lambda x: np.where(
        x > 1,
        cu * np.maximum(x, 1e-9) ** (-al),
        np.interp(x, S, I) / np.maximum(x, 1e-9) ** al,
    )
    X = np.linspace(1e-4, 1, 200001)
    uC = 4 * np.pi * trap(X**2 * u(X) * C(X), X)
    for L in (3, 9):
        a = 36 * 4 * np.pi * trap(X**2 * ((L**al * C(L * X)) ** 2 - C(X) ** 2), X)
        b = 48 * 4 * np.pi * trap(X**2 * ((L**al * C(L * X)) ** 3 - C(X) ** 3), X)
        gb = (L**eps - 1) / (L ** (2 * eps) * a)
        gp = (L**eps - 1) / (L**eps * a)
        print(
            f"eps={eps} L={L}: a/[72 int uC (1-L^-eps)/eps]={a / (72 * uC * (1 - L**-eps) / eps):.6f}  a/(144 pi c_u^2 log L)={a / (144 * np.pi * cu**2 * np.log(L)):.4f}  b/L^1.5={b / L**1.5:.3f}  "
            f"gbar(correct)*72intuC/eps={gb * 72 * uC / eps:.5f} (L^-eps={L**-eps:.5f}), as printed: {gp * 72 * uC / eps:.5f}"
        )
print(
    "Abdesselam (10): C~(x)=kappa_eps/|x|^{..}, kappa_0=(2pi)^{-3/2}, thus a(L,0)=36*4pi*kappa_0^2 log L =",
    36 * 4 * np.pi * (2 * np.pi) ** -3,
    "log L = (18/pi^2) log L =",
    18 / np.pi**2,
)
print(
    "Abdesselam (19) printed as log L/(18 pi^2) coefficient:",
    1 / (18 * np.pi**2),
    ", corresponding gbar_*/eps should be pi^2/18 =",
    np.pi**2 / 18,
    ",(21) printed as 18 pi^2 =",
    18 * np.pi**2,
)

al = 1.5
# Supply the interpolation knots to the adaptive integrator.
rad = quad(lambda s: s ** (al - 1) * u(s), 0, 1, points=R[1:-1], limit=1200)[0]
vol = quad(lambda s: 4 * np.pi * s**2 * s ** (al - 3) * u(s), 0, 1, points=R[1:-1], limit=1200)[0]
print(
    "Abdesselam (12)-(14) normalization, int d^3z|z|^{-3/2}u / int ds s^{1/2}u(s) =",
    vol / rad,
    "= 4 pi :(12)(13) multiply by 4 pi",
)
