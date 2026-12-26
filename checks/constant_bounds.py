"""Verify scalar bounds at sample inputs. The analytic bounds in the paper remain separate hypotheses of this calculation."""

import argparse
from fractions import Fraction
from math import comb
import json

import mpmath as mp

DEFAULTS = {
    "K_BMS": "10",
    "K_T": "1000000",
    "K_2": "1",
    "L_BMS": 65537,
    "A_star": "100",
    "b_min": "0.01",
    "b_max": "10",
    "C_star": "100",
    "C_L": "1000",
    "C_mu": "1000",
    "c_L": "0.0001",
    "c_L_B11": "0.01",
    "R_L": "100",
    "epsilon_B": "0.0001",
    "kappa": "0.001",
    "kappa_prime": "0.0001",
    "c": "0.01",
    "rho_L1": "2",
    "rho_radius": "1",
    "ig_lower": "0.1",
    "derivative_bound": "100",
    "Ce": "100",
    "N": 6,
}


# Sum positive terms in logarithmic coordinates, well beyond ordinary exponent ranges.
def logsum(*terms):

    top = max(terms)
    return top + mp.log(
        sum(mp.exp(term - top) for term in terms if top - term <= 3 * mp.mp.dps)
    )


# Separate constraints independent of epsilon from D * epsilon**p <= b.
class Budget:
    def __init__(self):
        self.fixed = []
        self.powers = []

    def inequality(self, name, log_lhs, log_rhs):
        self.fixed.append((name, log_lhs, log_rhs))

    def power(self, name, log_coefficient, exponent, log_rhs=0):
        exponent = Fraction(exponent)
        if exponent <= 0:
            raise ValueError(f"{name} requires a positive exponent")
        self.powers.append(
            (
                name,
                log_coefficient,
                mp.mpf(exponent.numerator) / exponent.denominator,
                log_rhs,
            )
        )

    # With epsilon = exp(-t), each remaining inequality is linear in t.
    def solve(self):

        t = max((c - rhs + 1) / exponent for _, c, exponent, rhs in self.powers)
        t = 2 * max(t, mp.mpf(1))
        checks = self.fixed + [
            (name, c - rhs, exponent * t) for name, c, exponent, rhs in self.powers
        ]
        failures = [name for name, lhs, rhs in checks if lhs > rhs]
        if failures:
            raise ArithmeticError("Failed inequalities" + ",".join(failures))
        return t, len(checks)


def check(values):
    log = mp.log
    exp = mp.exp
    n = int(values["N"])
    if n < 6:
        raise ValueError("N must be at least 6")
    parameters = {k: mp.mpf(v) for k, v in values.items() if k != "N"}
    for key, value in parameters.items():
        if not mp.isfinite(value) or value <= 0:
            raise ValueError(f"{key} must be positive and finite")
    p = parameters
    if not p["b_min"] <= p["b_max"] <= p["A_star"]:
        raise ValueError("require b_min ≤ b_max ≤ A_star")
    if p["rho_L1"] < 1 or p["kappa_prime"] > p["kappa"]:
        raise ValueError("require rho_L1 ≥ 1,kappa_prime ≤ kappa")
    # Choose the odd blocking factor before fixing the revelation thresholds.
    ell = max(1, 16 * p["rho_radius"])
    L = (
        int(
            mp.ceil(
                max(
                    65537,
                    p["L_BMS"],
                    (2 * (1 + p["rho_L1"])) ** 5,
                    (2**37 * p["K_T"]) ** (mp.mpf(10) / 7),
                    (8 * p["K_BMS"]) ** (mp.mpf(20) / 3),
                )
            )
        )
        | 1
    )
    Lr = mp.mpf(L)
    lL = log(Lr)
    D = 2 * (2 * L + 1) ** 3 + 2 ** (29**3)
    lD = log(D)
    lC = D * log(2)
    le = 4 + lC
    lE = 8 * le

    nw = sum(3**k for k in range(n + 3))

    B = max(1, p["derivative_bound"], p["rho_L1"])
    l_ck_sq = log(4) + 4 * log(B) + mp.mpf("1.6") * lL
    l_lam = -(log(4) + 6 * lL + 2 * log(nw) + logsum(0, log(nw) + l_ck_sq))
    hg = 216 * p["rho_L1"] / p["ig_lower"]
    hq = 576 * p["rho_L1"] * p["Ce"] * Lr**2 / p["ig_lower"]
    cg = 2 * (4 * Lr**9 * hg**2 + (3 * Lr) ** 3 * 54 * Lr**3 * hq**2)
    H = mp.mpf(5 * 247**3)

    U = 4 * nw * (2 * exp(-l_lam) + 48 * exp(-3 * l_lam)) * exp(-l_lam)
    varrho = 2 * max(
        1,
        mp.sqrt(48 * Lr**6 * cg * U),
        mp.sqrt(48 * H * 18 * Lr**3 * exp(-l_lam)),
        (48 * H * 9 * Lr**9 * U) ** mp.mpf("0.25"),
    )
    l_varrho = log(varrho)
    lq = log(2 * nw) - exp(l_lam + 2 * l_varrho) / 2
    lp2 = log(48) - 3 * l_lam + lq
    lU = logsum(log(2) + lq - l_lam, lp2)
    lT = logsum(
        6 * lL + log(cg) + lU,
        log(H * 18) + 3 * lL - 2 * l_varrho - l_lam,
        log(H * 9) + 9 * lL + lU - 2 * l_varrho,
    )
    c = p["c"]

    CG = 8 * Lr ** (n + 5)
    CPhi = CG + Lr ** (n + 2)
    CB = 3 * CPhi + 2 * Lr**6

    a0 = 2 * max(1, 2 * CB * varrho, (1024 * H * Lr**6 / c**4) ** mp.mpf("0.25"))
    CA = Lr**5 + 3 * CPhi
    n1, Ce = p["rho_L1"], p["Ce"]
    b = 288 * n1 * Ce * Lr**2 * 4**n
    CR = CG * (3 * 2**n + 108 * n1 * 2**n) + (3 * Lr) ** 3 * b
    CNw = CPhi + 3 * 2**n + CG * 2**n + CR
    CZ = (
        (3 * Lr) ** 3 * b
        + 8 * Lr**5 * (3 * 2**n + 108 * n1 * 2**n)
        + 108 * n1 * 2**n * Lr**3
        + 3 * 2**n
        + b
        + 8 * Lr**5
    )
    c4 = 64 * CZ**4 * (16 + 1024 * Lr**12 + (3 * Lr) ** 12)
    c1 = (CG + CR) * varrho
    G = 3 * p["b_max"] / 2
    C_star = p["C_star"]
    A = 1 + G * (1 + 6 * C_star + 3 * C_star**2) + C_star
    l_BA = logsum(
        log(16 * c1**4 + 4 + 2 * c4 * varrho**4 + A / p["b_min"]), log(2 * c4) + lp2
    )
    lC1 = (
        log(2)
        + p["kappa"] * comb(n + 3, 3) * (CNw * varrho) ** 2
        + A * c**4 / p["b_min"] * (10 * (a0 + CA * varrho + c1) ** 4 + 138)
    )

    theta = mp.mpf("0.5")
    # Upper bounds for the polymer weights from Section 11, kept in log form.
    lt = log(theta)
    l_rho_end = log(32) + lD
    lM1 = 2 * max(
        log(8) + lD + 217 * le, l_rho_end + 2 * lC + lC1, log(4) + 217 * le - lt
    )
    lM = 2 * max(le + 2 * lM1, log(4) + lD + 9 * le)
    l_tau = log(16) + lE - lt
    l_Cp = log(2) + lE
    l_nu_over_beta = log(32) - lt
    l_CL = log(p["C_L"])
    l_cL = log(p["c_L"])
    lUR = log(28 * 4**8) - l_cL

    # Bound the sum of the small activities and the contour contributions.
    def ex_coefficient(log_weight):
        return lD + 8 * (4 + log_weight) + logsum(lC + l_CL, log(3) + lUR)

    tests = Budget()
    put = tests.inequality
    small = tests.power
    put("SD.LK", 5 * log(2 * (1 + n1)), lL)
    put("σ≤N,N≥2", log(6), log(n))
    put("L regulator scaling", log(3) - mp.mpf("0.4") * lL, -log(2))
    put("L insertion contraction", 35 * log(2) + log(p["K_T"]) - mp.mpf("0.7") * lL, lt)
    put("B2/B3 insertion constant", log(2**8 * (1 + p["K_2"] / c)), log(p["K_T"]))
    put("B11 radius in admissible disk", log(p["c_L"] * p["b_max"]), log(p["c_L_B11"]))
    put("B12 linear remainder bound", log(8 * p["K_BMS"]) - mp.mpf("0.15") * lL, 0)
    put("SM tail bound", lT, -log(16))
    put("SM amplitude bound", log(64 * H) + 6 * lL - log(a0**4 * c**4), -log(16))
    put("SM L⁻³", log(H) - 3 * lL, -log(16))
    put("SmallI2.M₁_ge", log(8) + lD + 217 * le, lM1)
    put("SmallI2.M_ge", le + 2 * lM1, lM)
    put("Small156.M_ge", log(4) + lD + 9 * le, lM)
    put("SmallEnd.M₁_ge", l_rho_end + 2 * lC + lC1, lM1)
    put("SmallIns.hCp", logsum(lt - log(32) - lE, 0), log(2))
    put("SmallIns.θw", 217 * le - lM1, lt - log(4))

    small("Δ≥7/10", log(5), 1)
    small("B0 external threshold", -log(p["epsilon_B"]), 1)
    small("B0 ḡ≤1", log(p["A_star"]), 1)
    small("BMS.SmallK.t1", log(4 * p["K_BMS"]), "15/64")
    small("BMS.Small.s2", log(max(p["C_mu"], p["C_L"])), "1/64")
    small("BMS.Small.s3", log(p["K_BMS"]) + 3 * lL / 2, "33/64")
    small("BMS.SmallK.t2", log(64 * max(p["C_mu"], p["C_L"])), "1/2")
    small("BMS.Small.s4", log(lL / log(2)), 1)
    small("Good  g box and positive interval", log(4 / p["b_min"]), "1/2")
    small("Good  μ box", log(p["C_mu"]), 1)
    small(
        "P.h16,SM.hAm",
        log(max(30, 2 * CB * varrho / a0) / c) + log(p["b_max"]) / 4,
        "1/4",
    )
    small("VB.R2,B11 minimum radius", log(max(2, p["R_L"])) - l_cL, 1)
    small("B12 vacuum energy", l_CL + 2 * log(p["b_max"]), 2, log(log(2)))
    small("EstT.Vt0", log(A), 1, log(log(2)))
    small("SM β term", log(12) + 6 * lL, "1/8", -log(32))
    small("SM A₀ term", 6 * lL + log(A) + l_BA, 1, -log(32))
    small("Small156.small first term", lD + 8 * lM + l_CL, "3/10", -log(4))
    small(
        "Small156.small second term", 2 * lD + 8 * (4 + lM + lC) + l_CL, "3/10", -log(4)
    )
    small("Small156.small Ex", ex_coefficient(lM), "1/20", -log(4))
    small("Small156.Da", lD, "1/5")
    small("SmallI2.small aa", logsum(0, lD), "3/40", -log(4))
    small("SmallI2.small Ex", ex_coefficient(2 * lM1), "1/8", -log(4))
    small("SmallI2.Dβ", lD, "1/8")
    small("SmallEnd.β_le", 0, "1/8", -log(4))
    small("Lemma 15.6/15.7 extra margin", log(6), "1/40")
    small("SmallIns.hD", lD + logsum(0, l_tau, lE + l_nu_over_beta), "1/8")
    small("SmallIns.hDβ", log(16) + lD, "1/8")
    small("SmallIns.θc extraction term", log(2**25 * 7 * 4**8) - l_cL, 1, lt - log(8))
    small("SmallIns.θc  β term", log(2**16 * 8**8 * 32) + lD, "1/8", lt - log(8))

    t, count = tests.solve()
    l_h = log(c) + (t - log(p["b_min"])) / 4
    l_eta = l_lam - log(64) - logsum(0, log(A * c4) + logsum(0, lq + 6 * lL))
    l_mw = 2 * max(
        1,
        logsum(log(a0) + l_h, log(CA * varrho)),
        t,
        (log(32 * A * c4) + 4 * l_varrho + 6 * lL) / 4,
    )
    lhs_mw = log(2 * A * c4) + logsum(
        log(2) + l_eta - l_lam + logsum(0, lq + 6 * lL),
        -4 * l_mw + 4 * l_varrho + 6 * lL,
    )
    if lhs_mw > -log(4):
        raise ArithmeticError("SMw.h failed")
    return ell, L, varrho, a0, lC1, lM1, t, l_eta, l_mw, count + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--bounds", help="override defaults with a JSON file. Unknown keys are rejected"
    )
    args = parser.parse_args()
    values = DEFAULTS.copy()
    if args.bounds:
        with open(args.bounds, encoding="utf-8") as source:
            supplied = json.load(source, parse_float=str)
        unknown = supplied.keys() - values.keys()
        if unknown:
            parser.error("Unknown parameter" + ",".join(sorted(unknown)))
        values.update(supplied)
    mp.mp.dps = 100
    ell, L, varrho, a0, lC1, lM1, t, l_eta, l_mw, count = check(values)
    print("Input bounds", args.bounds or "illustrative values only")
    print(
        f"{count} scalar inequalities verified. For this L the bounds hold for 0 < ε ≤ exp(-t) ."
    )
    for name, value in (
        ("ℓ", ell),
        ("L", L),
        ("ϱ", varrho),
        ("a₀", a0),
        ("log C₁", lC1),
        ("log M₁", lM1),
        ("t", t),
        ("log η", l_eta),
        ("log mw before rounding up", l_mw),
    ):
        print(f"{name} = {mp.nstr(value, 16)}")


if __name__ == "__main__":
    main()
