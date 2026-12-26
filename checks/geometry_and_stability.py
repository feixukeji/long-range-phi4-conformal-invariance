"""Sample connected sets and test the powers of L in the regulator inequalities."""

import numpy as np, random

random.seed(1)
np.random.seed(1)
# A cube has 26 neighbors when faces, edges and vertices all count as contact.
nb = [
    (a, b, c)
    for a in (-1, 0, 1)
    for b in (-1, 0, 1)
    for c in (-1, 0, 1)
    if (a, b, c) != (0, 0, 0)
]


# Mix chains with branching growth to sample different connected shapes.
def grow(N, mode):
    o = tuple(random.randrange(1000) for _ in range(3))
    X = [o]
    S = {o}
    while len(X) < N:
        base = X[-1] if (mode == 1 or random.random() < mode) else random.choice(X)
        d = random.choice(
            nb if mode != 1 else [(1, 1, 1), (1, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 1)]
        )
        p = tuple(base[i] + d[i] for i in range(3))
        if p not in S:
            S.add(p)
            X.append(p)
        elif mode != 1 or random.random() < 0.1:
            X.append(p) if False else None
    return S


# Small test values of L illustrate the size ratio, not the asymptotic threshold.
for L in (19, 41):
    worst = 0
    for N in list(range(9, 40)) + [60, 100, 200, 400]:
        for mode in (0, 0.5, 0.9, 1):
            for _ in range(60):
                X = grow(N, mode)
                n = len({tuple(c // L for c in p) for p in X})
                worst = max(worst, n / len(X))

    print(
        f"L={L}: random |X|>=9  |L^-1 Xbar|/|X| maximum {worst:.4f} (required <=8/9={8 / 9:.4f})"
    )

# At least two derivatives of the covariance make the shell integral summable.
for eps in (0.0, 0.1):
    for k in (2, 3, 4, 8):
        f = [
            (L ** (3 - (3 - eps) / 2 - k) - 1) / (3 - (3 - eps) / 2 - k)
            for L in (3, 9, 81, 10**4, 10**8)
        ]
        print(
            f"eps={eps} |a+b|={k}: int_1^L dl l^(2-2[phi]-k) =",
            [round(x, 4) for x in f],
        )
    p = 3 - (3 - eps) / 2
    print(
        f"eps={eps} zero derivatives (alpha term): L^-(3+eps)/2 * int_1^L dl l^(2-2[phi]) =",
        [round((1 - L**-p) / p, 4) for L in (3, 9, 81, 10**4)],
    )
