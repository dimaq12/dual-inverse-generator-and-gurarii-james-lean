"""Numerical checks of the estimates in the paper on finite samples.

Usage: python3 scripts/verify_dual_inverse_generator_and_gurarii_james.py
Writes scripts/dual_inverse_generator_and_gurarii_james_verification.json and exits with status 1 if
a check fails.  The computations are in floating-point arithmetic and are not part of any proof.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

RNG = np.random.default_rng(20261222)
RESULTS = []


def record(name, value, bound, relation, note):
    ok = bool(value <= bound) if relation == "<=" else bool(value >= bound)
    RESULTS.append({"check": name, "value": float(value), "relation": relation,
                    "bound": float(bound), "passed": ok, "note": note})


def frequencies(n):
    y = [1]
    while len(y) < n:
        y.append(y[-1] ** 2 + 1)
    return y


def weight(d):
    return 0.0 if d == 0 else 1.0 / (d * (math.floor(math.log2(d)) + 1))


def pair_basis(m):
    """Columns: the first 2m vectors of the conditional basis, in the coordinates (e, f) cut at m.

    The cut-off part of the vectors is treated separately in `partial_sum_norms`."""
    w = np.array([weight(d) for d in range(m)])
    b = np.zeros((2 * m, 2 * m))
    for n in range(m):
        b[n, 2 * n] = 1
        b[m + n:, 2 * n] = w[: m - n]
        b[m + n, 2 * n + 1] = 1
    return b


def basis_constant(b):
    inv = np.linalg.inv(b)
    return max(np.linalg.norm(b[:, :k] @ inv[:k], 2) for k in range(1, b.shape[1] + 1))


def check_reflection():
    # exact integers modulo the period: exp(2 pi i y) = 1, so only t y matters
    worst = 0.0
    for y in frequencies(6):
        for t in np.linspace(0, 2 * math.pi, 41):
            left = np.exp(t * (-1 - 1j * y))
            right = np.exp(2 * math.pi - 2 * t) * np.exp((2 * math.pi - t) * (-1 + 1j * y))
            worst = max(worst, abs(left - right))
    record("time reflection", worst, 1e-8, "<=",
           "exp(t conj(mu)) = exp(2 pi - 2 t) exp((2 pi - t) mu) for the integers 1, 2, 5, 26, 677, 458330")
    y = 2.5
    t = 1.0
    gap = abs(np.exp(t * (-1 - 1j * y)) - np.exp(2 * math.pi - 2 * t) * np.exp((2 * math.pi - t) * (-1 + 1j * y)))
    record("time reflection fails for a frequency that is not an integer", gap, 0.1, ">=", "y = 5/2, t = 1")


def check_variation():
    y = [float(v) for v in frequencies(9)]
    lam = np.array([1 / (-1 + 1j * v) for v in y])
    t = np.concatenate([[0.0], np.logspace(-3, 40, 20001)])
    e = np.exp(np.outer(t, lam))
    var = np.abs(np.diff(e, axis=1)).sum(axis=1)
    record("variation of exp(t / mu_k)", var.max(), 10, "<=", "first nine frequencies, 20002 values of t")


def check_parseval():
    worst = 0.0
    freq = [1, 2, 5, 26, -7]
    v = RNG.normal(size=(6, 5)) + 1j * RNG.normal(size=(6, 5))
    m = 256
    t = 2 * math.pi * np.arange(m) / m
    orbit = v @ np.exp(1j * np.outer(freq, t))
    worst = abs((np.abs(orbit) ** 2).sum() / m - (np.abs(v) ** 2).sum())
    record("Parseval", worst, 1e-9, "<=", "frequencies 1, 2, 5, 26, -7, random vectors in C^6")


def check_riesz():
    """For a random basis of C^4 the constant M of the periodic group satisfies both l^2 estimates."""
    freq = np.array(frequencies(4))
    slack = math.inf
    for _ in range(20):
        b = RNG.normal(size=(4, 4)) + 1j * RNG.normal(size=(4, 4))
        inv = np.linalg.inv(b)
        big = max(np.linalg.norm(b @ np.diag(np.exp(1j * freq * t)) @ inv, 2)
                  for t in np.linspace(0, 2 * math.pi, 721))
        d = np.diag(np.linalg.norm(b, axis=0))
        upper = np.linalg.norm(b @ np.linalg.inv(d), 2)
        lower = np.linalg.norm(d @ inv, 2)
        slack = min(slack, big / upper, big / lower)
    record("two-sided l^2 estimates", slack, 1.0, ">=",
           "smallest ratio of M to the best constants, 20 random bases of C^4")


def check_example():
    hs = sum(d * weight(d) ** 2 for d in range(1, 2 ** 20)) + 1 / 20
    tail0 = sum(weight(d) ** 2 for d in range(1, 2 ** 20)) + 2 ** -20
    bound = 2 + math.sqrt(hs) + math.sqrt(tail0)
    ratios = {}
    for m in (8, 32, 128, 256):
        b = pair_basis(m)
        record(f"basis constant of the conditional basis, m = {m}", basis_constant(b), bound, "<=",
               "coordinates cut at m; the bound is 2 + sqrt(sum d w^2) + sqrt(sum w^2)")
        u = b[:, ::2].sum(axis=1)
        ratios[m] = np.linalg.norm(u) / math.sqrt(m)
    record("projections onto the vectors of even index grow", ratios[256] - ratios[8], 0.5, ">=",
           "difference of the lower bounds for m = 256 and m = 8")


def check_partial_multipliers():
    worst_general, worst_ratio, worst_angle = 0.0, 0.0, 0.0
    for _ in range(40):
        n = int(RNG.integers(2, 13))
        b = np.eye(n) + np.triu(RNG.normal(size=(n, n)), 1) * RNG.uniform(0, 0.6)
        k = basis_constant(b)
        inv = np.linalg.inv(b)
        s = math.sqrt(max(0.0, 1 - 1 / k ** 2))
        gamma = (1 + math.log2(1 + s)) / 2
        rho = k + math.sqrt(k ** 2 - 1)
        for _ in range(40):
            c = RNG.choice([-1.0, 1.0], size=n)
            norm = np.linalg.norm(b @ np.diag(c) @ inv, 2)
            worst_general = max(worst_general, norm / (2 * math.sqrt(2) * k * n ** gamma))
            worst_ratio = max(worst_ratio, norm / (rho * n ** math.log2(rho)))
        for cut in range(1, n):
            q1, _ = np.linalg.qr(b[:, :cut])
            q2, _ = np.linalg.qr(b[:, cut:])
            worst_angle = max(worst_angle, np.linalg.norm(q1.T @ q2, 2) - s)
    record("partial multipliers, exponent gamma", worst_general, 1.0, "<=", "norm divided by the bound")
    record("partial multipliers, exponent log2(rho)", worst_ratio, 1.0, "<=", "norm divided by the bound")
    record("angle between consecutive blocks", worst_angle, 1e-9, "<=", "cosine minus sqrt(1 - 1/K^2)")


def main():
    check_reflection()
    check_variation()
    check_parseval()
    check_riesz()
    check_example()
    check_partial_multipliers()
    ok = all(r["passed"] for r in RESULTS)
    out = Path(__file__).with_name("dual_inverse_generator_and_gurarii_james_verification.json")
    out.write_text(json.dumps({"all_passed": ok, "checks": RESULTS}, indent=2) + "\n")
    for r in RESULTS:
        print("ok  " if r["passed"] else "FAIL", r["check"], f"{r['value']:.6g}", r["relation"], f"{r['bound']:.6g}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
