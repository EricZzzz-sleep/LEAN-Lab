"""Linear-programming & Farkas obstruction tests for Main Road C potentials.

Tests whether an additive-by-prime stepwise potential
    Phi(n) = sum_{p | n} w(p, v_p(n))
can satisfy Phi(n') < Phi(n) on edges inside the X-smooth box B(S), for three
nested families:
  - linear: w(p, e) = c_p * e           (completely additive)
  - affine: w(p, e) = a_p + c_p * e     (includes log n - alpha log rad(n) + beta omega(n))
  - bank:   w(p, e) arbitrary (1 <= e < p)

When infeasible, exact rational RREF extracts an exact positive integer Farkas
certificate (fractional cycle) proving a rigorous No-Go theorem.

Run:
  python3 potential_lp.py --verify-certificates
  python3 potential_lp.py 19 23 29
"""
from collections import Counter
from fractions import Fraction
import math
import sys
import time
import numpy as np

from smooth_box_crt import primes_upto, box_edges


def arith_deriv_int(n):
    """Exact arithmetic derivative of positive integer n."""
    if n <= 1:
        return 0
    x, d = n, 0
    p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            d += e * (n // p)
        p += 1 if p == 2 else 2
    if x > 1:
        d += n // x
    return d


def factor_dict(n):
    """Prime factorization {p: e} of positive integer n."""
    out = {}
    x, p = n, 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            out[p] = e
        p += 1 if p == 2 else 2
    if x > 1:
        out[x] = 1
    return out


# Exact integer Farkas Certificate 1 (X = 19, all 9 nodes have indeg >= 1 in B(19)):
# prod_j D(n_j)^{m_j} == prod_j n_j^{m_j}, ruling out ALL completely additive stepwise potentials.
CERT_LINEAR_CORE_19 = [
    (48, 2 * 7),
    (44, 3**2),
    (31, 3**2 * 5**3 * 17),
    (25, 2 * 3**2 * 5 * 13**10),
    (22, 7**2 * 13**2 * 19**15),
    (10, 2 * 11**4 * 13 * 17**2),
    (9, 5**4 * 7**2),
    (6, 2 * 3**2 * 5 * 7 * 17**7),
    (5, 5**2 * 13 * 19**17),
]

# Exact integer Farkas Certificate 2 (X = 23, all 25 edges inside B(23)):
# For every prime power (p, e) with 1 <= e < p <= 23,
# sum_{p^e || D(n_j)} m_j == sum_{p^e || n_j} m_j,
# ruling out ALL stepwise potentials Phi(n) = sum_{p | n} w(p, v_p(n)) on R \cap D^{-1}(R).
CERT_BANK_ALL_23 = [
    (26683, 3 * 5**4 * 19),
    (25474, 3**2),
    (23079, 2 * 3 * 7**3 * 11),
    (22350, 2 * 5**2 * 7 * 13**2),
    (21268, 2 * 5 * 23),
    (16183, 5 * 7**4 * 19**2 * 23**2),
    (16183, 5**2 * 11**2 * 17**3 * 19),
    (13278, 5 * 7**2 * 13 * 17),
    (10156, 3 * 7**2 * 11 * 17**2),
    (9955, 7**4 * 11 * 23),
    (9955, 2 * 5**3 * 11**3 * 13 * 19),
    (9525, 2 * 7 * 11**2 * 13),
    (7524, 3 * 5**3 * 7**3 * 11**2 * 13),
    (6790, 3**2 * 5**3 * 17),
    (6658, 3 * 5**3 * 11 * 13**2),
    (6559, 5**3 * 7 * 19),
    (6351, 2 * 3**2 * 5**4 * 17 * 23**3),
    (5704, 2 * 5**3 * 7**2 * 13),
    (4465, 3**2 * 5 * 13**2 * 17**2),
    (2300, 2 * 3 * 5**2 * 11),
    (2100, 2 * 5**2 * 7**2 * 11**3 * 17**2),
    (1173, 3 * 11**2 * 23**3),
    (768, 2 * 3),
    (538, 2 * 3**2 * 7**2 * 23),
    (257, 5**2 * 17),
]


def verify_exact_certificates():
    """Verify both No-Go Farkas certificates using exact integer arithmetic."""
    # Verify Certificate 1 (completely additive, indeg >= 1 in B(19))
    lhs_exp, rhs_exp = Counter(), Counter()
    for m, n in CERT_LINEAR_CORE_19:
        dn = arith_deriv_int(n)
        fn, fdn = factor_dict(n), factor_dict(dn)
        assert all(e < p for p, e in fn.items()), f"{n} not in R"
        assert all(e < p for p, e in fdn.items()), f"D({n}) not in R"
        for p, e in fn.items():
            lhs_exp[p] += m * e
        for p, e in fdn.items():
            rhs_exp[p] += m * e
    assert lhs_exp == rhs_exp, f"Cert 1 mismatch: {lhs_exp} vs {rhs_exp}"
    print(
        f"[PASS] Certificate 1 (linear, 9 core edges, sum m = {sum(m for m, _ in CERT_LINEAR_CORE_19)}): "
        f"prod D(n_j)^m_j == prod n_j^m_j identically over Z."
    )

    # Verify Certificate 2 (arbitrary bank w(p, e), all edges in B(23))
    lhs_pe, rhs_pe = Counter(), Counter()
    for m, n in CERT_BANK_ALL_23:
        dn = arith_deriv_int(n)
        fn, fdn = factor_dict(n), factor_dict(dn)
        assert all(e < p for p, e in fn.items()), f"{n} not in R"
        assert all(e < p for p, e in fdn.items()), f"D({n}) not in R"
        for p, e in fn.items():
            lhs_pe[(p, e)] += m
        for p, e in fdn.items():
            rhs_pe[(p, e)] += m
    assert lhs_pe == rhs_pe, f"Cert 2 mismatch: {lhs_pe - rhs_pe} vs {rhs_pe - lhs_pe}"
    print(
        f"[PASS] Certificate 2 (arbitrary bank w(p, e), 25 edges, sum m = {sum(m for m, _ in CERT_BANK_ALL_23)}): "
        f"every prime-power (p, e) count matches identically ({len(lhs_pe)} distinct (p, e) pairs)."
    )


def decode_exps(code, S):
    exps = []
    for p in S:
        exps.append(code % p)
        code //= p
    return tuple(exps)


def build_feature_matrix(edges_decoded, S, family):
    r = len(S)
    if family == "linear":
        d = r
        def feat(exps):
            return np.array(exps, dtype=float)
    elif family == "affine":
        d = 2 * r
        def feat(exps):
            v = np.zeros(d)
            for i, e in enumerate(exps):
                if e > 0:
                    v[i] = 1.0
                    v[r + i] = float(e)
            return v
    elif family == "bank":
        offsets, cur = [], 0
        for p in S:
            offsets.append(cur)
            cur += p - 1
        d = cur
        def feat(exps):
            v = np.zeros(d)
            for i, e in enumerate(exps):
                if e > 0:
                    v[offsets[i] + (e - 1)] = 1.0
            return v
    else:
        raise ValueError(family)

    D = np.zeros((len(edges_decoded), d), dtype=float)
    for idx, (es, et) in enumerate(edges_decoded):
        D[idx] = feat(et) - feat(es)
    return D


def solve_convex_hull_min_norm(D, max_iter=5000, tol=1e-9):
    """Active-set minimum-norm point on conv(rows of D).
    Returns (min_norm, w = -x*, active_indices, active_weights)."""
    norms2 = np.sum(D * D, axis=1)
    idx0 = int(np.argmin(norms2))
    active = [idx0]
    lam = np.array([1.0])
    x = D[idx0].copy()

    for _ in range(max_iter):
        dots = D @ x
        j_min = int(np.argmin(dots))
        min_dot = float(dots[j_min])
        x_norm2 = float(np.dot(x, x))
        if x_norm2 < tol * tol:
            return math.sqrt(x_norm2), -x, active, lam
        if min_dot > 0 and (x_norm2 - min_dot) < 1e-7 * x_norm2:
            return math.sqrt(x_norm2), -x, active, lam
        if j_min not in active:
            active.append(j_min)
            lam = np.append(lam, 0.0)
        while True:
            A = D[active]
            k = len(active)
            G = A @ A.T + 1e-13 * np.eye(k)
            M = np.zeros((k + 1, k + 1))
            M[:k, :k] = G
            M[:k, k] = 1.0
            M[k, :k] = 1.0
            rhs = np.zeros(k + 1)
            rhs[k] = 1.0
            try:
                sol = np.linalg.solve(M, rhs)
            except np.linalg.LinAlgError:
                sol = np.linalg.lstsq(M, rhs, rcond=None)[0]
            u = sol[:k]
            if np.all(u >= -1e-12):
                lam = np.maximum(u, 0.0)
                lam /= lam.sum()
                keep = [i for i, v in enumerate(lam) if v > 1e-12]
                active = [active[i] for i in keep]
                lam = lam[keep]
                lam /= lam.sum()
                x = lam @ D[active]
                break
            neg = np.where(u < 0)[0]
            alpha = float(np.min(lam[neg] / (lam[neg] - u[neg])))
            lam = lam + alpha * (u - lam)
            keep = [i for i, v in enumerate(lam) if v > 1e-12]
            active = [active[i] for i in keep]
            lam = lam[keep]
            lam /= lam.sum()
            x = lam @ D[active]
    return float(np.linalg.norm(x)), -x, active, lam


def run_box_experiments(Xs):
    for X in Xs:
        t0 = time.time()
        S = primes_upto(X)
        f = box_edges(S)
        edges = [(u, v) for u, v in f.items() if u > 0 and v > 0]
        targets = {v for _, v in edges}
        all_dec = [(decode_exps(u, S), decode_exps(v, S)) for u, v in edges]
        core_dec = [(decode_exps(u, S), decode_exps(v, S)) for u, v in edges if u in targets]
        om3_dec = [
            (es, et) for es, et in all_dec
            if sum(e > 0 for e in es) <= 3 and sum(e > 0 for e in et) <= 3
        ]
        print(f"\n=== X = {X} (|S|={len(S)}, all={len(all_dec)}, core={len(core_dec)}, om<=3={len(om3_dec)}) ===")
        for label, ed in [("all", all_dec), ("core", core_dec), ("om<=3", om3_dec)]:
            res = []
            for fam in ["linear", "affine", "bank"]:
                D = build_feature_matrix(ed, S, fam)
                mn, w, act, _ = solve_convex_hull_min_norm(D)
                ok = float(np.max(D @ w)) < -1e-9
                res.append(f"{fam}:{'OK' if ok else f'NO({len(act)})'}")
            print(f"  {label:6s}: " + "  ".join(res))
        print(f"  ({time.time() - t0:.2f}s)")


if __name__ == "__main__":
    args = sys.argv[1:]
    if not args or "--verify-certificates" in args:
        verify_exact_certificates()
    Xs = [int(a) for a in args if a.isdigit()]
    if Xs:
        run_box_experiments(Xs)
