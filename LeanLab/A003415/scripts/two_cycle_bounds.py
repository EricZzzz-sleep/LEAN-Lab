"""Exact checks behind proofs.md, Theorem 5.3 and Proposition 5.5.

Run: python3 two_cycle_bounds.py
"""
from fractions import Fraction
import math


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


P = primes_upto(20000)

# Theorem 5.3: first k with sum_{i<=k} 1/p_i > 2.
partial, s = [], Fraction(0)
for p in P:
    s += Fraction(1, p)
    partial.append(s)
k = next(i + 1 for i, x in enumerate(partial) if x > 2)
print(f"first {k-1} primes: sum = {float(partial[k-2]):.6f}; first {k}: {float(partial[k-1]):.6f} (p_k = {P[k-1]})")
prim = math.prod(P[:k])
print(f"p_k# = {prim:.4e}, sqrt = {math.isqrt(prim):.4e}")
# Lower bound for min(n, m): find j with n < p_{j+1}# forcing omega(n) <= j.
for j in range(1, k):
    bound = math.isqrt(int(prim / partial[j - 1]))
    if bound < math.prod(P[: j + 1]):
        print(f"j = {j}: L(n) <= {float(partial[j-1]):.4f}, min(n, m) > {bound:.4e}")
        break

# Proposition 5.4: odd primes needed for reciprocal sum > 1.
s = Fraction(0)
for i, p in enumerate(P[1:]):
    s += Fraction(1, p)
    if s > 1:
        print(f"odd primes needed for sum > 1: {i+1} (up to {p})")
        break

# Proposition 5.5, q1 = 2: odd primes needed for sum > 1.99.
s, logprod = 0.0, 0.0
for i, p in enumerate(P[1:]):
    s += 1 / p
    logprod += math.log10(p)
    if s > 1.99:
        print(f"odd primes needed for sum > 1.99: {i+1} (up to {p}), product > 10^{logprod:.1f}")
        break
